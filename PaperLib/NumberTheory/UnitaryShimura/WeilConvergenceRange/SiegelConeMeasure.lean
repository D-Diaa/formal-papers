module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Root Multiplicities, Iwasawa Modular Characters, and Lebesgue Integrability on Siegel Weyl Cones

Graduate-textbook formalization of minimal-parabolic root multiplicities, positive Iwasawa modular
characters, ordered unitary Siegel Weyl chambers, multivariable Tonelli-Fubini cone integrability,
and Weil's convergence range $m - r > n$ (with boundary divergence at $m - r = n$) for reductive
dual pairs $(U(n, n), U(V))$ over a quadratic extension $[E : F] = 2$ (Weil, *Acta Math.* **113**
(1965), §§22–34; Kudla–Rallis, *J. reine angew. Math.* **387** (1988), §1; Ichino, *Amer. J. Math.*
**126** (2004), §1; Yamana, *Compos. Math.* **150** (2014), §2):

1. Unitary Witt signatures `UnitaryWittSignature`, parabolic root dimensions (`shortRootDim`,
   `longRootDim`, `offDiagRootDim`, `offDiagPairCount`), off-diagonal root cancellation, closed-form
   modular exponents `modularExponent U i = 2 * U.m - 2 - 4 * i.val`, Lie-algebraic root trace
   `parabolicRootTrace`, and positive Iwasawa modular character `modularDelta`.
2. Ordered unitary Siegel Weyl chamber `siegelChamber r t₀`, closedness, Borel measurability,
   positivity of Lebesgue volume, and uniform top-coordinate cone slicing via `chamberHeadBound`.
3. General multivariable power kernels `conePowerKernel`, prefix-exponent sums `conePrefixSum`,
   collapsed tail exponents `collapseHeadExponent`, necessary and sufficient Tonelli-Fubini
   Lebesgue integrability `integrableOn_conePowerKernel_iff`, and exact closed-form evaluation
   `integral_conePowerKernel_eq`.
4. Theta-Iwasawa coordinate exponents `weilCoordExponent`, Weil Siegel-cone kernel
   `weilSiegelKernel`, arithmetic telescoping sum `sum_range_step_exponent_int`, Weil range
   equivalence `step_exponents_neg_iff_weil_range`, unconditional convergence and closed-form
   integral `integrableOn_weilSiegelKernel` / `integral_weilSiegelKernel_eq`, boundary divergence
   `not_integrableOn_siegelChamber_splitU11` / `not_integrableOn_weilSiegelKernel_of_le`, and
   concrete signatures $U(2, 1)$, $U(3, 2)$, $U(3, 0)$, and $U(1, 1)$.

## Main declarations

- `UnitaryShimura.SiegelConeMeasure.UnitaryWittSignature`,
  `UnitaryShimura.SiegelConeMeasure.modularExponent`,
  `UnitaryShimura.SiegelConeMeasure.parabolicRootTrace`,
  `UnitaryShimura.SiegelConeMeasure.modularDelta`.
- `UnitaryShimura.SiegelConeMeasure.siegelChamber`,
  `UnitaryShimura.SiegelConeMeasure.chamberHeadBound`,
  `UnitaryShimura.SiegelConeMeasure.cons_mem_siegelChamber_iff`,
  `UnitaryShimura.SiegelConeMeasure.volume_siegelChamber_pos`.
- `UnitaryShimura.SiegelConeMeasure.conePowerKernel`,
  `UnitaryShimura.SiegelConeMeasure.conePrefixSum`,
  `UnitaryShimura.SiegelConeMeasure.collapseHeadExponent`,
  `UnitaryShimura.SiegelConeMeasure.integrableOn_conePowerKernel_iff`,
  `UnitaryShimura.SiegelConeMeasure.integral_conePowerKernel_eq`.
- `UnitaryShimura.SiegelConeMeasure.weilCoordExponent`,
  `UnitaryShimura.SiegelConeMeasure.weilSiegelKernel`,
  `UnitaryShimura.SiegelConeMeasure.sum_range_step_exponent_int`,
  `UnitaryShimura.SiegelConeMeasure.step_exponents_neg_iff_weil_range`,
  `UnitaryShimura.SiegelConeMeasure.integrableOn_weilSiegelKernel`,
  `UnitaryShimura.SiegelConeMeasure.integrableOn_weilSiegelKernel_iff`,
  `UnitaryShimura.SiegelConeMeasure.integral_weilSiegelKernel_eq`,
  `UnitaryShimura.SiegelConeMeasure.not_integrableOn_siegelChamber_splitU11`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal Topology

namespace UnitaryShimura.SiegelConeMeasure

/-! ### 1. Unitary Witt Towers, Parabolic Root Multiplicities, and Iwasawa Modular Character -/

/-- Unitary Witt signature `U = (m, r)` of a nondegenerate Hermitian space `V ≅ H^r ⊕ V₀` over a
quadratic extension `E / F`, storing ambient dimension `m = dim_E V`, Witt index `r`, and the
Witt-tower inequality `2 * r ≤ m` (\label{def:us-unitary-witt-signature}). -/
structure UnitaryWittSignature where
  /-- Ambient `E`-dimension `m = dim_E V` of the Hermitian space `V`. -/
  m : ℕ
  /-- Witt index `r` (rank of a maximal totally isotropic `E`-subspace of `V`). -/
  r : ℕ
  /-- Fundamental Witt-tower inequality `2 * r ≤ m` from `V ≅ H^r ⊕ V₀`. -/
  two_mul_r_le_m : 2 * r ≤ m
  deriving DecidableEq, Repr

/-- Dimension `m₀ = m - 2 * r` of the anisotropic Hermitian kernel `V₀` in `V ≅ H^r ⊕ V₀`
(\label{def:us-unitary-witt-signature}). -/
def UnitaryWittSignature.anisotropicDim (U : UnitaryWittSignature) : ℕ :=
  U.m - 2 * U.r

/-- Constructor evaluation for `UnitaryWittSignature.anisotropicDim`
(\label{def:us-unitary-witt-signature}). -/
@[simp]
theorem UnitaryWittSignature.anisotropicDim_mk (m r : ℕ) (h : 2 * r ≤ m) :
    (⟨m, r, h⟩ : UnitaryWittSignature).anisotropicDim = m - 2 * r := rfl

/-- Exact Witt dimension decomposition `m₀ + 2 * r = m`
(\label{def:us-unitary-witt-signature}). -/
theorem UnitaryWittSignature.anisotropicDim_add_two_mul_r (U : UnitaryWittSignature) :
    U.anisotropicDim + 2 * U.r = U.m := by
  have h := U.two_mul_r_le_m
  unfold UnitaryWittSignature.anisotropicDim
  omega

/-- The Witt index `r` never exceeds the ambient Hermitian dimension `m`
(\label{def:us-unitary-witt-signature}). -/
theorem UnitaryWittSignature.r_le_m (U : UnitaryWittSignature) : U.r ≤ U.m := by
  have h := U.two_mul_r_le_m
  omega

/-- Real root-space dimension `2 * anisotropicDim` of each short positive root `ε_i`
(`Hom_E(E, V₀)`) for a quadratic extension `[E : F] = 2`
(\label{def:us-parabolic-root-multiplicities}). -/
def shortRootDim (U : UnitaryWittSignature) : ℕ := 2 * U.anisotropicDim

/-- Real root-space dimension `1` of each long skew-Hermitian positive root `2 ε_i`
(\label{def:us-parabolic-root-multiplicities}). -/
def longRootDim : ℕ := 1

/-- Real root-space dimension `2` (`= [E : F]`) of each off-diagonal positive root `ε_i - ε_j` or
`ε_i + ε_j` (`i < j`) (\label{def:us-parabolic-root-multiplicities}). -/
def offDiagRootDim : ℕ := 2

/-- Number `r - 1 - i.val` of higher isotropic flag indices `j : Fin U.r` with `i < j`
(\label{def:us-parabolic-root-multiplicities}). -/
def offDiagPairCount (U : UnitaryWittSignature) (i : Fin U.r) : ℕ := U.r - 1 - i.val

/-- Minimal-parabolic modular exponent `2 * m₀ + 2 + 4 * (r - 1 - i.val)` of the `i`-th split-torus
coordinate `t_i` in `U(V)` (\label{def:us-parabolic-root-multiplicities}). -/
def modularExponent (U : UnitaryWittSignature) (i : Fin U.r) : ℕ :=
  2 * U.anisotropicDim + 2 + 4 * (U.r - 1 - i.val)

/-- Logarithmic adjoint trace of a split-torus element `x : Fin U.r → ℝ` acting on `Lie(N_B)` for
the minimal parabolic `B ⊂ U(V)`, summing short roots `ε_i`, long roots `2 ε_i`, and off-diagonal
pairs `ε_i - ε_j` and `ε_i + ε_j` (`i < j`) (\label{def:us-parabolic-root-multiplicities}). -/
def parabolicRootTrace (U : UnitaryWittSignature) (x : Fin U.r → ℝ) : ℝ :=
  ∑ i : Fin U.r,
    ((shortRootDim U : ℝ) * x i + (longRootDim : ℝ) * (2 * x i) +
      ∑ j ∈ Finset.Ioi i,
        ((offDiagRootDim : ℝ) * (x i - x j) + (offDiagRootDim : ℝ) * (x i + x j)))

/-- The cardinality of `{j : Fin U.r | i < j}` equals `offDiagPairCount U i = U.r - 1 - i.val`
(\label{prop:us-modular-exponent-closed-form}). -/
theorem card_Ioi_eq_offDiagPairCount (U : UnitaryWittSignature) (i : Fin U.r) :
    (Finset.Ioi i).card = offDiagPairCount U i := by
  rw [Fin.card_Ioi]
  rfl

/-- Decomposition of `modularExponent U i` into short, long (weight `2`), and paired off-diagonal
positive-root dimensions (\label{prop:us-modular-exponent-closed-form}). -/
theorem modularExponent_eq_root_sum (U : UnitaryWittSignature) (i : Fin U.r) :
    modularExponent U i =
      shortRootDim U + 2 * longRootDim + 2 * offDiagRootDim * offDiagPairCount U i := by
  unfold modularExponent shortRootDim longRootDim offDiagRootDim offDiagPairCount
  omega

/-- Exact Witt-invariant closed form `modularExponent U i = 2 * U.m - 2 - 4 * i.val` in `ℕ`
(\label{prop:us-modular-exponent-closed-form}). -/
theorem modularExponent_eq (U : UnitaryWittSignature) (i : Fin U.r) :
    modularExponent U i = 2 * U.m - 2 - 4 * i.val := by
  have hm := U.two_mul_r_le_m
  have hi := i.isLt
  unfold modularExponent UnitaryWittSignature.anisotropicDim
  omega

/-- Every split-torus modular exponent on an isotropic coordinate is at least `2`
(\label{prop:us-modular-exponent-closed-form}). -/
theorem two_le_modularExponent (U : UnitaryWittSignature) (i : Fin U.r) :
    2 ≤ modularExponent U i := by
  unfold modularExponent
  omega

/-- Exact integer cast `(modularExponent U i : ℤ) = 2 * U.m - 2 - 4 * i.val` without natural-number
truncation (\label{prop:us-modular-exponent-closed-form}). -/
theorem modularExponent_cast_int (U : UnitaryWittSignature) (i : Fin U.r) :
    (modularExponent U i : ℤ) = 2 * (U.m : ℤ) - 2 - 4 * (i.val : ℤ) := by
  have hm := U.two_mul_r_le_m
  have hi := i.isLt
  have h := modularExponent_eq U i
  omega

/-- Classical `1`-indexed form `2 * m + 2 - 4 * k` for `k = i.val + 1` of the minimal-parabolic
modular exponent (\label{prop:us-modular-exponent-closed-form}). -/
theorem modularExponent_one_indexed_int (U : UnitaryWittSignature) (i : Fin U.r) :
    (modularExponent U i : ℤ) = 2 * (U.m : ℤ) + 2 - 4 * ((i.val : ℤ) + 1) := by
  rw [modularExponent_cast_int]
  ring

/-- Exact real cast `(modularExponent U i : ℝ) = 2 * U.m - 2 - 4 * i.val`
(\label{prop:us-modular-exponent-closed-form}). -/
theorem modularExponent_cast_real (U : UnitaryWittSignature) (i : Fin U.r) :
    (modularExponent U i : ℝ) = 2 * (U.m : ℝ) - 2 - 4 * (i.val : ℝ) := by
  exact_mod_cast modularExponent_cast_int U i

/-- Off-diagonal root cancellation `(ε_i - ε_j) + (ε_i + ε_j) = 2 ε_i` reduces `parabolicRootTrace`
to `∑ i, modularExponent U i * x i` (\label{prop:us-modular-exponent-closed-form}). -/
theorem parabolicRootTrace_eq_sum_modularExponent (U : UnitaryWittSignature) (x : Fin U.r → ℝ) :
    parabolicRootTrace U x = ∑ i : Fin U.r, (modularExponent U i : ℝ) * x i := by
  unfold parabolicRootTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpair : ∀ j ∈ Finset.Ioi i,
      (offDiagRootDim : ℝ) * (x i - x j) + (offDiagRootDim : ℝ) * (x i + x j) = 4 * x i := by
    intro j _
    unfold offDiagRootDim
    push_cast
    ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, card_Ioi_eq_offDiagPairCount, nsmul_eq_mul]
  rw [modularExponent_eq_root_sum]
  unfold longRootDim offDiagRootDim
  push_cast
  ring

/-- Positive Iwasawa modular character `δ_B(U, t) = ∏ i, (t i) ^ (modularExponent U i)` of the
minimal parabolic subgroup `B ⊂ U(V)` (\label{def:us-modular-delta}). -/
def modularDelta (U : UnitaryWittSignature) (t : Fin U.r → ℝ) : ℝ :=
  ∏ i : Fin U.r, (t i) ^ (modularExponent U i : ℝ)

/-- Normalization `δ_B(U, 1) = 1` at the identity torus tuple (\label{def:us-modular-delta}). -/
@[simp]
theorem modularDelta_ones (U : UnitaryWittSignature) :
    modularDelta U (fun _ => (1 : ℝ)) = 1 := by
  unfold modularDelta
  simp

/-- Strict positivity of `modularDelta U t` on `(0, ∞)^r`
(\label{lem:us-modular-delta-properties}). -/
theorem modularDelta_pos (U : UnitaryWittSignature) {t : Fin U.r → ℝ}
    (ht : ∀ i : Fin U.r, 0 < t i) :
    0 < modularDelta U t := by
  unfold modularDelta
  exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) _

/-- Multiplicativity of `modularDelta U` on `[0, ∞)^r`
(\label{lem:us-modular-delta-properties}). -/
theorem modularDelta_mul (U : UnitaryWittSignature) {s t : Fin U.r → ℝ}
    (hs : ∀ i : Fin U.r, 0 ≤ s i) (ht : ∀ i : Fin U.r, 0 ≤ t i) :
    modularDelta U (fun i => s i * t i) = modularDelta U s * modularDelta U t := by
  unfold modularDelta
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Real.mul_rpow (hs i) (ht i)

/-- Exponential Lie-trace identity `δ_B(U, exp x) = exp (parabolicRootTrace U x)`
(\label{lem:us-modular-delta-properties}). -/
theorem modularDelta_exp (U : UnitaryWittSignature) (x : Fin U.r → ℝ) :
    modularDelta U (fun i => Real.exp (x i)) = Real.exp (parabolicRootTrace U x) := by
  unfold modularDelta
  rw [parabolicRootTrace_eq_sum_modularExponent, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_mul, mul_comm]

/-! ### 2. The Ordered Unitary Siegel Weyl Chamber and Recursive Cone Slicing -/

/-- The ordered unitary Siegel Weyl chamber
`{t : Fin r → ℝ | (∀ i, t₀ ≤ t i) ∧ Monotone (fun i => -(t i))}`, encoding `t 0 ≥ ... ≥ t₀`
(\label{def:us-siegel-chamber}). -/
def siegelChamber (r : ℕ) (t₀ : ℝ) : Set (Fin r → ℝ) :=
  {t | (∀ i : Fin r, t₀ ≤ t i) ∧ Monotone (fun i : Fin r => -(t i))}

/-- In Witt rank `r = 0`, the Siegel Weyl chamber is all of `Fin 0 → ℝ`
(\label{def:us-siegel-chamber}). -/
@[simp]
theorem siegelChamber_zero (t₀ : ℝ) : siegelChamber 0 t₀ = Set.univ := by
  ext t
  simp [siegelChamber, Monotone]

/-- Top-coordinate lower bound `b_{t₀}(u)` when peeling `t 0` off `Fin (r + 1) → ℝ`: equals `t₀`
when `r = 0` and `u 0` when `r ≥ 1` (\label{def:us-siegel-chamber}). -/
def chamberHeadBound (t₀ : ℝ) : ∀ {r : ℕ}, (Fin r → ℝ) → ℝ
  | 0, _ => t₀
  | _ + 1, u => u 0

/-- Base evaluation of `chamberHeadBound` at `r = 0` (\label{def:us-siegel-chamber}). -/
@[simp]
theorem chamberHeadBound_zero (t₀ : ℝ) (u : Fin 0 → ℝ) :
    chamberHeadBound t₀ u = t₀ := rfl

/-- Successor evaluation of `chamberHeadBound` at `r + 1` (\label{def:us-siegel-chamber}). -/
@[simp]
theorem chamberHeadBound_succ {r : ℕ} (t₀ : ℝ) (u : Fin (r + 1) → ℝ) :
    chamberHeadBound t₀ u = u 0 := rfl

/-- Equivalence between `siegelChamber r t₀` membership and lower-bounded antitonicity
`t 0 ≥ t 1 ≥ ... ≥ t (r - 1) ≥ t₀` (\label{lem:us-siegel-chamber-structure}). -/
theorem mem_siegelChamber_iff_antitone {r : ℕ} {t₀ : ℝ} {t : Fin r → ℝ} :
    t ∈ siegelChamber r t₀ ↔ (∀ i : Fin r, t₀ ≤ t i) ∧ Antitone t := by
  simp only [siegelChamber, Set.mem_ofPred, Monotone, Antitone, neg_le_neg_iff]

/-- The ordered Siegel Weyl chamber `siegelChamber r t₀` is closed in `Fin r → ℝ`
(\label{lem:us-siegel-chamber-structure}). -/
theorem isClosed_siegelChamber (r : ℕ) (t₀ : ℝ) : IsClosed (siegelChamber r t₀) := by
  have heq : siegelChamber r t₀ =
      (⋂ i : Fin r, {t : Fin r → ℝ | t₀ ≤ t i}) ∩
        ⋂ p : {p : Fin r × Fin r // p.1 ≤ p.2}, {t : Fin r → ℝ | -(t p.1.1) ≤ -(t p.1.2)} := by
    ext t
    simp only [siegelChamber, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall,
      Prod.forall, Monotone]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun p =>
      isClosed_le (continuous_apply p.1.1).neg (continuous_apply p.1.2).neg

/-- Borel measurability of `siegelChamber r t₀` in `Fin r → ℝ`
(\label{lem:us-siegel-chamber-structure}). -/
theorem measurableSet_siegelChamber (r : ℕ) (t₀ : ℝ) :
    MeasurableSet (siegelChamber r t₀) :=
  (isClosed_siegelChamber r t₀).measurableSet

/-- Recursive cone-slicing equivalence: `Fin.cons x u ∈ siegelChamber (r + 1) t₀` holds if and
only if `u ∈ siegelChamber r t₀` and `x ∈ Set.Ici (chamberHeadBound t₀ u)`
(\label{lem:us-siegel-chamber-structure}). -/
theorem cons_mem_siegelChamber_iff {r : ℕ} {t₀ x : ℝ} {u : Fin r → ℝ} :
    Fin.cons x u ∈ siegelChamber (r + 1) t₀ ↔
      u ∈ siegelChamber r t₀ ∧ x ∈ Set.Ici (chamberHeadBound t₀ u) := by
  rw [mem_siegelChamber_iff_antitone, mem_siegelChamber_iff_antitone, Set.mem_Ici]
  cases r with
  | zero =>
    constructor
    · intro h
      refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, ?_⟩
      simpa using h.1 0
    · intro h
      refine ⟨fun i => ?_, fun i j _ => ?_⟩
      · rw [Fin.eq_zero i]
        simpa using h.2
      · rw [Fin.eq_zero i, Fin.eq_zero j]
  | succ d =>
    simp only [chamberHeadBound_succ]
    constructor
    · intro h
      refine ⟨⟨fun j => ?_, fun j₁ j₂ hj => ?_⟩, ?_⟩
      · simpa using h.1 j.succ
      · simpa using h.2 (Fin.succ_le_succ_iff.mpr hj)
      · simpa using h.2 (Fin.zero_le (0 : Fin (d + 1)).succ)
    · rintro ⟨⟨hu_low, hu_anti⟩, hx⟩
      refine ⟨Fin.cases (le_trans (hu_low 0) hx) (fun j => hu_low j), ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          exact le_rfl
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact le_trans (hu_anti (Fin.zero_le j')) hx
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij
          exact (Fin.not_lt.mpr hij (Fin.succ_pos i')).elim
        · intro hij
          simp only [Fin.cons_succ]
          exact hu_anti (Fin.succ_le_succ_iff.mp hij)

/-- Positivity of the top-coordinate threshold `chamberHeadBound t₀ u` for `t₀ > 0` and
`u ∈ siegelChamber r t₀` (\label{lem:us-siegel-chamber-structure}). -/
theorem chamberHeadBound_pos {r : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) {u : Fin r → ℝ}
    (hu : u ∈ siegelChamber r t₀) :
    0 < chamberHeadBound t₀ u := by
  cases r with
  | zero => exact ht₀
  | succ d => exact lt_of_lt_of_le ht₀ (hu.1 0)

/-- Strictly positive Lebesgue volume `0 < volume (siegelChamber r t₀)` via an inscribed unit open
box of strictly decreasing intervals (\label{lem:us-siegel-chamber-structure}). -/
theorem volume_siegelChamber_pos (r : ℕ) (t₀ : ℝ) :
    0 < volume (siegelChamber r t₀) := by
  let box : Set (Fin r → ℝ) :=
    Set.univ.pi fun i : Fin r =>
      Set.Ioo (t₀ + ((r - 1 - i.val : ℕ) : ℝ)) (t₀ + ((r - i.val : ℕ) : ℝ))
  have hsub : box ⊆ siegelChamber r t₀ := by
    intro t ht
    rw [mem_siegelChamber_iff_antitone]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hi := ht i (Set.mem_univ i)
      have hnn : (0 : ℝ) ≤ ((r - 1 - i.val : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hi.1]
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hi := ht i (Set.mem_univ i)
        have hj := ht j (Set.mem_univ j)
        have hnat : r - j.val ≤ r - 1 - i.val := by
          have hij_lt : i.val < j.val := hlt
          omega
        have hcast : ((r - j.val : ℕ) : ℝ) ≤ ((r - 1 - i.val : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith [hi.1, hj.2]
  have hvol : volume box = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    have h1 : ∀ i : Fin r,
        volume (Set.Ioo (t₀ + ((r - 1 - i.val : ℕ) : ℝ)) (t₀ + ((r - i.val : ℕ) : ℝ))) = 1 := by
      intro i
      rw [Real.volume_Ioo]
      have hlt := i.isLt
      have hnat : r - i.val = (r - 1 - i.val) + 1 := by omega
      have hsub_eq :
          (t₀ + ((r - i.val : ℕ) : ℝ)) - (t₀ + ((r - 1 - i.val : ℕ) : ℝ)) = 1 := by
        rw [hnat]
        push_cast
        ring
      rw [hsub_eq, ENNReal.ofReal_one]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one]
  calc
    (0 : ℝ≥0∞) < 1 := zero_lt_one
    _ = volume box := hvol.symm
    _ ≤ volume (siegelChamber r t₀) := measure_mono hsub

/-! ### 3. Iterated Tonelli-Fubini Integrability and Closed-Form Cone Evaluation -/

/-- Multivariable power kernel `K_a(t) = ∏ i, (t i) ^ (a i - 1)` on `Fin r → ℝ`
(\label{def:us-cone-power-kernel}). -/
def conePowerKernel {r : ℕ} (a : Fin r → ℝ) (t : Fin r → ℝ) : ℝ :=
  ∏ i : Fin r, (t i) ^ (a i - 1)

/-- Empty-product normalization `conePowerKernel a t = 1` in rank `r = 0`
(\label{def:us-cone-power-kernel}). -/
@[simp]
theorem conePowerKernel_zero (a : Fin 0 → ℝ) (t : Fin 0 → ℝ) :
    conePowerKernel a t = 1 := by
  simp [conePowerKernel]

/-- Prefix-exponent sum `S_k(a) = ∑ j ≤ k, a j` arising after integrating `t 0 ≥ ... ≥ t k`
(\label{def:us-cone-power-kernel}). -/
def conePrefixSum {r : ℕ} (a : Fin r → ℝ) (k : Fin r) : ℝ :=
  ∑ j ∈ Finset.Iic k, a j

/-- Collapsed `(d + 1)`-variable exponent vector `(a 0 + a 1, a 2, ..., a (d + 1))` obtained after
integrating out `t 0 ∈ [t 1, ∞)` (\label{def:us-cone-power-kernel}). -/
def collapseHeadExponent {d : ℕ} (a : Fin (d + 2) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (a 0 + a 1) (Fin.tail (Fin.tail a))

/-- Initial prefix sum `conePrefixSum a 0 = a 0` (\label{lem:us-collapse-prefix-sum}). -/
@[simp]
theorem conePrefixSum_zero {d : ℕ} (a : Fin (d + 1) → ℝ) :
    conePrefixSum a 0 = a 0 := by
  unfold conePrefixSum
  have hIic : (Finset.Iic (0 : Fin (d + 1))) = {0} := by
    ext j
    simp
  rw [hIic, Finset.sum_singleton]

private lemma collapseHeadExponent_zero {d : ℕ} (a : Fin (d + 2) → ℝ) :
    collapseHeadExponent a 0 = a 0 + a 1 := rfl

private lemma collapseHeadExponent_succ {d : ℕ} (a : Fin (d + 2) → ℝ) (j : Fin d) :
    collapseHeadExponent a j.succ = a j.succ.succ := by
  simp [collapseHeadExponent, Fin.tail]

/-- Prefix-sum shift identity `conePrefixSum (collapseHeadExponent a) k = conePrefixSum a k.succ`
(\label{lem:us-collapse-prefix-sum}). -/
@[simp]
theorem conePrefixSum_collapseHeadExponent {d : ℕ} (a : Fin (d + 2) → ℝ) (k : Fin (d + 1)) :
    conePrefixSum (collapseHeadExponent a) k = conePrefixSum a k.succ := by
  unfold conePrefixSum
  have split_sum : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (c : Fin (m + 1)),
      (∑ j ∈ Finset.Iic c, f j) =
        f 0 + ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.succ ≤ c), f j.succ := by
    intro m f c
    have h0 : (0 : Fin (m + 1)) ∈ Finset.Iic c := Finset.mem_Iic.mpr (Fin.zero_le c)
    rw [← Finset.add_sum_erase _ _ h0]
    congr 1
    have hbij : (Finset.Iic c).erase 0 =
        ((Finset.univ : Finset (Fin m)).filter (fun j => j.succ ≤ c)).map
          ⟨Fin.succ, Fin.succ_injective m⟩ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      refine Fin.cases ?_ (fun j => ?_) x
      · simp [Fin.succ_ne_zero]
      · simp [Fin.succ_ne_zero]
    rw [hbij, Finset.sum_map]
    rfl
  rw [split_sum (collapseHeadExponent a) k, split_sum a k.succ]
  simp only [Fin.succ_le_succ_iff, collapseHeadExponent_zero]
  have hflt : ((Finset.univ : Finset (Fin (d + 1))).filter fun x => x ≤ k) = Finset.Iic k := by
    ext x
    simp
  rw [hflt, split_sum (fun j : Fin (d + 1) => a j.succ) k]
  have h1 : a (0 : Fin (d + 1)).succ = a 1 := rfl
  rw [h1, ← add_assoc]
  congr 1

/-- Total exponent sum invariance under `collapseHeadExponent`
(\label{lem:us-collapse-prefix-sum}). -/
@[simp]
theorem sum_collapseHeadExponent {d : ℕ} (a : Fin (d + 2) → ℝ) :
    (∑ j : Fin (d + 1), collapseHeadExponent a j) = ∑ i : Fin (d + 2), a i := by
  have hlast1 : (Finset.Iic (Fin.last d)) = Finset.univ := by
    ext j
    simp [Fin.le_last]
  have hlast2 : (Finset.Iic (Fin.last d).succ) = Finset.univ := by
    ext i
    have htop : (Fin.last d).succ = Fin.last (d + 1) := by
      ext
      simp
    rw [htop]
    simp [Fin.le_last]
  calc
    (∑ j : Fin (d + 1), collapseHeadExponent a j)
      = conePrefixSum (collapseHeadExponent a) (Fin.last d) := by
          unfold conePrefixSum
          rw [hlast1]
    _ = conePrefixSum a (Fin.last d).succ := conePrefixSum_collapseHeadExponent a (Fin.last d)
    _ = ∑ i : Fin (d + 2), a i := by
          unfold conePrefixSum
          rw [hlast2]

/-- Continuity of `conePowerKernel a` on `siegelChamber r t₀` when `t₀ > 0`
(\label{lem:us-collapse-prefix-sum}). -/
theorem continuousOn_conePowerKernel {r : ℕ} (a : Fin r → ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (conePowerKernel a) (siegelChamber r t₀) := by
  have hfn : conePowerKernel a =
      ∏ i : Fin r, (fun t : Fin r → ℝ => (t i) ^ (a i - 1)) := by
    ext t
    simp [conePowerKernel]
  rw [hfn]
  refine Finset.prod_induction _ (fun f => ContinuousOn f (siegelChamber r t₀))
    (fun _ _ hf hg => hf.mul hg)
    (continuousOn_const : ContinuousOn (fun _ : Fin r → ℝ => (1 : ℝ)) (siegelChamber r t₀))
    fun i _ => ?_
  refine ContinuousOn.rpow_const (continuous_apply i).continuousOn fun t ht => Or.inl ?_
  exact (lt_of_lt_of_le ht₀ (ht.1 i)).ne'

private lemma conePowerKernel_pos {r : ℕ} (a : Fin r → ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {t : Fin r → ℝ} (ht : t ∈ siegelChamber r t₀) :
    0 < conePowerKernel a t := by
  unfold conePowerKernel
  exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ (ht.1 i)) _

private lemma conePowerKernel_cons {r : ℕ} (a : Fin (r + 1) → ℝ) (x : ℝ) (u : Fin r → ℝ) :
    conePowerKernel a (Fin.cons x u) =
      x ^ (a 0 - 1) * ∏ j : Fin r, (u j) ^ (a j.succ - 1) := by
  unfold conePowerKernel
  rw [Fin.prod_univ_succ]
  simp

private lemma tail_prod_mul_rpow_eq_collapsed {d : ℕ} (a : Fin (d + 2) → ℝ) {u : Fin (d + 1) → ℝ}
    (hu0 : 0 < u 0) :
    (u 0) ^ (a 0) * (∏ j : Fin (d + 1), (u j) ^ (a j.succ - 1)) =
      conePowerKernel (collapseHeadExponent a) u := by
  rw [Fin.prod_univ_succ, ← mul_assoc]
  have h0 : (u 0) ^ (a 0) * (u 0) ^ (a (0 : Fin (d + 1)).succ - 1) =
      (u 0) ^ (collapseHeadExponent a 0 - 1) := by
    rw [← Real.rpow_add hu0]
    congr 1
    change a 0 + (a 1 - 1) = a 0 + a 1 - 1
    ring
  rw [h0]
  unfold conePowerKernel
  rw [Fin.prod_univ_succ]
  rfl

private lemma rank_one_chamber_preimage (t₀ : ℝ) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' siegelChamber 1 t₀ = Set.Ici t₀ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici, siegelChamber, Set.mem_ofPred]
  constructor
  · intro h
    simpa using h.1 0
  · intro hx
    refine ⟨fun i => ?_, fun i j _ => ?_⟩
    · rw [Fin.eq_zero i]
      simpa using hx
    · rw [Fin.eq_zero i, Fin.eq_zero j]

private lemma piFinZero_symm_eq_cons {r : ℕ} (p : ℝ × (Fin r → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by
  change @Fin.insertNth r (fun _ => ℝ) 0 p.1 p.2 = Fin.cons p.1 p.2
  exact Fin.insertNth_zero' p.1 p.2

private lemma combined_conePowerKernel_recursion :
    ∀ (r : ℕ) (a : Fin r → ℝ) {t₀ : ℝ}, 0 < t₀ →
      ((IntegrableOn (conePowerKernel a) (siegelChamber r t₀) volume ↔
          ∀ k : Fin r, conePrefixSum a k < 0) ∧
        ((∀ k : Fin r, conePrefixSum a k < 0) →
          (∫ t in siegelChamber r t₀, conePowerKernel a t) =
            t₀ ^ (∑ i : Fin r, a i) / ∏ k : Fin r, (- conePrefixSum a k)))
  | 0, a, t₀, _ => by
    refine ⟨⟨fun _ k => Fin.elim0 k, fun _ => ?_⟩, fun _ => ?_⟩
    · rw [siegelChamber_zero]
      have heq : conePowerKernel a = fun _ => (1 : ℝ) := funext (conePowerKernel_zero a)
      rw [heq]
      exact integrableOn_const (by simp)
    · rw [siegelChamber_zero]
      have heq : conePowerKernel a = fun _ => (1 : ℝ) := funext (conePowerKernel_zero a)
      have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ => Set.univ := by
          ext t
          simp
        rw [hpi, MeasureTheory.volume_pi_pi, Fin.prod_univ_zero]
      rw [heq]
      simp [Measure.real, hvol]
  | 1, a, t₀, ht₀ => by
    let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have mp : MeasurePreserving e volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    have hcomp : conePowerKernel a ∘ e = fun x : ℝ => x ^ (a 0 - 1) := by
      ext x
      simp [conePowerKernel, e]
    have hiff_int : IntegrableOn (conePowerKernel a) (siegelChamber 1 t₀) volume ↔
        IntegrableOn (fun x : ℝ => x ^ (a 0 - 1)) (Set.Ioi t₀) volume := by
      rw [← mp.integrableOn_comp_preimage hemb, rank_one_chamber_preimage, hcomp]
      exact integrableOn_Ici_iff_integrableOn_Ioi
    refine ⟨?_, ?_⟩
    · rw [hiff_int, integrableOn_Ioi_rpow_iff ht₀]
      constructor
      · intro hlt k
        rw [Fin.eq_zero k, conePrefixSum_zero]
        linarith
      · intro hk
        have h0 := hk 0
        rw [conePrefixSum_zero] at h0
        linarith
    · intro hk
      have h0 : a 0 < 0 := by simpa [conePrefixSum_zero] using hk 0
      have ha1 : a 0 - 1 < -1 := by linarith
      have hval : (∫ t in siegelChamber 1 t₀, conePowerKernel a t) =
          ∫ x in Set.Ioi t₀, x ^ (a 0 - 1) := by
        rw [← mp.setIntegral_preimage_emb hemb (conePowerKernel a) (siegelChamber 1 t₀)]
        rw [rank_one_chamber_preimage]
        have hfun : (fun x => conePowerKernel a (e x)) = fun x : ℝ => x ^ (a 0 - 1) := hcomp
        rw [hfun, integral_Ici_eq_integral_Ioi]
      rw [hval, integral_Ioi_rpow_of_lt ha1 ht₀]
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, conePrefixSum_zero]
      have hexp : a 0 - 1 + 1 = a 0 := by ring
      rw [hexp]
      ring
  | d + 2, a, t₀, ht₀ => by
    have ih := combined_conePowerKernel_recursion (d + 1) (collapseHeadExponent a) ht₀
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0).symm
    have mp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0).symm
    have hemb : MeasurableEmbedding e := e.measurableEmbedding
    have hcont_e : Continuous e := by
      have heq_e : (e : ℝ × (Fin (d + 1) → ℝ) → Fin (d + 2) → ℝ) =
          fun p => Fin.cons p.1 p.2 := funext piFinZero_symm_eq_cons
      rw [heq_e]
      exact continuous_pi (Fin.cases continuous_fst fun j =>
        (continuous_apply j).comp continuous_snd)
    let S : Set (ℝ × (Fin (d + 1) → ℝ)) := e ⁻¹' siegelChamber (d + 2) t₀
    have hS_meas : MeasurableSet S :=
      e.measurable (measurableSet_siegelChamber (d + 2) t₀)
    have hS_mem : ∀ p : ℝ × (Fin (d + 1) → ℝ),
        p ∈ S ↔ p.2 ∈ siegelChamber (d + 1) t₀ ∧ p.1 ∈ Set.Ici (p.2 0) := by
      intro p
      change e p ∈ siegelChamber (d + 2) t₀ ↔ _
      rw [piFinZero_symm_eq_cons, cons_mem_siegelChamber_iff, chamberHeadBound_succ]
    let g : ℝ × (Fin (d + 1) → ℝ) → ℝ := conePowerKernel a ∘ e
    let F : ℝ × (Fin (d + 1) → ℝ) → ℝ := Set.indicator S g
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
      rw [aestronglyMeasurable_indicator_iff hS_meas]
      have hcont : ContinuousOn g S :=
        (continuousOn_conePowerKernel a ht₀).comp hcont_e.continuousOn (Subset.refl _)
      exact hcont.aestronglyMeasurable hS_meas
    have hF_nonneg : ∀ p, 0 ≤ F p := by
      intro p
      by_cases hp : p ∈ S
      · simp only [F, Set.indicator_of_mem hp, g, Function.comp_apply]
        exact (conePowerKernel_pos a ht₀ hp).le
      · simp [F, Set.indicator_of_notMem hp]
    have hF_norm : ∀ p, ‖F p‖ = F p := fun p => Real.norm_of_nonneg (hF_nonneg p)
    let sliceFn (u : Fin (d + 1) → ℝ) : ℝ → ℝ :=
      Set.indicator (Set.Ici (u 0))
        (fun y : ℝ => y ^ (a 0 - 1) * ∏ j : Fin (d + 1), (u j) ^ (a j.succ - 1))
    have hF_slice_mem : ∀ {u : Fin (d + 1) → ℝ}, u ∈ siegelChamber (d + 1) t₀ →
        (fun x : ℝ => F (x, u)) = sliceFn u := by
      intro u hu
      ext x
      by_cases hx : x ∈ Set.Ici (u 0)
      · have hp : (x, u) ∈ S := (hS_mem (x, u)).mpr ⟨hu, hx⟩
        simp only [F, g, sliceFn, Function.comp_apply, Set.indicator_of_mem hp,
          Set.indicator_of_mem hx]
        change conePowerKernel a
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0).symm (x, u)) = _
        rw [piFinZero_symm_eq_cons, conePowerKernel_cons]
      · have hp : (x, u) ∉ S := fun h => hx ((hS_mem (x, u)).mp h).2
        simp [F, sliceFn, Set.indicator_of_notMem hp, Set.indicator_of_notMem hx]
    have hF_slice_notMem : ∀ {u : Fin (d + 1) → ℝ}, u ∉ siegelChamber (d + 1) t₀ →
        (fun x : ℝ => F (x, u)) = 0 := by
      intro u hu
      ext x
      have hp : (x, u) ∉ S := fun h => hu ((hS_mem (x, u)).mp h).1
      simp [F, Set.indicator_of_notMem hp]
    have hInt_bridge : IntegrableOn (conePowerKernel a) (siegelChamber (d + 2) t₀) volume ↔
        Integrable F (volume.prod volume) := by
      rw [← mp.integrableOn_comp_preimage hemb]
      exact (integrable_indicator_iff hS_meas).symm
    have hInner_eval : ∀ (ha0 : a 0 < 0) (u : Fin (d + 1) → ℝ),
        (∫ x : ℝ, F (x, u)) =
          Set.indicator (siegelChamber (d + 1) t₀)
            (fun v => (-a 0)⁻¹ * conePowerKernel (collapseHeadExponent a) v) u := by
      intro ha0 u
      by_cases hu : u ∈ siegelChamber (d + 1) t₀
      · rw [hF_slice_mem hu, Set.indicator_of_mem hu]
        dsimp only [sliceFn]
        rw [integral_indicator measurableSet_Ici, integral_mul_const, integral_Ici_eq_integral_Ioi]
        have hu0 : 0 < u 0 := lt_of_lt_of_le ht₀ (hu.1 0)
        have ha1 : a 0 - 1 < -1 := by linarith
        rw [integral_Ioi_rpow_of_lt ha1 hu0]
        have hexp : a 0 - 1 + 1 = a 0 := by ring
        rw [hexp]
        have hinv : -((u 0) ^ a 0) / a 0 = (-a 0)⁻¹ * (u 0) ^ a 0 := by
          have hnz : a 0 ≠ 0 := ha0.ne
          field_simp [hnz]
        rw [hinv, mul_assoc, tail_prod_mul_rpow_eq_collapsed a hu0]
      · rw [hF_slice_notMem hu, Set.indicator_of_notMem hu]
        simp
    have hrev : (∀ k : Fin (d + 2), conePrefixSum a k < 0) →
        IntegrableOn (conePowerKernel a) (siegelChamber (d + 2) t₀) volume := by
      intro hk
      have ha0 : a 0 < 0 := by simpa [conePrefixSum_zero] using hk 0
      have hk_tail : ∀ k : Fin (d + 1), conePrefixSum (collapseHeadExponent a) k < 0 := by
        intro k
        rw [conePrefixSum_collapseHeadExponent]
        exact hk k.succ
      have hcol_int :
          IntegrableOn (conePowerKernel (collapseHeadExponent a))
            (siegelChamber (d + 1) t₀) volume := ih.1.mpr hk_tail
      rw [hInt_bridge, integrable_prod_iff' hF_meas]
      refine ⟨Filter.Eventually.of_forall fun u => ?_, ?_⟩
      · by_cases hu : u ∈ siegelChamber (d + 1) t₀
        · rw [hF_slice_mem hu]
          dsimp only [sliceFn]
          rw [integrable_indicator_iff measurableSet_Ici]
          have hu0_pos : 0 < u 0 := lt_of_lt_of_le ht₀ (hu.1 0)
          have ha1 : a 0 - 1 < -1 := by linarith
          exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
            (integrableOn_Ioi_rpow_of_lt ha1 hu0_pos)).mul_const _
        · rw [hF_slice_notMem hu]
          exact integrable_zero _ _ _
      · have hnorm_eq : (fun u => ∫ x, ‖F (x, u)‖) =
            Set.indicator (siegelChamber (d + 1) t₀)
              (fun v => (-a 0)⁻¹ * conePowerKernel (collapseHeadExponent a) v) := by
          ext u
          simp_rw [hF_norm]
          exact hInner_eval ha0 u
        rw [hnorm_eq, integrable_indicator_iff (measurableSet_siegelChamber (d + 1) t₀)]
        exact hcol_int.const_mul _
    refine ⟨⟨?_, hrev⟩, ?_⟩
    · intro hint
      have hF_int : Integrable F (volume.prod volume) := hInt_bridge.mp hint
      have hae_x : ∀ᵐ u ∂volume, Integrable (fun x => F (x, u)) volume := hF_int.prod_left_ae
      have hpos_vol : 0 < volume (siegelChamber (d + 1) t₀) :=
        volume_siegelChamber_pos (d + 1) t₀
      have hex_u : ∃ u ∈ siegelChamber (d + 1) t₀, Integrable (fun x => F (x, u)) volume := by
        by_contra hnone
        have hsub : siegelChamber (d + 1) t₀ ⊆ {u | ¬ Integrable (fun x => F (x, u)) volume} :=
          fun u hu hiu => hnone ⟨u, hu, hiu⟩
        have hzero : volume {u | ¬ Integrable (fun x => F (x, u)) volume} = 0 :=
          ae_iff.mp hae_x
        exact hpos_vol.ne' (measure_mono_null hsub hzero)
      rcases hex_u with ⟨u₀, hu₀, hiu₀⟩
      have ha0 : a 0 < 0 := by
        rw [hF_slice_mem hu₀] at hiu₀
        dsimp only [sliceFn] at hiu₀
        rw [integrable_indicator_iff measurableSet_Ici] at hiu₀
        have hc_pos : 0 < ∏ j : Fin (d + 1), (u₀ j) ^ (a j.succ - 1) :=
          Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ (hu₀.1 j)) _
        have hpow : IntegrableOn (fun y : ℝ => y ^ (a 0 - 1)) (Set.Ici (u₀ 0)) volume := by
          have hmul : IntegrableOn
              (fun y : ℝ => (y ^ (a 0 - 1) * ∏ j : Fin (d + 1), (u₀ j) ^ (a j.succ - 1)) *
                (∏ j : Fin (d + 1), (u₀ j) ^ (a j.succ - 1))⁻¹)
              (Set.Ici (u₀ 0)) volume :=
            hiu₀.mul_const (∏ j : Fin (d + 1), (u₀ j) ^ (a j.succ - 1))⁻¹
          refine IntegrableOn.congr_fun hmul (fun y _ => ?_) measurableSet_Ici
          exact mul_inv_cancel_right₀ hc_pos.ne' (y ^ (a 0 - 1))
        have hu0_pos : 0 < u₀ 0 := lt_of_lt_of_le ht₀ (hu₀.1 0)
        have hioi : IntegrableOn (fun y : ℝ => y ^ (a 0 - 1)) (Set.Ioi (u₀ 0)) volume :=
          Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hpow
        have hlt := (integrableOn_Ioi_rpow_iff hu0_pos).mp hioi
        linarith
      have hnorm_int : Integrable (fun u => ∫ x, ‖F (x, u)‖) volume :=
        hF_int.integral_norm_prod_right
      have hnorm_eq : (fun u => ∫ x, ‖F (x, u)‖) =
          Set.indicator (siegelChamber (d + 1) t₀)
            (fun v => (-a 0)⁻¹ * conePowerKernel (collapseHeadExponent a) v) := by
        ext u
        simp_rw [hF_norm]
        exact hInner_eval ha0 u
      rw [hnorm_eq, integrable_indicator_iff (measurableSet_siegelChamber (d + 1) t₀)] at hnorm_int
      have hcol_int :
          IntegrableOn (conePowerKernel (collapseHeadExponent a))
            (siegelChamber (d + 1) t₀) volume := by
        have hnz : (-a 0) ≠ 0 := by linarith
        have hmul : IntegrableOn
            (fun v => (-a 0) * ((-a 0)⁻¹ * conePowerKernel (collapseHeadExponent a) v))
            (siegelChamber (d + 1) t₀) volume := hnorm_int.const_mul (-a 0)
        refine IntegrableOn.congr_fun hmul (fun v _ => ?_) (measurableSet_siegelChamber (d + 1) t₀)
        rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
      have hk_tail := ih.1.mp hcol_int
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa [conePrefixSum_zero] using ha0
      · rw [← conePrefixSum_collapseHeadExponent a k]
        exact hk_tail k
    · intro hk
      have ha0 : a 0 < 0 := by simpa [conePrefixSum_zero] using hk 0
      have hk_tail : ∀ k : Fin (d + 1), conePrefixSum (collapseHeadExponent a) k < 0 := by
        intro k
        rw [conePrefixSum_collapseHeadExponent]
        exact hk k.succ
      have hF_int : Integrable F (volume.prod volume) := hInt_bridge.mp (hrev hk)
      calc
        (∫ t in siegelChamber (d + 2) t₀, conePowerKernel a t)
          = ∫ p in S, g p ∂(volume.prod volume) := by
              symm
              exact mp.setIntegral_preimage_emb hemb (conePowerKernel a) (siegelChamber (d + 2) t₀)
        _ = ∫ p, F p ∂(volume.prod volume) := (integral_indicator hS_meas).symm
        _ = ∫ u, ∫ x, F (x, u) := integral_prod_symm F hF_int
        _ = ∫ u, Set.indicator (siegelChamber (d + 1) t₀)
              (fun v => (-a 0)⁻¹ * conePowerKernel (collapseHeadExponent a) v) u :=
              integral_congr_ae (Filter.Eventually.of_forall fun u => hInner_eval ha0 u)
        _ = (-a 0)⁻¹ * ∫ v in siegelChamber (d + 1) t₀,
              conePowerKernel (collapseHeadExponent a) v := by
              rw [integral_indicator (measurableSet_siegelChamber (d + 1) t₀), integral_const_mul]
        _ = (-a 0)⁻¹ *
              (t₀ ^ (∑ j : Fin (d + 1), collapseHeadExponent a j) /
                ∏ k : Fin (d + 1), (- conePrefixSum (collapseHeadExponent a) k)) := by
              rw [ih.2 hk_tail]
        _ = t₀ ^ (∑ i : Fin (d + 2), a i) / ∏ i : Fin (d + 2), (- conePrefixSum a i) := by
              have hprod : (∏ k : Fin (d + 1), (- conePrefixSum (collapseHeadExponent a) k)) =
                  ∏ k : Fin (d + 1), (- conePrefixSum a k.succ) := by
                refine Finset.prod_congr rfl fun k _ => ?_
                rw [conePrefixSum_collapseHeadExponent]
              rw [sum_collapseHeadExponent, hprod]
              rw [Fin.prod_univ_succ (f := fun i : Fin (d + 2) => - conePrefixSum a i)]
              rw [conePrefixSum_zero, inv_mul_eq_div, div_div, mul_comm _ (-a 0)]

/-- Multivariable Tonelli-Fubini sufficiency: if every prefix-exponent sum `conePrefixSum a k < 0`,
then `conePowerKernel a` is Lebesgue `IntegrableOn` `siegelChamber r t₀` (`t₀ > 0`)
(\label{thm:us-cone-power-integrable-iff}). -/
theorem integrableOn_conePowerKernel_of_prefix_neg {r : ℕ} {a : Fin r → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ha : ∀ k : Fin r, conePrefixSum a k < 0) :
    IntegrableOn (conePowerKernel a) (siegelChamber r t₀) volume :=
  (combined_conePowerKernel_recursion r a ht₀).1.mpr ha

/-- Exact closed-form Lebesgue integral of `conePowerKernel a` over `siegelChamber r t₀` (`t₀ > 0`)
when every prefix-exponent sum is strictly negative (\label{thm:us-cone-power-integrable-iff}). -/
theorem integral_conePowerKernel_eq {r : ℕ} {a : Fin r → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ha : ∀ k : Fin r, conePrefixSum a k < 0) :
    (∫ t in siegelChamber r t₀, conePowerKernel a t) =
      t₀ ^ (∑ i : Fin r, a i) / ∏ k : Fin r, (- conePrefixSum a k) :=
  (combined_conePowerKernel_recursion r a ht₀).2 ha

/-- Exact necessary and sufficient condition for Lebesgue integrability of `conePowerKernel a` on
`siegelChamber r t₀` (`t₀ > 0`): every prefix sum `conePrefixSum a k` (`k : Fin r`) is strictly
negative (\label{thm:us-cone-power-integrable-iff}). -/
theorem integrableOn_conePowerKernel_iff {r : ℕ} {a : Fin r → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (conePowerKernel a) (siegelChamber r t₀) volume ↔
      ∀ k : Fin r, conePrefixSum a k < 0 :=
  (combined_conePowerKernel_recursion r a ht₀).1

/-! ### 4. Weil's Convergence Range on Unitary Witt Towers and Boundary Sharpness -/

/-- Theta-Iwasawa coordinate exponent `2 * n - modularExponent U i` on the `i`-th split-torus
factor for the reductive dual pair `(U(n, n), U(V))` (\label{def:us-weil-siegel-kernel}). -/
def weilCoordExponent (U : UnitaryWittSignature) (n : ℕ) (i : Fin U.r) : ℝ :=
  2 * (n : ℝ) - (modularExponent U i : ℝ)

/-- Multivariable Weil theta-times-Iwasawa Siegel-cone kernel
`∏ i : Fin U.r, (t i) ^ (2 * n - modularExponent U i - 1)` (\label{def:us-weil-siegel-kernel}). -/
def weilSiegelKernel (U : UnitaryWittSignature) (n : ℕ) (t : Fin U.r → ℝ) : ℝ :=
  ∏ i : Fin U.r, (t i) ^ (2 * (n : ℝ) - (modularExponent U i : ℝ) - 1)

/-- Identification of `weilSiegelKernel U n` with `conePowerKernel (weilCoordExponent U n)`
(\label{def:us-weil-siegel-kernel}). -/
@[simp]
theorem weilSiegelKernel_eq_conePowerKernel (U : UnitaryWittSignature) (n : ℕ) :
    weilSiegelKernel U n = conePowerKernel (weilCoordExponent U n) := rfl

/-- Closed-form integer telescoping sum of the `k` leading theta-Iwasawa step exponents:
`∑ i ∈ Finset.range k, (2 * n - (2 * m - 2 - 4 * i)) = 2 * k * (n - m + k)`
(\label{prop:us-telescoping-weil-range}). -/
theorem sum_range_step_exponent_int (U : UnitaryWittSignature) (n k : ℕ) :
    (∑ i ∈ Finset.range k, (2 * (n : ℤ) - (2 * (U.m : ℤ) - 2 - 4 * (i : ℤ)))) =
      2 * (k : ℤ) * ((n : ℤ) - (U.m : ℤ) + (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Real prefix-exponent identity `conePrefixSum (weilCoordExponent U n) k = 2 * (k + 1) *
(n - m + (k + 1))` on `Fin U.r` (\label{prop:us-telescoping-weil-range}). -/
@[simp]
theorem conePrefixSum_weilCoordExponent (U : UnitaryWittSignature) (n : ℕ) (k : Fin U.r) :
    conePrefixSum (weilCoordExponent U n) k =
      2 * ((k.val : ℝ) + 1) * ((n : ℝ) - (U.m : ℝ) + ((k.val : ℝ) + 1)) := by
  unfold conePrefixSum weilCoordExponent
  have hbij : (∑ j ∈ Finset.Iic k, (2 * (n : ℝ) - (modularExponent U j : ℝ))) =
      ∑ i ∈ Finset.range (k.val + 1),
        (2 * (n : ℝ) - (2 * (U.m : ℝ) - 2 - 4 * (i : ℝ))) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hj_le : j ≤ k := Finset.mem_Iic.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hj_le))
    · intro j₁ _ j₂ _ hval
      exact Fin.ext hval
    · intro i hi
      have hle : i ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact ⟨⟨i, Nat.lt_of_le_of_lt hle k.isLt⟩, Finset.mem_Iic.mpr hle, rfl⟩
    · intro j _
      rw [modularExponent_cast_real]
  have hsum_real : ∀ c : ℕ,
      (∑ i ∈ Finset.range c, (2 * (n : ℝ) - (2 * (U.m : ℝ) - 2 - 4 * (i : ℝ)))) =
        2 * (c : ℝ) * ((n : ℝ) - (U.m : ℝ) + (c : ℝ)) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hbij, hsum_real (k.val + 1)]
  push_cast
  ring

private lemma sum_weilCoordExponent (U : UnitaryWittSignature) (n : ℕ) :
    (∑ i : Fin U.r, weilCoordExponent U n i) =
      2 * (U.r : ℝ) * ((n : ℝ) - (U.m : ℝ) + (U.r : ℝ)) := by
  rcases Nat.eq_zero_or_pos U.r with hr0 | hr_pos
  · have hempty : IsEmpty (Fin U.r) := by
      rw [hr0]
      infer_instance
    simp [hr0]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    let k_top : Fin U.r := ⟨d, by omega⟩
    have hIic : Finset.Iic k_top = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      change j.val ≤ d
      omega
    calc
      (∑ i : Fin U.r, weilCoordExponent U n i)
        = conePrefixSum (weilCoordExponent U n) k_top := by
            unfold conePrefixSum
            rw [hIic]
      _ = 2 * ((d : ℝ) + 1) * ((n : ℝ) - (U.m : ℝ) + ((d : ℝ) + 1)) :=
            conePrefixSum_weilCoordExponent U n k_top
      _ = 2 * (U.r : ℝ) * ((n : ℝ) - (U.m : ℝ) + (U.r : ℝ)) := by
            rw [hd]
            push_cast
            ring

/-- Converse arithmetic equivalence: every step exponent `(n : ℤ) - U.m + k` (`1 ≤ k ≤ U.r`) is
strictly negative if and only if either `U.r = 0` (`V` is anisotropic) or `n + U.r < U.m`
(`dim_E V - r > n`) (\label{prop:us-telescoping-weil-range}). -/
theorem step_exponents_neg_iff_weil_range (U : UnitaryWittSignature) (n : ℕ) :
    (∀ k : ℕ, 1 ≤ k → k ≤ U.r → (n : ℤ) - (U.m : ℤ) + (k : ℤ) < 0) ↔
      (U.r = 0 ∨ n + U.r < U.m) := by
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos U.r with hr0 | hr_pos
    · exact Or.inl hr0
    · right
      have htop := hk U.r hr_pos le_rfl
      omega
  · rintro (hr0 | hlt) k hk1 hkr
    · omega
    · omega

private lemma weil_prefix_neg_iff (U : UnitaryWittSignature) (n : ℕ) :
    (∀ k : Fin U.r, conePrefixSum (weilCoordExponent U n) k < 0) ↔
      (U.r = 0 ∨ n + U.r < U.m) := by
  rw [← step_exponents_neg_iff_weil_range]
  constructor
  · intro h k hk1 hkr
    have hk_lt : k - 1 < U.r := by omega
    have hk_eq : k - 1 + 1 = k := by omega
    have hpref := h ⟨k - 1, hk_lt⟩
    rw [conePrefixSum_weilCoordExponent] at hpref
    have hpos : (0 : ℝ) < 2 * (((k - 1 : ℕ) : ℝ) + 1) := by positivity
    have hneg : ((n : ℝ) - (U.m : ℝ) + (((k - 1 : ℕ) : ℝ) + 1)) < 0 := by nlinarith
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast hk_eq
    rw [hcast] at hneg
    have hint : ((n : ℤ) - (U.m : ℤ) + (k : ℤ) : ℝ) < 0 := by simpa using hneg
    exact_mod_cast hint
  · intro h k
    rw [conePrefixSum_weilCoordExponent]
    have hk_int := h (k.val + 1) (by omega) (by omega)
    have hk_real : ((n : ℝ) - (U.m : ℝ) + ((k.val : ℝ) + 1)) < 0 := by
      have hcast : (((n : ℤ) - (U.m : ℤ) + ((k.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) < 0 := by
        exact_mod_cast hk_int
      push_cast at hcast
      exact hcast
    have hpos : (0 : ℝ) < 2 * ((k.val : ℝ) + 1) := by positivity
    exact mul_neg_of_pos_of_neg hpos hk_real

/-- Unconditional Lebesgue `IntegrableOn` of the multivariable Weil theta-times-Iwasawa power
kernel `∏ i, (t i) ^ (2 * n - modularExponent U i - 1)` on `siegelChamber U.r t₀` (`t₀ > 0`) in
Weil's convergence range `U.r = 0 ∨ n + U.r < U.m` (\label{thm:us-weil-siegel-cone-convergence}). -/
theorem integrableOn_weilSiegelKernel (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hw : U.r = 0 ∨ n + U.r < U.m) :
    IntegrableOn
      (fun t : Fin U.r → ℝ => ∏ i : Fin U.r, (t i) ^ (2 * (n : ℝ) - (modularExponent U i : ℝ) - 1))
      (siegelChamber U.r t₀) volume := by
  change IntegrableOn (conePowerKernel (weilCoordExponent U n)) (siegelChamber U.r t₀) volume
  exact integrableOn_conePowerKernel_of_prefix_neg ht₀ ((weil_prefix_neg_iff U n).mpr hw)

/-- Necessary and sufficient Weil convergence criterion on the ordered Siegel Weyl chamber: for
`t₀ > 0`, `weilSiegelKernel U n` is Lebesgue `IntegrableOn` `siegelChamber U.r t₀` if and only if
`U.r = 0 ∨ n + U.r < U.m` (\label{thm:us-weil-siegel-cone-convergence}). -/
theorem integrableOn_weilSiegelKernel_iff (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume ↔
      (U.r = 0 ∨ n + U.r < U.m) := by
  rw [weilSiegelKernel_eq_conePowerKernel, integrableOn_conePowerKernel_iff ht₀]
  exact weil_prefix_neg_iff U n

/-- Exact closed-form evaluation of `∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t` across
Weil's convergence range (\label{thm:us-weil-siegel-cone-convergence}). -/
theorem integral_weilSiegelKernel_eq (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hw : U.r = 0 ∨ n + U.r < U.m) :
    (∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t) =
      t₀ ^ (2 * (U.r : ℝ) * ((n : ℝ) - (U.m : ℝ) + (U.r : ℝ))) /
        ∏ k : Fin U.r, (2 * ((k.val : ℝ) + 1) * ((U.m : ℝ) - (n : ℝ) - ((k.val : ℝ) + 1))) := by
  rw [weilSiegelKernel_eq_conePowerKernel]
  rw [integral_conePowerKernel_eq ht₀ ((weil_prefix_neg_iff U n).mpr hw)]
  rw [sum_weilCoordExponent]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [conePrefixSum_weilCoordExponent]
  ring

/-- Explicit positivity and `t₀ ^ (-2 * r) / 2 ^ r` tail decay bound for the ordered Siegel-cone
integral when `1 ≤ t₀` and `U.r = 0 ∨ n + U.r < U.m`
(\label{thm:us-weil-siegel-cone-convergence}). -/
theorem integral_weilSiegelKernel_le_of_one_le (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 1 ≤ t₀) (hw : U.r = 0 ∨ n + U.r < U.m) :
    0 < (∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t) ∧
      (∫ t in siegelChamber U.r t₀, weilSiegelKernel U n t) ≤
        t₀ ^ (-(2 * (U.r : ℝ))) / (2 : ℝ) ^ U.r := by
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀
  rw [integral_weilSiegelKernel_eq U n ht₀_pos hw]
  rcases hw with hr0 | hlt
  · have hempty : IsEmpty (Fin U.r) := by
      rw [hr0]
      infer_instance
    simp [hr0]
  · have hfac_ge_two : ∀ k : Fin U.r,
        (2 : ℝ) ≤ 2 * ((k.val : ℝ) + 1) * ((U.m : ℝ) - (n : ℝ) - ((k.val : ℝ) + 1)) := by
      intro k
      have hk_lt := k.isLt
      have hle : n + (k.val + 1) + 1 ≤ U.m := by omega
      have hcast : ((n + (k.val + 1) + 1 : ℕ) : ℝ) ≤ (U.m : ℝ) := by exact_mod_cast hle
      push_cast at hcast
      have hgap : (1 : ℝ) ≤ (U.m : ℝ) - (n : ℝ) - ((k.val : ℝ) + 1) := by linarith
      have hk1 : (1 : ℝ) ≤ (k.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
      nlinarith
    have hden_ge : (2 : ℝ) ^ U.r ≤
        ∏ k : Fin U.r, (2 * ((k.val : ℝ) + 1) * ((U.m : ℝ) - (n : ℝ) - ((k.val : ℝ) + 1))) := by
      calc
        (2 : ℝ) ^ U.r = ∏ _k : Fin U.r, (2 : ℝ) := by simp
        _ ≤ ∏ k : Fin U.r,
              (2 * ((k.val : ℝ) + 1) * ((U.m : ℝ) - (n : ℝ) - ((k.val : ℝ) + 1))) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => hfac_ge_two k)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ U.r := by positivity
    have hnum_pos : 0 < t₀ ^ (2 * (U.r : ℝ) * ((n : ℝ) - (U.m : ℝ) + (U.r : ℝ))) :=
      Real.rpow_pos_of_pos ht₀_pos _
    refine ⟨div_pos hnum_pos (lt_of_lt_of_le hden_pos hden_ge), ?_⟩
    have hexp_le : 2 * (U.r : ℝ) * ((n : ℝ) - (U.m : ℝ) + (U.r : ℝ)) ≤ -(2 * (U.r : ℝ)) := by
      have hm_le : ((n + U.r + 1 : ℕ) : ℝ) ≤ (U.m : ℝ) := by
        exact_mod_cast (by omega : n + U.r + 1 ≤ U.m)
      push_cast at hm_le
      nlinarith [Nat.cast_nonneg (α := ℝ) U.r]
    exact div_le_div₀ (Real.rpow_nonneg ht₀_pos.le _)
      (Real.rpow_le_rpow_of_exponent_le ht₀ hexp_le) hden_pos hden_ge

/-- General divergence outside Weil's range: for every isotropic unitary Witt signature (`U.r > 0`)
and every genus `n` with `U.m ≤ n + U.r`, `weilSiegelKernel U n` is NOT Lebesgue `IntegrableOn`
`siegelChamber U.r t₀` for `t₀ > 0` (\label{thm:us-boundary-divergence-sharpness}). -/
theorem not_integrableOn_weilSiegelKernel_of_le (U : UnitaryWittSignature) (n : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hr : 0 < U.r) (hbad : U.m ≤ n + U.r) :
    ¬ IntegrableOn (weilSiegelKernel U n) (siegelChamber U.r t₀) volume := by
  rw [integrableOn_weilSiegelKernel_iff U n ht₀]
  omega

/-- Boundary sharpness on split rank-one `U(1, 1)` (`r = 1, m = 2, n = 1`, where `m - r = 1 = n`)
at cutoff `t₀ = 1`: `(t 0) ^ ((2 * 1) - (2 * 2 - 2) - 1) = (t 0) ^ (-1)` is NOT Lebesgue
`IntegrableOn` `siegelChamber 1 1` (\label{thm:us-boundary-divergence-sharpness}). -/
theorem not_integrableOn_siegelChamber_splitU11 :
    ¬ IntegrableOn
      (fun t : Fin 1 → ℝ => (t 0) ^ ((2 * 1 : ℝ) - (2 * 2 - 2) - 1))
      (siegelChamber 1 1) volume := by
  intro hint
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have mp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hpre := (mp.integrableOn_comp_preimage hemb).mpr hint
  rw [rank_one_chamber_preimage] at hpre
  have hioi : IntegrableOn (fun x : ℝ => x ^ ((-1 : ℝ))) (Set.Ioi (1 : ℝ)) volume := by
    have h1 := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hpre
    refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
    dsimp [e]
    norm_num
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ)) hioi

/-! ### 5. Concrete Unitary Witt Signatures and Evaluated Integrals -/

/-- Quasi-split Picard unitary group signature `U(2, 1)` (`m = 3, r = 1`, `anisotropicDim = 1`)
(\label{ex:us-concrete-unitary-signatures}). -/
def sigU21 : UnitaryWittSignature := ⟨3, 1, by decide⟩

/-- Higher-rank quasi-split unitary group signature `U(3, 2)` (`m = 5, r = 2`, `anisotropicDim = 1`)
(\label{ex:us-concrete-unitary-signatures}). -/
def sigU32 : UnitaryWittSignature := ⟨5, 2, by decide⟩

/-- Split rank-one unitary group signature `U(1, 1)` (`m = 2, r = 1`, `anisotropicDim = 0`)
(\label{ex:us-concrete-unitary-signatures}). -/
def sigU11 : UnitaryWittSignature := ⟨2, 1, by decide⟩

/-- Compact definite unitary group signature `U(3, 0)` (`m = 3, r = 0`, `anisotropicDim = 3`)
(\label{ex:us-concrete-unitary-signatures}). -/
def anisotropicSigU30 : UnitaryWittSignature := ⟨3, 0, by decide⟩

/-- Concrete evaluation of root dimensions, modular character, and Lie trace on `U(2, 1)` (`m = 3,
r = 1`) (\label{ex:us-concrete-unitary-signatures}). -/
theorem sigU21_modular_evaluations (s : ℝ) :
    shortRootDim sigU21 = 2 ∧
      offDiagPairCount sigU21 ⟨0, by decide⟩ = 0 ∧
      modularExponent sigU21 ⟨0, by decide⟩ = 4 ∧
      modularDelta sigU21 (fun _ => s) = s ^ (4 : ℝ) ∧
      parabolicRootTrace sigU21 (fun _ => s) = 4 * s := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · change ∏ _i : Fin 1, s ^ (4 : ℝ) = s ^ (4 : ℝ)
    simp
  · rw [parabolicRootTrace_eq_sum_modularExponent]
    change ∑ _i : Fin 1, ((4 : ℕ) : ℝ) * s = 4 * s
    simp

/-- Concrete evaluation of root dimensions, Lie trace, and collapsed exponent vector on `U(3, 2)`
(`m = 5, r = 2`) at genus `n = 2` (\label{ex:us-concrete-unitary-signatures}). -/
theorem sigU32_modular_evaluations (s₁ s₂ : ℝ) :
    shortRootDim sigU32 = 2 ∧
      offDiagPairCount sigU32 ⟨0, by decide⟩ = 1 ∧
      modularExponent sigU32 ⟨0, by decide⟩ = 8 ∧
      modularExponent sigU32 ⟨1, by decide⟩ = 4 ∧
      parabolicRootTrace sigU32 (fun i => if i.val = 0 then s₁ else s₂) = 8 * s₁ + 4 * s₂ ∧
      collapseHeadExponent (weilCoordExponent sigU32 2) 0 = -4 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [parabolicRootTrace_eq_sum_modularExponent]
    change ∑ i : Fin 2,
        (modularExponent sigU32 ⟨i.val, i.isLt⟩ : ℝ) * (if i.val = 0 then s₁ else s₂) =
      8 * s₁ + 4 * s₂
    rw [Fin.sum_univ_two]
    have h0 : modularExponent sigU32 ⟨0, by decide⟩ = 8 := rfl
    have h1 : modularExponent sigU32 ⟨1, by decide⟩ = 4 := rfl
    simp [h0, h1]
  · change weilCoordExponent sigU32 2 ⟨0, by decide⟩ +
        weilCoordExponent sigU32 2 ⟨1, by decide⟩ = -4
    have h0 : modularExponent sigU32 ⟨0, by decide⟩ = 8 := rfl
    have h1 : modularExponent sigU32 ⟨1, by decide⟩ = 4 := rfl
    simp only [weilCoordExponent, h0, h1]
    norm_num

/-- Concrete non-vacuity witness for `siegelChamber` and `chamberHeadBound` in Witt ranks `1` and
`2` (\label{ex:us-concrete-unitary-signatures}). -/
theorem concrete_chamber_witnesses :
    (fun _ : Fin 1 => (2 : ℝ)) ∈ siegelChamber 1 1 ∧
      ![(5 : ℝ), (3 : ℝ)] ∈ siegelChamber 2 1 ∧
      chamberHeadBound 1 ![(5 : ℝ), (3 : ℝ)] = 5 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [mem_siegelChamber_iff_antitone]
    exact ⟨fun _ => by norm_num, fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]⟩
  · rw [mem_siegelChamber_iff_antitone]
    refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    intro i j hij
    fin_cases i
    · fin_cases j
      · norm_num
      · norm_num
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num

/-- Convergence on quasi-split `U(2, 1)` (`m = 3, r = 1`) at genus `n = 1` (`m - r = 2 > 1`)
(\label{ex:us-concrete-unitary-signatures}). -/
theorem integrableOn_sigU21_genus1 {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (weilSiegelKernel sigU21 1) (siegelChamber 1 t₀) volume :=
  integrableOn_weilSiegelKernel sigU21 1 ht₀ (Or.inr (by decide))

/-- Exact integral `t₀ ^ (-2) / 2` on `U(2, 1)` at genus `n = 1`
(\label{ex:us-concrete-unitary-signatures}). -/
theorem integral_sigU21_genus1 {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∫ t in siegelChamber 1 t₀, weilSiegelKernel sigU21 1 t) = t₀ ^ (-2 : ℝ) / 2 := by
  have heq := integral_weilSiegelKernel_eq sigU21 1 ht₀ (Or.inr (by decide))
  have hsimp :
      t₀ ^ (2 * (sigU21.r : ℝ) * (((1 : ℕ) : ℝ) - (sigU21.m : ℝ) + (sigU21.r : ℝ))) /
          ∏ k : Fin sigU21.r,
            (2 * ((k.val : ℝ) + 1) * ((sigU21.m : ℝ) - ((1 : ℕ) : ℝ) - ((k.val : ℝ) + 1))) =
        t₀ ^ (-2 : ℝ) / 2 := by
    rw [show sigU21.r = 1 from rfl, show sigU21.m = 3 from rfl, Fin.prod_univ_one]
    have hexp :
        (2 : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) = -2 := by
      norm_num
    have hden : (2 : ℝ) * ((((0 : Fin 1).val : ℝ) + 1)) * (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) -
        (((0 : Fin 1).val : ℝ) + 1)) = 2 := by norm_num
    rw [hexp, hden]
  exact heq.trans hsimp

/-- Convergence on higher-rank `U(3, 2)` (`m = 5, r = 2`) at genus `n = 2` (`m - r = 3 > 2`),
even though the marginal `t 1` factor has exponent `-1` before integrating `t 0 ≥ t 1`
(\label{ex:us-concrete-unitary-signatures}). -/
theorem integrableOn_sigU32_genus2 {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (weilSiegelKernel sigU32 2) (siegelChamber 2 t₀) volume :=
  integrableOn_weilSiegelKernel sigU32 2 ht₀ (Or.inr (by decide))

/-- Exact 2D cone integral `t₀ ^ (-4) / 16` on `U(3, 2)` at genus `n = 2`
(\label{ex:us-concrete-unitary-signatures}). -/
theorem integral_sigU32_genus2 {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∫ t in siegelChamber 2 t₀, weilSiegelKernel sigU32 2 t) = t₀ ^ (-4 : ℝ) / 16 := by
  have heq := integral_weilSiegelKernel_eq sigU32 2 ht₀ (Or.inr (by decide))
  have hsimp :
      t₀ ^ (2 * (sigU32.r : ℝ) * (((2 : ℕ) : ℝ) - (sigU32.m : ℝ) + (sigU32.r : ℝ))) /
          ∏ k : Fin sigU32.r,
            (2 * ((k.val : ℝ) + 1) * ((sigU32.m : ℝ) - ((2 : ℕ) : ℝ) - ((k.val : ℝ) + 1))) =
        t₀ ^ (-4 : ℝ) / 16 := by
    rw [show sigU32.r = 2 from rfl, show sigU32.m = 5 from rfl, Fin.prod_univ_two]
    have hexp :
        (2 : ℝ) * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - ((5 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) = -4 := by
      norm_num
    have hden :
        (2 : ℝ) * ((((0 : Fin 2).val : ℝ) + 1)) *
            (((5 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - (((0 : Fin 2).val : ℝ) + 1)) *
          ((2 : ℝ) * ((((1 : Fin 2).val : ℝ) + 1)) *
            (((5 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - (((1 : Fin 2).val : ℝ) + 1))) = 16 := by
      norm_num
    rw [hexp, hden]
  exact heq.trans hsimp

/-- Convergence for all `n : ℕ` on compact definite `U(3, 0)` (`m = 3, r = 0`)
(\label{ex:us-concrete-unitary-signatures}). -/
theorem integrableOn_anisotropicSigU30 (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (weilSiegelKernel anisotropicSigU30 n) (siegelChamber 0 t₀) volume :=
  integrableOn_weilSiegelKernel anisotropicSigU30 n ht₀ (Or.inl rfl)

/-- Boundary divergence of `weilSiegelKernel sigU11 1` on split `U(1, 1)` (`m = 2, r = 1, n = 1`)
at cutoff `t₀ = 1` (\label{ex:us-concrete-unitary-signatures}). -/
theorem not_integrableOn_sigU11_genus1 :
    ¬ IntegrableOn (weilSiegelKernel sigU11 1) (siegelChamber 1 1) volume :=
  not_integrableOn_weilSiegelKernel_of_le sigU11 1 zero_lt_one (by decide) (by decide)

end UnitaryShimura.SiegelConeMeasure
end
