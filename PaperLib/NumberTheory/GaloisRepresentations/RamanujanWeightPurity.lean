module

public import
  PaperLib.NumberTheory.GaloisRepresentations.RamanujanWeightPurity.FrobeniusArchimedeanPurity
public import PaperLib.NumberTheory.GaloisRepresentations.RamanujanWeightPurity.NewtonHodgePurity
public import
  PaperLib.NumberTheory.GaloisRepresentations.RamanujanWeightPurity.RegularWeightCohomology
public import
  PaperLib.NumberTheory.GaloisRepresentations.RamanujanWeightPurity.ShinTraceIsolation
public import
  PaperLib.NumberTheory.GaloisRepresentations.RamanujanWeightPurity.TemperedSatakeBound
public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.HarrisTaylorBridge
public import
  PaperLib.NumberTheory.GaloisRepresentations.SplitPlaceCompatibility.SatakeReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deligne Weil II Purity and Split-Place Ramanujan Temperedness for Unitary Cohomology

This headline synthesis module unites the five archimedean, cohomological, Newton--Hodge,
harmonic-analysis, and trace-isolation components of `RamanujanWeightPurity` with the unramified
Satake and ramified Bernstein--Zelevinsky components of `SplitPlaceCompatibility` under standard
Lean axioms, following Deligne (1980, *Weil II*), Harris--Taylor (2001), Shin (2011,
*Ann. of Math.* 173, 1645--1741), and Caraiani (2012, *Duke Math. J.* 161, 2311--2413).

1. **Regular-weight PEL unitary Shimura motives**: `UnitaryShimuraMotive` couples a regular
   Clozel-pure dominant highest weight, its rational Hodge polygon `hodgePolygon`, a
   Mazur-admissible Newton filtration, middle-degree Betti concentration at $d = n - 1$, a
   Hecke-separated packet, and total moment/Poincaré-duality bounds to deduce constituent purity.
2. **Unramified Generalized Ramanujan--Petersson and Euler nonvanishing**: equates weight-$(n-1)$
   $q$-Weil purity of `htFrobeniusEigenvalues q α` with `IsTemperedSatake α`, deducing $\|\alpha_i\|
   = 1$, $\|e_m(\alpha)\| \le \binom{n}{m}$, and automorphic, Galois, and Rankin--Selberg Euler
   nonvanishing.
3. **Caraiani ramified split-place monodromy-weight purity**: proves `IsGradedWeilPure D ↔
   isTemperedDecomposition D.segs`, `invEulerKerN` nonvanishing on $\mathrm{Re}(s) > (n - 1)/2$,
   contragredient invariance, shattering rigidity, and `unramifiedZelevinskyOfTempered` recovery.
4. **Concrete witnesses and sharpness counterexamples**: explicit rank-$2$ ($q = 2$) and rank-$3$
   ($q = 3$) motives and Zelevinsky witnesses, plus sharpness counterexamples for the Arthur
   $\mathrm{GL}_2$ trivial representation, zero-multiplicity packets, untwisted Satake parameters,
   and shattered Steinberg blocks.

## Main declarations

- `hodgePolygon`, `UnitaryShimuraMotive`, `UnitaryShimuraMotive.target_isQWeilPure`,
  `UnitaryShimuraMotive.toPureFrobeniusFamily`, `UnitaryShimuraMotive.purityWeight_unique`,
  `UnitaryShimuraMotive.isolated_trace_and_duality`, `pureFrobeniusFamilyOfPolarizedSpace`.
- `htFrobenius_isQWeilPure_iff_isTemperedSatake`, `IsUnramifiedReciprocityMatched`,
  `isTemperedSatake_of_reciprocity`, `ramanujan_hecke_bounds_of_reciprocity`,
  `unramified_euler_nonvanishing_of_reciprocity`, `galois_euler_nonvanishing_of_reciprocity`,
  `rankinSelberg_nonvanishing_of_reciprocity`.
- `IsGradedWeilPure`, `isGradedWeilPure_iff_isTempered`, `invEulerKerN_ne_zero_of_isGradedWeilPure`,
  `dualZelevinskyDecomposition`, `shatterZelevinskyDecomposition`,
  `isGradedWeilPure_shatter_iff_kerNDim_eq_rank`, `unramifiedZelevinskyOfTempered_properties`.
- `rank2EllipticMotive`, `rank3PicardMotive`, `not_isUnramifiedReciprocityMatched_arthurTrivialGL2`,
  `arthur_trivialRepGL2_purity_and_euler_counterexample`,
  `zero_mult_and_untwisted_sharpness_counterexamples`,
  `not_isGradedWeilPure_shatteredTateSteinberg`.
-/

@[expose] public section

namespace GaloisRepresentations.RamanujanWeightPurity

open scoped BigOperators
open GaloisRepresentations.SplitPlaceCompatibility

universe u v

/-! ### 1. Regular-Weight Cohomological Purity and Trace-Isolated PEL Unitary Motives -/

/-- Rational Hodge slope polygon $\mu_{\xi,i} = a_{n-1-i} + i \in \mathbb{Q}$ of $\xi$. -/
def hodgePolygon {n : ℕ} (ξ : RegularWeightCohomology.DominantWeight n) : Fin n → ℚ :=
  fun i ↦ (RegularWeightCohomology.hodgeTateVec ξ i : ℚ)

/-- Definitional unfolding of `hodgePolygon`. -/
theorem hodgePolygon_def {n : ℕ} (ξ : RegularWeightCohomology.DominantWeight n) :
    hodgePolygon ξ = fun i ↦ (RegularWeightCohomology.hodgeTateVec ξ i : ℚ) := rfl

/-- Coordinate evaluation of `hodgePolygon`. -/
@[simp] theorem hodgePolygon_apply {n : ℕ} (ξ : RegularWeightCohomology.DominantWeight n)
    (i : Fin n) : hodgePolygon ξ i = (RegularWeightCohomology.hodgeTateVec ξ i : ℚ) := rfl

/-- On the trivial weight $0$, `hodgePolygon` equals `NewtonHodgePurity.trivialHodgeSlope`. -/
@[simp] theorem hodgePolygon_zero (n : ℕ) :
    hodgePolygon (0 : RegularWeightCohomology.DominantWeight n) =
      NewtonHodgePurity.trivialHodgeSlope n := by
  ext i
  rw [hodgePolygon_apply, RegularWeightCohomology.hodgeTateVec_zero,
    NewtonHodgePurity.trivialHodgeSlope_apply]
  simp

/-- For every dominant weight $\xi$, `hodgePolygon ξ` is strictly increasing on `Fin n`. -/
theorem strictMono_hodgePolygon {n : ℕ} (ξ : RegularWeightCohomology.DominantWeight n) :
    StrictMono (hodgePolygon ξ) := fun _ _ hij ↦
  Int.cast_lt.mpr (RegularWeightCohomology.hodgeTateVec_strictMono ξ hij)

/-- Under `IsPureDualWeight c ξ`, `hodgePolygon ξ` is polarized of weight `motivicWeight n c`. -/
theorem polarizedSlope_hodgePolygon {n : ℕ} {c : ℤ} {ξ : RegularWeightCohomology.DominantWeight n}
    (hp : RegularWeightCohomology.IsPureDualWeight c ξ) :
    NewtonHodgePurity.PolarizedSlope
      (RegularWeightCohomology.motivicWeight n c : ℚ) (hodgePolygon ξ) := by
  rw [NewtonHodgePurity.polarizedSlope_def]
  intro i
  rw [hodgePolygon_apply, hodgePolygon_apply, RegularWeightCohomology.motivicWeight_def]
  exact_mod_cast RegularWeightCohomology.hodgeTateVec_add_rev_of_isPureDualWeight hp i

/-- Trace-isolated compact PEL unitary Shimura cohomology motive of Galois rank $n \ge 1$, pairing a
regular Clozel-pure dominant weight, a Mazur-admissible Newton polygon, middle-degree Betti
concentration at $d = n - 1$, a Hecke-separated packet, and total moment/Poincaré-duality bounds. -/
structure UnitaryShimuraMotive (ι : Type u) (k n : ℕ) where
  /-- Ambient unitary/Galois rank satisfies $1 \le n$. -/
  rank_pos : 1 ≤ n
  /-- Regular algebraic dominant highest weight $\xi = (a_0 > \dots > a_{n-1})$. -/
  weight : RegularWeightCohomology.DominantWeight n
  /-- Clozel purity constant $c \in \mathbb{Z}$ satisfying $a_i + a_{n-1-i} = c$. -/
  purityConst : ℤ
  /-- Regularity of the algebraic weight (`StrictAnti weight.a`). -/
  is_regular : RegularWeightCohomology.IsRegularWeight weight
  /-- Clozel conjugate self-duality up to determinant twist `purityConst`. -/
  is_pure_weight : RegularWeightCohomology.IsPureDualWeight purityConst weight
  /-- Graded Betti table concentrated in middle degree $d = n - 1$. -/
  cohomology : RegularWeightCohomology.MiddleDegreeCohomology (n - 1)
  /-- Middle-degree effective Hecke--Galois decomposition packet. -/
  packet : ShinTraceIsolation.EffectiveCohomologyPacket ι k n
  /-- Middle-degree Betti rank $b_{n-1}$ equals the total packet dimension $(\sum_a m_a) n$. -/
  betti_eq_totalRank :
    cohomology.betti (RegularWeightCohomology.middleDegree (n - 1)) = packet.totalRank
  /-- Pairwise spherical Hecke character separation across distinct constituents. -/
  hecke_sep : packet.PairwiseHeckeSeparated
  /-- Target $\Pi_f$-isotypic constituent index $a_0 \in \mathrm{Fin}\,k$. -/
  target : Fin k
  /-- Strict positivity $1 \le m_{a_0}$ of the target constituent multiplicity. -/
  target_mult_pos : 1 ≤ packet.mult target
  /-- Rational $p$-adic Newton slope tuple on the crystalline/Frobenius filtration. -/
  newtonSlope : Fin n → ℚ
  /-- Mazur Newton-above-Hodge polygon admissibility relative to `hodgePolygon weight`. -/
  newton_admissible : NewtonHodgePurity.MazurAdmissible (hodgePolygon weight) newtonSlope
  /-- Residue field cardinality $q > 1$ of the unramified split local place. -/
  q : ℝ
  /-- Strict base inequality $1 < q$. -/
  one_lt_q : 1 < q
  /-- Uniform Deligne high-moment amplification constant $M \in \mathbb{R}$. -/
  momentBound : ℝ
  /-- Total even-power Frobenius norm moment bound on $H^{n-1}_{\mathrm{ét}}$. -/
  total_moment_le : ∀ r : ℕ, 1 ≤ r → packet.totalNormMoment r ≤
    momentBound * q ^ ((r : ℝ) * (RegularWeightCohomology.motivicWeight n purityConst : ℝ))
  /-- Total Poincaré-duality determinant norm identity on $H^{n-1}_{\mathrm{ét}}$. -/
  total_det_eq : packet.totalDetNorm =
    q ^ ((packet.totalRank : ℝ) * (RegularWeightCohomology.motivicWeight n purityConst : ℝ) / 2)

namespace UnitaryShimuraMotive

/-- Real archimedean motivic purity weight $w = c + (n - 1)$ of a `UnitaryShimuraMotive`. -/
def purityWeight {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) : ℝ :=
  (RegularWeightCohomology.motivicWeight n B.purityConst : ℝ)

/-- Definitional unfolding of `UnitaryShimuraMotive.purityWeight`. -/
theorem purityWeight_def {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    B.purityWeight = (RegularWeightCohomology.motivicWeight n B.purityConst : ℝ) := rfl

/-- When `B.purityConst = 0`, the motivic purity weight equals $(n : \mathbb{R}) - 1$. -/
theorem purityWeight_eq_rank_sub_one {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) (hc : B.purityConst = 0) :
    B.purityWeight = (n : ℝ) - 1 := by
  rw [purityWeight_def, hc, RegularWeightCohomology.motivicWeight_zero_right]
  push_cast
  rfl

/-- When `B.purityConst = 2 * t`, the motivic purity weight equals $n - 1 + 2t$. -/
theorem purityWeight_eq_rank_sub_one_add_two_mul {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) {t : ℤ} (hc : B.purityConst = 2 * t) :
    B.purityWeight = (n : ℝ) - 1 + 2 * (t : ℝ) := by
  rw [purityWeight_def, hc, RegularWeightCohomology.motivicWeight_def]
  push_cast
  ring

/-- Target constituent Frobenius eigenvalue tuple $\beta_i = P.\mathrm{frobEig}(a_0, i)$. -/
def targetFrob {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) : Fin n → ℂ :=
  B.packet.frobEig B.target

/-- Definitional unfolding of `UnitaryShimuraMotive.targetFrob`. -/
theorem targetFrob_def {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    B.targetFrob = B.packet.frobEig B.target := rfl

/-- Coordinate evaluation of `UnitaryShimuraMotive.targetFrob`. -/
@[simp] theorem targetFrob_apply {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) (i : Fin n) :
    B.targetFrob i = B.packet.frobEig B.target i := rfl

/-- Strict positivity $0 < B.q$ of the split-place residue cardinality. -/
theorem q_pos {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) : 0 < B.q :=
  lt_trans zero_lt_one B.one_lt_q

/-- Endpoint matching, basic-stratum dominance, and extreme Hodge--Tate slope bounds for `B`. -/
theorem newton_endpoint_and_bounds {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    NewtonHodgePurity.prefixSlope n B.newtonSlope =
        (n : ℚ) * ((RegularWeightCohomology.motivicWeight n B.purityConst : ℚ) / 2) ∧
      NewtonHodgePurity.prefixSlope n B.newtonSlope =
        (∑ i : Fin n, RegularWeightCohomology.hodgeTateVec B.weight i : ℚ) ∧
      NewtonHodgePurity.MazurAdmissible B.newtonSlope
        (NewtonHodgePurity.basicSlope n
          (RegularWeightCohomology.motivicWeight n B.purityConst : ℚ)) ∧
      ∀ i : Fin n,
        (RegularWeightCohomology.hodgeTateVec B.weight ⟨0, B.rank_pos⟩ : ℚ) ≤ B.newtonSlope i ∧
          B.newtonSlope i ≤
            (RegularWeightCohomology.hodgeTateVec B.weight
              ⟨n - 1, Nat.sub_lt B.rank_pos Nat.one_pos⟩ : ℚ) := by
  have hpol := polarizedSlope_hodgePolygon B.is_pure_weight
  have hend_hodge := NewtonHodgePurity.polarizedSlope_prefixSlope_self hpol
  have hend_eq := B.newton_admissible.2.2.symm
  refine ⟨hend_eq.trans hend_hodge, ?_,
    NewtonHodgePurity.mazurAdmissible_to_basicSlope hpol B.newton_admissible,
    fun i ↦ NewtonHodgePurity.mazurAdmissible_slope_bounds B.rank_pos B.newton_admissible i⟩
  rw [hend_eq, NewtonHodgePurity.prefixSlope_self]
  simp [hodgePolygon_apply]

/-- Nonvanishing signed Euler characteristic and Weyl-dimension lower bound for `B`. -/
theorem eulerChar_and_weylDim_pos {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    0 < B.packet.totalRank ∧
      (-1 : ℤ) ^ (n - 1) * RegularWeightCohomology.eulerChar B.cohomology.betti =
        (B.packet.totalRank : ℤ) ∧
      RegularWeightCohomology.eulerChar B.cohomology.betti ≠ 0 ∧
      (2 : ℚ) ^ (n * (n - 1) / 2) ≤ RegularWeightCohomology.weylDim B.weight := by
  have hmult_le : B.packet.mult B.target ≤ ∑ a : Fin k, B.packet.mult a :=
    Finset.single_le_sum (fun a _ ↦ Nat.zero_le (B.packet.mult a)) (Finset.mem_univ B.target)
  have hsum_pos : 0 < ∑ a : Fin k, B.packet.mult a :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans B.target_mult_pos hmult_le)
  have hrank_pos : 0 < B.packet.totalRank := by
    rw [ShinTraceIsolation.EffectiveCohomologyPacket.totalRank_def]
    exact Nat.mul_pos hsum_pos B.rank_pos
  have hsign : (-1 : ℤ) ^ (n - 1) * RegularWeightCohomology.eulerChar B.cohomology.betti =
      (B.packet.totalRank : ℤ) := by rw [B.cohomology.sign_mul_eulerChar, B.betti_eq_totalRank]
  have hne : RegularWeightCohomology.eulerChar B.cohomology.betti ≠ 0 := fun hzero ↦ by
    rw [hzero, mul_zero] at hsign
    exact (Nat.cast_pos.mpr hrank_pos).ne' hsign.symm
  exact ⟨hrank_pos, hsign, hne,
    RegularWeightCohomology.two_pow_le_weylDim_of_isRegularWeight B.is_regular⟩

/-- **Shin--Deligne Constituent Weil Purity**: every active constituent is $q$-Weil pure. -/
theorem active_isQWeilPure {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) {a : Fin k} (ha : 0 < B.packet.mult a) (i : Fin n) :
    FrobeniusArchimedeanPurity.IsQWeilPure B.q B.purityWeight (B.packet.frobEig a i) := by
  have hmom : ∀ r : ℕ, 1 ≤ r →
      ∑ b : Fin k, (B.packet.mult b : ℝ) * ∑ j : Fin n, ‖B.packet.frobEig b j‖ ^ (2 * r) ≤
        B.momentBound * B.q ^ ((r : ℝ) * B.purityWeight) := fun r hr ↦ by
    rw [← ShinTraceIsolation.EffectiveCohomologyPacket.totalNormMoment_def, purityWeight_def]
    exact B.total_moment_le r hr
  have hdet : ∏ b : Fin k, (∏ j : Fin n, ‖B.packet.frobEig b j‖) ^ B.packet.mult b =
      B.q ^ (((∑ b : Fin k, B.packet.mult b) * n : ℝ) * B.purityWeight / 2) := by
    rw [← ShinTraceIsolation.EffectiveCohomologyPacket.totalDetNorm_def, purityWeight_def]
    have hcast : (((∑ b : Fin k, B.packet.mult b) * n : ℝ)) = (B.packet.totalRank : ℝ) := by
      rw [ShinTraceIsolation.EffectiveCohomologyPacket.totalRank_def]
      push_cast
      rfl
    rw [hcast]
    exact B.total_det_eq
  have hpure := ShinTraceIsolation.pure_of_effective_sum_pure B.packet B.q B.purityWeight
    B.momentBound B.q_pos hmom hdet
  rw [ShinTraceIsolation.EffectiveCohomologyPacket.isPureOfWeight_def] at hpure
  exact ⟨B.one_lt_q, hpure a ha i⟩

/-- Every target eigenvalue `B.targetFrob i` satisfies `IsQWeilPure B.q B.purityWeight`. -/
theorem target_isQWeilPure {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) (i : Fin n) :
    FrobeniusArchimedeanPurity.IsQWeilPure B.q B.purityWeight (B.targetFrob i) :=
  B.active_isQWeilPure B.target_mult_pos i

/-- Canonical `PureFrobeniusFamily` induced on the target constituent of `B`. -/
def toPureFrobeniusFamily {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    FrobeniusArchimedeanPurity.PureFrobeniusFamily n B.q B.purityWeight :=
  FrobeniusArchimedeanPurity.PureFrobeniusFamily.ofIsQWeilPure
    B.targetFrob B.one_lt_q B.target_isQWeilPure

/-- Definitional unfolding of `UnitaryShimuraMotive.toPureFrobeniusFamily`. -/
theorem toPureFrobeniusFamily_def {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    B.toPureFrobeniusFamily = FrobeniusArchimedeanPurity.PureFrobeniusFamily.ofIsQWeilPure
      B.targetFrob B.one_lt_q B.target_isQWeilPure := rfl

/-- Underlying Frobenius eigenvalue tuple of `B.toPureFrobeniusFamily`. -/
@[simp] theorem toPureFrobeniusFamily_β {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) : B.toPureFrobeniusFamily.β = B.targetFrob := rfl

/-- Combined Lagrange Hecke trace isolation, Poincaré conjugate-duality, determinant modulus, and
Lefschetz power-sum bounds on `B.targetFrob`. -/
theorem isolated_trace_and_duality {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n) :
    (∀ i : Fin n, B.targetFrob i * star (B.targetFrob i) = ((B.q ^ B.purityWeight : ℝ) : ℂ)) ∧
      ‖∏ i : Fin n, B.targetFrob i‖ = B.q ^ ((n : ℝ) * B.purityWeight / 2) ∧
      (∀ r : ℕ, ((B.packet.mult B.target : ℂ))⁻¹ *
          B.packet.heckeWeightedTrace
            (ShinTraceIsolation.heckeIdempotent B.packet.heckeChar B.hecke_sep B.target) r =
        ∑ i : Fin n, (B.targetFrob i) ^ r) ∧
      ∀ r : ℕ,
        ‖∑ i : Fin n, (B.targetFrob i) ^ r‖ ≤ (n : ℝ) * B.q ^ ((r : ℝ) * B.purityWeight / 2) :=
  ⟨fun i ↦ (B.target_isQWeilPure i).mul_star_eq, B.toPureFrobeniusFamily.norm_det_eq,
    fun r ↦ ShinTraceIsolation.isolated_frob_trace_of_pos_mult
      B.packet B.hecke_sep B.target B.target_mult_pos r,
    fun r ↦ B.toPureFrobeniusFamily.norm_powerSum_le r⟩

/-- Uniqueness of the archimedean motivic purity weight on `B.targetFrob`. -/
theorem purityWeight_unique {ι : Type u} {k n : ℕ} (B : UnitaryShimuraMotive ι k n)
    {w' : ℝ} {i : Fin n} (hw' : FrobeniusArchimedeanPurity.IsQWeilPure B.q w' (B.targetFrob i)) :
    w' = B.purityWeight := hw'.weight_unique (B.target_isQWeilPure i)

end UnitaryShimuraMotive

/-- Constructs a `PureFrobeniusFamily` from an eigenbasis of a `PolarizedFrobeniusSpace`. -/
def pureFrobeniusFamilyOfPolarizedSpace {n : ℕ} {q w : ℝ}
    (P : NewtonHodgePurity.PolarizedFrobeniusSpace n q w)
    (β : Fin n → ℂ) (v : Fin n → Fin n → ℂ) (hv : ∀ i : Fin n, v i ≠ 0)
    (heig : ∀ i : Fin n, Matrix.mulVec P.frobenius (v i) = β i • v i) :
    FrobeniusArchimedeanPurity.PureFrobeniusFamily n q w :=
  ⟨β, P.one_lt_base, fun i ↦ P.eigenvalue_norm_eq (hv i) (heig i)⟩

/-- Definitional unfolding of `pureFrobeniusFamilyOfPolarizedSpace`. -/
theorem pureFrobeniusFamilyOfPolarizedSpace_def {n : ℕ} {q w : ℝ}
    (P : NewtonHodgePurity.PolarizedFrobeniusSpace n q w)
    (β : Fin n → ℂ) (v : Fin n → Fin n → ℂ) (hv : ∀ i : Fin n, v i ≠ 0)
    (heig : ∀ i : Fin n, Matrix.mulVec P.frobenius (v i) = β i • v i) :
    pureFrobeniusFamilyOfPolarizedSpace P β v hv heig =
      ⟨β, P.one_lt_base, fun i ↦ P.eigenvalue_norm_eq (hv i) (heig i)⟩ := rfl

/-- Hodge--Riemann `PolarizedFrobeniusSpace` enforces $q$-Weil purity and semisimplicity. -/
theorem polarizedSpace_purity_and_semisimplicity {n : ℕ} {q w : ℝ}
    (P : NewtonHodgePurity.PolarizedFrobeniusSpace n q w) :
    (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → Matrix.mulVec P.frobenius v = μ • v →
      FrobeniusArchimedeanPurity.IsQWeilPure q w μ) ∧
      ‖P.frobenius.det‖ = q ^ ((n : ℝ) * w / 2) ∧
      ∀ (μ : ℂ) {m : ℕ}, 1 ≤ m → ∀ u : Fin n → ℂ,
        Matrix.mulVec ((P.frobenius - μ • 1) ^ m) u = 0 ↔
          Matrix.mulVec (P.frobenius - μ • 1) u = 0 :=
  ⟨fun _ _ hv heig ↦ ⟨P.one_lt_base, P.eigenvalue_norm_eq hv heig⟩, P.norm_det_frobenius,
    fun μ _ hm u ↦ P.pow_sub_smul_mulVec_eq_zero_iff μ hm u⟩

/-! ### 2. Unramified Split-Place Generalized Ramanujan--Petersson and Euler Nonvanishing -/

/-- Agreement of `htFrobeniusEigenvalues` and `frobeniusSatakeTwist`. -/
theorem htFrobeniusEigenvalues_eq_frobeniusSatakeTwist {n : ℕ} (q : ℝ) (α : Fin n → ℂ) :
    SatakeReciprocity.htFrobeniusEigenvalues q α =
      TemperedSatakeBound.frobeniusSatakeTwist q α := by
  rw [SatakeReciprocity.htFrobeniusEigenvalues_def, TemperedSatakeBound.frobeniusSatakeTwist_def]

/-- Equivalence between `IsRamanujanTempered` and `IsTemperedSatake`. -/
theorem isRamanujanTempered_iff_isTemperedSatake {n : ℕ} (α : Fin n → ℂ) :
    SatakeReciprocity.IsRamanujanTempered α ↔ TemperedSatakeBound.IsTemperedSatake α := by
  rw [SatakeReciprocity.IsRamanujanTempered_def, TemperedSatakeBound.isTemperedSatake_def]

/-- Agreement of elementary symmetric Hecke eigenvalues across all three modules. -/
theorem heckeElemSymm_eq_elemSymmHecke {n : ℕ} (m : ℕ) (α : Fin n → ℂ) :
    SatakeReciprocity.heckeElemSymm m α = TemperedSatakeBound.elemSymmHecke m α ∧
      SatakeReciprocity.heckeElemSymm m α = FrobeniusArchimedeanPurity.esymmFin α m := by
  rw [SatakeReciprocity.heckeElemSymm_def, TemperedSatakeBound.elemSymmHecke_def,
    FrobeniusArchimedeanPurity.esymmFin_def]
  exact ⟨rfl, rfl⟩

/-- Agreement of inverse local Euler factors `invEulerFactor` and `eulerDenom`. -/
theorem invEulerFactor_eq_eulerDenom {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    SatakeReciprocity.invEulerFactor α q s = TemperedSatakeBound.eulerDenom α q s := by
  rw [SatakeReciprocity.invEulerFactor_def, TemperedSatakeBound.eulerDenom_def]

/-- Agreement of unramified local $L$-factors `localLFactor` and `localEulerFactor`. -/
theorem localLFactor_eq_localEulerFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) :
    SatakeReciprocity.localLFactor α q s = TemperedSatakeBound.localEulerFactor α q s := by
  rw [SatakeReciprocity.localLFactor_def, TemperedSatakeBound.localEulerFactor_def,
    invEulerFactor_eq_eulerDenom]

/-- Pointwise `weilWeightShift q w α` satisfies `IsQWeilPure q w` iff `IsTemperedSatake α`. -/
theorem weilWeightShift_isQWeilPure_iff_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 1 < q) (w : ℝ)
    (α : Fin n → ℂ) :
    (∀ i : Fin n, FrobeniusArchimedeanPurity.IsQWeilPure q w
      (TemperedSatakeBound.weilWeightShift q w α i)) ↔ TemperedSatakeBound.IsTemperedSatake α := by
  rw [← TemperedSatakeBound.weilWeightShift_purity_iff_isTemperedSatake hq w α]
  exact ⟨fun h i ↦ (h i).2, fun h i ↦ ⟨hq, h i⟩⟩

/-- **Unramified Harris--Taylor Purity--Temperedness Bridge**: every `htFrobeniusEigenvalues q α i`
satisfies `IsQWeilPure q ((n : ℝ) - 1)` ($q > 1$) iff `IsTemperedSatake α` holds. -/
theorem htFrobenius_isQWeilPure_iff_isTemperedSatake {n : ℕ} {q : ℝ} (hq : 1 < q)
    (α : Fin n → ℂ) :
    (∀ i : Fin n, FrobeniusArchimedeanPurity.IsQWeilPure q ((n : ℝ) - 1)
      (SatakeReciprocity.htFrobeniusEigenvalues q α i)) ↔
      TemperedSatakeBound.IsTemperedSatake α := by
  rw [htFrobeniusEigenvalues_eq_frobeniusSatakeTwist,
    TemperedSatakeBound.frobeniusSatakeTwist_eq_weilWeightShift]
  exact weilWeightShift_isQWeilPure_iff_isTemperedSatake hq ((n : ℝ) - 1) α

/-- Unramified Harris--Taylor reciprocity matching between a self-dual ($c = 0$)
`UnitaryShimuraMotive` and `UnramifiedSatakeRoot n` up to Weyl permutation. -/
def IsUnramifiedReciprocityMatched {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) (S : SatakeReciprocity.UnramifiedSatakeRoot n) : Prop :=
  B.purityConst = 0 ∧ SatakeReciprocity.IsWeylEquivalent
    (SatakeReciprocity.htFrobeniusEigenvalues B.q S.α) B.targetFrob

/-- Definitional unfolding of `IsUnramifiedReciprocityMatched`. -/
theorem isUnramifiedReciprocityMatched_def {ι : Type u} {k n : ℕ}
    (B : UnitaryShimuraMotive ι k n) (S : SatakeReciprocity.UnramifiedSatakeRoot n) :
    IsUnramifiedReciprocityMatched B S ↔ B.purityConst = 0 ∧
      SatakeReciprocity.IsWeylEquivalent
        (SatakeReciprocity.htFrobeniusEigenvalues B.q S.α) B.targetFrob := Iff.rfl

/-- **Generalized Ramanujan--Petersson Theorem at Unramified Split Places**. -/
theorem isTemperedSatake_of_reciprocity {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) :
    TemperedSatakeBound.IsTemperedSatake S.α := by
  obtain ⟨hc0, hw⟩ := hrec
  rw [SatakeReciprocity.IsWeylEquivalent_def] at hw
  obtain ⟨σ, hσ⟩ := hw
  rw [← htFrobenius_isQWeilPure_iff_isTemperedSatake B.one_lt_q S.α]
  intro i
  have heq : SatakeReciprocity.htFrobeniusEigenvalues B.q S.α i = B.targetFrob (σ.symm i) := by
    simpa using congrFun hσ (σ.symm i)
  rw [heq, ← B.purityWeight_eq_rank_sub_one hc0]
  exact B.target_isQWeilPure (σ.symm i)

/-- Upgrades matched unramified Satake data `S` directly to a `TemperedSatakeParam n`. -/
def temperedTupleOfReciprocity {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) : TemperedSatakeBound.TemperedSatakeParam n :=
  ⟨S.α, isTemperedSatake_of_reciprocity hrec⟩

/-- Definitional unfolding of `temperedTupleOfReciprocity`. -/
theorem temperedTupleOfReciprocity_def {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) :
    temperedTupleOfReciprocity hrec = ⟨S.α, isTemperedSatake_of_reciprocity hrec⟩ := rfl

/-- Parameter projection of `temperedTupleOfReciprocity`. -/
@[simp] theorem temperedTupleOfReciprocity_params {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) : (temperedTupleOfReciprocity hrec).params = S.α :=
  rfl

/-- Sharp Generalized Ramanujan--Petersson Hecke trace, binomial elementary symmetric, power-sum,
and unit central character bounds deduced from `IsUnramifiedReciprocityMatched`. -/
theorem ramanujan_hecke_bounds_of_reciprocity {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) :
    (∀ i : Fin n, ‖S.α i‖ = 1) ∧
      ‖TemperedSatakeBound.heckeTrace S.α‖ ≤ n ∧
      (∀ m : ℕ, ‖SatakeReciprocity.heckeElemSymm m S.α‖ ≤ Nat.choose n m) ∧
      (∀ r : ℕ, ‖SatakeReciprocity.powerSumTrace r S.α‖ ≤ n) ∧
      ‖SatakeReciprocity.centralParam S.α‖ = 1 := by
  have htemp := isTemperedSatake_of_reciprocity hrec
  refine ⟨fun i ↦ htemp i, TemperedSatakeBound.norm_heckeTrace_le htemp, ?_, ?_, ?_⟩
  · intro m
    rw [(heckeElemSymm_eq_elemSymmHecke m S.α).1]
    exact TemperedSatakeBound.norm_elemSymmHecke_le_choose htemp m
  · intro r
    rw [SatakeReciprocity.powerSumTrace_def]
    exact TemperedSatakeBound.norm_sum_pow_le_rank htemp r
  · rw [SatakeReciprocity.centralParam_def, ← TemperedSatakeBound.satakeDet_def]
    exact htemp.norm_satakeDet_eq_one

/-- Half-plane nonvanishing and sharp two-sided norm bounds for the unramified automorphic local
Euler factor $L(s, \Pi_w)$ across $\mathrm{Re}(s) > 0$. -/
theorem unramified_euler_nonvanishing_of_reciprocity {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) {s : ℂ} (hs : 0 < s.re) :
    SatakeReciprocity.invEulerFactor S.α B.q s ≠ 0 ∧
      SatakeReciprocity.localLFactor S.α B.q s ≠ 0 ∧
      (1 + B.q ^ (-s.re)) ^ (-(n : ℝ)) ≤ ‖SatakeReciprocity.localLFactor S.α B.q s‖ ∧
      ‖SatakeReciprocity.localLFactor S.α B.q s‖ ≤ (1 - B.q ^ (-s.re)) ^ (-(n : ℝ)) := by
  have htemp := isTemperedSatake_of_reciprocity hrec
  have hram := (isRamanujanTempered_iff_isTemperedSatake S.α).mpr htemp
  have hbds := TemperedSatakeBound.localEulerFactor_norm_rpow_bounds htemp B.one_lt_q hs
  rw [← localLFactor_eq_localEulerFactor] at hbds
  exact ⟨SatakeReciprocity.invEulerFactor_ne_zero_of_tempered B.q B.one_lt_q hram hs,
    SatakeReciprocity.localLFactor_ne_zero_of_tempered B.q B.one_lt_q hram hs, hbds.1, hbds.2⟩

/-- Half-plane nonvanishing and analytic shift identity for the Galois local Euler factor
$L(s, B.\mathrm{targetFrob}) = L(s - (n - 1)/2, S.\alpha)$ on $\mathrm{Re}(s) > (n - 1)/2$. -/
theorem galois_euler_nonvanishing_of_reciprocity {ι : Type u} {k n : ℕ}
    {B : UnitaryShimuraMotive ι k n} {S : SatakeReciprocity.UnramifiedSatakeRoot n}
    (hrec : IsUnramifiedReciprocityMatched B S) {s : ℂ} (hs : ((n : ℝ) - 1) / 2 < s.re) :
    SatakeReciprocity.invEulerFactor B.targetFrob B.q s =
        SatakeReciprocity.invEulerFactor S.α B.q (s - ((n : ℂ) - 1) / 2) ∧
      SatakeReciprocity.localLFactor B.targetFrob B.q s =
        SatakeReciprocity.localLFactor S.α B.q (s - ((n : ℂ) - 1) / 2) ∧
      SatakeReciprocity.invEulerFactor B.targetFrob B.q s ≠ 0 ∧
      SatakeReciprocity.localLFactor B.targetFrob B.q s ≠ 0 := by
  have hram := (isRamanujanTempered_iff_isTemperedSatake S.α).mpr
    (isTemperedSatake_of_reciprocity hrec)
  obtain ⟨_, hw⟩ := hrec
  rw [SatakeReciprocity.IsWeylEquivalent_def] at hw
  obtain ⟨σ, hσ⟩ := hw
  have hinv_eq :
      SatakeReciprocity.invEulerFactor B.targetFrob B.q s =
        SatakeReciprocity.invEulerFactor
          (SatakeReciprocity.htFrobeniusEigenvalues B.q S.α) B.q s := by
    rw [← hσ, SatakeReciprocity.invEulerFactor_comp_perm]
  have hloc_eq :
      SatakeReciprocity.localLFactor B.targetFrob B.q s =
        SatakeReciprocity.localLFactor
          (SatakeReciprocity.htFrobeniusEigenvalues B.q S.α) B.q s := by
    rw [← hσ, SatakeReciprocity.localLFactor_comp_perm]
  have hinv_ne : SatakeReciprocity.invEulerFactor B.targetFrob B.q s ≠ 0 := by
    rw [hinv_eq]
    exact SatakeReciprocity.invEulerFactor_ht_ne_zero_of_re_gt B.q B.one_lt_q hram hs
  refine ⟨hinv_eq.trans (SatakeReciprocity.invEulerFactor_htFrobeniusEigenvalues B.q B.q_pos S.α s),
    hloc_eq.trans (SatakeReciprocity.localLFactor_htFrobeniusEigenvalues B.q B.q_pos S.α s),
    hinv_ne, ?_⟩
  rw [SatakeReciprocity.localLFactor_def]
  exact inv_ne_zero hinv_ne

/-- Rankin--Selberg tensor-product temperedness, trace bound $\le n_1 n_2$, and Euler factor
nonvanishing on $\mathrm{Re}(s) > 0$ for any pair of reciprocity-matched unitary constituents. -/
theorem rankinSelberg_nonvanishing_of_reciprocity
    {ι₁ : Type u} {ι₂ : Type v} {k₁ n₁ k₂ n₂ : ℕ}
    {B₁ : UnitaryShimuraMotive ι₁ k₁ n₁} {S₁ : SatakeReciprocity.UnramifiedSatakeRoot n₁}
    {B₂ : UnitaryShimuraMotive ι₂ k₂ n₂} {S₂ : SatakeReciprocity.UnramifiedSatakeRoot n₂}
    (hrec₁ : IsUnramifiedReciprocityMatched B₁ S₁)
    (hrec₂ : IsUnramifiedReciprocityMatched B₂ S₂)
    {q' : ℝ} (hq' : 1 < q') {s : ℂ} (hs : 0 < s.re) :
    TemperedSatakeBound.IsTemperedSatake
        (TemperedSatakeBound.rankinSelbergSatake S₁.α S₂.α) ∧
      ‖TemperedSatakeBound.heckeTrace
        (TemperedSatakeBound.rankinSelbergSatake S₁.α S₂.α)‖ ≤ (n₁ * n₂ : ℕ) ∧
      TemperedSatakeBound.eulerDenom
        (TemperedSatakeBound.rankinSelbergSatake S₁.α S₂.α) q' s ≠ 0 ∧
      TemperedSatakeBound.localEulerFactor
        (TemperedSatakeBound.rankinSelbergSatake S₁.α S₂.α) q' s ≠ 0 := by
  have ht₁ := isTemperedSatake_of_reciprocity hrec₁
  have ht₂ := isTemperedSatake_of_reciprocity hrec₂
  have hrs := TemperedSatakeBound.rankinSelberg_localEulerFactor_ne_zero ht₁ ht₂ hq' hs
  rw [TemperedSatakeBound.heckeTrace_def]
  exact ⟨ht₁.rankinSelberg ht₂,
    (TemperedSatakeBound.sum_rankinSelbergSatake_and_norm_le ht₁ ht₂).2, hrs.1, hrs.2⟩

/-! ### 3. Caraiani Ramified Split-Place Monodromy-Weight Purity and Steinberg Temperedness -/

/-- Graded $q$-Weil purity on a rank-$n$ `ZelevinskyDecomposition`: every constituent $(b, j)$ has
`FrobeniusArchimedeanPurity.IsQWeilPure D.q ((n : ℝ) - 1 + (monodromyIndex b.len j : ℝ))`. -/
def IsGradedWeilPure {n : ℕ} (D : HarrisTaylorBridge.ZelevinskyDecomposition n) : Prop :=
  ∀ b ∈ D.segs, ∀ j : Fin b.len,
    FrobeniusArchimedeanPurity.IsQWeilPure D.q
      ((n : ℝ) - 1 + (HarrisTaylorBridge.monodromyIndex b.len j : ℝ))
      (HarrisTaylorBridge.arithEigenvalue D.q n b j)

/-- Definitional unfolding of `IsGradedWeilPure`. -/
theorem isGradedWeilPure_def {n : ℕ} (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    IsGradedWeilPure D ↔
      ∀ b ∈ D.segs, ∀ j : Fin b.len,
        FrobeniusArchimedeanPurity.IsQWeilPure D.q
          ((n : ℝ) - 1 + (HarrisTaylorBridge.monodromyIndex b.len j : ℝ))
          (HarrisTaylorBridge.arithEigenvalue D.q n b j) := Iff.rfl

/-- Equivalence between `IsGradedWeilPure D` and `HarrisTaylorBridge.monodromyWeightPure`. -/
theorem isGradedWeilPure_iff_monodromyWeightPure {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    IsGradedWeilPure D ↔ HarrisTaylorBridge.monodromyWeightPure D.q n D.segs := by
  rw [isGradedWeilPure_def, HarrisTaylorBridge.monodromyWeightPure_def]
  have hexp : ∀ (m : ℕ) (j : Fin m),
      ((n : ℝ) - 1 + (HarrisTaylorBridge.monodromyIndex m j : ℝ)) / 2 =
        ((n : ℝ) - (m : ℝ) + 2 * (j : ℝ)) / 2 := fun m j ↦ by
    rw [HarrisTaylorBridge.monodromyIndex_def]
    push_cast
    ring
  refine ⟨fun h b hb j ↦ ?_, fun h b hb j ↦ ⟨D.one_lt_q, ?_⟩⟩
  · have hj := (h b hb j).2
    rwa [hexp b.len j] at hj
  · rw [hexp b.len j]
    exact h b hb j

/-- **Caraiani Split-Place Monodromy-Weight Purity Bridge**: `IsGradedWeilPure D` holds on every
graded piece $(b, j)$ if and only if `HarrisTaylorBridge.isTemperedDecomposition D.segs` holds. -/
theorem isGradedWeilPure_iff_isTempered {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    IsGradedWeilPure D ↔ HarrisTaylorBridge.isTemperedDecomposition D.segs :=
  (isGradedWeilPure_iff_monodromyWeightPure D).trans
    (HarrisTaylorBridge.monodromyWeightPure_iff_tempered D.one_lt_q n D.segs)

/-- Under `IsGradedWeilPure D`, every $\ker N$ eigenvalue ($j = 0$) of $b \in D.\mathrm{segs}$ is
$q$-Weil pure of weight $n - b.\mathrm{len}$. -/
theorem kerNEigenvalue_isQWeilPure_of_graded {n : ℕ}
    {D : HarrisTaylorBridge.ZelevinskyDecomposition n} (hD : IsGradedWeilPure D)
    {b : HarrisTaylorBridge.ZelevinskyBlock} (hb : b ∈ D.segs) :
    FrobeniusArchimedeanPurity.IsQWeilPure D.q
      ((n : ℝ) - (b.len : ℝ)) (HarrisTaylorBridge.kerNEigenvalue D.q n b) := by
  have hj0 := hD b hb ⟨0, b.len_pos⟩
  rw [HarrisTaylorBridge.arithEigenvalue_zero_eq_kerNEigenvalue] at hj0
  have hw0 :
      (n : ℝ) - 1 + (HarrisTaylorBridge.monodromyIndex b.len ⟨0, b.len_pos⟩ : ℝ) =
        (n : ℝ) - (b.len : ℝ) := by
    rw [HarrisTaylorBridge.monodromyIndex_def]
    simp only [CharP.cast_eq_zero, mul_zero, zero_sub]
    push_cast
    ring
  rwa [hw0] at hj0

/-- Monodromy-weight purity implies strict nonvanishing of both the ramified inverse Euler factor
`invEulerKerN` and `localLFactorKerN` throughout $\mathrm{Re}(s) > (n - 1)/2$. -/
theorem invEulerKerN_ne_zero_of_isGradedWeilPure {n : ℕ}
    {D : HarrisTaylorBridge.ZelevinskyDecomposition n} (hD : IsGradedWeilPure D)
    {s : ℂ} (hs : ((n : ℝ) - 1) / 2 < s.re) :
    HarrisTaylorBridge.invEulerKerN D.q n D.segs s ≠ 0 ∧
      HarrisTaylorBridge.localLFactorKerN D.q n D.segs s ≠ 0 := by
  have hinv := HarrisTaylorBridge.invEulerKerN_ne_zero_of_tempered D.one_lt_q
    ((isGradedWeilPure_iff_isTempered D).mp hD) hs
  rw [HarrisTaylorBridge.localLFactorKerN_def]
  exact ⟨hinv, inv_ne_zero hinv⟩

/-- Contragredient `ZelevinskyDecomposition n` obtained by inverting every block base parameter. -/
noncomputable def dualZelevinskyDecomposition {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    HarrisTaylorBridge.ZelevinskyDecomposition n :=
  ⟨D.q, HarrisTaylorBridge.dualDecomposition D.segs, D.one_lt_q,
    (HarrisTaylorBridge.totalRank_dualDecomposition D.segs).trans D.totalRank_eq⟩

/-- Definitional unfolding of `dualZelevinskyDecomposition`. -/
theorem dualZelevinskyDecomposition_def {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    dualZelevinskyDecomposition D =
      ⟨D.q, HarrisTaylorBridge.dualDecomposition D.segs, D.one_lt_q,
        (HarrisTaylorBridge.totalRank_dualDecomposition D.segs).trans D.totalRank_eq⟩ := rfl

/-- Residue cardinality and segment list projections of `dualZelevinskyDecomposition`. -/
@[simp]
theorem dualZelevinskyDecomposition_q_and_segs {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    (dualZelevinskyDecomposition D).q = D.q ∧
      (dualZelevinskyDecomposition D).segs = HarrisTaylorBridge.dualDecomposition D.segs :=
  ⟨rfl, rfl⟩

/-- `dualZelevinskyDecomposition` preserves `kerNDim` and is an involution. -/
theorem dualZelevinskyDecomposition_kerNDim_and_involutive {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    (dualZelevinskyDecomposition D).kerNDim = D.kerNDim ∧
      dualZelevinskyDecomposition (dualZelevinskyDecomposition D) = D := by
  refine ⟨?_, ?_⟩
  · rw [HarrisTaylorBridge.ZelevinskyDecomposition.kerNDim_def,
      HarrisTaylorBridge.ZelevinskyDecomposition.kerNDim_def,
      (dualZelevinskyDecomposition_q_and_segs D).2,
      HarrisTaylorBridge.dualDecomposition_def, List.length_map]
  · ext : 1
    · rfl
    · simp only [dualZelevinskyDecomposition, HarrisTaylorBridge.dualDecomposition_def]
      induction D.segs with
      | nil => rfl
      | cons b tl ih =>
        simp only [List.map_cons, HarrisTaylorBridge.ZelevinskyBlock.dual_dual, ih]

/-- Preservation of `IsGradedWeilPure` under contragredient `dualZelevinskyDecomposition`. -/
theorem isGradedWeilPure_dual_iff {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    IsGradedWeilPure (dualZelevinskyDecomposition D) ↔ IsGradedWeilPure D := by
  rw [isGradedWeilPure_iff_monodromyWeightPure, isGradedWeilPure_iff_monodromyWeightPure]
  exact HarrisTaylorBridge.monodromyWeightPure_dualDecomposition_iff D.one_lt_q n D.segs

/-- Unramified shattering of a `ZelevinskyDecomposition n` into $n$ length-$1$ blocks carrying the
same semisimplified Frobenius eigenvalues. -/
noncomputable def shatterZelevinskyDecomposition {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    HarrisTaylorBridge.ZelevinskyDecomposition n :=
  ⟨D.q, HarrisTaylorBridge.shatterDecomposition D.q D.q_pos D.segs, D.one_lt_q,
    (HarrisTaylorBridge.totalRank_shatterDecomposition D.q_pos D.segs).trans D.totalRank_eq⟩

/-- Definitional unfolding of `shatterZelevinskyDecomposition`. -/
theorem shatterZelevinskyDecomposition_def {n : ℕ}
    (D : HarrisTaylorBridge.ZelevinskyDecomposition n) :
    shatterZelevinskyDecomposition D =
      ⟨D.q, HarrisTaylorBridge.shatterDecomposition D.q D.q_pos D.segs, D.one_lt_q,
        (HarrisTaylorBridge.totalRank_shatterDecomposition D.q_pos D.segs).trans D.totalRank_eq⟩ :=
  rfl

/-- Shattering rigidity: for a graded $q$-Weil pure decomposition $D$, its shattering preserves all
semisimplified Frobenius traces, has $\dim \ker N = n$, and remains graded $q$-Weil pure iff
$D.\mathrm{kerNDim} = n$ (equivalently, every block monodromy matrix vanishes). -/
theorem isGradedWeilPure_shatter_iff_kerNDim_eq_rank {n : ℕ}
    {D : HarrisTaylorBridge.ZelevinskyDecomposition n} (hD : IsGradedWeilPure D) :
    (∀ r : ℕ,
      HarrisTaylorBridge.semisimplifiedTrace D.q n (shatterZelevinskyDecomposition D).segs r =
        HarrisTaylorBridge.semisimplifiedTrace D.q n D.segs r) ∧
      (shatterZelevinskyDecomposition D).kerNDim = n ∧
      (IsGradedWeilPure (shatterZelevinskyDecomposition D) ↔ D.kerNDim = n) ∧
      (D.kerNDim = n ↔ ∀ b ∈ D.segs, HarrisTaylorBridge.monodromyMatrix b.len = 0) := by
  have htemp := (isGradedWeilPure_iff_isTempered D).mp hD
  have hshat_pure :
      IsGradedWeilPure (shatterZelevinskyDecomposition D) ↔ ∀ b ∈ D.segs, b.len = 1 := by
    rw [isGradedWeilPure_iff_monodromyWeightPure]
    exact HarrisTaylorBridge.monodromyWeightPure_shatterDecomposition_iff_unramified
      D.one_lt_q n htemp
  have hker_shat : (shatterZelevinskyDecomposition D).kerNDim = n :=
    (shatterZelevinskyDecomposition D).kerNDim_eq_rank_iff.mpr
      (HarrisTaylorBridge.shatterDecomposition_all_len_one D.q_pos D.segs)
  refine ⟨fun r ↦ HarrisTaylorBridge.semisimplifiedTrace_shatterDecomposition D.q_pos n D.segs r,
    hker_shat, hshat_pure.trans D.kerNDim_eq_rank_iff.symm, ?_⟩
  rw [D.kerNDim_eq_rank_iff]
  exact ⟨fun h b hb ↦ (HarrisTaylorBridge.monodromyMatrix_eq_zero_iff b.len_pos).mpr (h b hb),
    fun h b hb ↦ (HarrisTaylorBridge.monodromyMatrix_eq_zero_iff b.len_pos).mp (h b hb)⟩

/-- Unramified segment list `[(1, T_0), ..., (1, T_{n-1})]` of a `TemperedSatakeParam n`. -/
def unramifiedBlocksOfTempered {n : ℕ}
    (T : TemperedSatakeBound.TemperedSatakeParam n) : List HarrisTaylorBridge.ZelevinskyBlock :=
  List.ofFn fun i : Fin n ↦ HarrisTaylorBridge.unramifiedBlock (T.params i) (T.params_ne_zero i)

/-- Definitional unfolding of `unramifiedBlocksOfTempered`. -/
theorem unramifiedBlocksOfTempered_def {n : ℕ}
    (T : TemperedSatakeBound.TemperedSatakeParam n) :
    unramifiedBlocksOfTempered T = List.ofFn (fun i : Fin n ↦
      HarrisTaylorBridge.unramifiedBlock (T.params i) (T.params_ne_zero i)) := rfl

/-- Total rank of `unramifiedBlocksOfTempered T` equals $n$. -/
theorem totalRank_unramifiedBlocksOfTempered {n : ℕ}
    (T : TemperedSatakeBound.TemperedSatakeParam n) :
    HarrisTaylorBridge.totalRank (unramifiedBlocksOfTempered T) = n := by
  rw [HarrisTaylorBridge.totalRank_def, unramifiedBlocksOfTempered, List.map_ofFn]
  have hfn : (HarrisTaylorBridge.ZelevinskyBlock.len ∘ fun i : Fin n ↦
      HarrisTaylorBridge.unramifiedBlock (T.params i) (T.params_ne_zero i)) =
      fun _ : Fin n ↦ 1 := by
    ext i
    exact HarrisTaylorBridge.unramifiedBlock_len (T.params i) (T.params_ne_zero i)
  rw [hfn, List.sum_ofFn]
  simp

/-- Canonical unramified `ZelevinskyDecomposition n` built from a `TemperedSatakeParam n`. -/
def unramifiedZelevinskyOfTempered {n : ℕ} (q : ℝ) (hq : 1 < q)
    (T : TemperedSatakeBound.TemperedSatakeParam n) :
    HarrisTaylorBridge.ZelevinskyDecomposition n :=
  ⟨q, unramifiedBlocksOfTempered T, hq, totalRank_unramifiedBlocksOfTempered T⟩

/-- Definitional unfolding of `unramifiedZelevinskyOfTempered`. -/
theorem unramifiedZelevinskyOfTempered_def {n : ℕ} (q : ℝ) (hq : 1 < q)
    (T : TemperedSatakeBound.TemperedSatakeParam n) :
    unramifiedZelevinskyOfTempered q hq T =
      ⟨q, unramifiedBlocksOfTempered T, hq, totalRank_unramifiedBlocksOfTempered T⟩ := rfl

/-- Segment list projection of `unramifiedZelevinskyOfTempered`. -/
@[simp] theorem unramifiedZelevinskyOfTempered_segs {n : ℕ} (q : ℝ) (hq : 1 < q)
    (T : TemperedSatakeBound.TemperedSatakeParam n) :
    (unramifiedZelevinskyOfTempered q hq T).segs = unramifiedBlocksOfTempered T := rfl

/-- `unramifiedZelevinskyOfTempered` has $\dim \ker N = n$, `IsGradedWeilPure`, and $\ker N$
inverse Euler factor equal to the Harris--Taylor unramified inverse Euler factor. -/
theorem unramifiedZelevinskyOfTempered_properties {n : ℕ} (q : ℝ) (hq : 1 < q)
    (T : TemperedSatakeBound.TemperedSatakeParam n) :
    (unramifiedZelevinskyOfTempered q hq T).kerNDim = n ∧
      IsGradedWeilPure (unramifiedZelevinskyOfTempered q hq T) ∧
      ∀ s : ℂ,
        HarrisTaylorBridge.invEulerKerN q n (unramifiedZelevinskyOfTempered q hq T).segs s =
          SatakeReciprocity.invEulerFactor
            (SatakeReciprocity.htFrobeniusEigenvalues q T.params) q s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [HarrisTaylorBridge.ZelevinskyDecomposition.kerNDim_def,
      unramifiedZelevinskyOfTempered_segs]
    simp [unramifiedBlocksOfTempered]
  · rw [isGradedWeilPure_iff_isTempered, HarrisTaylorBridge.isTemperedDecomposition_def,
      unramifiedZelevinskyOfTempered_segs]
    intro b hb
    rw [unramifiedBlocksOfTempered, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    rw [HarrisTaylorBridge.unramifiedBlock_γ]
    exact T.norm_params i
  · intro s
    rw [unramifiedZelevinskyOfTempered_segs, HarrisTaylorBridge.invEulerKerN_def,
      SatakeReciprocity.invEulerFactor_def, unramifiedBlocksOfTempered, List.map_ofFn,
      List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply]
    have hker : HarrisTaylorBridge.kerNEigenvalue q n
        (HarrisTaylorBridge.unramifiedBlock (T.params i) (T.params_ne_zero i)) =
        SatakeReciprocity.htFrobeniusEigenvalues q T.params i := by
      rw [HarrisTaylorBridge.kerNEigenvalue_def, SatakeReciprocity.htFrobeniusEigenvalues_apply,
        HarrisTaylorBridge.unramifiedBlock_len, HarrisTaylorBridge.unramifiedBlock_γ, Nat.cast_one]
    rw [hker]

/-! ### 4. Concrete Unconditional Classical Witnesses and Sharpness Counterexamples -/

/-- Regular $0$-pure dominant weight $(1, -1)$ on `Fin 2` (Weyl dimension $3$). -/
def rank2SelfDualWeight : RegularWeightCohomology.DominantWeight 2 := ⟨![1, -1], by decide⟩

/-- Definitional unfolding of `rank2SelfDualWeight`. -/
theorem rank2SelfDualWeight_def : rank2SelfDualWeight = ⟨![1, -1], by decide⟩ := rfl

/-- `rank2SelfDualWeight` is both regular and $0$-pure. -/
theorem rank2SelfDualWeight_reg_and_pure :
    RegularWeightCohomology.IsRegularWeight rank2SelfDualWeight ∧
      RegularWeightCohomology.IsPureDualWeight 0 rank2SelfDualWeight := by
  refine ⟨?_, ?_⟩
  · rw [RegularWeightCohomology.isRegularWeight_def]
    decide
  · rw [RegularWeightCohomology.isPureDualWeight_def]
    decide

/-- Concrete two-constituent rank-$2$ effective packet at $q = 2$, $w = 1$. -/
noncomputable def rank2EllipticPacket : ShinTraceIsolation.EffectiveCohomologyPacket Unit 2 2 where
  mult _ := 1
  heckeChar a _ := if a = 0 then 0 else 1
  frobEig a i :=
    if a = 0 then
      SatakeReciprocity.htFrobeniusEigenvalues 2 SatakeReciprocity.unitaryGL2Satake.α i
    else if i = 0 then FrobeniusArchimedeanPurity.weilNumberTwoPlus
    else FrobeniusArchimedeanPurity.weilNumberTwoMinus

/-- Definitional unfolding of `rank2EllipticPacket`. -/
theorem rank2EllipticPacket_def :
    rank2EllipticPacket.mult = (fun _ ↦ 1) ∧
      rank2EllipticPacket.heckeChar = (fun a _ ↦ if a = 0 then 0 else 1) := ⟨rfl, rfl⟩

private lemma rank2EllipticPacket_pure : rank2EllipticPacket.IsPureOfWeight 2 1 := by
  rw [ShinTraceIsolation.EffectiveCohomologyPacket.isPureOfWeight_def]
  intro a _ i
  have hu := (SatakeReciprocity.IsWeilPureOfWeight_def _ _ _).mp
    SatakeReciprocity.isWeilPureOfWeight_unitaryGL2_at_two i
  fin_cases a
  · dsimp only [rank2EllipticPacket]
    exact hu
  · fin_cases i
    · dsimp only [rank2EllipticPacket]
      exact FrobeniusArchimedeanPurity.isQWeilPure_weilNumberTwo.1.2
    · dsimp only [rank2EllipticPacket]
      exact FrobeniusArchimedeanPurity.isQWeilPure_weilNumberTwo.2.2

/-- **Concrete Unconditional Witness 1 (`rank2EllipticMotive`)**: rank-$2$ unitary Shimura
motive at $q = 2$, regular $0$-pure weight $(1, -1)$, and supersingular slope $(1/2, 1/2)$. -/
noncomputable def rank2EllipticMotive : UnitaryShimuraMotive Unit 2 2 where
  rank_pos := by decide
  weight := rank2SelfDualWeight
  purityConst := 0
  is_regular := rank2SelfDualWeight_reg_and_pure.1
  is_pure_weight := rank2SelfDualWeight_reg_and_pure.2
  cohomology := RegularWeightCohomology.singleMiddleCohomology 1 4
  packet := rank2EllipticPacket
  betti_eq_totalRank := by
    rw [RegularWeightCohomology.singleMiddleCohomology_betti_middle,
      ShinTraceIsolation.EffectiveCohomologyPacket.totalRank_def]
    decide
  hecke_sep := by
    rw [ShinTraceIsolation.EffectiveCohomologyPacket.pairwiseHeckeSeparated_def]
    intro a b hne
    refine ⟨(), ?_⟩
    fin_cases a
    · fin_cases b
      · exact False.elim (hne rfl)
      · norm_num [rank2EllipticPacket]
    · fin_cases b
      · norm_num [rank2EllipticPacket]
      · exact False.elim (hne rfl)
  target := 0
  target_mult_pos := by decide
  newtonSlope := NewtonHodgePurity.basicSlope 2 1
  newton_admissible := by
    have hpol := polarizedSlope_hodgePolygon rank2SelfDualWeight_reg_and_pure.2
    have hm : (RegularWeightCohomology.motivicWeight 2 0 : ℚ) = 1 := by
      rw [RegularWeightCohomology.motivicWeight_zero_right]
      norm_num
    rw [hm] at hpol
    exact NewtonHodgePurity.mazurAdmissible_basicSlope
      (strictMono_hodgePolygon rank2SelfDualWeight).monotone hpol
  q := 2
  one_lt_q := by norm_num
  momentBound := 4
  total_moment_le r _ := by
    have hw : (RegularWeightCohomology.motivicWeight 2 0 : ℝ) = 1 := by
      rw [RegularWeightCohomology.motivicWeight_zero_right]
      norm_num
    rw [hw, ShinTraceIsolation.totalNormMoment_eq_of_isPureOfWeight
      rank2EllipticPacket 2 1 (by norm_num) rank2EllipticPacket_pure r]
    have hsum : ∑ a : Fin 2, rank2EllipticPacket.mult a = 2 := by decide
    rw [hsum]
    norm_num
  total_det_eq := by
    have hw : (RegularWeightCohomology.motivicWeight 2 0 : ℝ) = 1 := by
      rw [RegularWeightCohomology.motivicWeight_zero_right]
      norm_num
    rw [hw, ShinTraceIsolation.totalDetNorm_eq_of_isPureOfWeight
        rank2EllipticPacket 2 1 (by norm_num) rank2EllipticPacket_pure,
      ShinTraceIsolation.EffectiveCohomologyPacket.totalRank_def]
    have hsum : ∑ a : Fin 2, rank2EllipticPacket.mult a = 2 := by decide
    rw [hsum]
    norm_num

/-- Definitional unfolding of `rank2EllipticMotive`. -/
theorem rank2EllipticMotive_def :
    rank2EllipticMotive.q = 2 ∧ rank2EllipticMotive.purityConst = 0 ∧
      rank2EllipticMotive.weight = rank2SelfDualWeight := ⟨rfl, rfl, rfl⟩

/-- Concrete Producer 1 for `IsUnramifiedReciprocityMatched`: `rank2EllipticMotive`. -/
theorem isUnramifiedReciprocityMatched_rank2 :
    IsUnramifiedReciprocityMatched rank2EllipticMotive SatakeReciprocity.unitaryGL2Satake :=
  ⟨rfl, SatakeReciprocity.IsWeylEquivalent.refl _⟩

/-- Concrete Producer 1 for `IsGradedWeilPure`: `tateSteinbergDecomp q hq` for $q > 1$. -/
theorem isGradedWeilPure_tateSteinbergDecomp {q : ℝ} (hq : 1 < q) :
    IsGradedWeilPure (HarrisTaylorBridge.tateSteinbergDecomp q hq) := by
  rw [isGradedWeilPure_iff_monodromyWeightPure, HarrisTaylorBridge.tateSteinbergDecomp_def]
  exact (HarrisTaylorBridge.tateSteinberg_vs_unramifiedPrincipalGL2 hq).2.2.2.2.1

/-- Concrete two-constituent rank-$3$ effective packet at $q = 3$, $w = 2$. -/
noncomputable def rank3PicardPacket : ShinTraceIsolation.EffectiveCohomologyPacket Unit 2 3 where
  mult _ := 1
  heckeChar a _ := if a = 0 then 0 else -2
  frobEig a i :=
    if a = 0 then
      SatakeReciprocity.htFrobeniusEigenvalues 3 SatakeReciprocity.cyclotomicGL3Satake.α i
    else match i with
      | 0 => FrobeniusArchimedeanPurity.weilNumberThreePlus ^ 2
      | 1 => FrobeniusArchimedeanPurity.weilNumberThreeMinus ^ 2
      | 2 => 3

/-- Definitional unfolding of `rank3PicardPacket`. -/
theorem rank3PicardPacket_def :
    rank3PicardPacket.mult = (fun _ ↦ 1) ∧
      rank3PicardPacket.heckeChar = (fun a _ ↦ if a = 0 then 0 else -2) := ⟨rfl, rfl⟩

private lemma rank3PicardPacket_pure : rank3PicardPacket.IsPureOfWeight 3 2 := by
  rw [ShinTraceIsolation.EffectiveCohomologyPacket.isPureOfWeight_def]
  intro a _ i
  have hc := (SatakeReciprocity.IsWeilPureOfWeight_def _ _ _).mp
    SatakeReciprocity.isWeilPureOfWeight_cyclotomicGL3_at_three i
  fin_cases a
  · dsimp only [rank3PicardPacket]
    exact hc
  · fin_cases i
    · dsimp only [rank3PicardPacket]
      simpa using (FrobeniusArchimedeanPurity.isQWeilPure_weilNumberThree.1.pow 2).2
    · dsimp only [rank3PicardPacket]
      simpa using (FrobeniusArchimedeanPurity.isQWeilPure_weilNumberThree.2.pow 2).2
    · dsimp only [rank3PicardPacket]
      norm_num

/-- **Concrete Unconditional Witness 2 (`rank3PicardMotive`)**: rank-$3$ Picard unitary surface
Shimura motive at $q = 3$, strongly regular $0$-pure weight $(2, 0, -2)$, ordinary polygon. -/
noncomputable def rank3PicardMotive : UnitaryShimuraMotive Unit 2 3 where
  rank_pos := by decide
  weight := RegularWeightCohomology.symTwoAdjointWeight
  purityConst := 0
  is_regular := RegularWeightCohomology.symTwoAdjointWeight_properties.2.1
  is_pure_weight := RegularWeightCohomology.symTwoAdjointWeight_properties.2.2.2.1
  cohomology := RegularWeightCohomology.singleMiddleCohomology 2 6
  packet := rank3PicardPacket
  betti_eq_totalRank := by
    rw [RegularWeightCohomology.singleMiddleCohomology_betti_middle,
      ShinTraceIsolation.EffectiveCohomologyPacket.totalRank_def]
    decide
  hecke_sep := by
    rw [ShinTraceIsolation.EffectiveCohomologyPacket.pairwiseHeckeSeparated_def]
    intro a b hne
    refine ⟨(), ?_⟩
    fin_cases a
    · fin_cases b
      · exact False.elim (hne rfl)
      · norm_num [rank3PicardPacket]
    · fin_cases b
      · norm_num [rank3PicardPacket]
      · exact False.elim (hne rfl)
  target := 0
  target_mult_pos := by decide
  newtonSlope := hodgePolygon RegularWeightCohomology.symTwoAdjointWeight
  newton_admissible := NewtonHodgePurity.mazurAdmissible_refl
    (strictMono_hodgePolygon RegularWeightCohomology.symTwoAdjointWeight).monotone
  q := 3
  one_lt_q := by norm_num
  momentBound := 6
  total_moment_le r _ := by
    have hw : (RegularWeightCohomology.motivicWeight 3 0 : ℝ) = 2 := by
      rw [RegularWeightCohomology.motivicWeight_zero_right]
      norm_num
    rw [hw, ShinTraceIsolation.totalNormMoment_eq_of_isPureOfWeight
      rank3PicardPacket 3 2 (by norm_num) rank3PicardPacket_pure r]
    have hsum2 : ∑ a : Fin 2, rank3PicardPacket.mult a = 2 := by decide
    rw [hsum2]
    norm_num
  total_det_eq := by
    have hw : (RegularWeightCohomology.motivicWeight 3 0 : ℝ) = 2 := by
      rw [RegularWeightCohomology.motivicWeight_zero_right]
      norm_num
    rw [hw, ShinTraceIsolation.totalDetNorm_eq_of_isPureOfWeight
        rank3PicardPacket 3 2 (by norm_num) rank3PicardPacket_pure,
      ShinTraceIsolation.EffectiveCohomologyPacket.totalRank_def]
    have hsum2 : ∑ a : Fin 2, rank3PicardPacket.mult a = 2 := by decide
    rw [hsum2]
    norm_num

/-- Definitional unfolding of `rank3PicardMotive`. -/
theorem rank3PicardMotive_def :
    rank3PicardMotive.q = 3 ∧ rank3PicardMotive.purityConst = 0 ∧
      rank3PicardMotive.weight = RegularWeightCohomology.symTwoAdjointWeight := ⟨rfl, rfl, rfl⟩

/-- Concrete Producer 2 for `IsUnramifiedReciprocityMatched`: `rank3PicardMotive`. -/
theorem isUnramifiedReciprocityMatched_rank3 :
    IsUnramifiedReciprocityMatched rank3PicardMotive SatakeReciprocity.cyclotomicGL3Satake :=
  ⟨rfl, SatakeReciprocity.IsWeylEquivalent.refl _⟩

/-- Nonvanishing of `SatakeReciprocity.cubeRootOmega`. -/
theorem cubeRootOmega_ne_zero : SatakeReciprocity.cubeRootOmega ≠ 0 := by
  intro hz
  have hn := SatakeReciprocity.norm_cubeRootOmega
  rw [hz, norm_zero] at hn
  norm_num at hn

/-- Concrete rank-$3$ mixed $(2, 1)$ Bernstein--Zelevinsky decomposition at $q = 3$. -/
noncomputable def rank3MixedZelevinskyDecomp : HarrisTaylorBridge.ZelevinskyDecomposition 3 :=
  HarrisTaylorBridge.mixedRank3Decomp 3 (by norm_num)
    1 SatakeReciprocity.cubeRootOmega one_ne_zero cubeRootOmega_ne_zero

/-- Definitional unfolding of `rank3MixedZelevinskyDecomp`. -/
theorem rank3MixedZelevinskyDecomp_def :
    rank3MixedZelevinskyDecomp = HarrisTaylorBridge.mixedRank3Decomp 3 (by norm_num)
      1 SatakeReciprocity.cubeRootOmega one_ne_zero cubeRootOmega_ne_zero := rfl

/-- Concrete Producer 2 for `IsGradedWeilPure`: `rank3MixedZelevinskyDecomp` ($\dim \ker N = 2$). -/
theorem isGradedWeilPure_rank3Mixed :
    rank3MixedZelevinskyDecomp.kerNDim = 2 ∧ IsGradedWeilPure rank3MixedZelevinskyDecomp := by
  refine ⟨?_, ?_⟩
  · have hsegs : rank3MixedZelevinskyDecomp.segs =
        HarrisTaylorBridge.mixedRank3Blocks 1 SatakeReciprocity.cubeRootOmega
          one_ne_zero cubeRootOmega_ne_zero := by
      rw [rank3MixedZelevinskyDecomp_def, HarrisTaylorBridge.mixedRank3Decomp_def]
    rw [HarrisTaylorBridge.ZelevinskyDecomposition.kerNDim_def, hsegs,
      HarrisTaylorBridge.mixedRank3Blocks_def]
    rfl
  · rw [isGradedWeilPure_iff_monodromyWeightPure, rank3MixedZelevinskyDecomp_def,
      HarrisTaylorBridge.mixedRank3Decomp_def]
    exact (HarrisTaylorBridge.mixedRank3_purity_and_euler_summary (q := 3) (by norm_num)
      1 SatakeReciprocity.cubeRootOmega one_ne_zero cubeRootOmega_ne_zero).2.1.mpr
      ⟨norm_one, SatakeReciprocity.norm_cubeRootOmega⟩

/-- Unramified $\mathrm{GL}_2$ Satake data $(\sqrt{q}, (\sqrt{q})^{-1})$ of the Arthur trivial
representation for $q > 1$. -/
noncomputable def arthurTrivialGL2Satake (q : ℝ) (hq : 1 < q) :
    SatakeReciprocity.UnramifiedSatakeRoot 2 where
  α := TemperedSatakeBound.trivialRepGL2Satake q
  ne_zero i := by
    have hsqrt : (Real.sqrt q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_trans zero_lt_one hq)).ne'
    fin_cases i
    · simpa using hsqrt
    · simpa using inv_ne_zero hsqrt

/-- Definitional unfolding of `arthurTrivialGL2Satake`. -/
theorem arthurTrivialGL2Satake_def (q : ℝ) (hq : 1 < q) :
    (arthurTrivialGL2Satake q hq).α = TemperedSatakeBound.trivialRepGL2Satake q := rfl

/-- **Sharpness Counterexample A (Arthur Non-Tempered $\mathrm{GL}_2$ Trivial Representation)**:
for $1 < q$, `trivialRepGL2Satake q` is self-contragredient, yet its Harris--Taylor eigenvalues
$(q, 1)$ both fail `IsQWeilPure q 1`, and its inverse Euler factor vanishes at $s = 1/2$. -/
theorem arthur_trivialRepGL2_purity_and_euler_counterexample {q : ℝ} (hq : 1 < q) :
    ({TemperedSatakeBound.trivialRepGL2Satake q 0,
        TemperedSatakeBound.trivialRepGL2Satake q 1} : Set ℂ) =
        {(TemperedSatakeBound.trivialRepGL2Satake q 0)⁻¹,
          (TemperedSatakeBound.trivialRepGL2Satake q 1)⁻¹} ∧
      SatakeReciprocity.htFrobeniusEigenvalues q
          (TemperedSatakeBound.trivialRepGL2Satake q) 0 = (q : ℂ) ∧
      SatakeReciprocity.htFrobeniusEigenvalues q
          (TemperedSatakeBound.trivialRepGL2Satake q) 1 = 1 ∧
      ¬ FrobeniusArchimedeanPurity.IsQWeilPure q 1
          (SatakeReciprocity.htFrobeniusEigenvalues q
            (TemperedSatakeBound.trivialRepGL2Satake q) 0) ∧
      ¬ FrobeniusArchimedeanPurity.IsQWeilPure q 1
          (SatakeReciprocity.htFrobeniusEigenvalues q
            (TemperedSatakeBound.trivialRepGL2Satake q) 1) ∧
      (0 < (1 / 2 : ℂ).re ∧
        TemperedSatakeBound.eulerDenom
          (TemperedSatakeBound.trivialRepGL2Satake q) q (1 / 2 : ℂ) = 0) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hsqrt_ne : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hqpos).ne'
  have hht0 : SatakeReciprocity.htFrobeniusEigenvalues q
      (TemperedSatakeBound.trivialRepGL2Satake q) 0 = (q : ℂ) := by
    rw [SatakeReciprocity.htFrobeniusEigenvalues_dim_two,
      TemperedSatakeBound.trivialRepGL2Satake_zero]
    norm_cast
    exact Real.mul_self_sqrt hqpos.le
  have hht1 : SatakeReciprocity.htFrobeniusEigenvalues q
      (TemperedSatakeBound.trivialRepGL2Satake q) 1 = 1 := by
    rw [SatakeReciprocity.htFrobeniusEigenvalues_dim_two,
      TemperedSatakeBound.trivialRepGL2Satake_one]
    exact mul_inv_cancel₀ hsqrt_ne
  have hsharp := FrobeniusArchimedeanPurity.sharpness_unpureDetPair hq
  have hu0 : FrobeniusArchimedeanPurity.unpureDetPair q 0 = (q : ℂ) := by
    rw [FrobeniusArchimedeanPurity.unpureDetPair_def]
    simp
  have hu1 : FrobeniusArchimedeanPurity.unpureDetPair q 1 = 1 := by
    rw [FrobeniusArchimedeanPurity.unpureDetPair_def]
    simp
  refine ⟨(TemperedSatakeBound.trivialRepGL2_arthur_counterexample hq).2.1, hht0, hht1, ?_, ?_,
    ⟨TemperedSatakeBound.half_re_pos, TemperedSatakeBound.eulerDenom_trivialRepGL2_half_eq_zero hq⟩⟩
  · rw [hht0, ← hu0]
    exact hsharp.2.2.1
  · rw [hht1, ← hu1]
    exact hsharp.2.2.2.1

/-- Negation witness for `IsUnramifiedReciprocityMatched`: `arthurTrivialGL2Satake`. -/
theorem not_isUnramifiedReciprocityMatched_arthurTrivialGL2 {ι : Type u} {k : ℕ}
    (B : UnitaryShimuraMotive ι k 2) :
    ¬ IsUnramifiedReciprocityMatched B (arthurTrivialGL2Satake B.q B.one_lt_q) := by
  intro hrec
  have htemp := isTemperedSatake_of_reciprocity hrec
  rw [arthurTrivialGL2Satake_def] at htemp
  exact TemperedSatakeBound.not_isTemperedSatake_trivialRepGL2 B.one_lt_q htemp

/-- **Sharpness Counterexample B (Zero Multiplicity and Untwisted Satake Normalization)**:
`zeroMultImpurePacket` is packet-pure with an impure $m = 0$ constituent, and untwisted
`trivialSatakeData n` ($n \ge 2$) fails weight-$(n - 1)$ purity and critical-point alignment. -/
theorem zero_mult_and_untwisted_sharpness_counterexamples {n : ℕ} {q : ℝ}
    (hq : 1 < q) (hn : 2 ≤ n) :
    (ShinTraceIsolation.zeroMultImpurePacket.IsPureOfWeight 2 1 ∧
      ¬ FrobeniusArchimedeanPurity.IsQWeilPure 2 1
        (ShinTraceIsolation.zeroMultImpurePacket.frobEig 1 0)) ∧
      SatakeReciprocity.IsRamanujanTempered (SatakeReciprocity.trivialSatakeData n).α ∧
      ¬ FrobeniusArchimedeanPurity.IsQWeilPure q ((n : ℝ) - 1)
          ((SatakeReciprocity.trivialSatakeData n).α ⟨0, by omega⟩) ∧
      SatakeReciprocity.invEulerFactor (SatakeReciprocity.trivialSatakeData n).α q
          (((n : ℂ) - 1) / 2) ≠
        SatakeReciprocity.invEulerFactor
          (SatakeReciprocity.htFrobeniusEigenvalues q
            (SatakeReciprocity.trivialSatakeData n).α) q (((n : ℂ) - 1) / 2) := by
  have hz := ShinTraceIsolation.zeroMultImpurePacket_pure_but_zero_constituent_not_pure
  have huntw := SatakeReciprocity.untwisted_counterexample_on_trivialSatake q hq hn
  refine ⟨⟨hz.1, ?_⟩, huntw.1, ?_, huntw.2.2⟩
  · intro hp0
    apply hz.2
    rw [ShinTraceIsolation.EffectiveCohomologyPacket.isConstituentPureOfWeight_def]
    intro i
    fin_cases i
    · exact hp0.2
    · exfalso
      have hn2 : ‖ShinTraceIsolation.zeroMultImpurePacket.frobEig 1 0‖ = 2 := by
        rw [ShinTraceIsolation.zeroMultImpurePacket_def]
        norm_num
      have hsq := hp0.norm_sq_eq
      rw [hn2, Real.rpow_one] at hsq
      norm_num at hsq
  · intro hp
    have hnorm := hp.2
    rw [← SatakeReciprocity.htShiftFactor_def] at hnorm
    exact (huntw.2.1 ⟨0, by omega⟩).2 hnorm

/-- Negation witness for `IsGradedWeilPure`: shattered `tateSteinbergDecomp q hq` ($q > 1$). -/
theorem not_isGradedWeilPure_shatteredTateSteinberg {q : ℝ} (hq : 1 < q) :
    ¬ IsGradedWeilPure
      (shatterZelevinskyDecomposition (HarrisTaylorBridge.tateSteinbergDecomp q hq)) := by
  have hpure := isGradedWeilPure_tateSteinbergDecomp hq
  rw [(isGradedWeilPure_shatter_iff_kerNDim_eq_rank hpure).2.2.1]
  have hsegs : (HarrisTaylorBridge.tateSteinbergDecomp q hq).segs =
      HarrisTaylorBridge.tateSteinbergGL2 := by rw [HarrisTaylorBridge.tateSteinbergDecomp_def]
  rw [HarrisTaylorBridge.ZelevinskyDecomposition.kerNDim_def, hsegs,
    HarrisTaylorBridge.tateSteinbergGL2_def]
  decide

end GaloisRepresentations.RamanujanWeightPurity

end
