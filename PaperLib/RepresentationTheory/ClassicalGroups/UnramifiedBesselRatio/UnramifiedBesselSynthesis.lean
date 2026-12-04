module

public import
  PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.TemperedBesselSynthesis
public import
  PaperLib.RepresentationTheory.ClassicalGroups.UnramifiedBesselRatio.CasselmanShalikaWhittaker
public import
  PaperLib.RepresentationTheory.ClassicalGroups.UnramifiedBesselRatio.CauchySchurSummation
public import
  PaperLib.RepresentationTheory.ClassicalGroups.UnramifiedBesselRatio.LocalBesselIdentity
public import
  PaperLib.RepresentationTheory.ClassicalGroups.UnramifiedBesselRatio.MacdonaldSphericalFormula
public import
  PaperLib.RepresentationTheory.ClassicalGroups.UnramifiedBesselRatio.SatakeEulerFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Unramified Local Bessel Matrix-Coefficient Ratios and Gan–Gross–Prasad $L$-Factor Synthesis

This capstone module unifies the Part-I tempered $\Xi_q$-convergence framework and the five Part-II
pillars of the unramified local Gan–Gross–Prasad (GGP) theory for unitary groups $U_m(E/F) \times
U_{m+1}(E/F)$ over a non-Archimedean local field $F$ ($q > 1$): polynomial/Macdonald/Whittaker/
Cauchy–Schur bridges, unified split-and-inert ($\eta = \pm 1$) Satake Euler factors and rank-$1$
spherical Bessel identity ($\alpha_v^\natural = \mathrm{vol}(H(\mathcal{O}_F))$), all-rank
$\mathrm{GL}_m \times \mathrm{GL}_{m+1}$ Whittaker–Bessel $L$-ratio reduction, tempered spectral
positivity and adelic stabilization, multi-prime benchmarks ($q = 2, 3, 4, 5$), and sharpness
counterexamples.

## References
* Y. Liu, J. Reine Angew. Math. **717** (2016), 133–194; R. N. Harris, IMRN **2014**, 303–389.
* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, 1971.
* W. Casselman and J. Shalika, Compositio Math. **41** (1980), 207–231.
* W. T. Gan, B. H. Gross, and D. Prasad, Astérisque **346** (2012), 1–109.
-/
@[expose] public section

namespace ClassicalGroups.UnramifiedBesselRatio

/-! ### 1. Cross-Pillar Polynomial, Spherical, and Whittaker Kernel Bridges -/

/-- All-rank equivalence between `completeHomogEval` and `completeSymPoly`. -/
theorem completeHomogEval_eq_completeSymPoly (m k : ℕ) (β : Fin m → ℂ) :
    CauchySchurSummation.completeHomogEval k β =
      CasselmanShalikaWhittaker.completeSymPoly m k β := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [CasselmanShalikaWhittaker.completeSymPoly_zero_right]
    | succ k => simp [CasselmanShalikaWhittaker.completeSymPoly_zero_left_succ]
  | succ n ihn =>
    induction k with
    | zero => simp [CasselmanShalikaWhittaker.completeSymPoly_zero_right]
    | succ k ihk => rw [CauchySchurSummation.completeHomogEval_succ,
        CasselmanShalikaWhittaker.completeSymPoly_succ_succ, ihk, ihn (k + 1) (Fin.tail β)]
/-- All-rank bridge equating `completeHomogEval` and single-row `schurEval (oneRowDiagram k)`. -/
theorem completeHomogEval_eq_schurEval_oneRow (m k : ℕ) (β : Fin m → ℂ) :
    CauchySchurSummation.completeHomogEval k β =
      CasselmanShalikaWhittaker.schurEval (CasselmanShalikaWhittaker.oneRowDiagram k) β := by
  rw [CasselmanShalikaWhittaker.schurEval_oneRowDiagram, completeHomogEval_eq_completeSymPoly]
/-- Definitional bridge equating `completeHomog2` and `LocalBesselIdentity.homogSym2`. -/
theorem completeHomog2_eq_homogSym2 (b₀ b₁ : ℂ) (k : ℕ) :
    MacdonaldSphericalFormula.completeHomog2 b₀ b₁ k = LocalBesselIdentity.homogSym2 b₀ b₁ k := rfl
/-- Rank-$2$ bridge equating `CasselmanShalikaWhittaker.completeSymPoly 2` and `completeHomog2`. -/
theorem completeSymPoly_two_eq_completeHomog2 (k : ℕ) (α : Fin 2 → ℂ) :
    CasselmanShalikaWhittaker.completeSymPoly 2 k α =
      MacdonaldSphericalFormula.completeHomog2 (α 0) (α 1) k := by
  rw [CasselmanShalikaWhittaker.completeSymPoly_two_eq_sum]
  rfl
/-- Rank-$2$ bridge equating `completeHomogEval` on `![b₀, b₁]` and `homogSym2`. -/
theorem completeHomogEval_pair_eq_homogSym2 (b₀ b₁ : ℂ) (k : ℕ) :
    CauchySchurSummation.completeHomogEval k ![b₀, b₁] = LocalBesselIdentity.homogSym2 b₀ b₁ k := by
  rw [CauchySchurSummation.completeHomogEval_pair]
  rfl
/-- Four-way rank-$2$ homogeneous symmetric and two-row Schur polynomial bridge across all four
combinatorial sub-pillars. -/
theorem completeHomog2_and_twoRowSchur_fourWay_bridge (b₀ b₁ : ℂ) (k r : ℕ) :
    MacdonaldSphericalFormula.completeHomog2 b₀ b₁ k = LocalBesselIdentity.homogSym2 b₀ b₁ k ∧
      LocalBesselIdentity.homogSym2 b₀ b₁ k =
        CauchySchurSummation.completeHomogEval k ![b₀, b₁] ∧
      CauchySchurSummation.completeHomogEval k ![b₀, b₁] =
        CasselmanShalikaWhittaker.schurEval
          (CasselmanShalikaWhittaker.oneRowDiagram k) ![b₀, b₁] ∧
      CasselmanShalikaWhittaker.schurEval
          (CasselmanShalikaWhittaker.twoRowDiagram (k + r) r (Nat.le_add_left r k)) ![b₀, b₁] =
        CauchySchurSummation.schurEval2 k r b₀ b₁ ∧
      CauchySchurSummation.schurEval2 k r b₀ b₁ =
        (b₀ * b₁) ^ r * LocalBesselIdentity.homogSym2 b₀ b₁ k := by
  refine ⟨rfl, (completeHomogEval_pair_eq_homogSym2 b₀ b₁ k).symm,
    completeHomogEval_eq_schurEval_oneRow 2 k ![b₀, b₁], ?_, ?_⟩
  · rw [CasselmanShalikaWhittaker.schurEval_twoRowDiagram_eq_mul_completeSymPoly,
      Nat.add_sub_cancel, ← completeHomogEval_eq_completeSymPoly]
    rfl
  · change (b₀ * b₁) ^ r * CauchySchurSummation.completeHomogEval k ![b₀, b₁] = _
    rw [completeHomogEval_pair_eq_homogSym2]
/-- Three-way Cauchy–Molien–Jacquet summation bridge uniting `tsum_cauchySchur_homogSym2`,
`molienJacquetRatio`, `tsum_completeSymPoly_two_mul`, and double two-row Schur Cauchy sums. -/
theorem tsum_cauchySchur_molienJacquet_threeWay_bridge {t α₀ α₁ β₀ β₁ : ℂ}
    (h00 : ‖t * α₀ * β₀‖ < 1) (h01 : ‖t * α₀ * β₁‖ < 1)
    (h10 : ‖t * α₁ * β₀‖ < 1) (h11 : ‖t * α₁ * β₁‖ < 1) :
    (∑' k : ℕ, LocalBesselIdentity.homogSym2 (t * α₀) (t * α₁) k *
        LocalBesselIdentity.homogSym2 β₀ β₁ k) =
      CauchySchurSummation.molienJacquetRatio t α₀ α₁ β₀ β₁ ∧
    (∑' k : ℕ, CasselmanShalikaWhittaker.completeSymPoly 2 k ![α₀, α₁] *
        CasselmanShalikaWhittaker.completeSymPoly 2 k ![β₀, β₁] * t ^ k) =
      CauchySchurSummation.molienJacquetRatio t α₀ α₁ β₀ β₁ ∧
    (∑' r : ℕ, ∑' k : ℕ,
        CasselmanShalikaWhittaker.schurEval
          (CasselmanShalikaWhittaker.twoRowDiagram (k + r) r (Nat.le_add_left r k)) ![α₀, α₁] *
        CasselmanShalikaWhittaker.schurEval
          (CasselmanShalikaWhittaker.twoRowDiagram (k + r) r (Nat.le_add_left r k)) ![β₀, β₁] *
          t ^ (k + 2 * r)) =
      (∑' rk : ℕ × ℕ, t ^ (rk.2 + 2 * rk.1) *
        CauchySchurSummation.schurEval2 rk.2 rk.1 α₀ α₁ *
        CauchySchurSummation.schurEval2 rk.2 rk.1 β₀ β₁) := by
  have hij : ∀ i j : Fin 2, ‖t * (![α₀, α₁] : Fin 2 → ℂ) i * (![β₀, β₁] : Fin 2 → ℂ) j‖ < 1 :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [LocalBesselIdentity.tsum_cauchySchur_homogSym2 h00 h01 h10 h11]
    change _ = (1 - t ^ 2 * α₀ * α₁ * β₀ * β₁) /
      ((1 - t * α₀ * β₀) * (1 - t * α₀ * β₁) * (1 - t * α₁ * β₀) * (1 - t * α₁ * β₁))
    exact congrArg (· / _) (by ring)
  · rw [CasselmanShalikaWhittaker.tsum_completeSymPoly_two_mul hij,
      CasselmanShalikaWhittaker.rankinSelbergEulerGL2_eq_inv_prod,
      CauchySchurSummation.molienJacquetRatio_eq_mul_localRankinSelbergGL2]
    rfl
  · rw [CasselmanShalikaWhittaker.tsum_twoRowDiagram_schurEval_cauchy hij,
      CasselmanShalikaWhittaker.rankinSelbergEulerGL2_eq_inv_prod,
      CauchySchurSummation.tsum_twoRowSchur_cauchy_prod h00 h01 h10 h11, one_div]
    rfl
/-- Unconditional Cartan-shell scaling bridge $\Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k) =
r^k K^{\mathrm{Mac}}_{r^2, (b_0, b_1)}(k)$. -/
theorem sphericalCoeffGL2_eq_pow_mul_macdonaldKernel2 (r b₀ b₁ : ℂ) (k : ℕ) :
    LocalBesselIdentity.sphericalCoeffGL2 r b₀ b₁ k =
      r ^ k * CauchySchurSummation.macdonaldKernel2 (r ^ 2) b₀ b₁ k := by
  match k with
  | 0 => simp
  | 1 =>
    simp only [LocalBesselIdentity.sphericalCoeffGL2_one, CauchySchurSummation.macdonaldKernel2_one,
      pow_one]
    ring
  | m + 2 =>
    rw [LocalBesselIdentity.sphericalCoeffGL2_add_two_eq_homogSym2,
      CauchySchurSummation.macdonaldKernel2_add_two, completeHomogEval_pair_eq_homogSym2,
      completeHomogEval_pair_eq_homogSym2]
    ring
/-- Bridge equating `macdonaldGL2` and `sphericalCoeffGL2` for all $k$ when $1 + r^2 \ne 0$. -/
theorem macdonaldGL2_eq_sphericalCoeffGL2 {r : ℂ} (hr : 1 + r ^ 2 ≠ 0) (b₀ b₁ : ℂ) (k : ℕ) :
    MacdonaldSphericalFormula.macdonaldGL2 r b₀ b₁ k =
      LocalBesselIdentity.sphericalCoeffGL2 r b₀ b₁ k := by
  match k with
  | 0 => rw [MacdonaldSphericalFormula.macdonaldGL2_zero hr,
      LocalBesselIdentity.sphericalCoeffGL2_zero]
  | 1 => rw [MacdonaldSphericalFormula.macdonaldGL2_one, LocalBesselIdentity.sphericalCoeffGL2_one]
  | m + 2 =>
    rw [MacdonaldSphericalFormula.macdonaldGL2_add_two,
      LocalBesselIdentity.sphericalCoeffGL2_add_two_eq_homogSym2, completeHomog2_eq_homogSym2,
      completeHomog2_eq_homogSym2]
    ring
/-- General-rank Macdonald $c$-function specialization at $m = 2$ bridged to `sphericalCoeffGL2`
together with its removable-singularity limit across $b_1 \to b_0$. -/
theorem macdonaldGeneralM_two_and_wall_limit_sphericalCoeffGL2 {r : ℂ} (hr : 1 + r ^ 2 ≠ 0)
    {β : Fin 2 → ℂˣ} (hne : β 0 ≠ β 1) (k : ℕ) :
    MacdonaldSphericalFormula.macdonaldGeneralM 2 r β ![(k : ℤ), 0] =
        LocalBesselIdentity.sphericalCoeffGL2 r (β 0 : ℂ) (β 1 : ℂ) k ∧
      Filter.Tendsto
        (fun b₁ : ℂ => r ^ k / (1 + r ^ 2) *
          (MacdonaldSphericalFormula.harishChandraC2 (r ^ 2) (β 0 : ℂ) b₁ * (β 0 : ℂ) ^ k +
            MacdonaldSphericalFormula.harishChandraC2 (r ^ 2) b₁ (β 0 : ℂ) * b₁ ^ k))
        (nhdsWithin (β 0 : ℂ) {(β 0 : ℂ)}ᶜ)
        (nhds (LocalBesselIdentity.sphericalCoeffGL2 r (β 0 : ℂ) (β 0 : ℂ) k)) := by
  refine ⟨?_, ?_⟩
  · rw [MacdonaldSphericalFormula.macdonaldGeneralM_two_eq_macdonaldGL2 r hne k,
      macdonaldGL2_eq_sphericalCoeffGL2 hr]
  · rw [← macdonaldGL2_eq_sphericalCoeffGL2 hr (β 0 : ℂ) (β 0 : ℂ) k]
    exact MacdonaldSphericalFormula.tendsto_cFunction_sum_macdonaldGL2_wall r (β 0).ne_zero k
/-- Macdonald's $\mathrm{GL}_2$ spherical matrix coefficient at shell $k + 2$ expressed via
Casselman–Shalika normalized Whittaker values, paired with its Hecke eigenrelation. -/
theorem sphericalCoeffGL2_whittaker_and_hecke_bridge {r : ℂ} (hr : 1 + r ^ 2 ≠ 0)
    (β : Fin 2 → ℂˣ) (k : ℕ) :
    ((1 + r ^ 2) * LocalBesselIdentity.sphericalCoeffGL2 r (β 0 : ℂ) (β 1 : ℂ) (k + 2) =
      CasselmanShalikaWhittaker.sphericalWhittakerNorm r β ![(k + 2 : ℤ), 0] -
        r ^ 4 * CasselmanShalikaWhittaker.sphericalWhittakerNorm r β ![(k + 1 : ℤ), 1]) ∧
    (1 ≤ k →
      r * ((β 0 : ℂ) + (β 1 : ℂ)) *
          LocalBesselIdentity.sphericalCoeffGL2 r (β 0 : ℂ) (β 1 : ℂ) k =
        LocalBesselIdentity.sphericalCoeffGL2 r (β 0 : ℂ) (β 1 : ℂ) (k + 1) +
          r ^ 2 * ((β 0 : ℂ) * (β 1 : ℂ)) *
            LocalBesselIdentity.sphericalCoeffGL2 r (β 0 : ℂ) (β 1 : ℂ) (k - 1)) := by
  refine ⟨?_, fun hk => ?_⟩
  · have h1 : (![(k + 2 : ℤ), 0] : Fin 2 → ℤ) = ![(0 : ℤ) + ((k + 2 : ℕ) : ℤ), 0] :=
      funext (Fin.forall_fin_two.mpr ⟨by simp, rfl⟩)
    have h2 : (![(k + 1 : ℤ), 1] : Fin 2 → ℤ) = ![(1 : ℤ) + (k : ℤ), 1] :=
      funext (Fin.forall_fin_two.mpr ⟨add_comm (k : ℤ) 1, rfl⟩)
    rw [h1, h2, CasselmanShalikaWhittaker.sphericalWhittakerNorm_fin_two_add_nat,
      CasselmanShalikaWhittaker.sphericalWhittakerNorm_fin_two_add_nat,
      LocalBesselIdentity.sphericalCoeffGL2_add_two_eq_homogSym2,
      completeSymPoly_two_eq_completeHomog2, completeSymPoly_two_eq_completeHomog2,
      completeHomog2_eq_homogSym2, completeHomog2_eq_homogSym2]
    simp only [zpow_zero, zpow_one, Units.val_one, Units.val_mul, mul_one]
    field_simp [hr]
    ring
  · rw [← macdonaldGL2_eq_sphericalCoeffGL2 hr, ← macdonaldGL2_eq_sphericalCoeffGL2 hr,
      ← macdonaldGL2_eq_sphericalCoeffGL2 hr]
    exact MacdonaldSphericalFormula.macdonaldGL2_hecke_step hr (β 0 : ℂ) (β 1 : ℂ) hk
/-- Unconditional bilateral bridge equating `unramifiedSplitBesselIntegrand` and
`CauchySchurSummation.bilateralMacdonaldTerm` on $\mathbb{Z}$. -/
theorem unramifiedSplitBesselIntegrand_eq_bilateralMacdonaldTerm (r a b₀ b₁ : ℂ) (n : ℤ) :
    LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁ n =
      CauchySchurSummation.bilateralMacdonaldTerm
        (a * r) ((a * b₀ * b₁)⁻¹ * r) (r ^ 2) b₀ b₁ n := by
  cases n with
  | ofNat k =>
    change LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁ (k : ℤ) =
      CauchySchurSummation.bilateralMacdonaldTerm
        (a * r) ((a * b₀ * b₁)⁻¹ * r) (r ^ 2) b₀ b₁ (k : ℤ)
    rw [LocalBesselIdentity.unramifiedSplitBesselIntegrand_natCast,
      CauchySchurSummation.bilateralMacdonaldTerm_ofNat,
      sphericalCoeffGL2_eq_pow_mul_macdonaldKernel2, mul_pow]
    ring
  | negSucc k =>
    have hneg : Int.negSucc k = -((k : ℤ) + 1) := rfl
    rw [CauchySchurSummation.bilateralMacdonaldTerm_negSucc, hneg,
      LocalBesselIdentity.unramifiedSplitBesselIntegrand_neg_succ,
      sphericalCoeffGL2_eq_pow_mul_macdonaldKernel2, mul_pow]
    ring
/-- Bilateral orbital bridge equating `unramifiedSplitBesselIntegrand` with
$a^n \cdot \mathrm{macdonaldGL2Diag}(r, b_0, b_1, n)$ across $\mathbb{Z}$ when $1 + r^2 \ne 0$. -/
theorem unramifiedSplitBesselIntegrand_eq_zpow_mul_macdonaldGL2Diag {r : ℂ} (hr : 1 + r ^ 2 ≠ 0)
    (a b₀ b₁ : ℂ) (n : ℤ) :
    LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁ n =
      a ^ n * MacdonaldSphericalFormula.macdonaldGL2Diag r b₀ b₁ n := by
  cases n with
  | ofNat k =>
    change LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁ (k : ℤ) =
      a ^ (k : ℤ) * MacdonaldSphericalFormula.macdonaldGL2Diag r b₀ b₁ (k : ℤ)
    rw [LocalBesselIdentity.unramifiedSplitBesselIntegrand_natCast,
      MacdonaldSphericalFormula.macdonaldGL2Diag_natCast, zpow_natCast,
      macdonaldGL2_eq_sphericalCoeffGL2 hr]
  | negSucc k =>
    have hneg1 : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    have hneg2 : -((k + 1 : ℕ) : ℤ) = -((k : ℤ) + 1) := by
      push_cast
      ring
    rw [hneg1, MacdonaldSphericalFormula.macdonaldGL2Diag_neg_natCast,
      macdonaldGL2_eq_sphericalCoeffGL2 hr, hneg2,
      LocalBesselIdentity.unramifiedSplitBesselIntegrand_neg_succ, ← hneg2,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, ← mul_assoc,
      ← mul_pow, ← mul_inv, ← mul_assoc]

/-! ### 2. Cross-Pillar Satake Euler Factor, Asai Factorization, and $L$-Ratio Bridges -/

/-- Unramified quadratic étale $F_v$-algebra regime (`split` $\eta = 1$ vs `inert` $\eta = -1$). -/
inductive QuadraticUnramifiedType : Type | split | inert deriving DecidableEq, Repr
instance instInhabitedQuadraticUnramifiedType : Inhabited QuadraticUnramifiedType := ⟨.split⟩
instance instFintypeQuadraticUnramifiedType : Fintype QuadraticUnramifiedType where
  elems := {.split, .inert}
  complete := fun | .split => by simp | .inert => by simp
/-- Unramified local quadratic character value $\eta_{E/F}(\varpi_v) \in \{+1, -1\}$. -/
def QuadraticUnramifiedType.sign : QuadraticUnramifiedType → ℂ | .split => 1 | .inert => -1
@[simp] theorem QuadraticUnramifiedType.sign_split : QuadraticUnramifiedType.split.sign = 1 := rfl
@[simp] theorem QuadraticUnramifiedType.sign_inert : QuadraticUnramifiedType.inert.sign = -1 := rfl
/-- Dichotomy $\eta_\tau \in \{1, -1\}$, unit norm $\|\eta_\tau\| = 1$, and $\eta_\tau^2 = 1$. -/
theorem QuadraticUnramifiedType.sign_properties :
    ∀ τ : QuadraticUnramifiedType, (τ.sign = 1 ∨ τ.sign = -1) ∧ ‖τ.sign‖ = 1 ∧ τ.sign ^ 2 = 1
  | .split => by simp | .inert => by simp
/-- Unified local Gross–Motive group Euler factor $\Delta_{U_N}(q, \eta_\tau)$ at $q = r^{-2}$. -/
noncomputable def localUnitaryDelta (τ : QuadraticUnramifiedType) (qHalfInv : ℂ) (N : ℕ) : ℂ :=
  SatakeEulerFactor.unitaryGroupDelta (qHalfInv⁻¹ ^ 2) τ.sign N
/-- Unified rank-$m$ unramified local adjoint Euler factor $L(1, \pi, \mathrm{Ad}_{U_m})$. -/
noncomputable def localAdjointLFactor (τ : QuadraticUnramifiedType) (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) : ℂ :=
  match τ with
  | .split => SatakeEulerFactor.splitAdjointOne (qHalfInv ^ 2) α
  | .inert => SatakeEulerFactor.inertAdjointOne (qHalfInv ^ 2) α
@[simp] theorem localAdjointLFactor_split (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) :
    localAdjointLFactor .split qHalfInv α =
      SatakeEulerFactor.splitAdjointOne (qHalfInv ^ 2) α := rfl
@[simp] theorem localAdjointLFactor_inert (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) :
    localAdjointLFactor .inert qHalfInv α =
      SatakeEulerFactor.inertAdjointOne (qHalfInv ^ 2) α := rfl
/-- Unified central base-change Rankin–Selberg Euler factor $L(1/2, \mathrm{BC}(\pi_1) \times
\mathrm{BC}(\pi_2))$ across split and inert unitary groups. -/
noncomputable def localRankinSelbergHalfLFactor (τ : QuadraticUnramifiedType) (qHalfInv : ℂ)
    {m n : ℕ} (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams n) : ℂ :=
  match τ with
  | .split => SatakeEulerFactor.splitRankinSelbergHalf qHalfInv α β
  | .inert => SatakeEulerFactor.inertRankinSelbergHalf (qHalfInv ^ 2) α β
@[simp] theorem localRankinSelbergHalfLFactor_split (qHalfInv : ℂ) {m n : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams n) :
    localRankinSelbergHalfLFactor .split qHalfInv α β =
      SatakeEulerFactor.splitRankinSelbergHalf qHalfInv α β := rfl
@[simp] theorem localRankinSelbergHalfLFactor_inert (qHalfInv : ℂ) {m n : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams n) :
    localRankinSelbergHalfLFactor .inert qHalfInv α β =
      SatakeEulerFactor.inertRankinSelbergHalf (qHalfInv ^ 2) α β := rfl
/-- Unified unramified local Gan–Gross–Prasad $L$-value ratio on $U_m(E/F) \times U_{m+1}(E/F)$. -/
noncomputable def localGGPLRatio (τ : QuadraticUnramifiedType) (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1)) : ℂ :=
  localUnitaryDelta τ qHalfInv (m + 1) * localRankinSelbergHalfLFactor τ qHalfInv α β /
    (localAdjointLFactor τ qHalfInv α * localAdjointLFactor τ qHalfInv β)
@[simp] theorem localGGPLRatio_split (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1)) :
    localGGPLRatio .split qHalfInv α β = SatakeEulerFactor.splitGGPLRatio qHalfInv α β := rfl
@[simp] theorem localGGPLRatio_inert (qHalfInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1)) :
    localGGPLRatio .inert qHalfInv α β = SatakeEulerFactor.inertGGPLRatio (qHalfInv ^ 2) α β := by
  unfold localGGPLRatio localUnitaryDelta
  rw [localRankinSelbergHalfLFactor_inert, localAdjointLFactor_inert, localAdjointLFactor_inert,
    QuadraticUnramifiedType.sign_inert, inv_pow]
  rfl
/-- Weyl $\mathrm{Sym}_m \times \mathrm{Sym}_{m+1}$ permutation symmetry and contragredient duality
of `localAdjointLFactor`, `localRankinSelbergHalfLFactor`, and `localGGPLRatio`. -/
theorem localGGPLRatio_weyl_and_dual_symmetries (τ : QuadraticUnramifiedType) (qHalfInv : ℂ)
    {m : ℕ} (w₁ : Equiv.Perm (Fin m)) (w₂ : Equiv.Perm (Fin (m + 1)))
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1)) :
    localAdjointLFactor τ qHalfInv (SatakeEulerFactor.permuteSatake w₁ α) =
        localAdjointLFactor τ qHalfInv α ∧
      localRankinSelbergHalfLFactor τ qHalfInv (SatakeEulerFactor.permuteSatake w₁ α)
          (SatakeEulerFactor.permuteSatake w₂ β) =
        localRankinSelbergHalfLFactor τ qHalfInv α β ∧
      localGGPLRatio τ qHalfInv (SatakeEulerFactor.permuteSatake w₁ α)
          (SatakeEulerFactor.permuteSatake w₂ β) =
        localGGPLRatio τ qHalfInv α β ∧
      ((τ = .inert →
          SatakeEulerFactor.IsRevSelfDualSatake α ∧ SatakeEulerFactor.IsRevSelfDualSatake β) →
        localGGPLRatio τ qHalfInv (SatakeEulerFactor.dualSatake α)
            (SatakeEulerFactor.dualSatake β) = localGGPLRatio τ qHalfInv α β) := by
  cases τ with
  | split => exact ⟨by simp, by simp, by simp, fun _ => by simp⟩
  | inert =>
    refine ⟨?_, ?_, by simp, fun hrev => ?_⟩
    · rw [localAdjointLFactor_inert, localAdjointLFactor_inert]
      change (SatakeEulerFactor.inertAdjointOneInv (qHalfInv ^ 2)
        (SatakeEulerFactor.permuteSatake w₁ α))⁻¹ = _
      rw [SatakeEulerFactor.inertAdjointOneInv_permuteSatake]
      rfl
    · rw [localRankinSelbergHalfLFactor_inert, localRankinSelbergHalfLFactor_inert]
      change (SatakeEulerFactor.inertRankinSelbergHalfInv (qHalfInv ^ 2)
        (SatakeEulerFactor.permuteSatake w₁ α) (SatakeEulerFactor.permuteSatake w₂ β))⁻¹ = _
      rw [SatakeEulerFactor.inertRankinSelbergHalfInv_permuteSatake]
      rfl
    · obtain ⟨hα, hβ⟩ := hrev rfl
      rw [localGGPLRatio_inert, localGGPLRatio_inert, ← hα.permuteSatake_revPerm,
        ← hβ.permuteSatake_revPerm, SatakeEulerFactor.inertGGPLRatio_permuteSatake]
/-- Bridges equating `unitaryGroupDelta` with `deltaGL` (all $N$) and `deltaU2` ($N = 2$). -/
theorem unitaryGroupDelta_split_and_two_bridges (q qInv : ℂ) (N : ℕ) (τ : QuadraticUnramifiedType) :
    SatakeEulerFactor.unitaryGroupDelta qInv⁻¹ 1 N = LocalBesselIdentity.deltaGL qInv N ∧
      SatakeEulerFactor.unitaryGroupDelta q τ.sign 2 = LocalBesselIdentity.deltaU2 q τ.sign := by
  refine ⟨?_, ?_⟩
  · change (SatakeEulerFactor.unitaryGroupDeltaInv qInv⁻¹ 1 N)⁻¹ =
      (∏ j ∈ Finset.range N, (1 - qInv ^ (j + 1)))⁻¹
    rw [SatakeEulerFactor.unitaryGroupDeltaInv_eq_prod_range, inv_inv]
    simp only [one_pow, one_mul]
  · change (SatakeEulerFactor.unitaryGroupDeltaInv q τ.sign 2)⁻¹ = _
    rw [SatakeEulerFactor.unitaryGroupDeltaInv_two, (τ.sign_properties).2.2, one_mul, ← inv_pow]
    rfl
/-- All-rank bridge equating `splitAdjointOne` and `localLAdGLm`, paired with Asai factorization. -/
theorem splitAdjointOne_eq_localLAdGLm_and_asai (qInv : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) :
    SatakeEulerFactor.splitAdjointOne qInv α =
        LocalBesselIdentity.localLAdGLm qInv (fun i => (α i : ℂ)) ∧
      (SatakeEulerFactor.IsRevSelfDualSatake α →
        LocalBesselIdentity.localLAdGLm (qInv ^ 2) (fun i => (α i : ℂ)) =
          (SatakeEulerFactor.asaiPlusInv qInv α * SatakeEulerFactor.asaiMinusInv qInv α)⁻¹) := by
  have heq : ∀ z : ℂ, SatakeEulerFactor.splitAdjointOne z α =
      LocalBesselIdentity.localLAdGLm z (fun i => (α i : ℂ)) := fun z => by
    change (∏ i : Fin m, ∏ j : Fin m, (1 - (α i : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * z))⁻¹ =
      (∏ p : Fin m × Fin m, (1 - z * (α p.1 : ℂ) * (α p.2 : ℂ)⁻¹))⁻¹
    rw [Fintype.prod_prod_type]
    refine congrArg Inv.inv (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
    rw [Units.val_inv_eq_inv_val]
    ring
  refine ⟨heq qInv, fun hA => ?_⟩
  rw [← heq (qInv ^ 2)]
  change (SatakeEulerFactor.splitAdjointOneInv (qInv ^ 2) α)⁻¹ = _
  rw [SatakeEulerFactor.asaiPlus_mul_asaiMinus_eq_splitAdjoint qInv hA]
/-- Low-rank and $\mathfrak{gl}_2 = \mathfrak{z} \oplus \mathfrak{pgl}_2$ split adjoint bridges
uniting `localAdjointLFactor .split`, `localLAdGL1` / `localLAdGL2`, and `localAdjointPGL2`. -/
theorem localAdjointLFactor_split_lowRank_bridges (r : ℂ)
    (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2) :
    localAdjointLFactor .split r α = LocalBesselIdentity.localLAdGL1 r ∧
      localAdjointLFactor .split r β = LocalBesselIdentity.localLAdGL2 r (β 0 : ℂ) (β 1 : ℂ) ∧
      LocalBesselIdentity.localLAdGL2 r (β 0 : ℂ) (β 1 : ℂ) =
        LocalBesselIdentity.localLAdGL1 r *
          CauchySchurSummation.localAdjointPGL2 (r ^ 2) (β 0 : ℂ) (β 1 : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [localAdjointLFactor_split, (splitAdjointOne_eq_localLAdGLm_and_asai (r ^ 2) α).1]
    change (∏ p : Fin 1 × Fin 1, (1 - r ^ 2 * (α p.1 : ℂ) * (α p.2 : ℂ)⁻¹))⁻¹ = (1 - r ^ 2)⁻¹
    rw [Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_one, mul_assoc,
      mul_inv_cancel₀ (α 0).ne_zero, mul_one]
  · rw [localAdjointLFactor_split, (splitAdjointOne_eq_localLAdGLm_and_asai (r ^ 2) β).1]
    change (∏ p : Fin 2 × Fin 2, (1 - r ^ 2 * (β p.1 : ℂ) * (β p.2 : ℂ)⁻¹))⁻¹ =
      ((1 - r ^ 2) ^ 2 * (1 - ((β 0 : ℂ) / (β 1 : ℂ)) * r ^ 2) *
        (1 - ((β 1 : ℂ) / (β 0 : ℂ)) * r ^ 2))⁻¹
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      show 1 - r ^ 2 * (β 0 : ℂ) * (β 0 : ℂ)⁻¹ = 1 - r ^ 2 by
        rw [mul_assoc, mul_inv_cancel₀ (β 0).ne_zero, mul_one],
      show 1 - r ^ 2 * (β 1 : ℂ) * (β 1 : ℂ)⁻¹ = 1 - r ^ 2 by
        rw [mul_assoc, mul_inv_cancel₀ (β 1).ne_zero, mul_one],
      div_eq_mul_inv, div_eq_mul_inv]
    exact congrArg Inv.inv (by ring)
  · change ((1 - r ^ 2) ^ 2 * (1 - ((β 0 : ℂ) / (β 1 : ℂ)) * r ^ 2) *
        (1 - ((β 1 : ℂ) / (β 0 : ℂ)) * r ^ 2))⁻¹ =
      (1 - r ^ 2)⁻¹ * ((1 - r ^ 2) * (1 - r ^ 2 * (β 0 : ℂ) * (β 1 : ℂ)⁻¹) *
        (1 - r ^ 2 * (β 1 : ℂ) * (β 0 : ℂ)⁻¹))⁻¹
    rw [← mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    exact congrArg Inv.inv (by ring)
/-- All-rank split Rankin–Selberg and GGP $L$-ratio bridges equating `SatakeEulerFactor` and
`LocalBesselIdentity` formulations. -/
theorem satake_splitGGPLRatio_eq_generalSplitGGPLRatio (r : ℂ) {m : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1)) :
    SatakeEulerFactor.splitRankinSelbergHalf r α β =
        LocalBesselIdentity.localLSplitGGPGeneral r (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) ∧
      SatakeEulerFactor.splitGGPLRatio r α β =
        LocalBesselIdentity.generalSplitGGPLRatio r (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) := by
  have hrs : SatakeEulerFactor.splitRankinSelbergHalf r α β =
      LocalBesselIdentity.localLSplitGGPGeneral r (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) := by
    change (∏ i : Fin m, ∏ j : Fin (m + 1), (1 - (α i : ℂ) * (β j : ℂ) * r) *
        (1 - (((α i)⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * r))⁻¹ =
      (∏ p : Fin m × Fin (m + 1), (1 - r * (α p.1 : ℂ) * (β p.2 : ℂ)))⁻¹ *
        (∏ p : Fin m × Fin (m + 1), (1 - r * (α p.1 : ℂ)⁻¹ * (β p.2 : ℂ)⁻¹))⁻¹
    rw [← mul_inv, ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
    refine congrArg Inv.inv (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    ring
  refine ⟨hrs, ?_⟩
  change SatakeEulerFactor.unitaryGroupDelta (r⁻¹ ^ 2) 1 (m + 1) *
      SatakeEulerFactor.splitRankinSelbergHalf r α β /
      (SatakeEulerFactor.splitAdjointOne (r ^ 2) α *
        SatakeEulerFactor.splitAdjointOne (r ^ 2) β) = _
  rw [inv_pow, (unitaryGroupDelta_split_and_two_bridges 1 (r ^ 2) (m + 1) .split).1, hrs,
    (splitAdjointOne_eq_localLAdGLm_and_asai (r ^ 2) α).1,
    (splitAdjointOne_eq_localLAdGLm_and_asai (r ^ 2) β).1]
  rfl
/-- Rank-$1$ split GGP $L$-ratio bridge equating `SatakeEulerFactor.splitGGPLRatio`,
`LocalBesselIdentity.splitGGPLRatio`, and the `CauchySchurSummation` $\mathrm{PGL}_2$ quotient. -/
theorem satake_splitGGPLRatio_one_two_eq_local (r : ℂ)
    (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2) :
    SatakeEulerFactor.splitGGPLRatio r α β =
        LocalBesselIdentity.splitGGPLRatio r (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) ∧
      (1 - r ^ 2 ≠ 0 → 1 + r ^ 2 ≠ 0 →
        CauchySchurSummation.localAdjointPGL2 (r ^ 2) (β 0 : ℂ) (β 1 : ℂ) ≠ 0 →
        SatakeEulerFactor.splitGGPLRatio r α β =
          CauchySchurSummation.localZetaRatioGL2 (r ^ 2) *
            CauchySchurSummation.localRankinSelbergGL12 r (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) /
            CauchySchurSummation.localAdjointPGL2 (r ^ 2) (β 0 : ℂ) (β 1 : ℂ)) := by
  have h1 : (fun i : Fin 1 => (α i : ℂ)) = ![(α 0 : ℂ)] := funext (Fin.forall_fin_one.mpr rfl)
  have h2 : (fun j : Fin 2 => (β j : ℂ)) = ![(β 0 : ℂ), (β 1 : ℂ)] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hmain : SatakeEulerFactor.splitGGPLRatio r α β =
      LocalBesselIdentity.splitGGPLRatio r (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) := by
    rw [(satake_splitGGPLRatio_eq_generalSplitGGPLRatio r α β).2, h1, h2,
      LocalBesselIdentity.generalSplitGGPLRatio_one_eq_splitGGPLRatio r
        (α 0).ne_zero (β 0).ne_zero (β 1).ne_zero]
  refine ⟨hmain, fun hr_sub hr_add hadj => ?_⟩
  rw [hmain]
  change (LocalBesselIdentity.deltaU2 (r ^ (-2 : ℤ)) 1 *
      LocalBesselIdentity.localLSplitGGP r (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ)) /
      (LocalBesselIdentity.localLAdGL1 r * LocalBesselIdentity.localLAdGL2 r (β 0 : ℂ) (β 1 : ℂ)) =
    (1 + r ^ 2)⁻¹ * LocalBesselIdentity.localLSplitGGP r (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) /
      CauchySchurSummation.localAdjointPGL2 (r ^ 2) (β 0 : ℂ) (β 1 : ℂ)
  rw [LocalBesselIdentity.deltaU2_zpow_neg_two_one,
    (localAdjointLFactor_split_lowRank_bridges r α β).2.2]
  change (((1 - r ^ 2) * (1 - r ^ 4))⁻¹ *
      LocalBesselIdentity.localLSplitGGP r (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ)) /
      ((1 - r ^ 2)⁻¹ * ((1 - r ^ 2)⁻¹ *
        CauchySchurSummation.localAdjointPGL2 (r ^ 2) (β 0 : ℂ) (β 1 : ℂ))) = _
  rw [show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring]
  field_simp [hr_sub, hr_add, hadj]
/-- Inert $U_1(E/F) \times U_2(E/F)$ Euler-factor, $4 \times 4$ twisted Frobenius eigenvalue
polynomial, and GGP $L$-ratio bridges across `SatakeEulerFactor` and `LocalBesselIdentity`. -/
theorem inert_u1_u2_euler_and_ggpLRatio_bridges (q : ℂ) (b : ℂˣ) :
    SatakeEulerFactor.inertAdjointOne q⁻¹ SatakeEulerFactor.inertU1BCSatake =
        LocalBesselIdentity.localLAdInertU1 q ∧
      SatakeEulerFactor.inertAdjointOne q⁻¹ (SatakeEulerFactor.inertU2BCSatake b) =
        LocalBesselIdentity.localLAdInertU2 q (b : ℂ) ∧
      SatakeEulerFactor.inertAdjointOneInv q⁻¹ (SatakeEulerFactor.inertU2BCSatake b) =
        (1 - q⁻¹ * (-1)) * (1 - q⁻¹ * 1) * (1 - q⁻¹ * (b : ℂ)) * (1 - q⁻¹ * (b : ℂ)⁻¹) ∧
      SatakeEulerFactor.inertGGPLRatio q⁻¹ SatakeEulerFactor.inertU1BCSatake
          (SatakeEulerFactor.inertU2BCSatake b) = LocalBesselIdentity.inertGGPLRatio q (b : ℂ) := by
  have had1 : SatakeEulerFactor.inertAdjointOne q⁻¹ SatakeEulerFactor.inertU1BCSatake =
      LocalBesselIdentity.localLAdInertU1 q := by
    change (SatakeEulerFactor.inertAdjointOneInv q⁻¹ SatakeEulerFactor.inertU1BCSatake)⁻¹ = _
    rw [SatakeEulerFactor.inertAdjointOneInv_u1]
    rfl
  have hinv2 : SatakeEulerFactor.inertAdjointOneInv q⁻¹ (SatakeEulerFactor.inertU2BCSatake b) =
      (1 + q⁻¹) * (1 - q⁻¹) * (1 - (b : ℂ) * q⁻¹) * (1 - (b : ℂ)⁻¹ * q⁻¹) := by
    rw [SatakeEulerFactor.inertAdjointOneInv_u2, Units.val_inv_eq_inv_val]
  have had2 : SatakeEulerFactor.inertAdjointOne q⁻¹ (SatakeEulerFactor.inertU2BCSatake b) =
      LocalBesselIdentity.localLAdInertU2 q (b : ℂ) := congrArg Inv.inv hinv2
  have hrs : SatakeEulerFactor.inertRankinSelbergHalf q⁻¹ SatakeEulerFactor.inertU1BCSatake
      (SatakeEulerFactor.inertU2BCSatake b) = LocalBesselIdentity.localLInertGGP q (b : ℂ) := by
    change (SatakeEulerFactor.inertRankinSelbergHalfInv q⁻¹ SatakeEulerFactor.inertU1BCSatake
      (SatakeEulerFactor.inertU2BCSatake b))⁻¹ = _
    rw [SatakeEulerFactor.inertRankinSelbergHalfInv_u1_u2, Units.val_inv_eq_inv_val]
    rfl
  have hdel : SatakeEulerFactor.unitaryGroupDelta (q⁻¹)⁻¹ (-1) 2 =
      LocalBesselIdentity.deltaU2 q (-1) := by
    rw [inv_inv]
    exact (unitaryGroupDelta_split_and_two_bridges q q 2 .inert).2
  refine ⟨had1, had2, hinv2.trans (LocalBesselIdentity.inertU2AdjointFrob_eulerPoly q (b : ℂ)).symm,
    ?_⟩
  change SatakeEulerFactor.unitaryGroupDelta (q⁻¹)⁻¹ (-1) 2 *
      SatakeEulerFactor.inertRankinSelbergHalf q⁻¹ SatakeEulerFactor.inertU1BCSatake
        (SatakeEulerFactor.inertU2BCSatake b) /
      (SatakeEulerFactor.inertAdjointOne q⁻¹ SatakeEulerFactor.inertU1BCSatake *
        SatakeEulerFactor.inertAdjointOne q⁻¹ (SatakeEulerFactor.inertU2BCSatake b)) = _
  rw [hdel, hrs, had1, had2]
  rfl
/-- All-rank Casselman–Shalika unipotent prefactor and Rankin–Selberg Euler-factor bridges across
`CasselmanShalikaWhittaker`, `LocalBesselIdentity`, and `CauchySchurSummation`. -/
theorem casselmanShalika_and_rankinSelberg_bridges (qInv z t : ℂ) {m n : ℕ}
    (α : SatakeEulerFactor.SatakeParams m) (γ : Fin n → ℂ) (u v : Fin 2 → ℂ) :
    CasselmanShalikaWhittaker.casselmanShalikaFactor qInv α =
        LocalBesselIdentity.casselmanShalikaAtOne qInv (fun i => (α i : ℂ)) ∧
      CasselmanShalikaWhittaker.localEulerFactorGL z γ =
        CauchySchurSummation.localEulerFactorGL1n z γ ∧
      CasselmanShalikaWhittaker.rankinSelbergEulerGL2 t u v =
        CauchySchurSummation.localRankinSelbergGL2 t (u 0) (u 1) (v 0) (v 1) := by
  refine ⟨?_, rfl, CasselmanShalikaWhittaker.rankinSelbergEulerGL2_eq_inv_prod t u v⟩
  change (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ))) =
    ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      (1 - qInv * (α p.1 : ℂ) * (α p.2 : ℂ)⁻¹)
  let g : Fin m × Fin m → ℂ := fun p => 1 - qInv * (α p.1 : ℂ) * (α p.2 : ℂ)⁻¹
  have hcurried : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (1 - qInv * (α i : ℂ) * ((α j)⁻¹ : ℂ))) =
      ∏ p ∈ Finset.univ.sigma (fun i : Fin m => Finset.Ioi i), g ⟨p.1, p.2⟩ := by
    rw [Finset.prod_sigma]
  rw [hcurried]
  refine Finset.prod_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · exact fun _ _ _ _ heq => Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hq⟩, rfl⟩

/-! ### 3. Unified Split-and-Inert Unramified Local GGP Spherical Bessel Identity -/

/-- Rank-$2$ reversal-self-dual characterization: `IsRevSelfDualSatake B` holds iff
$B = \mathrm{inertU2BCSatake}(B_0) = (B_0, B_0^{-1})$. -/
theorem isRevSelfDualSatake_fin_two_iff_eq_inertU2BCSatake (B : SatakeEulerFactor.SatakeParams 2) :
    SatakeEulerFactor.IsRevSelfDualSatake B ↔ B = SatakeEulerFactor.inertU2BCSatake (B 0) := by
  rw [SatakeEulerFactor.isRevSelfDualSatake_iff]
  exact ⟨fun h => funext (Fin.forall_fin_two.mpr ⟨rfl, h 0⟩),
    fun h => h ▸ SatakeEulerFactor.isRevSelfDualSatake_inertU2BCSatake (B 0)⟩
/-- Unified rank-$1$ unramified local spherical Bessel matrix-coefficient period on
$U_1(E/F) \times U_2(E/F)$ across `split` ($\eta = +1$) and `inert` ($\eta = -1$). -/
noncomputable def unramifiedRankOneBesselPeriod (τ : QuadraticUnramifiedType) (q : ℝ)
    (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2) (volH : ℂ) : ℂ :=
  match τ with
  | .split => LocalBesselIdentity.splitBesselPeriod ((Real.sqrt q : ℂ)⁻¹)
      (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) volH
  | .inert => LocalBesselIdentity.inertBesselPeriod volH
@[simp] theorem unramifiedRankOneBesselPeriod_split (q : ℝ)
    (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2) (volH : ℂ) :
    unramifiedRankOneBesselPeriod .split q α β volH =
      LocalBesselIdentity.splitBesselPeriod ((Real.sqrt q : ℂ)⁻¹)
        (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) volH := rfl
@[simp] theorem unramifiedRankOneBesselPeriod_inert (q : ℝ)
    (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2) (volH : ℂ) :
    unramifiedRankOneBesselPeriod .inert q α β volH = LocalBesselIdentity.inertBesselPeriod volH :=
  rfl
/-- $L$-ratio-normalized rank-$1$ local spherical Bessel period (Liu 2016, Definition 1.5). -/
noncomputable def normalizedRankOneBesselPeriod (τ : QuadraticUnramifiedType) (q : ℝ)
    (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2) (volH : ℂ) : ℂ :=
  unramifiedRankOneBesselPeriod τ q α β volH / localGGPLRatio τ ((Real.sqrt q : ℂ)⁻¹) α β
private lemma inv_sqrt_sq_of_nonneg {q : ℝ} (hq : 0 ≤ q) :
    ((Real.sqrt q : ℂ)⁻¹) ^ 2 = (q : ℂ)⁻¹ := by
  rw [inv_pow]
  exact congrArg Inv.inv (by exact_mod_cast Real.sq_sqrt hq)
private lemma qHalfInv_real_bounds_of_one_lt {q : ℝ} (hq : 1 < q) :
    0 < (Real.sqrt q)⁻¹ ∧ (Real.sqrt q)⁻¹ < 1 ∧ 0 < q⁻¹ ∧ q⁻¹ < 1 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hs1 : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hq
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr hq0), inv_lt_one_of_one_lt₀ hs1,
    inv_pos.mpr hq0, inv_lt_one_of_one_lt₀ hq⟩
/-- Orbital and Bochner integral realizations of `unramifiedRankOneBesselPeriod` via
`MacdonaldSphericalFormula.macdonaldGL2Diag` (split) and $\int_{H(F)} \chi \Phi \, d\mu$ (inert). -/
theorem unramifiedRankOneBesselPeriod_orbital_and_bochner_bridges {H : Type*} [MeasurableSpace H]
    (μ : MeasureTheory.Measure H) (χ Φ : H → ℂ) (hχ : ∀ h, χ h = 1) (hΦ : ∀ h, Φ h = 1)
    (q : ℝ) (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2)
    (volH : ℂ) :
    unramifiedRankOneBesselPeriod .split q α β volH =
        volH * ∑' n : ℤ, (α 0 : ℂ) ^ n *
          MacdonaldSphericalFormula.macdonaldGL2Diag ((Real.sqrt q : ℂ)⁻¹) (β 0 : ℂ) (β 1 : ℂ) n ∧
      ∫ h : H, χ h * Φ h ∂μ =
        unramifiedRankOneBesselPeriod .inert q α β ((μ.real Set.univ : ℝ) : ℂ) := by
  have hr : 1 + ((Real.sqrt q : ℂ)⁻¹) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_inv]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (Real.sqrt q)⁻¹ ^ 2).ne'
  refine ⟨?_, ?_⟩
  · rw [unramifiedRankOneBesselPeriod_split]
    change volH * (∑' n : ℤ, LocalBesselIdentity.unramifiedSplitBesselIntegrand
      ((Real.sqrt q : ℂ)⁻¹) (α 0 : ℂ) (β 0 : ℂ) (β 1 : ℂ) n) = _
    exact congrArg (volH * ·)
      (tsum_congr (unramifiedSplitBesselIntegrand_eq_zpow_mul_macdonaldGL2Diag hr _ _ _))
  · rw [LocalBesselIdentity.integral_inertSphericalBessel_eq_vol μ χ Φ hχ hΦ,
      unramifiedRankOneBesselPeriod_inert]
    rfl
/-- **Analytic-Continuation Strip Unified Rank-$1$ Local GGP Bessel Identity**: evaluates
`unramifiedRankOneBesselPeriod` and `normalizedRankOneBesselPeriod` across the open Jacquet–Shalika
strip (split) and the Arthur-pole-free locus $b \notin \{q, q^{-1}\}$ (inert). -/
theorem unified_rankOne_localBessel_analytic_strip (τ : QuadraticUnramifiedType) {q : ℝ}
    (hq : 1 < q) (α : SatakeEulerFactor.SatakeParams 1) (β : SatakeEulerFactor.SatakeParams 2)
    (hsplit : τ = .split →
      ‖(α 0 : ℂ) * ((Real.sqrt q : ℂ)⁻¹) * (β 0 : ℂ)‖ < 1 ∧
        ‖(α 0 : ℂ) * ((Real.sqrt q : ℂ)⁻¹) * (β 1 : ℂ)‖ < 1 ∧
        ‖((Real.sqrt q : ℂ)⁻¹) / ((α 0 : ℂ) * (β 0 : ℂ))‖ < 1 ∧
        ‖((Real.sqrt q : ℂ)⁻¹) / ((α 0 : ℂ) * (β 1 : ℂ))‖ < 1)
    (hinert : τ = .inert → α 0 = 1 ∧ SatakeEulerFactor.IsRevSelfDualSatake β ∧
      (β 0 : ℂ) ≠ (q : ℂ) ∧ (β 0 : ℂ) ≠ (q : ℂ)⁻¹) (volH : ℂ) :
    let r : ℂ := (Real.sqrt q : ℂ)⁻¹
    localGGPLRatio τ r α β ≠ 0 ∧
      unramifiedRankOneBesselPeriod τ q α β volH = volH * localGGPLRatio τ r α β ∧
      normalizedRankOneBesselPeriod τ q α β volH = volH := by
  intro r
  cases τ with
  | split =>
    obtain ⟨h1, h2, h3, h4⟩ := hsplit rfl
    have hL_eq := (satake_splitGGPLRatio_one_two_eq_local r α β).1
    have hL_ne : localGGPLRatio .split r α β ≠ 0 := by
      rw [localGGPLRatio_split, hL_eq]
      exact LocalBesselIdentity.splitGGPLRatio_ne_zero (α 0).ne_zero (β 0).ne_zero (β 1).ne_zero
        h1 h2 h3 h4
    have hper : unramifiedRankOneBesselPeriod .split q α β volH =
        volH * localGGPLRatio .split r α β := by
      rw [unramifiedRankOneBesselPeriod_split, localGGPLRatio_split, hL_eq]
      exact LocalBesselIdentity.splitBesselPeriod_eq_vol_mul_ggpLRatio volH
        (α 0).ne_zero (β 0).ne_zero (β 1).ne_zero h1 h2 h3 h4
    refine ⟨hL_ne, hper, ?_⟩
    unfold normalizedRankOneBesselPeriod
    rw [hper, mul_div_cancel_right₀ volH hL_ne]
  | inert =>
    obtain ⟨hα0, hrev2, hne_q, hne_qinv⟩ := hinert rfl
    have hs1 : α = SatakeEulerFactor.inertU1BCSatake := funext (Fin.forall_fin_one.mpr hα0)
    have hs2 : β = SatakeEulerFactor.inertU2BCSatake (β 0) :=
      (isRevSelfDualSatake_fin_two_iff_eq_inertU2BCSatake β).mp hrev2
    have hL_one : localGGPLRatio .inert r α β = 1 := by
      rw [localGGPLRatio_inert, inv_sqrt_sq_of_nonneg (le_of_lt (lt_trans zero_lt_one hq)),
        hs1, hs2]
      exact SatakeEulerFactor.inertGGPLRatio_u1_u2_of_one_lt hq hne_q hne_qinv
    have hL_ne : localGGPLRatio .inert r α β ≠ 0 := hL_one ▸ one_ne_zero
    have hper : unramifiedRankOneBesselPeriod .inert q α β volH =
        volH * localGGPLRatio .inert r α β := by
      rw [unramifiedRankOneBesselPeriod_inert, hL_one, mul_one]
      rfl
    refine ⟨hL_ne, hper, ?_⟩
    unfold normalizedRankOneBesselPeriod
    rw [hper, mul_div_cancel_right₀ volH hL_ne]
/-- **Unified Unramified Split-and-Inert Local GGP Spherical Bessel Identity** (Y. Liu 2016,
Theorem 2.10, and R. N. Harris 2014, Theorem 2.12): for $q > 1$ and tempered Satake parameters
$(\alpha, \beta)$ (with $\alpha_0 = 1$ and reversal-self-dual $\beta$ when $\tau = \mathrm{inert}$),
the normalized spherical Bessel period equals $\mathrm{vol}(H(\mathcal{O}_F))$ ($= 1$ at unit Haar
volume) across both split ($\eta = +1$) and inert ($\eta = -1$) regimes with zero fudge factors. -/
theorem unified_rankOne_localBessel_identity (τ : QuadraticUnramifiedType) {q : ℝ} (hq : 1 < q)
    {α : SatakeEulerFactor.SatakeParams 1} {β : SatakeEulerFactor.SatakeParams 2}
    (hα : SatakeEulerFactor.IsTemperedSatake α) (hβ : SatakeEulerFactor.IsTemperedSatake β)
    (hinert : τ = .inert → α 0 = 1 ∧ SatakeEulerFactor.IsRevSelfDualSatake β) (volH : ℂ) :
    let r : ℂ := (Real.sqrt q : ℂ)⁻¹
    localGGPLRatio τ r α β ≠ 0 ∧
      unramifiedRankOneBesselPeriod τ q α β volH = volH * localGGPLRatio τ r α β ∧
      normalizedRankOneBesselPeriod τ q α β volH = volH ∧
      normalizedRankOneBesselPeriod τ q α β 1 = 1 := by
  obtain ⟨hqh0, hqh1, hqi0, hqi1⟩ := qHalfInv_real_bounds_of_one_lt hq
  have hr_lt : ‖(Real.sqrt q : ℂ)⁻¹‖ < 1 := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg hqh0.le]
    exact hqh1
  have hsp : τ = .split →
      ‖(α 0 : ℂ) * ((Real.sqrt q : ℂ)⁻¹) * (β 0 : ℂ)‖ < 1 ∧
        ‖(α 0 : ℂ) * ((Real.sqrt q : ℂ)⁻¹) * (β 1 : ℂ)‖ < 1 ∧
        ‖((Real.sqrt q : ℂ)⁻¹) / ((α 0 : ℂ) * (β 0 : ℂ))‖ < 1 ∧
        ‖((Real.sqrt q : ℂ)⁻¹) / ((α 0 : ℂ) * (β 1 : ℂ))‖ < 1 := fun _ =>
    ⟨by rwa [norm_mul, norm_mul, hα 0, hβ 0, one_mul, mul_one],
      by rwa [norm_mul, norm_mul, hα 0, hβ 1, one_mul, mul_one],
      by rwa [norm_div, norm_mul, hα 0, hβ 0, one_mul, div_one],
      by rwa [norm_div, norm_mul, hα 0, hβ 1, one_mul, div_one]⟩
  have hin : τ = .inert → α 0 = 1 ∧ SatakeEulerFactor.IsRevSelfDualSatake β ∧
      (β 0 : ℂ) ≠ (q : ℂ) ∧ (β 0 : ℂ) ≠ (q : ℂ)⁻¹ := fun hτ => by
    obtain ⟨h1, h2⟩ := hinert hτ
    refine ⟨h1, h2, fun h => ?_, fun h => ?_⟩
    · have hn : ‖(β 0 : ℂ)‖ = q := by
        rw [h, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans zero_lt_one hq))]
      linarith [hβ 0]
    · have hn : ‖(β 0 : ℂ)‖ = q⁻¹ := by
        rw [h, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg hqi0.le]
      linarith [hβ 0]
  obtain ⟨hL, hper, hnorm⟩ := unified_rankOne_localBessel_analytic_strip τ hq α β hsp hin volH
  exact ⟨hL, hper, hnorm, (unified_rankOne_localBessel_analytic_strip τ hq α β hsp hin 1).2.2⟩
/-- Probability-Haar Bochner integral corollary for inert unramified $U_1(E/F) \times U_2(E/F)$. -/
theorem integral_normalizedInertRankOneBessel_eq_one {H : Type*} [MeasurableSpace H]
    (μ : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure μ]
    (χ Φ : H → ℂ) (hχ : ∀ h, χ h = 1) (hΦ : ∀ h, Φ h = 1)
    {q : ℝ} (hq : 1 < q) {b : ℂˣ} (hb : ‖(b : ℂ)‖ = 1) :
    (∫ h : H, χ h * Φ h ∂μ) /
      localGGPLRatio .inert ((Real.sqrt q : ℂ)⁻¹)
        SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) = 1 := by
  rw [(unramifiedRankOneBesselPeriod_orbital_and_bochner_bridges μ χ Φ hχ hΦ q
    SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) 1).2]
  have hprob : ((μ.real Set.univ : ℝ) : ℂ) = 1 := by simp
  rw [hprob]
  exact (unified_rankOne_localBessel_identity .inert hq
    SatakeEulerFactor.isTemperedSatake_inertU1BCSatake
    (SatakeEulerFactor.isTemperedSatake_inertU2BCSatake_iff.mpr hb)
    (fun _ => ⟨rfl, SatakeEulerFactor.isRevSelfDualSatake_inertU2BCSatake b⟩) 1).2.2.2

/-! ### 4. All-Rank Whittaker–Shintani–Casselman–Shalika–Cauchy–Schur Reduction -/

/-- All-rank Casselman–Shalika identity-coweight product and Plancherel Whittaker norm bridge:
$W^{\mathrm{CS}}_\alpha(\varpi^0) W^{\mathrm{CS}}_{\alpha^\vee}(\varpi^0) = (1 - q^{-1})^{-m}
\mathrm{splitAdjointOneInv}(q^{-1}, \alpha)$ determines `whittakerUnitNormSq`. -/
theorem sphericalWhittakerCS_zero_and_whittakerUnitNormSq_bridge
    (qInv qHalfInv : ℂ) {m : ℕ} (α : SatakeEulerFactor.SatakeParams m) (hq : 1 - qInv ≠ 0) :
    CasselmanShalikaWhittaker.sphericalWhittakerCS qInv qHalfInv α 0 *
        CasselmanShalikaWhittaker.sphericalWhittakerCS qInv qHalfInv
          (SatakeEulerFactor.dualSatake α) 0 =
      (1 - qInv)⁻¹ ^ m * SatakeEulerFactor.splitAdjointOneInv qInv α ∧
    LocalBesselIdentity.whittakerUnitNormSq qInv (fun i => (α i : ℂ)) =
      SatakeEulerFactor.unitaryGroupDelta qInv⁻¹ 1 m * (1 - qInv) ^ m *
        (CasselmanShalikaWhittaker.sphericalWhittakerCS qInv qHalfInv α 0 *
          CasselmanShalikaWhittaker.sphericalWhittakerCS qInv qHalfInv
            (SatakeEulerFactor.dualSatake α) 0) := by
  have hdual : (fun i : Fin m => ((SatakeEulerFactor.dualSatake α i : ℂˣ) : ℂ)) =
      fun i : Fin m => (α i : ℂ)⁻¹ := funext fun i => by
    rw [SatakeEulerFactor.dualSatake_apply, Units.val_inv_eq_inv_val]
  have hprod : CasselmanShalikaWhittaker.sphericalWhittakerCS qInv qHalfInv α 0 *
      CasselmanShalikaWhittaker.sphericalWhittakerCS qInv qHalfInv
        (SatakeEulerFactor.dualSatake α) 0 =
      (1 - qInv)⁻¹ ^ m * SatakeEulerFactor.splitAdjointOneInv qInv α := by
    rw [CasselmanShalikaWhittaker.sphericalWhittakerCS_zero,
      CasselmanShalikaWhittaker.sphericalWhittakerCS_zero,
      (casselmanShalika_and_rankinSelberg_bridges qInv 0 0 α Fin.elim0 ![0, 0] ![0, 0]).1,
      (casselmanShalika_and_rankinSelberg_bridges qInv 0 0
        (SatakeEulerFactor.dualSatake α) Fin.elim0 ![0, 0] ![0, 0]).1,
      hdual, LocalBesselIdentity.casselmanShalikaAtOne_mul_inv_eq_localLAdGLm qInv
        (fun i => (α i : ℂ)) (fun i => (α i).ne_zero) hq,
      ← (splitAdjointOne_eq_localLAdGLm_and_asai qInv α).1]
    exact congrArg ((1 - qInv)⁻¹ ^ m * ·) (inv_inv (SatakeEulerFactor.splitAdjointOneInv qInv α))
  refine ⟨hprod, ?_⟩
  rw [hprod, (unitaryGroupDelta_split_and_two_bridges 1 qInv m .split).1]
  have h1 : (1 - qInv) ^ m * (1 - qInv)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  have hadj : LocalBesselIdentity.localLAdGLm qInv (fun i => (α i : ℂ)) =
      (SatakeEulerFactor.splitAdjointOneInv qInv α)⁻¹ := by
    rw [← (splitAdjointOne_eq_localLAdGLm_and_asai qInv α).1]
    rfl
  change LocalBesselIdentity.deltaGL qInv m /
    LocalBesselIdentity.localLAdGLm qInv (fun i => (α i : ℂ)) = _
  rw [hadj, div_inv_eq_mul]
  linear_combination LocalBesselIdentity.deltaGL qInv m *
    SatakeEulerFactor.splitAdjointOneInv qInv α * h1.symm
/-- Rank-$2$ contragredient Whittaker inner-product bridge uniting `sphericalWhittakerNorm`,
`LocalBesselIdentity.tsum_whittakerInnerProductGL2`, and `whittakerUnitNormSq`. -/
theorem tsum_whittakerContragredientInner_gl2_bridge {r : ℂ} (hr : ‖r ^ 2‖ < 1)
    {β : SatakeEulerFactor.SatakeParams 2}
    (hAd : ∀ i j : Fin 2, ‖r ^ 2 * (β i : ℂ) * ((β j)⁻¹ : ℂ)‖ < 1) :
    (∑' k : ℕ, CasselmanShalikaWhittaker.sphericalWhittakerNorm r β ![(k : ℤ), 0] *
        CasselmanShalikaWhittaker.sphericalWhittakerNorm r β⁻¹ ![(k : ℤ), 0]) =
      (1 - r ^ 4) * LocalBesselIdentity.localLAdGL2 r (β 0 : ℂ) (β 1 : ℂ) ∧
    (LocalBesselIdentity.whittakerUnitNormSq (r ^ 2) (fun j => (β j : ℂ)))⁻¹ =
      (1 - r ^ 2) * (∑' k : ℕ, CasselmanShalikaWhittaker.sphericalWhittakerNorm r β ![(k : ℤ), 0] *
        CasselmanShalikaWhittaker.sphericalWhittakerNorm r β⁻¹ ![(k : ℤ), 0]) := by
  have hb01 : ‖((β 0 : ℂ) / (β 1 : ℂ)) * r ^ 2‖ < 1 := by
    rw [div_eq_mul_inv, show (β 0 : ℂ) * (β 1 : ℂ)⁻¹ * r ^ 2 = r ^ 2 * (β 0 : ℂ) * (β 1 : ℂ)⁻¹
      by ring]
    exact hAd 0 1
  have hb10 : ‖((β 1 : ℂ) / (β 0 : ℂ)) * r ^ 2‖ < 1 := by
    rw [div_eq_mul_inv, show (β 1 : ℂ) * (β 0 : ℂ)⁻¹ * r ^ 2 = r ^ 2 * (β 1 : ℂ) * (β 0 : ℂ)⁻¹
      by ring]
    exact hAd 1 0
  have hterm : (fun k : ℕ => CasselmanShalikaWhittaker.sphericalWhittakerNorm r β ![(k : ℤ), 0] *
        CasselmanShalikaWhittaker.sphericalWhittakerNorm r β⁻¹ ![(k : ℤ), 0]) =
      fun k : ℕ => r ^ (2 * k) * LocalBesselIdentity.homogSym2 (β 0 : ℂ) (β 1 : ℂ) k *
        LocalBesselIdentity.homogSym2 (β 0 : ℂ)⁻¹ (β 1 : ℂ)⁻¹ k := funext fun k => by
    rw [CasselmanShalikaWhittaker.sphericalWhittakerNorm_fin_two_nat_zero,
      CasselmanShalikaWhittaker.sphericalWhittakerNorm_fin_two_nat_zero,
      completeSymPoly_two_eq_completeHomog2, completeSymPoly_two_eq_completeHomog2,
      completeHomog2_eq_homogSym2, completeHomog2_eq_homogSym2, pow_mul]
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    ring
  have hval : (∑' k : ℕ, CasselmanShalikaWhittaker.sphericalWhittakerNorm r β ![(k : ℤ), 0] *
        CasselmanShalikaWhittaker.sphericalWhittakerNorm r β⁻¹ ![(k : ℤ), 0]) =
      (1 - r ^ 4) * LocalBesselIdentity.localLAdGL2 r (β 0 : ℂ) (β 1 : ℂ) := by
    rw [hterm]
    exact LocalBesselIdentity.tsum_whittakerInnerProductGL2 (β 0).ne_zero (β 1).ne_zero hr hb01 hb10
  refine ⟨hval, ?_⟩
  have had_eq : LocalBesselIdentity.localLAdGLm (r ^ 2) (fun j => (β j : ℂ)) =
      LocalBesselIdentity.localLAdGL2 r (β 0 : ℂ) (β 1 : ℂ) := by
    rw [← (splitAdjointOne_eq_localLAdGLm_and_asai (r ^ 2) β).1, ← localAdjointLFactor_split,
      (localAdjointLFactor_split_lowRank_bridges r (SatakeEulerFactor.trivialSatake 1) β).2.1]
  rw [hval]
  change (LocalBesselIdentity.deltaGL (r ^ 2) 2 /
    LocalBesselIdentity.localLAdGLm (r ^ 2) (fun j => (β j : ℂ)))⁻¹ = _
  rw [LocalBesselIdentity.deltaGL_two, had_eq, inv_div, div_inv_eq_mul]
  ring
/-- All-rank $\mathrm{GL}_1 \times \mathrm{GL}_{m+2}$ JPSS Whittaker torus product bridge:
multiplying the paired $\mathbb{Z}$-indexed JPSS spherical Whittaker series yields
`SatakeEulerFactor.splitRankinSelbergHalf`. -/
theorem tsum_jpss_gl1_glm_paired_eq_splitRankinSelbergHalf {m : ℕ} {qHalfInv : ℂ}
    (hq0 : qHalfInv ≠ 0) {χ : ℂˣ} {β : SatakeEulerFactor.SatakeParams (m + 2)}
    (h₁ : ∀ j : Fin (m + 2), ‖(χ : ℂ) * (β j : ℂ) * qHalfInv‖ < 1)
    (h₂ : ∀ j : Fin (m + 2), ‖((χ⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * qHalfInv‖ < 1) :
    let uHalf : ℂˣ := Units.mk0 qHalfInv hq0
    let χPos : ℂˣ := χ * (uHalf ^ m)⁻¹
    let χNeg : ℂˣ := χ⁻¹ * (uHalf ^ m)⁻¹
    (∑' k : ℤ, ((χPos ^ k : ℂˣ) : ℂ) *
        CasselmanShalikaWhittaker.sphericalWhittakerNorm qHalfInv β
          (CasselmanShalikaWhittaker.embedFirstCoweight (m + 2) k)) *
      (∑' k : ℤ, ((χNeg ^ k : ℂˣ) : ℂ) *
        CasselmanShalikaWhittaker.sphericalWhittakerNorm qHalfInv (SatakeEulerFactor.dualSatake β)
          (CasselmanShalikaWhittaker.embedFirstCoweight (m + 2) k)) =
      SatakeEulerFactor.splitRankinSelbergHalf qHalfInv ![χ] β := by
  intro uHalf χPos χNeg
  have hm : (qHalfInv ^ m)⁻¹ * qHalfInv ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero m hq0)
  have hval_pos : ((χPos : ℂˣ) : ℂ) * qHalfInv ^ (m + 1) = (χ : ℂ) * qHalfInv := by
    simp only [χPos, uHalf, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, pow_succ]
    linear_combination (χ : ℂ) * qHalfInv * hm
  have hval_neg : ((χNeg : ℂˣ) : ℂ) * qHalfInv ^ (m + 1) = ((χ⁻¹ : ℂˣ) : ℂ) * qHalfInv := by
    simp only [χNeg, uHalf, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, pow_succ]
    linear_combination (χ : ℂ)⁻¹ * qHalfInv * hm
  have h₁' : ∀ j : Fin (m + 2), ‖(χPos : ℂ) * qHalfInv ^ (m + 1) * (β j : ℂ)‖ < 1 := fun j => by
    rw [hval_pos, show (χ : ℂ) * qHalfInv * (β j : ℂ) = (χ : ℂ) * (β j : ℂ) * qHalfInv by ring]
    exact h₁ j
  have h₂' : ∀ j : Fin (m + 2),
      ‖(χNeg : ℂ) * qHalfInv ^ (m + 1) * ((SatakeEulerFactor.dualSatake β j : ℂˣ) : ℂ)‖ < 1 :=
    fun j => by
      rw [hval_neg, SatakeEulerFactor.dualSatake_apply,
        show ((χ⁻¹ : ℂˣ) : ℂ) * qHalfInv * (((β j)⁻¹ : ℂˣ) : ℂ) =
          ((χ⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * qHalfInv by ring]
      exact h₂ j
  rw [CasselmanShalikaWhittaker.tsum_jpss_gl1_glm_int h₁',
    CasselmanShalikaWhittaker.tsum_jpss_gl1_glm_int h₂']
  change _ = (∏ i : Fin 1, ∏ j : Fin (m + 2), (1 - (![χ] i : ℂ) * (β j : ℂ) * qHalfInv) *
    (1 - (((![χ] i)⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * qHalfInv))⁻¹
  rw [Fin.prod_univ_one, ← Finset.prod_mul_distrib]
  simp_rw [← mul_inv]
  rw [Finset.prod_inv_distrib]
  refine congrArg Inv.inv (Finset.prod_congr rfl fun j _ => ?_)
  rw [hval_pos, hval_neg, SatakeEulerFactor.dualSatake_apply]
  simp only [Matrix.cons_val_zero]
  ring
/-- General-rank Plancherel-unfolded unramified Whittaker–Bessel functional on
$\mathrm{GL}_m(F) \times \mathrm{GL}_{m+1}(F)$. -/
noncomputable def allRankWhittakerBesselPeriod {m : ℕ} (qHalfInv : ℂ)
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1))
    (volH : ℂ) : ℂ :=
  LocalBesselIdentity.whittakerUnfoldedBesselPeriod qHalfInv
    (fun i => (α i : ℂ)) (fun j => (β j : ℂ)) volH
/-- $L$-ratio-normalized general-rank Whittaker–Bessel functional on
$\mathrm{GL}_m(F) \times \mathrm{GL}_{m+1}(F)$. -/
noncomputable def normalizedAllRankWhittakerBesselPeriod {m : ℕ} (qHalfInv : ℂ)
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1))
    (volH : ℂ) : ℂ :=
  allRankWhittakerBesselPeriod qHalfInv α β volH / SatakeEulerFactor.splitGGPLRatio qHalfInv α β
/-- **All-Rank Unramified Whittaker–Bessel $L$-Ratio Synthesis Theorem** ($\mathrm{GL}_m \times
\mathrm{GL}_{m+1}$, arbitrary $m \in \mathbb{N}$, Liu 2016 Theorem 2.10, Gan–Gross–Prasad 2012). -/
theorem allRank_whittakerBessel_eq_satakeGGPLRatio {m : ℕ} {qHalfInv : ℝ}
    (hq0 : 0 < qHalfInv) (hq1 : qHalfInv < 1)
    (α : SatakeEulerFactor.SatakeParams m) (β : SatakeEulerFactor.SatakeParams (m + 1))
    (volH : ℂ) :
    (allRankWhittakerBesselPeriod (qHalfInv : ℂ) α β volH =
      volH * SatakeEulerFactor.splitGGPLRatio (qHalfInv : ℂ) α β) ∧
    (∀ (w₁ : Equiv.Perm (Fin m)) (w₂ : Equiv.Perm (Fin (m + 1))),
      allRankWhittakerBesselPeriod (qHalfInv : ℂ)
        (SatakeEulerFactor.permuteSatake w₁ α) (SatakeEulerFactor.permuteSatake w₂ β) volH =
      allRankWhittakerBesselPeriod (qHalfInv : ℂ) α β volH) ∧
    (allRankWhittakerBesselPeriod (qHalfInv : ℂ)
        (SatakeEulerFactor.dualSatake α) (SatakeEulerFactor.dualSatake β) volH =
      allRankWhittakerBesselPeriod (qHalfInv : ℂ) α β volH) ∧
    (SatakeEulerFactor.IsTemperedSatake α → SatakeEulerFactor.IsTemperedSatake β →
      normalizedAllRankWhittakerBesselPeriod (qHalfInv : ℂ) α β volH = volH ∧
        normalizedAllRankWhittakerBesselPeriod (qHalfInv : ℂ) α β 1 = 1) := by
  have hΔ : LocalBesselIdentity.deltaGL ((qHalfInv : ℂ) ^ 2) m ≠ 0 := by
    rw [← (unitaryGroupDelta_split_and_two_bridges 1 ((qHalfInv : ℂ) ^ 2) m .split).1, ← inv_pow]
    exact SatakeEulerFactor.unitaryGroupDelta_split_ne_zero hq0 hq1 m
  have heval : ∀ (α' : SatakeEulerFactor.SatakeParams m)
      (β' : SatakeEulerFactor.SatakeParams (m + 1)) (V : ℂ),
      allRankWhittakerBesselPeriod (qHalfInv : ℂ) α' β' V =
        V * SatakeEulerFactor.splitGGPLRatio (qHalfInv : ℂ) α' β' := fun α' β' V => by
    unfold allRankWhittakerBesselPeriod
    rw [LocalBesselIdentity.whittakerUnfoldedBesselPeriod_eq_generalSplitGGPLRatio _ _ _ V hΔ,
      ← (satake_splitGGPLRatio_eq_generalSplitGGPLRatio (qHalfInv : ℂ) α' β').2]
  refine ⟨heval α β volH, fun w₁ w₂ => ?_, ?_, fun hα hβ => ?_⟩
  · rw [heval, heval, SatakeEulerFactor.splitGGPLRatio_permuteSatake]
  · rw [heval, heval, SatakeEulerFactor.splitGGPLRatio_dualSatake]
  · have hne := SatakeEulerFactor.splitGGPLRatio_ne_zero_of_tempered hq0 hq1 hα hβ
    refine ⟨?_, ?_⟩
    · unfold normalizedAllRankWhittakerBesselPeriod
      rw [heval α β volH, mul_div_cancel_right₀ volH hne]
    · unfold normalizedAllRankWhittakerBesselPeriod
      rw [heval α β 1, mul_div_cancel_right₀ 1 hne]
/-- **Four-Way Rank-$1$ Unification Theorem** ($\mathrm{GL}_1(F) \times \mathrm{GL}_2(F)$):
for $0 < r < 1$ and tempered $(\chi, \beta)$, the Casselman–Shalika–JPSS Whittaker quotient, the
bilateral Macdonald spherical sum, `allRankWhittakerBesselPeriod` at $m = 1$, and
`SatakeEulerFactor.splitGGPLRatio` coincide identically. -/
theorem rankOne_fourWay_whittaker_macdonald_ggp_unification {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {χ : ℂˣ} {β : SatakeEulerFactor.SatakeParams 2}
    (hχ : ‖(χ : ℂ)‖ = 1) (hβ : SatakeEulerFactor.IsTemperedSatake β) :
    let rc : ℂ := (r : ℂ)
    let qInv : ℂ := rc ^ 2
    (((∑' k : ℤ, ((χ ^ k : ℂˣ) : ℂ) *
          CasselmanShalikaWhittaker.sphericalWhittakerCS qInv rc β ![k, 0]) *
        (∑' k : ℤ, (((χ⁻¹ : ℂˣ) ^ k : ℂˣ) : ℂ) *
          CasselmanShalikaWhittaker.sphericalWhittakerCS qInv rc β⁻¹ ![k, 0])) /
        (∑' k : ℕ, CasselmanShalikaWhittaker.sphericalWhittakerCS qInv rc β ![(k : ℤ), 0] *
          CasselmanShalikaWhittaker.sphericalWhittakerCS qInv rc β⁻¹ ![(k : ℤ), 0]) =
      SatakeEulerFactor.splitGGPLRatio rc ![χ] β) ∧
    ((∑' n : ℤ, (χ : ℂ) ^ n *
        MacdonaldSphericalFormula.macdonaldGL2Diag rc (β 0 : ℂ) (β 1 : ℂ) n) =
      SatakeEulerFactor.splitGGPLRatio rc ![χ] β) ∧
    (allRankWhittakerBesselPeriod rc ![χ] β 1 = SatakeEulerFactor.splitGGPLRatio rc ![χ] β) := by
  intro rc qInv
  have hrc_lt : ‖rc‖ < 1 := by
    dsimp [rc]
    rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hqInv_lt : ‖rc ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg rc) hrc_lt (by omega)
  have hχ₁ : ∀ j : Fin 2, ‖(χ : ℂ) * (β j : ℂ) * rc‖ < 1 := fun j => by
    rwa [norm_mul, norm_mul, hχ, hβ j, one_mul, one_mul]
  have hχ₂ : ∀ j : Fin 2, ‖((χ⁻¹ : ℂˣ) : ℂ) * ((β⁻¹ j : ℂˣ) : ℂ) * rc‖ < 1 := fun j => by
    rwa [Pi.inv_apply, norm_mul, norm_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      norm_inv, norm_inv, hχ, hβ j, inv_one, one_mul, one_mul]
  have hAd : ∀ i j : Fin 2, ‖qInv * (β i : ℂ) * ((β j)⁻¹ : ℂ)‖ < 1 := fun i j => by
    change ‖rc ^ 2 * (β i : ℂ) * (β j : ℂ)⁻¹‖ < 1
    rwa [norm_mul, norm_mul, norm_inv, hβ i, hβ j, inv_one, mul_one, mul_one]
  have hne1 : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := fun z hz h =>
    lt_irrefl (1 : ℝ) (by rwa [(sub_eq_zero.mp h).symm, norm_one] at hz)
  have hadd : 1 + rc ^ 2 ≠ 0 := by
    dsimp [rc]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  have hadj_ne : CauchySchurSummation.localAdjointPGL2 (rc ^ 2) (β 0 : ℂ) (β 1 : ℂ) ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (hne1 _ hqInv_lt) (hne1 _ (hAd 0 1))) (hne1 _ (hAd 1 0)))
  refine ⟨?_, ?_, by simpa [one_mul] using (allRank_whittakerBessel_eq_satakeGGPLRatio hr0 hr1
    ![χ] β 1).1⟩
  · rw [CasselmanShalikaWhittaker.unramifiedBesselWhittakerQuotientGL2 rfl hχ₁ hχ₂ hAd,
      CasselmanShalikaWhittaker.localEulerFactorGL_fin_two,
      CasselmanShalikaWhittaker.localEulerFactorGL_fin_two,
      (satake_splitGGPLRatio_one_two_eq_local rc ![χ] β).2 (hne1 _ hqInv_lt) hadd hadj_ne]
    simp only [Matrix.cons_val_zero, Units.val_inv_eq_inv_val]
    change _ = (1 + rc ^ 2)⁻¹ *
        ((1 - (χ : ℂ) * (β 0 : ℂ) * rc) * (1 - (χ : ℂ) * (β 1 : ℂ) * rc) *
          (1 - (χ : ℂ)⁻¹ * (β 0 : ℂ)⁻¹ * rc) * (1 - (χ : ℂ)⁻¹ * (β 1 : ℂ)⁻¹ * rc))⁻¹ /
        ((1 - rc ^ 2) * (1 - rc ^ 2 * (β 0 : ℂ) * (β 1 : ℂ)⁻¹) *
          (1 - rc ^ 2 * (β 1 : ℂ) * (β 0 : ℂ)⁻¹))⁻¹
    have hCD : ((1 - (χ : ℂ) * rc * (β 0 : ℂ)) * (1 - (χ : ℂ) * rc * (β 1 : ℂ)))⁻¹ *
        ((1 - (χ : ℂ)⁻¹ * rc * (β 0 : ℂ)⁻¹) * (1 - (χ : ℂ)⁻¹ * rc * (β 1 : ℂ)⁻¹))⁻¹ =
        ((1 - (χ : ℂ) * (β 0 : ℂ) * rc) * (1 - (χ : ℂ) * (β 1 : ℂ) * rc) *
          (1 - (χ : ℂ)⁻¹ * (β 0 : ℂ)⁻¹ * rc) * (1 - (χ : ℂ)⁻¹ * (β 1 : ℂ)⁻¹ * rc))⁻¹ := by
      rw [← mul_inv]
      exact congrArg Inv.inv (by ring)
    rw [div_inv_eq_mul, mul_assoc (_ / (1 + rc ^ 2)), hCD, div_eq_mul_inv]
    ring
  · have h12 := (satake_splitGGPLRatio_one_two_eq_local rc ![χ] β).1
    simp only [Matrix.cons_val_zero] at h12
    rw [← tsum_congr (unramifiedSplitBesselIntegrand_eq_zpow_mul_macdonaldGL2Diag hadd
      (χ : ℂ) (β 0 : ℂ) (β 1 : ℂ)),
      LocalBesselIdentity.tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered
        hrc_lt hχ (hβ 0) (hβ 1), ← h12]

/-! ### 5. Tempered Spectral Positivity and Global Adelic Euler-Product Stabilization -/

/-- Harish-Chandra $\Xi_q$-majorization, unconditional $L^1(\mathbb{Z})$-summability, and Hermitian
involution symmetry on the GGP torus derived from `SatakeEulerFactor.IsTemperedSatake`. -/
theorem tempered_xi_decay_and_hermitian_symmetry {q : ℝ} (hq : 1 < q)
    {α : SatakeEulerFactor.SatakeParams 1} {β : SatakeEulerFactor.SatakeParams 2}
    (hα : SatakeEulerFactor.IsTemperedSatake α) (hβ : SatakeEulerFactor.IsTemperedSatake β) :
    let r : ℝ := (Real.sqrt q)⁻¹
    (∀ n : ℤ, ‖(α 0 : ℂ) ^ n *
        MacdonaldSphericalFormula.macdonaldGL2Diag (r : ℂ) (β 0 : ℂ) (β 1 : ℂ) n‖ ≤
      MacdonaldSphericalFormula.harishChandraXiGL2 q n.natAbs) ∧
    Summable (fun n : ℤ => ‖(α 0 : ℂ) ^ n *
      MacdonaldSphericalFormula.macdonaldGL2Diag (r : ℂ) (β 0 : ℂ) (β 1 : ℂ) n‖) ∧
    (∀ n : ℤ, (α 0 : ℂ) ^ (-n) *
        MacdonaldSphericalFormula.macdonaldGL2Diag (r : ℂ) (β 0 : ℂ) (β 1 : ℂ) (-n) =
      starRingEnd ℂ ((α 0 : ℂ) ^ n *
        MacdonaldSphericalFormula.macdonaldGL2Diag (r : ℂ) (β 0 : ℂ) (β 1 : ℂ) n)) := by
  intro r
  have hnorm1 : ∀ n : ℤ, ‖(α 0 : ℂ) ^ n *
      MacdonaldSphericalFormula.macdonaldGL2Diag (r : ℂ) (β 0 : ℂ) (β 1 : ℂ) n‖ =
      ‖MacdonaldSphericalFormula.macdonaldGL2Diag (r : ℂ) (β 0 : ℂ) (β 1 : ℂ) n‖ := fun n => by
    rw [norm_mul, norm_zpow, hα 0, one_zpow, one_mul]
  refine ⟨fun n => ?_, ?_, fun n => ?_⟩
  · rw [hnorm1 n]
    exact MacdonaldSphericalFormula.norm_macdonaldGL2Diag_le_xi hq (hβ 0) (hβ 1) n
  · simp_rw [hnorm1]
    exact MacdonaldSphericalFormula.summable_norm_macdonaldGL2Diag_of_tempered hq (hβ 0) (hβ 1)
  · have hstar_a : (α 0 : ℂ)⁻¹ = starRingEnd ℂ (α 0 : ℂ) := by
      rw [← Complex.star_def]
      exact SatakeEulerFactor.inv_eq_star_of_norm_eq_one (hα 0)
    rw [zpow_neg, ← inv_zpow, hstar_a,
      MacdonaldSphericalFormula.macdonaldGL2Diag_neg_eq_conj r (hβ 0) (hβ 1) n, map_mul, map_zpow₀]
/-- Cross-capstone bridge equating `MacdonaldSphericalFormula.harishChandraXiGL2` with
`TemperedBesselConvergence.HarishChandraXi.padicRankOneXi` and instantiating
`TemperedBesselConvergence.StabilizedBesselIntegral.HasTemperedShellDecay` on spherical shells. -/
theorem harishChandraXiGL2_eq_padicRankOneXi_and_shellDecay {q : ℝ} (hq : 1 < q)
    {α : SatakeEulerFactor.SatakeParams 1} {β : SatakeEulerFactor.SatakeParams 2}
    (hα : SatakeEulerFactor.IsTemperedSatake α) (hβ : SatakeEulerFactor.IsTemperedSatake β) :
    (∀ n : ℤ, MacdonaldSphericalFormula.harishChandraXiGL2 q n.natAbs =
        TemperedBesselConvergence.HarishChandraXi.padicRankOneXi q n) ∧
      TemperedBesselConvergence.StabilizedBesselIntegral.HasTemperedShellDecay q 1 1
        (fun _ : Fin 1 => 1 / 2) (fun c : Fin 1 → ℕ => (α 0 : ℂ) ^ (c 0) *
          MacdonaldSphericalFormula.macdonaldGL2 (((Real.sqrt q)⁻¹ : ℝ) : ℂ)
            (β 0 : ℂ) (β 1 : ℂ) (c 0)) := by
  have hxi : ∀ n : ℤ, MacdonaldSphericalFormula.harishChandraXiGL2 q n.natAbs =
      TemperedBesselConvergence.HarishChandraXi.padicRankOneXi q n := fun n => by
    have habs : (n.natAbs : ℝ) = (|n| : ℝ) := by
      cases n with
      | ofNat k => simp
      | negSucc k =>
        rw [Int.natAbs_negSucc, Int.negSucc_eq]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    rw [MacdonaldSphericalFormula.harishChandraXiGL2_eq_rpow (zero_lt_one.trans hq),
      TemperedBesselConvergence.HarishChandraXi.padicRankOneXi_def, habs]
    exact congrArg (q ^ (-(|n| : ℝ) / 2) * ·) (by ring)
  refine ⟨hxi, fun c => ?_⟩
  have h1 := ((tempered_xi_decay_and_hermitian_symmetry hq hα hβ).1 (c 0 : ℤ)).trans
    (le_of_eq (hxi (c 0 : ℤ)))
  rw [zpow_natCast, MacdonaldSphericalFormula.macdonaldGL2Diag_natCast] at h1
  have h2 := h1.trans
    (TemperedBesselConvergence.HarishChandraXi.padicRankOneXi_le_one_add_abs_mul_rpow q hq (c 0))
  have hdom : TemperedBesselConvergence.StabilizedBesselIntegral.dominantWeight c 0 = c 0 := by simp
  have hlen : TemperedBesselConvergence.StabilizedBesselIntegral.dominantWeightLen c = c 0 := by
    simp [TemperedBesselConvergence.StabilizedBesselIntegral.dominantWeightLen_eq_weighted_sum]
  have habs0 : (|((c 0 : ℕ) : ℤ)| : ℝ) = (c 0 : ℝ) := by simp
  rw [habs0] at h2
  simpa [hlen, Fin.sum_univ_one, hdom, div_eq_inv_mul] using h2
/-- **All-Rank Unified Tempered Spectral Positivity of `localGGPLRatio`**: for every rank $m$,
quadratic type $\tau$, $q > 1$, and tempered $(\alpha, \beta)$ (reversal-self-dual if inert),
`localGGPLRatio` is a strictly positive real number in $\mathbb{C}$. -/
theorem localGGPLRatio_real_pos_of_tempered {m : ℕ} (τ : QuadraticUnramifiedType) {q : ℝ}
    (hq : 1 < q) {α : SatakeEulerFactor.SatakeParams m} {β : SatakeEulerFactor.SatakeParams (m + 1)}
    (hα : SatakeEulerFactor.IsTemperedSatake α) (hβ : SatakeEulerFactor.IsTemperedSatake β)
    (hrev : τ = .inert →
      SatakeEulerFactor.IsRevSelfDualSatake α ∧ SatakeEulerFactor.IsRevSelfDualSatake β) :
    let L := localGGPLRatio τ ((Real.sqrt q : ℂ)⁻¹) α β
    L ≠ 0 ∧ L.im = 0 ∧ 0 < L.re ∧ ∃ c : ℝ, 0 < c ∧ L = (c : ℂ) := by
  intro L
  dsimp only [L]
  obtain ⟨hqh0, hqh1, hqi0, hqi1⟩ := qHalfInv_real_bounds_of_one_lt hq
  have hmain : localGGPLRatio τ ((Real.sqrt q : ℂ)⁻¹) α β ≠ 0 ∧
      (localGGPLRatio τ ((Real.sqrt q : ℂ)⁻¹) α β).im = 0 ∧
      0 < (localGGPLRatio τ ((Real.sqrt q : ℂ)⁻¹) α β).re := by
    cases τ with
    | split =>
      rw [localGGPLRatio_split, ← Complex.ofReal_inv]
      exact ⟨SatakeEulerFactor.splitGGPLRatio_ne_zero_of_tempered hqh0 hqh1 hα hβ,
        SatakeEulerFactor.splitGGPLRatio_im_eq_zero_of_tempered hqh0 hqh1 hα hβ,
        SatakeEulerFactor.splitGGPLRatio_re_pos_of_tempered hqh0 hqh1 hα hβ⟩
    | inert =>
      obtain ⟨hr1, hr2⟩ := hrev rfl
      rw [localGGPLRatio_inert, inv_sqrt_sq_of_nonneg (le_of_lt (lt_trans zero_lt_one hq)),
        ← Complex.ofReal_inv]
      exact ⟨SatakeEulerFactor.inertGGPLRatio_ne_zero_of_tempered hqi0 hqi1 hα hr1 hβ hr2,
        SatakeEulerFactor.inertGGPLRatio_im_eq_zero_of_tempered hqi0 hqi1 hα hr1 hβ hr2,
        SatakeEulerFactor.inertGGPLRatio_re_pos_of_tempered hqi0 hqi1 hα hr1 hβ hr2⟩
  exact ⟨hmain.1, hmain.2.1, hmain.2.2, _, hmain.2.2,
    Complex.ext (by simp) (by simp [hmain.2.1])⟩
/-- **Unified Spectral Positivity of `unramifiedRankOneBesselPeriod`** (Liu 2016, §2.2). -/
theorem unramifiedRankOneBesselPeriod_re_pos_and_im_zero (τ : QuadraticUnramifiedType)
    {q : ℝ} (hq : 1 < q) {α : SatakeEulerFactor.SatakeParams 1}
    {β : SatakeEulerFactor.SatakeParams 2}
    (hα : SatakeEulerFactor.IsTemperedSatake α) (hβ : SatakeEulerFactor.IsTemperedSatake β)
    (hinert : τ = .inert → α 0 = 1 ∧ SatakeEulerFactor.IsRevSelfDualSatake β)
    {volH : ℝ} (hvol : 0 < volH) :
    0 < (unramifiedRankOneBesselPeriod τ q α β (volH : ℂ)).re ∧
      (unramifiedRankOneBesselPeriod τ q α β (volH : ℂ)).im = 0 := by
  obtain ⟨_, hper, _, _⟩ := unified_rankOne_localBessel_identity τ hq hα hβ hinert (volH : ℂ)
  have hrev_both : τ = .inert →
      SatakeEulerFactor.IsRevSelfDualSatake α ∧ SatakeEulerFactor.IsRevSelfDualSatake β :=
    fun hτ => by
      obtain ⟨hα0, hr2⟩ := hinert hτ
      have hs1 : α = SatakeEulerFactor.inertU1BCSatake := funext (Fin.forall_fin_one.mpr hα0)
      exact ⟨hs1 ▸ SatakeEulerFactor.isRevSelfDualSatake_inertU1BCSatake, hr2⟩
  obtain ⟨_, _, _, c, hc_pos, hc_eq⟩ := localGGPLRatio_real_pos_of_tempered τ hq hα hβ hrev_both
  rw [hper, hc_eq, ← Complex.ofReal_mul]
  exact ⟨by simpa using mul_pos hvol hc_pos, Complex.ofReal_im _⟩
/-- Partial global unramified Gan–Gross–Prasad $L$-ratio over any finite place set $U$. -/
noncomputable def partialUnramifiedGGPLRatio {Place : Type*} {m : ℕ}
    (τ : Place → QuadraticUnramifiedType) (q : Place → ℝ)
    (α : Place → SatakeEulerFactor.SatakeParams m)
    (β : Place → SatakeEulerFactor.SatakeParams (m + 1)) (U : Finset Place) : ℂ :=
  ∏ v ∈ U, localGGPLRatio (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (α v) (β v)
/-- Exact Euler-product factorization, strict real positivity, and $T \setminus S$ partial Bessel
factorization for `partialUnramifiedGGPLRatio` over finite place sets. -/
theorem partialUnramifiedGGPLRatio_factorization_and_pos {Place : Type*} [DecidableEq Place]
    {m : ℕ} (τ : Place → QuadraticUnramifiedType) (q : Place → ℝ)
    (α : Place → SatakeEulerFactor.SatakeParams m)
    (β : Place → SatakeEulerFactor.SatakeParams (m + 1)) (αLoc : Place → ℂ) (S T : Finset Place) :
    (partialUnramifiedGGPLRatio τ q α β (T \ S) =
      ((∏ v ∈ T \ S, localUnitaryDelta (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (m + 1)) *
        (∏ v ∈ T \ S, localRankinSelbergHalfLFactor (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (α v) (β v))) /
      ((∏ v ∈ T \ S, localAdjointLFactor (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (α v)) *
        (∏ v ∈ T \ S, localAdjointLFactor (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (β v)))) ∧
    (S ⊆ T →
      (∀ v ∉ S, αLoc v = localGGPLRatio (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (α v) (β v)) →
      (∏ v ∈ T, αLoc v) = partialUnramifiedGGPLRatio τ q α β (T \ S) * ∏ v ∈ S, αLoc v) ∧
    ((∀ v ∈ T \ S, 1 < q v ∧ SatakeEulerFactor.IsTemperedSatake (α v) ∧
        SatakeEulerFactor.IsTemperedSatake (β v) ∧
        (τ v = .inert → SatakeEulerFactor.IsRevSelfDualSatake (α v) ∧
          SatakeEulerFactor.IsRevSelfDualSatake (β v))) →
      partialUnramifiedGGPLRatio τ q α β (T \ S) ≠ 0 ∧
        (partialUnramifiedGGPLRatio τ q α β (T \ S)).im = 0 ∧
        0 < (partialUnramifiedGGPLRatio τ q α β (T \ S)).re) := by
  refine ⟨?_, fun hST hunram => ?_, fun htemp => ?_⟩
  · unfold partialUnramifiedGGPLRatio localGGPLRatio
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  · rw [← Finset.prod_sdiff (s₁ := S) (s₂ := T) hST (f := αLoc)]
    exact congrArg (· * _) (Finset.prod_congr rfl fun v hv => hunram v (Finset.mem_sdiff.mp hv).2)
  · have hex : ∃ c : ℝ, 0 < c ∧ partialUnramifiedGGPLRatio τ q α β (T \ S) = (c : ℂ) := by
      unfold partialUnramifiedGGPLRatio
      revert htemp
      refine Finset.induction_on (T \ S) (fun _ => ⟨1, zero_lt_one, by simp⟩)
        fun a s' ha ih hs => ?_
      obtain ⟨hqa, hαa, hβa, hreva⟩ := hs a (Finset.mem_insert_self a s')
      obtain ⟨ca, hca_pos, hca_eq⟩ :=
        (localGGPLRatio_real_pos_of_tempered (τ a) hqa hαa hβa hreva).2.2.2
      obtain ⟨cs, hcs_pos, hcs_eq⟩ := ih (fun v hv => hs v (Finset.mem_insert_of_mem hv))
      refine ⟨ca * cs, mul_pos hca_pos hcs_pos, ?_⟩
      rw [Finset.prod_insert ha, hca_eq, hcs_eq, Complex.ofReal_mul]
    obtain ⟨c, hc_pos, hc_eq⟩ := hex
    rw [hc_eq]
    exact ⟨Complex.ofReal_ne_zero.mpr hc_pos.ne', Complex.ofReal_im c, by simpa using hc_pos⟩
/-- **Global Adelic Mixed Split-and-Inert Euler-Product Stabilization** (Liu 2016, Definition 1.5
and §2.2–2.3): outside any finite set of ramified places $S$, normalized local Bessel periods equal
$1$ across mixed split and inert unramified places, stabilizing both `∏' v` and `∏ᶠ v`. -/
theorem adelic_mixed_split_inert_bessel_stabilization {Place : Type*} (S : Finset Place)
    (τ : Place → QuadraticUnramifiedType) (q : Place → ℝ)
    (α : Place → SatakeEulerFactor.SatakeParams 1)
    (β : Place → SatakeEulerFactor.SatakeParams 2) (αLoc : Place → ℂ)
    (hq : ∀ v ∉ S, 1 < q v) (hα : ∀ v ∉ S, SatakeEulerFactor.IsTemperedSatake (α v))
    (hβ : ∀ v ∉ S, SatakeEulerFactor.IsTemperedSatake (β v))
    (hinert : ∀ v ∉ S, τ v = .inert → α v 0 = 1 ∧ SatakeEulerFactor.IsRevSelfDualSatake (β v))
    (hunram : ∀ v ∉ S, αLoc v = unramifiedRankOneBesselPeriod (τ v) (q v) (α v) (β v) 1) :
    let LGGP : Place → ℂ := fun v => localGGPLRatio (τ v) ((Real.sqrt (q v) : ℂ)⁻¹) (α v) (β v)
    let αNat := LocalBesselIdentity.normalizedLocalBessel αLoc LGGP
    (∀ v ∉ S, αNat v = 1) ∧ Multipliable αNat ∧
      (∏' v : Place, αNat v) = (∏ v ∈ S, αNat v) ∧ (∏ᶠ v : Place, αNat v) = (∏ v ∈ S, αNat v) := by
  intro LGGP αNat
  have hloc_eq : ∀ v ∉ S, αLoc v = LGGP v := fun v hv => by
    rw [hunram v hv, (unified_rankOne_localBessel_identity (τ v) (hq v hv) (hα v hv) (hβ v hv)
      (hinert v hv) 1).2.1, one_mul]
  have hL_ne : ∀ v ∉ S, LGGP v ≠ 0 := fun v hv =>
    (unified_rankOne_localBessel_identity (τ v) (hq v hv) (hα v hv) (hβ v hv) (hinert v hv) 1).1
  exact ⟨fun v hv => LocalBesselIdentity.normalizedLocalBessel_eq_one_of_notMem hloc_eq hL_ne hv,
    LocalBesselIdentity.multipliable_normalizedLocalBessel hloc_eq hL_ne,
    LocalBesselIdentity.tprod_normalizedLocalBessel_eq_prod hloc_eq hL_ne,
    LocalBesselIdentity.finprod_normalizedLocalBessel_eq_prod hloc_eq hL_ne⟩

/-! ### 6. Multi-Prime Benchmarks ($q = 2, 3, 4, 5$, $m = 1, 2$) and Sharpness Counterexamples -/

/-- Split principal evaluation at $q = 5, m = 1$: period and $L$-ratio are $(7 + 3\sqrt{5})/3$. -/
theorem splitGGPLRatio_and_bessel_q5_m1_principal :
    localGGPLRatio .split ((Real.sqrt 5 : ℂ)⁻¹)
        (SatakeEulerFactor.trivialSatake 1) (SatakeEulerFactor.trivialSatake 2) =
      (7 + 3 * (Real.sqrt 5 : ℂ)) / 3 ∧
    unramifiedRankOneBesselPeriod .split 5
        (SatakeEulerFactor.trivialSatake 1) (SatakeEulerFactor.trivialSatake 2) 1 =
      (7 + 3 * (Real.sqrt 5 : ℂ)) / 3 ∧
    normalizedRankOneBesselPeriod .split 5
        (SatakeEulerFactor.trivialSatake 1) (SatakeEulerFactor.trivialSatake 2) 1 = 1 := by
  obtain ⟨_, hper, _, hnorm1⟩ := unified_rankOne_localBessel_identity .split (q := 5)
    (by norm_num) (SatakeEulerFactor.isTemperedSatake_trivialSatake 1)
    (SatakeEulerFactor.isTemperedSatake_trivialSatake 2) (fun h => nomatch h) 1
  set s : ℂ := (Real.sqrt 5 : ℂ)
  have hs5_sq : s ^ 2 = 5 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs5_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs5_4 : s ^ 4 = 25 := by linear_combination (s ^ 2 + 5) * hs5_sq
  have hq4 : (s⁻¹) ^ 4 ≠ 1 := by
    rw [inv_pow, hs5_4]
    norm_num
  have h1s : 1 + s⁻¹ = s⁻¹ * (s + 1) := by field_simp [hs5_ne]
  have hs1_4 : (s + 1) ^ 4 = 56 + 24 * s := by linear_combination (s ^ 2 + 4 * s + 11) * hs5_sq
  have hval : localGGPLRatio .split (s⁻¹) (SatakeEulerFactor.trivialSatake 1)
      (SatakeEulerFactor.trivialSatake 2) = (7 + 3 * s) / 3 := by
    rw [localGGPLRatio_split, SatakeEulerFactor.splitGGPLRatio_trivial_one_two hq4, h1s, mul_pow,
      inv_pow, hs5_4, hs1_4]
    ring
  exact ⟨hval, by rw [hper, one_mul, hval], hnorm1⟩
/-- Closed quadratic-dihedral evaluation for $q > 1$: at $(1)$ and $(1, -1)$ on $\mathrm{GL}_1
\times \mathrm{GL}_2$, both period and $L$-ratio equal $(q + 1)/(q - 1)$. -/
theorem unramifiedRankOneBesselPeriod_split_dihedral {q : ℝ} (hq : 1 < q) :
    unramifiedRankOneBesselPeriod .split q ![1] ![1, -1] 1 = ((q : ℂ) + 1) / ((q : ℂ) - 1) ∧
      localGGPLRatio .split ((Real.sqrt q : ℂ)⁻¹) ![1] ![1, -1] =
        ((q : ℂ) + 1) / ((q : ℂ) - 1) := by
  obtain ⟨hqh0, hqh1, _, _⟩ := qHalfInv_real_bounds_of_one_lt hq
  have hr_lt : ‖((Real.sqrt q : ℂ)⁻¹)‖ < 1 := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg hqh0.le]
    exact hqh1
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_sub_ne : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  have h1_sub_ne : (1 : ℂ) - (q : ℂ)⁻¹ ≠ 0 := fun h => hq_sub_ne (by
    have hm := congrArg ((q : ℂ) * ·) h
    simp only [mul_sub, mul_one, mul_inv_cancel₀ hq_ne, mul_zero] at hm
    exact hm)
  have hper : unramifiedRankOneBesselPeriod .split q ![1] ![1, -1] 1 =
      ((q : ℂ) + 1) / ((q : ℂ) - 1) := by
    change (1 : ℂ) * (∑' n : ℤ, LocalBesselIdentity.unramifiedSplitBesselIntegrand
      ((Real.sqrt q : ℂ)⁻¹) 1 1 (-1) n) = _
    rw [one_mul, LocalBesselIdentity.tsum_unramifiedSplitBesselIntegrand_dihedral_eq hr_lt,
      inv_sqrt_sq_of_nonneg hq0.le]
    field_simp [hq_ne, hq_sub_ne, h1_sub_ne]
  have hα_temp : SatakeEulerFactor.IsTemperedSatake (![1] : SatakeEulerFactor.SatakeParams 1) :=
    fun i => by
      fin_cases i
      simp
  have hβ_temp : SatakeEulerFactor.IsTemperedSatake (![1, -1] : SatakeEulerFactor.SatakeParams 2) :=
    fun j => by
      fin_cases j
      · simp
      · simp
  obtain ⟨_, hrel, _, _⟩ := unified_rankOne_localBessel_identity .split hq hα_temp hβ_temp
    (fun h => nomatch h) 1
  rw [one_mul] at hrel
  exact ⟨hper, hrel.symm.trans hper⟩
/-- Unified multi-prime benchmark table across $q = 2, 3, 4, 5$ for split principal ($m = 1, 2$),
split quadratic-dihedral $(1, 1, -1)$, and inert ($m = 1, 2$) GGP Bessel periods and $L$-ratios. -/
theorem multiPrime_split_dihedral_inert_benchmarks :
    unramifiedRankOneBesselPeriod .split 4 ![1] ![1, 1] 1 = 27 / 5 ∧
      (∑' k : ℕ, (1 / 2 : ℂ) ^ k * CauchySchurSummation.macdonaldKernel2 (1 / 4) 1 1 k) = 16 / 5 ∧
      unramifiedRankOneBesselPeriod .split 2 ![1] ![1, 1] 1 =
        (17 + 12 * (Real.sqrt 2 : ℂ)) / 3 ∧
      unramifiedRankOneBesselPeriod .split 3 ![1] ![1, 1] 1 =
        (7 + 4 * (Real.sqrt 3 : ℂ)) / 2 ∧
      unramifiedRankOneBesselPeriod .split 5 ![1] ![1, 1] 1 =
        (7 + 3 * (Real.sqrt 5 : ℂ)) / 3 ∧
      allRankWhittakerBesselPeriod (1 / 2 : ℂ)
        (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) 1 = 19683 / 140 ∧
      unramifiedRankOneBesselPeriod .split 2 ![1] ![1, -1] 1 = 3 ∧
      unramifiedRankOneBesselPeriod .split 3 ![1] ![1, -1] 1 = 2 ∧
      unramifiedRankOneBesselPeriod .split 4 ![1] ![1, -1] 1 = 5 / 3 ∧
      unramifiedRankOneBesselPeriod .split 5 ![1] ![1, -1] 1 = 3 / 2 ∧
      (∀ b : ℂˣ, ‖(b : ℂ)‖ = 1 →
        localGGPLRatio .inert ((Real.sqrt 2 : ℂ)⁻¹)
            SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) = 1 ∧
          localGGPLRatio .inert ((Real.sqrt 3 : ℂ)⁻¹)
            SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) = 1 ∧
          localGGPLRatio .inert ((Real.sqrt 4 : ℂ)⁻¹)
            SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) = 1 ∧
          localGGPLRatio .inert ((Real.sqrt 5 : ℂ)⁻¹)
            SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) = 1) ∧
      localGGPLRatio .inert ((Real.sqrt 2 : ℂ)⁻¹)
        (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) = 27 / 2 ∧
      localGGPLRatio .inert ((Real.sqrt 3 : ℂ)⁻¹)
        (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) = 128 / 21 ∧
      localGGPLRatio .inert ((Real.sqrt 5 : ℂ)⁻¹)
        (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) = 108 / 35 := by
  have hsqrt4 : ((Real.sqrt 4 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsp : ∀ q : ℝ, unramifiedRankOneBesselPeriod .split q ![1] ![1, 1] 1 =
      ∑' n : ℤ, LocalBesselIdentity.unramifiedSplitBesselIntegrand
        ((Real.sqrt q : ℂ)⁻¹) 1 1 1 n := fun q => one_mul _
  have hall2 : allRankWhittakerBesselPeriod (1 / 2 : ℂ)
      (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) 1 = 19683 / 140 := by
    have heq := (allRank_whittakerBessel_eq_satakeGGPLRatio (qHalfInv := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
      (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) 1).1
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul] at heq
    rw [heq, SatakeEulerFactor.splitGGPLRatio_q4_m2_trivial]
  have hinert_all : ∀ {q : ℝ}, 1 < q → ∀ {b : ℂˣ}, ‖(b : ℂ)‖ = 1 →
      localGGPLRatio .inert ((Real.sqrt q : ℂ)⁻¹)
        SatakeEulerFactor.inertU1BCSatake (SatakeEulerFactor.inertU2BCSatake b) = 1 :=
    fun {q} hq {b} hb => by
      rw [localGGPLRatio_inert, inv_sqrt_sq_of_nonneg (le_of_lt (lt_trans zero_lt_one hq))]
      exact SatakeEulerFactor.inertGGPLRatio_u1_u2_of_tempered hq hb
  have hin2 : ∀ {q : ℝ}, 0 ≤ q → localGGPLRatio .inert ((Real.sqrt q : ℂ)⁻¹)
      (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) =
      SatakeEulerFactor.inertGGPLRatio (1 / (q : ℂ))
        (SatakeEulerFactor.trivialSatake 2) (SatakeEulerFactor.trivialSatake 3) :=
    fun {q} hq => by rw [localGGPLRatio_inert, inv_sqrt_sq_of_nonneg hq, one_div]
  refine ⟨?_, CauchySchurSummation.tsum_macdonaldKernel2_q4_unilateral, ?_, ?_, ?_, hall2,
    by norm_num [(unramifiedRankOneBesselPeriod_split_dihedral (q := 2) (by norm_num)).1],
    by norm_num [(unramifiedRankOneBesselPeriod_split_dihedral (q := 3) (by norm_num)).1],
    by norm_num [(unramifiedRankOneBesselPeriod_split_dihedral (q := 4) (by norm_num)).1],
    by norm_num [(unramifiedRankOneBesselPeriod_split_dihedral (q := 5) (by norm_num)).1],
    fun b hb => ⟨hinert_all (by norm_num) hb, hinert_all (by norm_num) hb,
      hinert_all (by norm_num) hb, hinert_all (by norm_num) hb⟩,
    (hin2 (by norm_num)).trans SatakeEulerFactor.inertGGPLRatio_q2_m2_trivial,
    (hin2 (by norm_num)).trans SatakeEulerFactor.inertGGPLRatio_q3_m2_trivial,
    (hin2 (by norm_num)).trans SatakeEulerFactor.inertGGPLRatio_q5_m2_trivial⟩
  · rw [hsp, hsqrt4, LocalBesselIdentity.tsum_unramifiedSplitBesselIntegrand_q4_eq]
  · rw [hsp, LocalBesselIdentity.tsum_unramifiedSplitBesselIntegrand_q2_eq]
  · rw [hsp, LocalBesselIdentity.tsum_unramifiedSplitBesselIntegrand_q3_eq]
    ring
  · rw [show (![1, 1] : SatakeEulerFactor.SatakeParams 2) = SatakeEulerFactor.trivialSatake 2 from
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
      show (![1] : SatakeEulerFactor.SatakeParams 1) = SatakeEulerFactor.trivialSatake 1 from
        funext (Fin.forall_fin_one.mpr rfl)]
    exact splitGGPLRatio_and_bessel_q5_m1_principal.2.1
/-- **Sharpness Theorem 1 (Necessary-and-Sufficient Jacquet–Shalika Bilateral Convergence Strip &
Cauchy–Schur Boundary Divergence)**. -/
theorem summable_unramifiedSplitBesselIntegrand_iff_and_cauchySchur_boundary :
    (∀ {r a b₀ b₁ : ℂ}, r ≠ 0 → ‖r‖ < 1 → a ≠ 0 → b₀ ≠ 0 → b₁ ≠ 0 →
      (Summable (LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁) ↔
        ‖a * r * b₀‖ < 1 ∧ ‖a * r * b₁‖ < 1 ∧ ‖r / (a * b₀)‖ < 1 ∧ ‖r / (a * b₁)‖ < 1)) ∧
    (∀ {m : ℕ} {z : ℂ} {β : Fin m → ℂ} {j₀ : Fin m}, 1 ≤ ‖z * β j₀‖ →
      ¬ Summable (fun k : ℕ => z ^ k * CasselmanShalikaWhittaker.completeSymPoly m k β)) ∧
    (∀ {t : ℂ}, 1 ≤ ‖t‖ →
      ¬ Summable (fun k : ℕ => CasselmanShalikaWhittaker.completeSymPoly 2 k ![1, 1] *
        CasselmanShalikaWhittaker.completeSymPoly 2 k ![1, 1] * t ^ k)) ∧
    (1 ≤ ‖(3 / 4 : ℂ) * 2‖ ∧
      Summable (fun k : ℕ => (3 / 4 : ℂ) ^ k * CauchySchurSummation.macdonaldKernel2 2 2 1 k)) := by
  refine ⟨fun {r a b₀ b₁} _ hr1 ha hb₀ hb₁ => ?_, fun {m z β j₀} hge => ?_,
    fun {t} ht => ?_, CauchySchurSummation.summable_macdonaldKernel2_pole_cancel_counterexample⟩
  · refine ⟨fun hsum => ?_, fun ⟨h1, h2, h3, h4⟩ =>
      LocalBesselIdentity.summable_unramifiedSplitBesselIntegrand h1 h2 h3 h4⟩
    have hr2 : ‖r ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg r) hr1 (by omega)
    have hpos : Summable (fun k : ℕ =>
        (a * r) ^ k * CauchySchurSummation.macdonaldKernel2 (r ^ 2) b₀ b₁ k) := by
      refine (hsum.comp_injective Int.ofNat_injective).congr fun k => ?_
      change LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁ (k : ℤ) = _
      rw [unramifiedSplitBesselIntegrand_eq_bilateralMacdonaldTerm,
        CauchySchurSummation.bilateralMacdonaldTerm_ofNat]
    have hneg_inj : Function.Injective Int.negSucc := fun _ _ h => Int.negSucc.inj h
    have hneg_succ : Summable (fun k : ℕ => ((a * b₀ * b₁)⁻¹ * r) ^ (k + 1) *
        CauchySchurSummation.macdonaldKernel2 (r ^ 2) b₀ b₁ (k + 1)) := by
      refine (hsum.comp_injective hneg_inj).congr fun k => ?_
      change LocalBesselIdentity.unramifiedSplitBesselIntegrand r a b₀ b₁ (Int.negSucc k) = _
      rw [unramifiedSplitBesselIntegrand_eq_bilateralMacdonaldTerm,
        CauchySchurSummation.bilateralMacdonaldTerm_negSucc]
    have hneg : Summable (fun k : ℕ => ((a * b₀ * b₁)⁻¹ * r) ^ k *
        CauchySchurSummation.macdonaldKernel2 (r ^ 2) b₀ b₁ k) :=
      (summable_nat_add_iff 1).mp hneg_succ
    obtain ⟨hp0, hp1⟩ := (CauchySchurSummation.summable_macdonaldKernel2_mul_pow_iff hr2).mp hpos
    obtain ⟨hn0, hn1⟩ := (CauchySchurSummation.summable_macdonaldKernel2_mul_pow_iff hr2).mp hneg
    rw [show (a * b₀ * b₁)⁻¹ * r * b₀ = r / (a * b₁) by field_simp [ha, hb₀, hb₁]] at hn0
    rw [show (a * b₀ * b₁)⁻¹ * r * b₁ = r / (a * b₀) by field_simp [ha, hb₀, hb₁]] at hn1
    exact ⟨hp0, hp1, hn1, hn0⟩
  · simp_rw [← completeHomogEval_eq_completeSymPoly]
    exact CauchySchurSummation.not_summable_completeHomogEval_mul_pow_of_one_le_norm hge
  · intro hs
    refine CauchySchurSummation.not_summable_molienJacquet_ones_of_one_le_norm ht
      (hs.congr fun k => ?_)
    rw [← completeHomogEval_eq_completeSymPoly]
    ring
/-- **Sharpness Theorem 2 (Dropping Temperedness — Untempered Trivial Representation Divergence and
Central $L$-Pole)**. -/
theorem sharpness_untempered_trivial_divergence_and_pole {q : ℝ} (hq : 1 < q) :
    let hq0 : 0 < q := lt_trans zero_lt_one hq
    let s : ℂˣ := Units.mk0 (Real.sqrt q : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne')
    let r : ℂ := (Real.sqrt q : ℂ)⁻¹
    let β : SatakeEulerFactor.SatakeParams 2 := ![s, s⁻¹]
    ¬ SatakeEulerFactor.IsTemperedSatake β ∧
      (∀ n : ℤ, MacdonaldSphericalFormula.macdonaldGL2Diag r (β 0 : ℂ) (β 1 : ℂ) n = 1) ∧
      (∀ n : ℤ, LocalBesselIdentity.unramifiedSplitBesselIntegrand r 1 (β 0 : ℂ) (β 1 : ℂ) n = 1) ∧
      ¬ Summable (fun k : ℕ => ‖MacdonaldSphericalFormula.macdonaldGL2 r (β 0 : ℂ) (β 1 : ℂ) k‖) ∧
      ¬ Summable (LocalBesselIdentity.unramifiedSplitBesselIntegrand r 1 (β 0 : ℂ) (β 1 : ℂ)) ∧
      SatakeEulerFactor.splitRankinSelbergHalfInv r (SatakeEulerFactor.trivialSatake 1) β = 0 ∧
      LocalBesselIdentity.localLSplitGGP r 1 (β 0 : ℂ) (β 1 : ℂ) = 0 := by
  intro hq0 s r β
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hs_gt : 1 < Real.sqrt q := by simpa using Real.sqrt_lt_sqrt zero_le_one hq
  have hr_ne : r ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  have hr_add : 1 + r ^ 2 ≠ 0 := by
    rw [show r = ((Real.sqrt q)⁻¹ : ℝ) from (Complex.ofReal_inv _).symm]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (Real.sqrt q)⁻¹ ^ 2).ne'
  have hs0 : (β 0 : ℂ) = r⁻¹ := (inv_inv (Real.sqrt q : ℂ)).symm
  have hs1 : (β 1 : ℂ) = r := rfl
  have hbes_one : ∀ n : ℤ, LocalBesselIdentity.unramifiedSplitBesselIntegrand r 1
      (β 0 : ℂ) (β 1 : ℂ) n = 1 := fun n => by
    simpa [hs0, hs1] using
      LocalBesselIdentity.unramifiedSplitBesselIntegrand_untempered_trivial hr_ne hr_add n
  have hdiag_one : ∀ n : ℤ,
      MacdonaldSphericalFormula.macdonaldGL2Diag r (β 0 : ℂ) (β 1 : ℂ) n = 1 := fun n => by
    have hbr := unramifiedSplitBesselIntegrand_eq_zpow_mul_macdonaldGL2Diag hr_add 1
      (β 0 : ℂ) (β 1 : ℂ) n
    rw [hbes_one n, one_zpow, one_mul] at hbr
    exact hbr.symm
  refine ⟨fun htemp => ?_, hdiag_one, hbes_one, fun hsum => ?_, ?_, ?_, ?_⟩
  · have hn := htemp 0
    change ‖(Real.sqrt q : ℂ)‖ = 1 at hn
    rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hn
    linarith
  · have hconst : (fun k : ℕ => ‖MacdonaldSphericalFormula.macdonaldGL2 r (β 0 : ℂ) (β 1 : ℂ) k‖) =
        fun _ => (1 : ℝ) := funext fun k => by
      rw [← MacdonaldSphericalFormula.macdonaldGL2Diag_natCast, hdiag_one (k : ℤ), norm_one]
    rw [hconst] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  · rw [hs0, hs1]
    exact LocalBesselIdentity.not_summable_unramifiedSplitBesselIntegrand_untempered_trivial
      hr_ne hr_add
  · change (∏ i : Fin 1, ∏ j : Fin 2,
      (1 - ((SatakeEulerFactor.trivialSatake 1 i : ℂˣ) : ℂ) * (β j : ℂ) * r) * _) = 0
    rw [Fin.prod_univ_one, Fin.prod_univ_two, SatakeEulerFactor.trivialSatake_apply,
      Units.val_one, one_mul, hs0, inv_mul_cancel₀ hr_ne, sub_self, zero_mul, zero_mul]
  · rw [hs0, hs1]
    exact LocalBesselIdentity.localLSplitGGP_untempered_trivial_eq_zero hr_ne
/-- **Sharpness Theorem 3 (Dropping Hyperspecial Sphericality — Steinberg Iwahori Reducibility
Boundary Witness)**: at $\beta_0 = q \beta_1$ ($q \in \mathbb{C}^\times$, $q^{-2} \ne 1$),
`sphericalWhittakerCS` and `splitAdjointOneInv` vanish, whereas at $(\beta_1, \beta_0)$ one has
$W^{\mathrm{CS}}(\varpi^0) = 1 - q^{-2} \ne 0$. -/
theorem sharpness_steinberg_iwahori_whittaker_degeneracy {q qHalfInv : ℂ} (hq0 : q ≠ 0)
    (hq2 : (q⁻¹) ^ 2 ≠ 1) {β : SatakeEulerFactor.SatakeParams 2}
    (hstein : (β 0 : ℂ) = q * (β 1 : ℂ)) :
    (∀ lam : Fin 2 → ℤ, CasselmanShalikaWhittaker.sphericalWhittakerCS q⁻¹ qHalfInv β lam = 0) ∧
    CasselmanShalikaWhittaker.sphericalWhittakerCS q⁻¹ qHalfInv
        (SatakeEulerFactor.permuteSatake (Equiv.swap 0 1) β) 0 = 1 - (q⁻¹) ^ 2 ∧
    CasselmanShalikaWhittaker.sphericalWhittakerCS q⁻¹ qHalfInv
        (SatakeEulerFactor.permuteSatake (Equiv.swap 0 1) β) 0 ≠ 0 ∧
    SatakeEulerFactor.splitAdjointOneInv q⁻¹ β = 0 ∧
    (CasselmanShalikaWhittaker.casselmanShalikaFactor (1 / 2 : ℂ)
        ![Units.mk0 2 two_ne_zero, 1] = 0 ∧
      CasselmanShalikaWhittaker.casselmanShalikaFactor (1 / 2 : ℂ)
        ![1, Units.mk0 2 two_ne_zero] = 3 / 4) := by
  have hinv_mul : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0
  have hswap_rel : ((SatakeEulerFactor.permuteSatake (Equiv.swap 0 1) β 1 : ℂˣ) : ℂ) =
      q * ((SatakeEulerFactor.permuteSatake (Equiv.swap 0 1) β 0 : ℂˣ) : ℂ) := by
    simpa [SatakeEulerFactor.permuteSatake_apply] using hstein
  obtain ⟨hsw_eq, hsw_ne⟩ :=
    CasselmanShalikaWhittaker.casselmanShalikaFactor_two_swap_steinberg_ne_zero
      hinv_mul hq2 hswap_rel
  refine ⟨CasselmanShalikaWhittaker.sphericalWhittakerCS_eq_zero_of_steinberg hinv_mul qHalfInv
      (by decide : (0 : Fin 2) < 1) hstein, ?_, ?_, ?_,
    CasselmanShalikaWhittaker.casselmanShalikaFactor_steinberg_witness⟩
  · rw [CasselmanShalikaWhittaker.sphericalWhittakerCS_zero, hsw_eq]
  · rw [CasselmanShalikaWhittaker.sphericalWhittakerCS_zero]
    exact hsw_ne
  · rcases em (1 - q⁻¹ = 0) with hq1 | hq1
    · change (∏ i : Fin 2, ∏ j : Fin 2, (1 - (β i : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * q⁻¹)) = 0
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
        (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_)
      rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (β 0).ne_zero, one_mul]
      exact hq1
    · have hprod := (sphericalWhittakerCS_zero_and_whittakerUnitNormSq_bridge
        q⁻¹ qHalfInv β hq1).1
      rw [CasselmanShalikaWhittaker.sphericalWhittakerCS_eq_zero_of_steinberg hinv_mul qHalfInv
        (by decide : (0 : Fin 2) < 1) hstein 0, zero_mul] at hprod
      exact (mul_eq_zero.mp hprod.symm).resolve_left (pow_ne_zero 2 (inv_ne_zero hq1))

end ClassicalGroups.UnramifiedBesselRatio
