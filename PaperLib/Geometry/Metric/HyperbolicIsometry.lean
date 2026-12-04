module

public import PaperLib.Geometry.Group.Acylindrical
public import PaperLib.Geometry.Metric.CATZeroSplitting.Basic
public import PaperLib.Geometry.Metric.GromovHausdorff.InducedLength
public import PaperLib.Geometry.Metric.MorseStability
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Topology.MetricSpace.GromovProduct
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Isometries, Quasi-Convexity, and Approximate Fixed Sets

This file develops foundational metric-geometric notions for isometries of Gromov hyperbolic spaces:
punctured balls, $\alpha$-quasi-convexity, strong quasi-convexity, $\eta$-projections, local
quasi-geodesics, stable translation length, elliptic/loxodromic/parabolic classification, energy
and approximate fixed sets of isometry families, Gromov's two-step loxodromic criterion, the
$4\delta$ translation-length bound for elliptic isometries on length spaces, and the exact
displacement growth estimate along Gromov products. All results are proved under standard Lean
axioms.
-/

public section

namespace Metric

open scoped ENNReal

/-! ### 1. Punctured Balls, Quasi-Convexity, Projections, and Local Quasi-Geodesics -/

section QuasiConvexityAndLocalGeodesics

variable {X : Type*} [PseudoMetricSpace X]

/-- The punctured open ball $B(x, r) \setminus \{x\}$ of radius $r$ centered at $x$. -/
@[expose]
def puncturedBall (x : X) (r : ℝ) : Set X :=
  Metric.ball x r \ {x}

/-- Equational unfolding of `Metric.puncturedBall`. -/
theorem puncturedBall_def (x : X) (r : ℝ) :
    puncturedBall x r = Metric.ball x r \ {x} := rfl

/-- Membership characterization for `Metric.puncturedBall`. -/
@[simp]
theorem mem_puncturedBall {x y : X} {r : ℝ} :
    y ∈ puncturedBall x r ↔ y ∈ Metric.ball x r ∧ y ≠ x :=
  Set.mem_sdiff_singleton

/-- Every punctured ball is contained in the corresponding open ball. -/
theorem puncturedBall_subset_ball (x : X) (r : ℝ) :
    puncturedBall x r ⊆ Metric.ball x r :=
  Set.sdiff_subset

/-- The center never belongs to its own punctured ball. -/
theorem self_notMem_puncturedBall (x : X) (r : ℝ) :
    x ∉ puncturedBall x r :=
  fun h ↦ (mem_puncturedBall.mp h).2 rfl

/-- Monotonicity of punctured balls in the radius. -/
theorem puncturedBall_mono {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    puncturedBall x r₁ ⊆ puncturedBall x r₂ :=
  Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr)

/-- A subset $Y \subseteq X$ is $\alpha$-quasi-convex if every $x \in X$ has extended infimal
distance at most $\mathrm{ofReal}((y \mid y')_x + \alpha)$ to $Y$ for all $y, y' \in Y$. -/
@[expose]
def IsAlphaQuasiConvex (α : ℝ) (Y : Set X) : Prop :=
  ∀ x : X, ∀ y ∈ Y, ∀ y' ∈ Y,
    Metric.infEDist x Y ≤ ENNReal.ofReal (gromovProduct x y y' + α)

/-- Equational unfolding of `Metric.IsAlphaQuasiConvex`. -/
theorem isAlphaQuasiConvex_def (α : ℝ) (Y : Set X) :
    IsAlphaQuasiConvex α Y =
      (∀ x : X, ∀ y ∈ Y, ∀ y' ∈ Y,
        Metric.infEDist x Y ≤ ENNReal.ofReal (gromovProduct x y y' + α)) := rfl

/-- Characterization of `Metric.IsAlphaQuasiConvex`. -/
theorem isAlphaQuasiConvex_iff {α : ℝ} {Y : Set X} :
    IsAlphaQuasiConvex α Y ↔
      ∀ x : X, ∀ y ∈ Y, ∀ y' ∈ Y,
        Metric.infEDist x Y ≤ ENNReal.ofReal (gromovProduct x y y' + α) := Iff.rfl

/-- Monotonicity of $\alpha$-quasi-convexity in the parameter $\alpha$. -/
theorem IsAlphaQuasiConvex.mono {α₁ α₂ : ℝ} {Y : Set X}
    (h : IsAlphaQuasiConvex α₁ Y) (hα : α₁ ≤ α₂) :
    IsAlphaQuasiConvex α₂ Y := fun x y hy y' hy' ↦
  (h x y hy y' hy').trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- A subset $Y \subseteq X$ is $\delta$-strongly quasi-convex if it is $(2\delta)$-quasi-convex
and its induced intrinsic extended distance exceeds the ambient extended distance by at most
$8\delta$. -/
@[expose]
def IsStronglyQuasiConvex (δ : ℝ) (Y : Set X) : Prop :=
  IsAlphaQuasiConvex (2 * δ) Y ∧
    ∀ y y' : Y, GromovHausdorff.inducedLengthEDist Y y y' ≤
      edist y y' + ENNReal.ofReal (8 * δ)

/-- Equational unfolding of `Metric.IsStronglyQuasiConvex`. -/
theorem isStronglyQuasiConvex_def (δ : ℝ) (Y : Set X) :
    IsStronglyQuasiConvex δ Y =
      (IsAlphaQuasiConvex (2 * δ) Y ∧
        ∀ y y' : Y, GromovHausdorff.inducedLengthEDist Y y y' ≤
          edist y y' + ENNReal.ofReal (8 * δ)) := rfl

/-- Characterization of `Metric.IsStronglyQuasiConvex`. -/
theorem isStronglyQuasiConvex_iff {δ : ℝ} {Y : Set X} :
    IsStronglyQuasiConvex δ Y ↔
      IsAlphaQuasiConvex (2 * δ) Y ∧
        ∀ y y' : Y, GromovHausdorff.inducedLengthEDist Y y y' ≤
          edist y y' + ENNReal.ofReal (8 * δ) := Iff.rfl

/-- Strong $\delta$-quasi-convexity implies $(2\delta)$-quasi-convexity. -/
theorem IsStronglyQuasiConvex.isAlphaQuasiConvex {δ : ℝ} {Y : Set X}
    (h : IsStronglyQuasiConvex δ Y) : IsAlphaQuasiConvex (2 * δ) Y := h.1

/-- Intrinsic extended distance bound for strongly $\delta$-quasi-convex sets. -/
theorem IsStronglyQuasiConvex.inducedLengthEDist_le {δ : ℝ} {Y : Set X}
    (h : IsStronglyQuasiConvex δ Y) (y y' : Y) :
    GromovHausdorff.inducedLengthEDist Y y y' ≤ edist y y' + ENNReal.ofReal (8 * δ) := h.2 y y'

/-- Monotonicity of strong quasi-convexity in the parameter $\delta$. -/
theorem IsStronglyQuasiConvex.mono {δ₁ δ₂ : ℝ} {Y : Set X}
    (h : IsStronglyQuasiConvex δ₁ Y) (hδ : δ₁ ≤ δ₂) :
    IsStronglyQuasiConvex δ₂ Y :=
  ⟨h.1.mono (by linarith), fun y y' ↦
    (h.2 y y').trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))⟩

/-- A point $y \in Y$ is an $\eta$-projection of $x$ onto $Y$ if
$\mathrm{edist}(x, y) \le \mathrm{infEDist}(x, Y) + \mathrm{ofReal}(\eta)$. -/
@[expose]
def IsEtaProjection (η : ℝ) (x : X) (Y : Set X) (y : X) : Prop :=
  y ∈ Y ∧ edist x y ≤ Metric.infEDist x Y + ENNReal.ofReal η

/-- Equational unfolding of `Metric.IsEtaProjection`. -/
theorem isEtaProjection_def (η : ℝ) (x : X) (Y : Set X) (y : X) :
    IsEtaProjection η x Y y =
      (y ∈ Y ∧ edist x y ≤ Metric.infEDist x Y + ENNReal.ofReal η) := rfl

/-- Characterization of `Metric.IsEtaProjection`. -/
theorem isEtaProjection_iff {η : ℝ} {x : X} {Y : Set X} {y : X} :
    IsEtaProjection η x Y y ↔
      y ∈ Y ∧ edist x y ≤ Metric.infEDist x Y + ENNReal.ofReal η := Iff.rfl

/-- Monotonicity of $\eta$-projections in the slack parameter $\eta$. -/
theorem IsEtaProjection.mono {η₁ η₂ : ℝ} {x : X} {Y : Set X} {y : X}
    (h : IsEtaProjection η₁ x Y y) (hη : η₁ ≤ η₂) :
    IsEtaProjection η₂ x Y y :=
  ⟨h.1, h.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη))⟩

/-- Quasi-convexity projection inequality: if $Y$ is $\alpha$-quasi-convex with $0 \le \alpha$ and
$y$ is an $\eta$-projection of $x$ onto $Y$ ($0 \le \eta$), then $(x \mid y')_y \le \alpha + \eta$
for every $y' \in Y$. -/
theorem IsAlphaQuasiConvex.gromovProduct_le_of_isEtaProjection
    {α η : ℝ} {x : X} {Y : Set X} {y y' : X}
    (hY : IsAlphaQuasiConvex α Y) (hα : 0 ≤ α)
    (hy : IsEtaProjection η x Y y) (hη : 0 ≤ η) (hy' : y' ∈ Y) :
    gromovProduct y x y' ≤ α + η := by
  have h1 : edist x y ≤ ENNReal.ofReal (gromovProduct x y y' + α) + ENNReal.ofReal η :=
    hy.2.trans (add_le_add (hY x y hy.1 y' hy') le_rfl)
  have hnn : 0 ≤ gromovProduct x y y' + α := add_nonneg (gromovProduct_nonneg x y y') hα
  rw [edist_dist, ← ENNReal.ofReal_add hnn hη] at h1
  have hdist : dist x y ≤ gromovProduct x y y' + α + η :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn hη)).mp h1
  rw [gromovProduct_eq] at hdist ⊢
  rw [dist_comm y x]
  linarith

/-- A map $c : \mathbb{R} \to X$ is an $L$-local $(\kappa, \ell)$-quasi-geodesic on $I \subseteq
\mathbb{R}$ if its restriction to every subinterval $[a, b] \subseteq I$ of length $b - a \le L$
is a $(\kappa, \ell)$-quasi-isometric embedding. -/
@[expose]
def IsLocalQuasiGeodesic (L κ ℓ : ℝ) (I : Set ℝ) (c : ℝ → X) : Prop :=
  ∀ a b : ℝ, a ≤ b → b - a ≤ L → Set.Icc a b ⊆ I →
    IsQuasiIsometricEmbedding κ ℓ (fun t : Set.Icc a b ↦ c t.1)

/-- Equational unfolding of `Metric.IsLocalQuasiGeodesic`. -/
theorem isLocalQuasiGeodesic_def (L κ ℓ : ℝ) (I : Set ℝ) (c : ℝ → X) :
    IsLocalQuasiGeodesic L κ ℓ I c =
      (∀ a b : ℝ, a ≤ b → b - a ≤ L → Set.Icc a b ⊆ I →
        IsQuasiIsometricEmbedding κ ℓ (fun t : Set.Icc a b ↦ c t.1)) := rfl

/-- Characterization of `Metric.IsLocalQuasiGeodesic`. -/
theorem isLocalQuasiGeodesic_iff {L κ ℓ : ℝ} {I : Set ℝ} {c : ℝ → X} :
    IsLocalQuasiGeodesic L κ ℓ I c ↔
      ∀ a b : ℝ, a ≤ b → b - a ≤ L → Set.Icc a b ⊆ I →
        IsQuasiIsometricEmbedding κ ℓ (fun t : Set.Icc a b ↦ c t.1) := Iff.rfl

/-- On every short subinterval $[a, b] \subseteq I$ with $b - a \le L$, an $L$-local
$(\kappa, \ell)$-quasi-geodesic is a $(\kappa, \ell)$-quasi-geodesic. -/
theorem IsLocalQuasiGeodesic.isQuasiGeodesic {L κ ℓ : ℝ} {I : Set ℝ} {c : ℝ → X}
    (hc : IsLocalQuasiGeodesic L κ ℓ I c) {a b : ℝ} (hab : a ≤ b) (hL : b - a ≤ L)
    (hI : Set.Icc a b ⊆ I) :
    IsQuasiGeodesic κ ℓ c a b := by
  have hqi := hc a b hab hL hI
  refine isQuasiGeodesic_iff.mpr ⟨hab, hqi.one_le, hqi.nonneg, fun s hs t ht ↦ ?_⟩
  have h1 := hqi.le_dist ⟨s, hs⟩ ⟨t, ht⟩
  have h2 := hqi.dist_le ⟨s, hs⟩ ⟨t, ht⟩
  simpa only [Subtype.dist_eq, Real.dist_eq] using ⟨h1, h2⟩

/-- Monotonicity of local quasi-geodesics in the scale $L$, constants $(\kappa, \ell)$, and
domain $I$. -/
theorem IsLocalQuasiGeodesic.mono {L₁ L₂ κ₁ κ₂ ℓ₁ ℓ₂ : ℝ} {I₁ I₂ : Set ℝ} {c : ℝ → X}
    (hc : IsLocalQuasiGeodesic L₁ κ₁ ℓ₁ I₁ c) (hL : L₂ ≤ L₁) (hκ : κ₁ ≤ κ₂) (hℓ : ℓ₁ ≤ ℓ₂)
    (hI : I₂ ⊆ I₁) :
    IsLocalQuasiGeodesic L₂ κ₂ ℓ₂ I₂ c :=
  fun a b hab hbL hsub ↦ (hc a b hab (hbL.trans hL) (hsub.trans hI)).mono hκ hℓ

end QuasiConvexityAndLocalGeodesics

/-! ### 2. Isometry Classification, Stable Translation Length, Energy, and Approximate Fixed Sets -/

namespace IsometryAction

/-- Scoped tautological action of `X ≃ᵢ X` on `X`. -/
scoped instance instSMulIsometryEquiv (X : Type*) [PseudoEMetricSpace X] :
    SMul (X ≃ᵢ X) X where
  smul γ x := γ x

/-- Scoped multiplicative action of `X ≃ᵢ X` on `X`. -/
scoped instance instMulActionIsometryEquiv (X : Type*) [PseudoEMetricSpace X] :
    MulAction (X ≃ᵢ X) X where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Scoped isometric action instance for `X ≃ᵢ X` on `X`. -/
scoped instance instIsIsometricSMulIsometryEquiv (X : Type*) [PseudoEMetricSpace X] :
    IsIsometricSMul (X ≃ᵢ X) X where
  isometry_smul γ := γ.isometry

end IsometryAction

section IsometryClassification

open scoped Metric.IsometryAction

variable {X : Type*} [PseudoMetricSpace X]

/-- Canonical group homomorphism from `Multiplicative ℤ` to `X ≃ᵢ X` generated by `γ`. -/
@[expose]
def isometryZPowHom (γ : X ≃ᵢ X) : Multiplicative ℤ →* (X ≃ᵢ X) where
  toFun k := γ ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

/-- Evaluation of `Metric.isometryZPowHom` on `Multiplicative.ofAdd k`. -/
@[simp]
theorem isometryZPowHom_ofAdd (γ : X ≃ᵢ X) (k : ℤ) :
    isometryZPowHom γ (Multiplicative.ofAdd k) = γ ^ k := rfl

/-- Stable translation length
$\tau_{x_0}(\gamma) = \inf_{n \ge 1} \mathrm{dist}(x_0, \gamma^n x_0) / n$ of an isometry
$\gamma : X \simeqᵢ X$ at basepoint $x_0 \in X$. -/
@[expose]
noncomputable def isometryStableTranslationLength (γ : X ≃ᵢ X) (x₀ : X) : ℝ :=
  sInf (Set.range fun n : ℕ ↦ dist x₀ ((γ ^ (n + 1)) x₀) / ((n + 1 : ℕ) : ℝ))

/-- Equational unfolding of `Metric.isometryStableTranslationLength`. -/
theorem isometryStableTranslationLength_def (γ : X ≃ᵢ X) (x₀ : X) :
    isometryStableTranslationLength γ x₀ =
      sInf (Set.range fun n : ℕ ↦ dist x₀ ((γ ^ (n + 1)) x₀) / ((n + 1 : ℕ) : ℝ)) := rfl

/-- Identification of `Metric.isometryStableTranslationLength` with
`MulAction.stableTranslationLength` for the tautological action of `X ≃ᵢ X` on `X`. -/
theorem isometryStableTranslationLength_eq_mulAction (γ : X ≃ᵢ X) (x₀ : X) :
    isometryStableTranslationLength γ x₀ = MulAction.stableTranslationLength x₀ γ := rfl

/-- Identification of `Metric.isometryStableTranslationLength` with
`MulAction.stableTranslationLength` for the canonical `Multiplicative ℤ`-action generated by `γ`. -/
theorem isometryStableTranslationLength_eq_mulAction_zpow (γ : X ≃ᵢ X) (x₀ : X) :
    let inst : MulAction (Multiplicative ℤ) X := MulAction.compHom X (isometryZPowHom γ)
    isometryStableTranslationLength γ x₀ =
      @MulAction.stableTranslationLength (Multiplicative ℤ) X _ _ inst x₀
        (Multiplicative.ofAdd (1 : ℤ)) := by
  intro inst
  rw [isometryStableTranslationLength_def, @MulAction.stableTranslationLength_def]
  congr 2; ext n
  have hpow :
      ((Multiplicative.ofAdd (1 : ℤ)) ^ (n + 1) • x₀ : X) = (γ ^ (n + 1)) x₀ := by
    change (γ ^ Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ (n + 1))) x₀ =
      (γ ^ (n + 1)) x₀
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, zpow_natCast]
  rw [hpow]

/-- Nonnegativity of `Metric.isometryStableTranslationLength`. -/
theorem isometryStableTranslationLength_nonneg (γ : X ≃ᵢ X) (x₀ : X) :
    0 ≤ isometryStableTranslationLength γ x₀ :=
  MulAction.stableTranslationLength_nonneg x₀ γ

/-- Upper bound $\tau_{x_0}(\gamma) \le \mathrm{dist}(x_0, \gamma^n x_0) / n$ for $n \ge 1$. -/
theorem isometryStableTranslationLength_le_div (γ : X ≃ᵢ X) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    isometryStableTranslationLength γ x₀ ≤ dist x₀ ((γ ^ n) x₀) / (n : ℝ) :=
  MulAction.stableTranslationLength_le_div x₀ γ hn

/-- Linear lower bound $n \, \tau_{x_0}(\gamma) \le \mathrm{dist}(x_0, \gamma^n x_0)$ for
$n \in \mathbb{N}$. -/
theorem mul_isometryStableTranslationLength_le_dist_pow (γ : X ≃ᵢ X) (x₀ : X) (n : ℕ) :
    (n : ℝ) * isometryStableTranslationLength γ x₀ ≤ dist x₀ ((γ ^ n) x₀) :=
  MulAction.mul_stableTranslationLength_le_dist_pow x₀ γ n

/-- Single-step upper bound $\tau_{x_0}(\gamma) \le \mathrm{dist}(x_0, \gamma x_0)$. -/
theorem isometryStableTranslationLength_le_dist (γ : X ≃ᵢ X) (x₀ : X) :
    isometryStableTranslationLength γ x₀ ≤ dist x₀ (γ x₀) :=
  MulAction.stableTranslationLength_le_dist x₀ γ

/-- Independence of `Metric.isometryStableTranslationLength` from the choice of basepoint. -/
theorem isometryStableTranslationLength_eq_of_points (γ : X ≃ᵢ X) (x₀ x₁ : X) :
    isometryStableTranslationLength γ x₀ = isometryStableTranslationLength γ x₁ :=
  MulAction.stableTranslationLength_indep_basepoint x₀ x₁ γ

/-- The stable translation length of an isometry is bounded above by its translation length. -/
theorem isometryStableTranslationLength_le_translationLength (γ : X ≃ᵢ X) (x₀ : X) :
    isometryStableTranslationLength γ x₀ ≤ translationLength γ := by
  rw [translationLength_def]
  refine le_csInf ⟨dist x₀ (γ x₀), ⟨x₀, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  rw [isometryStableTranslationLength_eq_of_points γ x₀ x]
  exact isometryStableTranslationLength_le_dist γ x

/-- The stable translation length of the identity isometry is $0$. -/
@[simp]
theorem isometryStableTranslationLength_one (x₀ : X) :
    isometryStableTranslationLength (1 : X ≃ᵢ X) x₀ = 0 :=
  MulAction.stableTranslationLength_one (G := X ≃ᵢ X) x₀

/-- Inversion invariance of `Metric.isometryStableTranslationLength`. -/
@[simp]
theorem isometryStableTranslationLength_inv (γ : X ≃ᵢ X) (x₀ : X) :
    isometryStableTranslationLength γ⁻¹ x₀ = isometryStableTranslationLength γ x₀ :=
  MulAction.stableTranslationLength_inv x₀ γ

/-- An isometry with a bounded forward orbit has stable translation length $0$. -/
theorem isometryStableTranslationLength_eq_zero_of_bounded (γ : X ≃ᵢ X) (x₀ : X)
    (hbdd : Bornology.IsBounded (Set.range fun n : ℕ ↦ (γ ^ n) x₀)) :
    isometryStableTranslationLength γ x₀ = 0 := by
  refine le_antisymm ?_ (isometryStableTranslationLength_nonneg γ x₀)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ε)
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hle := isometryStableTranslationLength_le_div γ x₀ hn1
  have hdist : dist x₀ ((γ ^ (n + 1)) x₀) ≤ R := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hR ⟨n + 1, rfl⟩)
  have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
  have hdiv : R / ((n + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hnR]
    have h1 : R < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    have h2 : (n : ℝ) * ε < ((n + 1 : ℕ) : ℝ) * ε :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) hε
    linarith
  have hdiv2 : dist x₀ ((γ ^ (n + 1)) x₀) / ((n + 1 : ℕ) : ℝ) ≤ R / ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hdist hnR.le
  linarith

/-- An isometry $\gamma : X \simeqᵢ X$ is elliptic if every cyclic orbit
$\{\gamma^n x : n \in \mathbb{Z}\}$ is bounded. -/
@[expose]
def IsEllipticIsometry (γ : X ≃ᵢ X) : Prop :=
  ∀ x : X, Bornology.IsBounded (Set.range fun n : ℤ ↦ (γ ^ n) x)

/-- Equational unfolding of `Metric.IsEllipticIsometry`. -/
theorem isEllipticIsometry_def (γ : X ≃ᵢ X) :
    IsEllipticIsometry γ =
      (∀ x : X, Bornology.IsBounded (Set.range fun n : ℤ ↦ (γ ^ n) x)) := rfl

/-- Characterization of `Metric.IsEllipticIsometry`. -/
theorem isEllipticIsometry_iff {γ : X ≃ᵢ X} :
    IsEllipticIsometry γ ↔
      ∀ x : X, Bornology.IsBounded (Set.range fun n : ℤ ↦ (γ ^ n) x) := Iff.rfl

/-- On a nonempty space, $\gamma$ is elliptic iff some point has a bounded cyclic orbit. -/
theorem isEllipticIsometry_iff_exists_isBounded [Nonempty X] {γ : X ≃ᵢ X} :
    IsEllipticIsometry γ ↔ ∃ x : X, Bornology.IsBounded (Set.range fun n : ℤ ↦ (γ ^ n) x) := by
  refine ⟨fun h ↦ let ⟨x⟩ := ‹Nonempty X›; ⟨x, h x⟩, fun ⟨x, hx⟩ y ↦ ?_⟩
  obtain ⟨R, hR⟩ := hx.subset_closedBall x
  rw [Metric.isBounded_iff_subset_closedBall y]
  refine ⟨2 * dist y x + R, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall]
  have htri := dist_triangle4 ((γ ^ n) y) ((γ ^ n) x) x y
  have hiso : dist ((γ ^ n) y) ((γ ^ n) x) = dist y x := (γ ^ n).dist_eq y x
  have hmem : dist ((γ ^ n) x) x ≤ R := Metric.mem_closedBall.mp (hR ⟨n, rfl⟩)
  rw [dist_comm x y] at htri
  dsimp only
  linarith

/-- Every elliptic isometry has stable translation length $0$ at every point. -/
theorem IsEllipticIsometry.isometryStableTranslationLength_eq_zero {γ : X ≃ᵢ X}
    (hγ : IsEllipticIsometry γ) (x₀ : X) :
    isometryStableTranslationLength γ x₀ = 0 := by
  refine isometryStableTranslationLength_eq_zero_of_bounded γ x₀ ?_
  exact (hγ x₀).subset (by rintro _ ⟨n, rfl⟩; exact ⟨(n : ℤ), rfl⟩)

/-- The identity isometry is elliptic. -/
theorem isEllipticIsometry_one : IsEllipticIsometry (1 : X ≃ᵢ X) := fun x ↦ by
  rw [Metric.isBounded_iff_subset_closedBall x]
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp

/-- Inversion invariance of ellipticity for isometries. -/
@[simp]
theorem isEllipticIsometry_inv_iff {γ : X ≃ᵢ X} :
    IsEllipticIsometry γ⁻¹ ↔ IsEllipticIsometry γ := by
  have hrange : ∀ x : X,
      (Set.range fun n : ℤ ↦ (γ⁻¹ ^ n) x) = (Set.range fun n : ℤ ↦ (γ ^ n) x) := fun x ↦ by
    ext y; simp only [Set.mem_range, inv_zpow]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using hn⟩, fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using hn⟩⟩
  simp only [isEllipticIsometry_iff, hrange]

/-- An isometry $\gamma : X \simeqᵢ X$ is loxodromic if its stable translation length is strictly
positive at some basepoint. -/
@[expose]
def IsLoxodromicIsometry (γ : X ≃ᵢ X) : Prop :=
  ∃ x : X, 0 < isometryStableTranslationLength γ x

/-- Equational unfolding of `Metric.IsLoxodromicIsometry`. -/
theorem isLoxodromicIsometry_def (γ : X ≃ᵢ X) :
    IsLoxodromicIsometry γ = (∃ x : X, 0 < isometryStableTranslationLength γ x) := rfl

/-- Characterization of `Metric.IsLoxodromicIsometry`. -/
theorem isLoxodromicIsometry_iff {γ : X ≃ᵢ X} :
    IsLoxodromicIsometry γ ↔ ∃ x : X, 0 < isometryStableTranslationLength γ x := Iff.rfl

/-- On a nonempty space, $\gamma$ is loxodromic iff its stable translation length is positive at
every point. -/
theorem isLoxodromicIsometry_iff_forall [Nonempty X] {γ : X ≃ᵢ X} :
    IsLoxodromicIsometry γ ↔ ∀ x : X, 0 < isometryStableTranslationLength γ x :=
  ⟨fun ⟨x₀, hx₀⟩ x ↦ isometryStableTranslationLength_eq_of_points γ x x₀ ▸ hx₀,
    fun h ↦ let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, h x₀⟩⟩

/-- A loxodromic isometry witnesses nonemptiness of the ambient space. -/
theorem IsLoxodromicIsometry.nonempty {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) : Nonempty X :=
  ⟨hγ.choose⟩

/-- Loxodromic isometries are never elliptic. -/
theorem IsLoxodromicIsometry.not_isEllipticIsometry {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) :
    ¬ IsEllipticIsometry γ := fun hell ↦ by
  obtain ⟨x, hx⟩ := hγ
  rw [hell.isometryStableTranslationLength_eq_zero x] at hx
  exact lt_irrefl 0 hx

/-- Elliptic isometries are never loxodromic. -/
theorem IsEllipticIsometry.not_isLoxodromicIsometry {γ : X ≃ᵢ X} (hγ : IsEllipticIsometry γ) :
    ¬ IsLoxodromicIsometry γ := fun hlox ↦ hlox.not_isEllipticIsometry hγ

/-- A loxodromic isometry has strictly positive translation length. -/
theorem IsLoxodromicIsometry.translationLength_pos {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) :
    0 < translationLength γ := by
  obtain ⟨x, hx⟩ := hγ
  exact hx.trans_le (isometryStableTranslationLength_le_translationLength γ x)

/-- The inverse of a loxodromic isometry is loxodromic. -/
theorem IsLoxodromicIsometry.inv {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) :
    IsLoxodromicIsometry γ⁻¹ := by
  obtain ⟨x, hx⟩ := hγ
  exact ⟨x, by simpa using hx⟩

/-- Inversion invariance of loxodromicity for isometries. -/
@[simp]
theorem isLoxodromicIsometry_inv_iff {γ : X ≃ᵢ X} :
    IsLoxodromicIsometry γ⁻¹ ↔ IsLoxodromicIsometry γ :=
  ⟨fun h ↦ inv_inv γ ▸ h.inv, fun h ↦ h.inv⟩

/-- An isometry $\gamma : X \simeqᵢ X$ is parabolic if it is neither elliptic nor loxodromic. -/
@[expose]
def IsParabolicIsometry (γ : X ≃ᵢ X) : Prop :=
  ¬ IsEllipticIsometry γ ∧ ¬ IsLoxodromicIsometry γ

/-- Equational unfolding of `Metric.IsParabolicIsometry`. -/
theorem isParabolicIsometry_def (γ : X ≃ᵢ X) :
    IsParabolicIsometry γ = (¬ IsEllipticIsometry γ ∧ ¬ IsLoxodromicIsometry γ) := rfl

/-- Characterization of `Metric.IsParabolicIsometry`. -/
theorem isParabolicIsometry_iff {γ : X ≃ᵢ X} :
    IsParabolicIsometry γ ↔ ¬ IsEllipticIsometry γ ∧ ¬ IsLoxodromicIsometry γ := Iff.rfl

/-- Parabolic isometries are not elliptic. -/
theorem IsParabolicIsometry.not_isEllipticIsometry {γ : X ≃ᵢ X} (hγ : IsParabolicIsometry γ) :
    ¬ IsEllipticIsometry γ := hγ.1

/-- Parabolic isometries are not loxodromic. -/
theorem IsParabolicIsometry.not_isLoxodromicIsometry {γ : X ≃ᵢ X} (hγ : IsParabolicIsometry γ) :
    ¬ IsLoxodromicIsometry γ := hγ.2

/-- Every parabolic isometry has stable translation length $0$ at every point. -/
theorem IsParabolicIsometry.isometryStableTranslationLength_eq_zero {γ : X ≃ᵢ X}
    (hγ : IsParabolicIsometry γ) (x₀ : X) :
    isometryStableTranslationLength γ x₀ = 0 := by
  refine le_antisymm ?_ (isometryStableTranslationLength_nonneg γ x₀)
  by_contra! hpos
  exact hγ.2 ⟨x₀, hpos⟩

/-- Classification trichotomy for isometries: every $\gamma : X \simeqᵢ X$ is elliptic, parabolic,
or loxodromic. -/
theorem isometry_trichotomy (γ : X ≃ᵢ X) :
    IsEllipticIsometry γ ∨ IsParabolicIsometry γ ∨ IsLoxodromicIsometry γ := by
  by_cases hell : IsEllipticIsometry γ
  · exact Or.inl hell
  · by_cases hlox : IsLoxodromicIsometry γ
    · exact Or.inr (Or.inr hlox)
    · exact Or.inr (Or.inl ⟨hell, hlox⟩)

/-- The energy $\inf_{x \in X} \sup_{\gamma \in U} \mathrm{edist}(\gamma x, x)$ of a set $U$ of
isometries. -/
@[expose]
noncomputable def isometrySetEnergy (U : Set (X ≃ᵢ X)) : ℝ≥0∞ :=
  ⨅ x : X, ⨆ γ ∈ U, edist (γ x) x

/-- Equational unfolding of `Metric.isometrySetEnergy`. -/
theorem isometrySetEnergy_def (U : Set (X ≃ᵢ X)) :
    isometrySetEnergy U = ⨅ x : X, ⨆ γ ∈ U, edist (γ x) x := rfl

/-- Energy of a singleton set $\{\gamma\}$ of isometries. -/
theorem isometrySetEnergy_singleton (γ : X ≃ᵢ X) :
    isometrySetEnergy {γ} = ⨅ x : X, edist (γ x) x := by
  simp only [isometrySetEnergy_def, Set.mem_singleton_iff, iSup_iSup_eq_left]

/-- On a nonempty space, the energy of $\{\gamma\}$ equals $\mathrm{ofReal}(\tau(\gamma))$. -/
theorem isometrySetEnergy_singleton_eq_ofReal_translationLength [Nonempty X] (γ : X ≃ᵢ X) :
    isometrySetEnergy {γ} = ENNReal.ofReal (translationLength γ) := by
  rw [isometrySetEnergy_singleton]
  refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hnn : 0 ≤ sInf (Set.range fun x : X ↦ dist x (γ x)) :=
      translationLength_def γ ▸ translationLength_nonneg γ
    rw [translationLength_def]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (lt_add_of_pos_right (sInf (Set.range fun x : X ↦ dist x (γ x))) (NNReal.coe_pos.mpr hε))
    refine iInf_le_of_le x ?_
    rw [edist_dist, dist_comm (γ x) x, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal hx.le
  · rw [edist_dist, dist_comm (γ x) x]
    exact ENNReal.ofReal_le_ofReal (translationLength_le_dist γ x)

/-- Monotonicity of `Metric.isometrySetEnergy` with respect to set inclusion. -/
theorem isometrySetEnergy_mono {U V : Set (X ≃ᵢ X)} (hUV : U ⊆ V) :
    isometrySetEnergy U ≤ isometrySetEnergy V :=
  iInf_mono fun _ ↦ iSup₂_le fun γ hγ ↦ le_iSup₂_of_le γ (hUV hγ) le_rfl

/-- The $d$-approximate fixed set
$\{x \in X : \forall \gamma \in U,\, \mathrm{dist}(\gamma x, x) \le d\}$ of a set $U$ of
isometries. -/
@[expose]
def approxFix (U : Set (X ≃ᵢ X)) (d : ℝ) : Set X :=
  {x : X | ∀ γ ∈ U, dist (γ x) x ≤ d}

/-- Equational unfolding of `Metric.approxFix`. -/
theorem approxFix_def (U : Set (X ≃ᵢ X)) (d : ℝ) :
    approxFix U d = {x : X | ∀ γ ∈ U, dist (γ x) x ≤ d} := rfl

/-- Membership characterization for `Metric.approxFix`. -/
@[simp]
theorem mem_approxFix {U : Set (X ≃ᵢ X)} {d : ℝ} {x : X} :
    x ∈ approxFix U d ↔ ∀ γ ∈ U, dist (γ x) x ≤ d := Iff.rfl

/-- Approximate fixed sets are closed. -/
theorem isClosed_approxFix (U : Set (X ≃ᵢ X)) (d : ℝ) :
    IsClosed (approxFix U d) := by
  have heq : approxFix U d = ⋂ γ ∈ U, {x : X | dist (γ x) x ≤ d} := by
    ext x; simp only [mem_approxFix, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_biInter fun γ _ ↦
    isClosed_le (γ.continuous.dist continuous_id) continuous_const

/-- Monotonicity of `Metric.approxFix` in the displacement threshold $d$. -/
theorem approxFix_mono {U : Set (X ≃ᵢ X)} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    approxFix U d₁ ⊆ approxFix U d₂ :=
  fun _ hx γ hγ ↦ (hx γ hγ).trans hd

/-- Antitonicity of `Metric.approxFix` in the set of isometries $U$. -/
theorem approxFix_anti {U V : Set (X ≃ᵢ X)} (hUV : U ⊆ V) (d : ℝ) :
    approxFix V d ⊆ approxFix U d :=
  fun _ hx γ hγ ↦ hx γ (hUV hγ)

/-- The $d$-approximate fixed set $\{x \in X : \mathrm{dist}(\gamma x, x) \le d\}$ of a single
isometry $\gamma : X \simeqᵢ X$. -/
@[expose]
def approxFixSingle (γ : X ≃ᵢ X) (d : ℝ) : Set X :=
  approxFix {γ} d

/-- Equational unfolding of `Metric.approxFixSingle`. -/
theorem approxFixSingle_def (γ : X ≃ᵢ X) (d : ℝ) :
    approxFixSingle γ d = approxFix {γ} d := rfl

/-- Membership characterization for `Metric.approxFixSingle`. -/
@[simp]
theorem mem_approxFixSingle_iff {γ : X ≃ᵢ X} {d : ℝ} {x : X} :
    x ∈ approxFixSingle γ d ↔ dist (γ x) x ≤ d := by
  simp only [approxFixSingle_def, mem_approxFix, Set.mem_singleton_iff, forall_eq]

/-- Approximate fixed sets of a single isometry are closed. -/
theorem isClosed_approxFixSingle (γ : X ≃ᵢ X) (d : ℝ) :
    IsClosed (approxFixSingle γ d) :=
  isClosed_approxFix {γ} d

/-- Monotonicity of `Metric.approxFixSingle` in the displacement threshold $d$. -/
theorem approxFixSingle_mono {γ : X ≃ᵢ X} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    approxFixSingle γ d₁ ⊆ approxFixSingle γ d₂ :=
  approxFix_mono hd

/-- Membership characterization for `Metric.approxFixSingle` of the inverse isometry. -/
theorem mem_approxFixSingle_inv_iff {γ : X ≃ᵢ X} {d : ℝ} {x : X} :
    x ∈ approxFixSingle γ⁻¹ d ↔ γ⁻¹ x ∈ approxFixSingle γ d := by
  rw [mem_approxFixSingle_iff, mem_approxFixSingle_iff]
  have h : γ (γ⁻¹ x) = x := γ.apply_symm_apply x
  rw [h, dist_comm]

end IsometryClassification

/-! ### 3. Gromov Two-Step Lemma, Elliptic Translation Bound, and Displacement Growth -/

section HyperbolicIsometryLemmas

open scoped Metric.IsometryAction

variable {X : Type*} [PseudoMetricSpace X]

/-- **Gromov Two-Step Stable Length Lemma**: in a $\delta$-hyperbolic space, if
$\mathrm{dist}(y, \gamma^2 y) > \mathrm{dist}(y, \gamma y) + 2\delta$, then for all $n \ge 1$,
$\mathrm{dist}(y, \gamma^n y) \ge \mathrm{dist}(y, \gamma y) +
(n - 1)(\mathrm{dist}(y, \gamma^2 y) - \mathrm{dist}(y, \gamma y) - 2\delta)$. -/
theorem isometry_dist_pow_ge_of_dist_sq_gt {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (γ : X ≃ᵢ X) (y : X) (hgt : dist y ((γ ^ 2) y) > dist y (γ y) + 2 * δ) :
    ∀ n : ℕ, 1 ≤ n → dist y ((γ ^ n) y) ≥
      dist y (γ y) + ((n : ℝ) - 1) * (dist y ((γ ^ 2) y) - dist y (γ y) - 2 * δ) := by
  let ε : ℝ := dist y ((γ ^ 2) y) - dist y (γ y) - 2 * δ
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hsq : dist (γ y) ((γ ^ 2) y) = dist y (γ y) := by
    rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
  have hstep : ∀ n : ℕ, ε ≤ dist y ((γ ^ (n + 1)) y) - dist y ((γ ^ n) y) := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, IsometryEquiv.coe_one, id_eq, dist_self, sub_zero, Nat.zero_add,
        pow_one]
      linarith [dist_triangle y (γ y) ((γ ^ 2) y), hδ.nonneg]
    | succ m ih =>
      have hgp := hδ.le_gromovProduct (γ y) y ((γ ^ (m + 2)) y) ((γ ^ 2) y)
      have h1 : dist (γ y) ((γ ^ (m + 2)) y) = dist y ((γ ^ (m + 1)) y) := by
        rw [pow_succ', IsometryEquiv.mul_apply, γ.dist_eq]
      have h3 : dist ((γ ^ (m + 2)) y) ((γ ^ 2) y) = dist y ((γ ^ m) y) := by
        rw [show (γ ^ (m + 2)) y = (γ ^ 2) ((γ ^ m) y) by
          rw [← IsometryEquiv.mul_apply, ← pow_add, add_comm 2 m], (γ ^ 2).dist_eq, dist_comm]
      have h02 : 2 * gromovProduct (γ y) y ((γ ^ 2) y) = dist y (γ y) - 2 * δ - ε := by
        rw [gromovProduct_eq, dist_comm (γ y) y, hsq]; dsimp only [ε]; ring
      have h0n : 2 * gromovProduct (γ y) y ((γ ^ (m + 2)) y) =
          dist y (γ y) + dist y ((γ ^ (m + 1)) y) - dist y ((γ ^ (m + 2)) y) := by
        rw [gromovProduct_eq, dist_comm (γ y) y, h1]; ring
      have hn2 : 2 * gromovProduct (γ y) ((γ ^ (m + 2)) y) ((γ ^ 2) y) =
          dist y ((γ ^ (m + 1)) y) + dist y (γ y) - dist y ((γ ^ m) y) := by
        rw [gromovProduct_eq, h1, hsq, h3]; ring
      rcases min_le_iff.mp (by linarith :
          min (gromovProduct (γ y) y ((γ ^ (m + 2)) y))
            (gromovProduct (γ y) ((γ ^ (m + 2)) y) ((γ ^ 2) y)) ≤
            gromovProduct (γ y) y ((γ ^ 2) y) + δ) with hA | hB
      · have hA2 : 2 * gromovProduct (γ y) y ((γ ^ (m + 2)) y) ≤
            2 * gromovProduct (γ y) y ((γ ^ 2) y) + 2 * δ := by linarith
        linarith
      · exfalso
        have hB2 : 2 * gromovProduct (γ y) ((γ ^ (m + 2)) y) ((γ ^ 2) y) ≤
            2 * gromovProduct (γ y) y ((γ ^ 2) y) + 2 * δ := by linarith
        linarith
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt1
    · obtain rfl : k = 0 := by omega
      simp
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      have hs := hstep k
      push_cast
      linarith

/-- Under the Gromov two-step condition, the stable translation length is bounded below by
$\mathrm{dist}(y, \gamma^2 y) - \mathrm{dist}(y, \gamma y) - 2\delta > 0$. -/
theorem isometryStableTranslationLength_ge_of_dist_sq_gt {δ : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X) (y : X)
    (hgt : dist y ((γ ^ 2) y) > dist y (γ y) + 2 * δ) :
    isometryStableTranslationLength γ y ≥ dist y ((γ ^ 2) y) - dist y (γ y) - 2 * δ := by
  let ε : ℝ := dist y ((γ ^ 2) y) - dist y (γ y) - 2 * δ
  have hsq : dist (γ y) ((γ ^ 2) y) = dist y (γ y) := by
    rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
  have hε_le : ε ≤ dist y (γ y) := by
    dsimp only [ε]
    linarith [dist_triangle y (γ y) ((γ ^ 2) y), hδ.nonneg]
  rw [isometryStableTranslationLength_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  dsimp only
  have hpow := isometry_dist_pow_ge_of_dist_sq_gt hδ γ y hgt (n + 1) (Nat.succ_pos n)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [le_div_iff₀ hn_pos]
  have hcast : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
  rw [hcast] at hpow
  nlinarith

/-- Gromov's two-step loxodromic criterion: if
$\mathrm{dist}(y, \gamma^2 y) > \mathrm{dist}(y, \gamma y) +
  2\delta$, then $\gamma$ is loxodromic. -/
theorem isLoxodromicIsometry_of_dist_sq_gt {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (γ : X ≃ᵢ X) (y : X) (hgt : dist y ((γ ^ 2) y) > dist y (γ y) + 2 * δ) :
    IsLoxodromicIsometry γ :=
  ⟨y, lt_of_lt_of_le (by linarith) (isometryStableTranslationLength_ge_of_dist_sq_gt hδ γ y hgt)⟩

/-- Contrapositive of Gromov's two-step criterion: if
$\mathrm{dist}(y, \gamma^2 y) > \mathrm{dist}(y, \gamma y) + 2\delta$, then $\gamma$ is not
elliptic. -/
theorem not_isEllipticIsometry_of_dist_sq_gt {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (γ : X ≃ᵢ X) (y : X) (hgt : dist y ((γ ^ 2) y) > dist y (γ y) + 2 * δ) :
    ¬ IsEllipticIsometry γ :=
  (isLoxodromicIsometry_of_dist_sq_gt hδ γ y hgt).not_isEllipticIsometry

private lemma exists_almost_midpoint_of_isLengthSpace [TauCeti.IsLengthSpace X]
    (x y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : X, dist m x ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · refine ⟨x, ?_, ?_⟩
    · rw [dist_self, ← h0]; linarith
    · rw [← h0]; linarith
  · obtain ⟨σ, hσ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
      (x := x) (y := y) (r := dist x y + ε) (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ dist x (σ t)) (Set.Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hσ.continuousOn
    have hmem : dist x y / 2 ∈ Set.Icc (dist x (σ 0)) (dist x (σ 1)) := by
      rw [hσ.source, hσ.target, dist_self]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc zero_le_one hcont hmem
    dsimp only at hdt
    refine ⟨σ t, ?_, ?_⟩
    · rw [dist_comm, hdt]; linarith
    · have hle1 : edist x (σ t) ≤ eVariationOn σ (Set.Icc 0 t) := by
        simpa only [hσ.source] using
          eVariationOn.edist_le σ (Set.left_mem_Icc.2 ht.1) (Set.right_mem_Icc.2 ht.1)
      have hle2 : edist (σ t) y ≤ eVariationOn σ (Set.Icc t 1) := by
        simpa only [hσ.target] using
          eVariationOn.edist_le σ (Set.left_mem_Icc.2 ht.2) (Set.right_mem_Icc.2 ht.2)
      have hsplit := eVariationOn.Icc_add_Icc σ (s := Set.univ) ht.1 ht.2 (Set.mem_univ t)
      rw [Set.univ_inter, Set.univ_inter, Set.univ_inter] at hsplit
      have hsum_ed : edist x (σ t) + edist (σ t) y < ENNReal.ofReal (dist x y + ε) :=
        (add_le_add hle1 hle2).trans_lt (hsplit ▸ hvar)
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hsum_ed
      rw [hdt] at hsum_ed
      linarith

/-- **Elliptic Translation Length Bound**: on a $\delta$-hyperbolic length space (nonempty),
every elliptic isometry $\gamma$ satisfies $\tau(\gamma) \le 4\delta$. -/
theorem translationLength_le_four_mul_delta_of_isElliptic
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) [TauCeti.IsLengthSpace X] [Nonempty X]
    {γ : X ≃ᵢ X} (hγ : IsEllipticIsometry γ) :
    translationLength γ ≤ 4 * δ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let S : Set X := Set.range fun n : ℤ ↦ (γ ^ n) x₀
  have hSne : S.Nonempty := ⟨x₀, ⟨0, rfl⟩⟩
  have hSbd : Bornology.IsBounded S := hγ x₀
  have hSinv : γ '' S = S := by
    ext z; simp only [Set.mem_image, S, Set.mem_range]
    refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨(γ ^ (n - 1)) x₀, ⟨n - 1, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, by rw [← IsometryEquiv.mul_apply, ← zpow_one_add, add_comm 1 n]⟩
    · rw [← hn, ← IsometryEquiv.mul_apply, ← zpow_one_add, add_sub_cancel]
  let r : X → ℝ := fun z ↦ sSup (dist z '' S)
  have hbdd : ∀ z : X, BddAbove (dist z '' S) := fun z ↦ by
    obtain ⟨C, hC⟩ := hSbd.subset_closedBall z
    refine ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hC hs)
  have hr_nn : ∀ z : X, 0 ≤ r z := fun z ↦ by
    obtain ⟨s₀, hs₀⟩ := hSne
    exact dist_nonneg.trans (le_csSup (hbdd z) ⟨s₀, hs₀, rfl⟩)
  have hr_inv : ∀ z : X, r (γ z) = r z := fun z ↦ by
    dsimp only [r]; congr 1
    conv_lhs => rw [← hSinv]
    rw [Set.image_image]
    simp only [γ.dist_eq]
  let R₀ : ℝ := sInf (Set.range r)
  have hR₀_le : ∀ z : X, R₀ ≤ r z := fun z ↦
    csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact hr_nn w⟩ ⟨z, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt (Set.range_nonempty r) (show R₀ < R₀ + ε / 16 by linarith)
  suffices hdy : dist y (γ y) < 4 * δ + ε from (translationLength_le_dist γ y).trans_lt hdy
  obtain ⟨m, hmy, hmgy⟩ :=
    exists_almost_midpoint_of_isLengthSpace y (γ y) (by linarith : 0 < ε / 16)
  have htri_y : dist y (γ y) ≤ dist m y + dist m (γ y) := by
    simpa only [dist_comm m y] using dist_triangle y m (γ y)
  have hrm : R₀ - ε / 16 < r m := by linarith [hR₀_le m]
  obtain ⟨_, ⟨s, hs, rfl⟩, hms⟩ := exists_lt_of_lt_csSup (hSne.image (dist m)) hrm
  have hys : dist y s ≤ r y := le_csSup (hbdd y) ⟨s, hs, rfl⟩
  have hgys : dist (γ y) s ≤ r y := by
    rw [← hr_inv y]
    exact le_csSup (hbdd (γ y)) ⟨s, hs, rfl⟩
  have hgp0 : gromovProduct m y (γ y) ≤ ε / 16 := by
    rw [gromovProduct_eq]; linarith
  have hhyp := hδ.le_gromovProduct m y s (γ y)
  rcases min_le_iff.mp (by linarith : min (gromovProduct m y s) (gromovProduct m s (γ y)) ≤
      δ + ε / 16) with h1 | h2
  · rw [gromovProduct_eq] at h1
    linarith
  · rw [gromovProduct_eq, dist_comm s (γ y)] at h2
    linarith

/-- **Exact Displacement Growth Lemma**: in a $\delta$-hyperbolic space, if
$(x \mid z)_m \le \varepsilon / 2$ ($\varepsilon \ge 0$) and
$\mathrm{dist}(m, \gamma m) > \max(\mathrm{dist}(z, \gamma z) + 2\delta + \varepsilon, 3\delta +
\varepsilon)$,
then $\mathrm{dist}(x, \gamma x) \ge 2\,\mathrm{dist}(x, m) +
\mathrm{dist}(m, \gamma m) - 6\delta - 2\varepsilon$. -/
theorem dist_isometry_ge_of_gromovProduct_le {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (γ : X ≃ᵢ X) {x m z : X} {ε : ℝ} (hgp : gromovProduct m x z ≤ ε / 2)
    (hm_gt : dist m (γ m) > max (dist z (γ z) + 2 * δ + ε) (3 * δ + ε)) :
    dist x (γ x) ≥ 2 * dist x m + dist m (γ m) - 6 * δ - 2 * ε := by
  have hm_z : dist z (γ z) + 2 * δ + ε < dist m (γ m) := (max_lt_iff.mp hm_gt).1
  have hm_3δ : 3 * δ + ε < dist m (γ m) := (max_lt_iff.mp hm_gt).2
  have h1 : gromovProduct m x (γ m) ≤ δ + ε / 2 := by
    have hhyp := hδ.le_gromovProduct m x (γ m) z
    rcases min_le_iff.mp (by linarith :
        min (gromovProduct m x (γ m)) (gromovProduct m (γ m) z) ≤ δ + ε / 2) with hA | hB
    · exact hA
    · exfalso
      rw [gromovProduct_eq] at hB
      have htri := dist_triangle (γ m) (γ z) z
      rw [γ.dist_eq m z, dist_comm (γ z) z] at htri
      linarith
  have h2 : gromovProduct (γ m) (γ x) m ≤ δ + ε / 2 := by
    have hgp_iso : gromovProduct (γ m) (γ x) (γ z) ≤ ε / 2 := by
      simpa only [γ.gromovProduct_eq] using hgp
    have hhyp := hδ.le_gromovProduct (γ m) (γ x) m (γ z)
    rcases min_le_iff.mp (by linarith :
        min (gromovProduct (γ m) (γ x) m) (gromovProduct (γ m) m (γ z)) ≤ δ + ε / 2) with
        hA | hB
    · exact hA
    · exfalso
      rw [gromovProduct_eq, dist_comm (γ m) m, γ.dist_eq m z] at hB
      have htri := dist_triangle m z (γ z)
      linarith
  have hmgx : dist x m + dist m (γ m) - 2 * δ - ε ≤ dist m (γ x) := by
    rw [gromovProduct_eq, γ.dist_eq m x, dist_comm (γ m) m, dist_comm (γ x) m] at h2
    rw [dist_comm x m]
    linarith
  have hgp_mgx : dist m (γ m) - δ - ε / 2 ≤ gromovProduct m (γ m) (γ x) := by
    rw [gromovProduct_eq, γ.dist_eq m x]
    rw [dist_comm x m] at hmgx
    linarith
  have hgp_xgx : gromovProduct m x (γ x) ≤ 2 * δ + ε / 2 := by
    have hhyp := hδ.le_gromovProduct m x (γ x) (γ m)
    rcases min_le_iff.mp (by linarith :
        min (gromovProduct m x (γ x)) (gromovProduct m (γ x) (γ m)) ≤ 2 * δ + ε / 2) with
        hA | hB
    · exact hA
    · exfalso
      rw [gromovProduct_comm m (γ x) (γ m)] at hB
      linarith
  rw [gromovProduct_eq, dist_comm m x] at hgp_xgx
  linarith

end HyperbolicIsometryLemmas

end Metric

end
