module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Pointed Lipschitz Spaces and Lipschitz-Free Banach Spaces

Given a pointed metric space `(X, 0)` and a seminormed or normed space `E`, the space
`NormedSpace.PointedLipschitz X E` (`\mathrm{Lip}_0(X, E)`) consists of all Lipschitz maps
`f : X → E` satisfying `f 0 = 0`, equipped with the optimal global Lipschitz constant as norm:
`‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y}`.
When `E` is a Banach space over a normed field `𝕜`, `PointedLipschitz X E` is itself a Banach
space over `𝕜`.

For `𝕜` equal to `ℝ` or `ℂ` (`[RCLike 𝕜]`), Kalton's and Weaver's *Lipschitz-free Banach space*
(also known as the *Arens–Eells space*) `NormedSpace.LipschitzFree 𝕜 X` (`\mathcal{F}_𝕜(X)`) is
constructed as the Banach-space completion of the normed molecular space
`NormedSpace.LipschitzMolecule 𝕜 X` finitely supported on `{x : X // x ≠ 0}`, endowed with the
dual-evaluation norm against the unit ball of `PointedLipschitz X 𝕜`. The nonlinear Dirac
evaluation map `NormedSpace.LipschitzFree.delta 𝕜 X : PointedLipschitz X (LipschitzFree 𝕜 X)`
embeds `X` isometrically into `LipschitzFree 𝕜 X` with `delta 𝕜 X 0 = 0`, and every pointed
Lipschitz map `f : PointedLipschitz X E` into a `𝕜`-Banach space `E` extends uniquely to a
continuous linear operator `f.lift 𝕜 : LipschitzFree 𝕜 X →L[𝕜] E` of the exact same norm, yielding
the canonical linear isometric equivalence `NormedSpace.PointedLipschitz.liftLinearIsometryEquiv`.

## Main declarations

* `NormedSpace.PointedLipschitz`: pointed Lipschitz maps `f : X → E` with `f 0 = 0`, endowed with
  `SeminormedAddCommGroup`, `NormedAddCommGroup`, `NormedSpace`, and `CompleteSpace` instances.
* `NormedSpace.PointedLipschitz.mkOfLipschitzWith`, `NormedSpace.PointedLipschitz.mkOfBound`:
  constructors from `LipschitzWith K f` or an explicit non-negative metric Lipschitz bound.
* `NormedSpace.PointedLipschitz.norm_le_iff`, `NormedSpace.PointedLipschitz.norm_eq_sInf_pos`,
  `NormedSpace.PointedLipschitz.norm_eq_iSup_div`: characterizations of the Lipschitz norm via
  upper bounds, strictly positive constants, and difference-quotient suprema.
* `NormedSpace.PointedLipschitz.id`, `NormedSpace.PointedLipschitz.comp`,
  `NormedSpace.PointedLipschitz.smulRight`, `NormedSpace.PointedLipschitz.postcompCLM`,
  `ContinuousLinearMap.toPointedLipschitz`: structural operations on pointed Lipschitz maps.
* `NormedSpace.LipschitzMolecule`, `NormedSpace.LipschitzFree`: the molecular normed space and its
  completion, the Lipschitz-free Banach space `\mathcal{F}_𝕜(X)` over `[RCLike 𝕜]`.
* `NormedSpace.LipschitzFree.delta`, `NormedSpace.LipschitzFree.dist_delta`: canonical pointed
  isometric embedding `X → LipschitzFree 𝕜 X`.
* `NormedSpace.PointedLipschitz.lift`, `NormedSpace.LipschitzFree.ext_delta`,
  `NormedSpace.PointedLipschitz.liftLinearIsometryEquiv`: universal linearization and the isometric
  isomorphism `\mathrm{Lip}_0(X, E) ≃ₗᵢ[𝕜] (\mathcal{F}_𝕜(X) →L[𝕜] E)`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

universe u v w

namespace NormedSpace

section PointedLipschitz

/-- The space `\mathrm{Lip}_0(X, E)` of pointed Lipschitz maps from a pointed metric space `(X, 0)`
into a seminormed additive commutative group `E`, preserving the basepoint `0`. -/
structure PointedLipschitz (X : Type u) (E : Type v) [MetricSpace X] [Zero X]
    [SeminormedAddCommGroup E] : Type (max u v) where
  /-- The underlying function of a pointed Lipschitz map. -/
  toFun : X → E
  /-- Preservation of the basepoint `0`. -/
  map_zero' : toFun 0 = 0
  /-- Existence of a global Lipschitz constant. -/
  lipschitz' : ∃ K : ℝ≥0, LipschitzWith K toFun

namespace PointedLipschitz

section Seminormed

variable {X : Type u} {E : Type v} [MetricSpace X] [Zero X] [SeminormedAddCommGroup E]

/-- Pointed Lipschitz maps coerce to functions `X → E`. -/
instance instFunLike : FunLike (PointedLipschitz X E) X E where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[ext]
theorem ext {f g : PointedLipschitz X E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_zero (f : PointedLipschitz X E) : f 0 = 0 :=
  f.map_zero'

@[simp]
theorem mk_apply (f : X → E) (hf0 : f 0 = 0) (hf : ∃ K : ℝ≥0, LipschitzWith K f) (x : X) :
    mk f hf0 hf x = f x := by
  rfl

/-- Construct a `PointedLipschitz` map from a function `f` with `f 0 = 0` and a `LipschitzWith K f`
certificate. -/
def mkOfLipschitzWith (f : X → E) (hf0 : f 0 = 0) {K : ℝ≥0} (hf : LipschitzWith K f) :
    PointedLipschitz X E where
  toFun := f
  map_zero' := hf0
  lipschitz' := ⟨K, hf⟩

@[simp]
theorem mkOfLipschitzWith_apply (f : X → E) (hf0 : f 0 = 0) {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : X) : mkOfLipschitzWith f hf0 hf x = f x := by
  rfl

/-- Construct a `PointedLipschitz` map from an explicit real metric Lipschitz bound `C ≥ 0`. -/
def mkOfBound (f : X → E) (hf0 : f 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y) : PointedLipschitz X E :=
  mkOfLipschitzWith f hf0 (K := ⟨C, hC⟩) (LipschitzWith.of_dist_le_mul hf)

@[simp]
theorem mkOfBound_apply (f : X → E) (hf0 : f 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y) (x : X) :
    mkOfBound f hf0 hC hf x = f x := by
  rfl

/-- The zero pointed Lipschitz map. -/
instance instZero : Zero (PointedLipschitz X E) where
  zero := mkOfLipschitzWith 0 rfl (LipschitzWith.const 0)

@[simp]
theorem zero_apply (x : X) : (0 : PointedLipschitz X E) x = 0 := by
  rfl

/-- Pointwise addition of pointed Lipschitz maps. -/
instance instAdd : Add (PointedLipschitz X E) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      map_zero' := by simp
      lipschitz' :=
        let ⟨Kf, hKf⟩ := f.lipschitz'
        let ⟨Kg, hKg⟩ := g.lipschitz'
        ⟨Kf + Kg, hKf.add hKg⟩ }

@[simp]
theorem add_apply (f g : PointedLipschitz X E) (x : X) : (f + g) x = f x + g x := by
  rfl

/-- Pointwise negation of a pointed Lipschitz map. -/
instance instNeg : Neg (PointedLipschitz X E) where
  neg f :=
    { toFun := fun x ↦ -f x
      map_zero' := by simp
      lipschitz' :=
        let ⟨K, hK⟩ := f.lipschitz'
        ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦
          (dist_neg_neg (f.toFun x) (f.toFun y)).trans_le (hK.dist_le_mul x y)⟩ }

@[simp]
theorem neg_apply (f : PointedLipschitz X E) (x : X) : (-f) x = -f x := by
  rfl

/-- Pointwise subtraction of pointed Lipschitz maps. -/
instance instSub : Sub (PointedLipschitz X E) where
  sub f g :=
    { toFun := fun x ↦ f x - g x
      map_zero' := by simp
      lipschitz' :=
        let ⟨Kf, hKf⟩ := f.lipschitz'
        let ⟨Kg, hKg⟩ := g.lipschitz'
        ⟨Kf + Kg, LipschitzWith.of_dist_le_mul fun x y ↦ by
          calc
            dist (f x - g x) (f y - g y)
                = dist (f x + -g x) (f y + -g y) := by simp [sub_eq_add_neg]
            _ ≤ dist (f x) (f y) + dist (-g x) (-g y) := dist_add_add_le _ _ _ _
            _ ≤ Kf * dist x y + Kg * dist x y := by
                rw [dist_neg_neg]
                exact add_le_add (hKf.dist_le_mul x y) (hKg.dist_le_mul x y)
            _ = ↑(Kf + Kg) * dist x y := by push_cast; ring⟩ }

@[simp]
theorem sub_apply (f g : PointedLipschitz X E) (x : X) : (f - g) x = f x - g x := by
  rfl

/-- Pointwise natural-number scalar multiplication on `PointedLipschitz X E`. -/
instance instSMulNat : SMul ℕ (PointedLipschitz X E) where
  smul n f :=
    { toFun := fun x ↦ n • f x
      map_zero' := by simp
      lipschitz' :=
        let ⟨K, hK⟩ := f.lipschitz'
        ⟨n * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
          calc
            dist (n • f x) (n • f y) = ‖n • (f x - f y)‖ := by rw [dist_eq_norm, smul_sub]
            _ ≤ n * ‖f x - f y‖ := norm_nsmul_le
            _ = n * dist (f x) (f y) := by rw [dist_eq_norm]
            _ ≤ n * ((K : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (Nat.cast_nonneg n)
            _ = ↑(n * K) * dist x y := by push_cast; ring⟩ }

/-- Pointwise integer scalar multiplication on `PointedLipschitz X E`. -/
instance instSMulInt : SMul ℤ (PointedLipschitz X E) where
  smul z f :=
    { toFun := fun x ↦ z • f x
      map_zero' := by simp
      lipschitz' :=
        let ⟨K, hK⟩ := f.lipschitz'
        ⟨‖z‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
          calc
            dist (z • f x) (z • f y) = ‖z • (f x - f y)‖ := by rw [dist_eq_norm, smul_sub]
            _ ≤ ‖z‖ * ‖f x - f y‖ := norm_zsmul_le z (f x - f y)
            _ = ‖z‖ * dist (f x) (f y) := by rw [dist_eq_norm]
            _ ≤ ‖z‖ * ((K : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (norm_nonneg z)
            _ = ↑(‖z‖₊ * K) * dist x y := by simp [coe_nnNorm, mul_assoc]⟩ }

@[simp]
theorem nsmul_apply (n : ℕ) (f : PointedLipschitz X E) (x : X) : (n • f) x = n • f x := by
  rfl

@[simp]
theorem zsmul_apply (z : ℤ) (f : PointedLipschitz X E) (x : X) : (z • f) x = z • f x := by
  rfl

/-- Pointwise additive commutative group structure on `PointedLipschitz X E`. -/
instance instAddCommGroup : AddCommGroup (PointedLipschitz X E) where
  add_assoc f g h := by ext x; exact add_assoc (f x) (g x) (h x)
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  nsmul n f := n • f
  nsmul_zero f := by ext x; exact zero_nsmul (f x)
  nsmul_succ n f := by ext x; exact succ_nsmul (f x) n
  zsmul z f := z • f
  zsmul_zero' f := by ext x; exact zero_zsmul (f x)
  zsmul_succ' n f := by ext x; exact SubNegMonoid.zsmul_succ' n (f x)
  zsmul_neg' n f := by ext x; exact SubNegMonoid.zsmul_neg' n (f x)
  neg_add_cancel f := by ext x; exact neg_add_cancel (f x)
  add_comm f g := by ext x; exact add_comm (f x) (g x)
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg (f x) (g x)

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → PointedLipschitz X E) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise scalar multiplication of a pointed Lipschitz map over a normed field. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    SMul 𝕜 (PointedLipschitz X E) where
  smul c f :=
    { toFun := fun x ↦ c • f x
      map_zero' := by simp
      lipschitz' :=
        let ⟨K, hK⟩ := f.lipschitz'
        ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
          calc
            dist (c • f x) (c • f y) = ‖c • (f x - f y)‖ := by rw [dist_eq_norm, smul_sub]
            _ = ‖c‖ * dist (f x) (f y) := by rw [norm_smul, dist_eq_norm]
            _ ≤ ‖c‖ * ((K : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (norm_nonneg c)
            _ = ↑(‖c‖₊ * K) * dist x y := by simp [coe_nnNorm, mul_assoc]⟩ }

@[simp]
theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (f : PointedLipschitz X E) (x : X) : (c • f) x = c • f x := by
  rfl

/-- Module structure on `PointedLipschitz X E` over a normed field `𝕜`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    Module 𝕜 (PointedLipschitz X E) where
  one_smul f := by ext x; exact one_smul 𝕜 (f x)
  mul_smul c₁ c₂ f := by ext x; exact mul_smul c₁ c₂ (f x)
  smul_zero c := by ext _; exact smul_zero c
  smul_add c f g := by ext x; exact smul_add c (f x) (g x)
  add_smul c₁ c₂ f := by ext x; exact add_smul c₁ c₂ (f x)
  zero_smul f := by ext x; exact zero_smul 𝕜 (f x)

/-- Scalar tower compatibility for pointed Lipschitz maps. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [SMul 𝕜₁ 𝕜₂] [IsScalarTower 𝕜₁ 𝕜₂ E] :
    IsScalarTower 𝕜₁ 𝕜₂ (PointedLipschitz X E) where
  smul_assoc c₁ c₂ f := by ext x; exact smul_assoc c₁ c₂ (f x)

/-- Commuting scalar actions on pointed Lipschitz maps. -/
instance instSMulCommClass {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ E] [SMulCommClass 𝕜₁ 𝕜₂ E] :
    SMulCommClass 𝕜₁ 𝕜₂ (PointedLipschitz X E) where
  smul_comm c₁ c₂ f := by ext x; exact smul_comm c₁ c₂ (f x)

/-- The optimal global Lipschitz constant as norm on `PointedLipschitz X E`. -/
noncomputable instance instNorm : Norm (PointedLipschitz X E) where
  norm f := sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y}

/-- Metric distance induced by the Lipschitz norm on `PointedLipschitz X E`. -/
noncomputable instance instDist : Dist (PointedLipschitz X E) where
  dist f g := ‖f - g‖

theorem norm_def (f : PointedLipschitz X E) :
    ‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y} := by
  rfl

private lemma lipSet_nonempty (f : PointedLipschitz X E) :
    {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y}.Nonempty := by
  obtain ⟨K, hK⟩ := f.lipschitz'
  exact ⟨K, K.coe_nonneg, hK.dist_le_mul⟩

private lemma lipSet_bddBelow (f : PointedLipschitz X E) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y} :=
  ⟨0, fun _ h ↦ h.1⟩

private lemma norm_nonneg' (f : PointedLipschitz X E) : 0 ≤ ‖f‖ :=
  le_csInf (lipSet_nonempty f) fun _ h ↦ h.1

/-- Every pointed Lipschitz map satisfies the metric Lipschitz bound with constant `‖f‖`. -/
theorem dist_apply_le_mul (f : PointedLipschitz X E) (x y : X) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hxy | hxy
  · obtain rfl : x = y := dist_eq_zero.mp hxy.symm
    simp
  · rw [← div_le_iff₀ hxy, norm_def]
    exact le_csInf (lipSet_nonempty f) fun C hC ↦ (div_le_iff₀ hxy).mpr (hC.2 x y)

/-- Characterization of `‖f‖ ≤ C` for `C ≥ 0` in terms of pointwise Lipschitz bounds. -/
theorem norm_le_iff {f : PointedLipschitz X E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y := by
  constructor
  · intro h x y
    exact (f.dist_apply_le_mul x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  · intro h
    exact csInf_le (lipSet_bddBelow f) ⟨hC, h⟩

private lemma norm_zero' : ‖(0 : PointedLipschitz X E)‖ = 0 :=
  le_antisymm ((norm_le_iff le_rfl).mpr fun x y ↦ by simp) (norm_nonneg' 0)

private lemma norm_add_le' (f g : PointedLipschitz X E) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (norm_le_iff (add_nonneg (norm_nonneg' f) (norm_nonneg' g))).mpr fun x y ↦ by
    calc
      dist ((f + g) x) ((f + g) y)
          ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
      _ ≤ ‖f‖ * dist x y + ‖g‖ * dist x y :=
          add_le_add (f.dist_apply_le_mul x y) (g.dist_apply_le_mul x y)
      _ = (‖f‖ + ‖g‖) * dist x y := (add_mul _ _ _).symm

private lemma norm_neg' (f : PointedLipschitz X E) : ‖-f‖ = ‖f‖ :=
  le_antisymm
    ((norm_le_iff (norm_nonneg' f)).mpr fun x y ↦ by
      simpa only [neg_apply, dist_neg_neg] using f.dist_apply_le_mul x y)
    ((norm_le_iff (norm_nonneg' (-f))).mpr fun x y ↦ by
      simpa only [neg_apply, dist_neg_neg] using (-f).dist_apply_le_mul x y)

/-- Seminormed additive commutative group structure on `PointedLipschitz X E`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (PointedLipschitz X E) where
  dist_self f := by change ‖f - f‖ = 0; rw [sub_self]; exact norm_zero'
  dist_comm f g := by
    change ‖f - g‖ = ‖g - f‖
    rw [← neg_sub g f]
    exact norm_neg' (g - f)
  dist_triangle f g h := by
    change ‖f - h‖ ≤ ‖f - g‖ + ‖g - h‖
    have hsub : f - h = (f - g) + (g - h) := (sub_add_sub_cancel f g h).symm
    rw [hsub]
    exact norm_add_le' (f - g) (g - h)
  dist_eq f g := by change ‖f - g‖ = ‖-f + g‖; rw [← neg_sub, norm_neg', sub_eq_neg_add]

/-- Pointwise norm bound `‖f x‖ ≤ ‖f‖ * dist x 0` deduced from `f 0 = 0`. -/
theorem norm_apply_le (f : PointedLipschitz X E) (x : X) : ‖f x‖ ≤ ‖f‖ * dist x 0 := by
  simpa [f.map_zero] using f.dist_apply_le_mul x 0

/-- Every `f : PointedLipschitz X E` is `LipschitzWith ‖f‖₊`. -/
theorem lipschitzWith_nnnorm (f : PointedLipschitz X E) : LipschitzWith ‖f‖₊ f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [coe_nnNorm] using f.dist_apply_le_mul x y

/-- Every pointed Lipschitz map is continuous. -/
theorem continuous (f : PointedLipschitz X E) : Continuous f :=
  f.lipschitzWith_nnnorm.continuous

/-- Upper bound on the Lipschitz norm of `mkOfLipschitzWith`. -/
theorem norm_mkOfLipschitzWith_le (f : X → E) (hf0 : f 0 = 0) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ‖mkOfLipschitzWith f hf0 hf‖ ≤ K :=
  (norm_le_iff K.coe_nonneg).mpr hf.dist_le_mul

/-- Upper bound on the Lipschitz norm of `mkOfBound`. -/
theorem norm_mkOfBound_le (f : X → E) (hf0 : f 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y) :
    ‖mkOfBound f hf0 hC hf‖ ≤ C :=
  (norm_le_iff hC).mpr hf

/-- The Lipschitz norm equals the infimum over strictly positive Lipschitz constants. -/
theorem norm_eq_sInf_pos (f : PointedLipschitz X E) :
    ‖f‖ = sInf {C : ℝ | 0 < C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y} := by
  let Spos := {C : ℝ | 0 < C ∧ ∀ x y : X, dist (f x) (f y) ≤ C * dist x y}
  have hmem : ∀ ε : ℝ, 0 < ε → ‖f‖ + ε ∈ Spos := fun ε hε ↦
    ⟨add_pos_of_nonneg_of_pos (norm_nonneg f) hε,
      (norm_le_iff (by positivity)).mp (le_add_of_nonneg_right hε.le)⟩
  have hbdd : BddBelow Spos := ⟨0, fun _ h ↦ h.1.le⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨‖f‖ + 1, hmem 1 one_pos⟩ fun C hC ↦ (norm_le_iff hC.1.le).mpr hC.2
  · exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le hbdd (hmem ε hε)

/-- Normed space structure on `PointedLipschitz X E` over a normed field `𝕜`. -/
noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (PointedLipschitz X E) where
  norm_smul_le c f := by
    refine (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun x y ↦ ?_
    calc
      dist ((c • f) x) ((c • f) y) = ‖c • (f x - f y)‖ := by
        rw [smul_apply, smul_apply, dist_eq_norm, smul_sub]
      _ = ‖c‖ * dist (f x) (f y) := by rw [norm_smul, dist_eq_norm]
      _ ≤ ‖c‖ * (‖f‖ * dist x y) :=
          mul_le_mul_of_nonneg_left (f.dist_apply_le_mul x y) (norm_nonneg c)
      _ = (‖c‖ * ‖f‖) * dist x y := (mul_assoc _ _ _).symm

/-- Completeness of `PointedLipschitz X E` whenever the target space `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PointedLipschitz X E) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : X, CauchySeq fun n ↦ u n x := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := 0)) with hx0 | hx0
    · obtain rfl : x = 0 := dist_eq_zero.mp hx0.symm
      exact ⟨0, fun m _ n _ ↦ by simpa using hε⟩
    · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / dist x 0) (div_pos hε hx0)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn ⊢
      calc
        ‖u m x - u n x‖ = ‖(u m - u n) x‖ := by rw [sub_apply]
        _ ≤ ‖u m - u n‖ * dist x 0 := (u m - u n).norm_apply_le x
        _ < (ε / dist x 0) * dist x 0 := mul_lt_mul_of_pos_right hmn hx0
        _ = ε := div_mul_cancel₀ ε hx0.ne'
  choose g₀ hg₀ using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  let g : X → E := fun x ↦ if x = 0 then 0 else g₀ x
  have hg0 : g 0 = 0 := by simp [g]
  have hg : ∀ x : X, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simpa [g] using (tendsto_const_nhds (x := (0 : E)))
    · simpa [g, hx] using hg₀ x
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  have hB : 0 ≤ ‖u N₀‖ + 1 := add_nonneg (norm_nonneg _) zero_le_one
  have hbound : ∀ x y : X, dist (g x) (g y) ≤ (‖u N₀‖ + 1) * dist x y := fun x y ↦ by
    have hlim : Tendsto (fun n ↦ dist (u n x) (u n y)) atTop (𝓝 (dist (g x) (g y))) :=
      (hg x).dist (hg y)
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    have hn_norm : ‖u n‖ ≤ ‖u N₀‖ + 1 := by
      have hdist : ‖u n - u N₀‖ < 1 := by simpa only [dist_eq_norm] using hN₀ n hn N₀ le_rfl
      linarith [norm_sub_norm_le (u n) (u N₀)]
    exact ((u n).dist_apply_le_mul x y).trans (mul_le_mul_of_nonneg_right hn_norm dist_nonneg)
  let glip : PointedLipschitz X E := mkOfBound g hg0 hB hbound
  refine ⟨glip, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - glip‖ ≤ ε / 2 := by
    refine (norm_le_iff (half_pos hε).le).mpr fun x y ↦ ?_
    have hlim : Tendsto (fun m ↦ dist (u n x - u m x) (u n y - u m y)) atTop
        (𝓝 (dist (u n x - g x) (u n y - g y))) :=
      ((tendsto_const_nhds.sub (hg x)).dist (tendsto_const_nhds.sub (hg y)))
    have hlim' : Tendsto (fun m ↦ dist ((u n - u m) x) ((u n - u m) y)) atTop
        (𝓝 (dist ((u n - glip) x) ((u n - glip) y))) := by
      have hglipx : glip x = g x := mkOfBound_apply g hg0 hB hbound x
      have hglipy : glip y = g y := mkOfBound_apply g hg0 hB hbound y
      simpa only [sub_apply, hglipx, hglipy] using hlim
    refine le_of_tendsto hlim' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hnm : ‖u n - u m‖ ≤ ε / 2 := by
      simpa only [dist_eq_norm] using (hN n hn m hm).le
    exact ((u n - u m).dist_apply_le_mul x y).trans
      (mul_le_mul_of_nonneg_right hnm dist_nonneg)
  linarith

end Seminormed

section Normed

variable {X : Type u} {E : Type v} [MetricSpace X] [Zero X] [NormedAddCommGroup E]

/-- Normed additive commutative group structure on `PointedLipschitz X E` when `E` is normed. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PointedLipschitz X E) where
  dist_eq f g := dist_eq_norm_neg_add f g
  eq_of_dist_eq_zero {f g} h := by
    rw [dist_eq_norm] at h
    ext x
    have hx : ‖(f - g) x‖ ≤ 0 := by simpa [h] using (f - g).norm_apply_le x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

end Normed

section NormedDomain

/-- Difference-norm Lipschitz estimate when the domain `X` is a normed additive group. -/
theorem norm_sub_apply_le {X : Type u} [NormedAddCommGroup X] {E : Type v}
    [SeminormedAddCommGroup E] (f : PointedLipschitz X E) (x y : X) :
    ‖f x - f y‖ ≤ ‖f‖ * ‖x - y‖ := by
  simpa only [dist_eq_norm] using f.dist_apply_le_mul x y

/-- Norm estimate `‖f x‖ ≤ ‖f‖ * ‖x‖` when the domain `X` is a normed additive group. -/
theorem norm_apply_le_norm {X : Type u} [NormedAddCommGroup X] {E : Type v}
    [SeminormedAddCommGroup E] (f : PointedLipschitz X E) (x : X) :
    ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
  simpa only [dist_zero_right] using f.norm_apply_le x

/-- Quotient-supremum formula for the pointed Lipschitz norm between normed additive groups. -/
theorem norm_eq_iSup_div {X : Type u} [NormedAddCommGroup X] {E : Type v}
    [NormedAddCommGroup E] (f : PointedLipschitz X E) :
    ‖f‖ = ⨆ (x : X) (y : {y : X // x ≠ y}), ‖f x - f y‖ / ‖x - y‖ := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · have hf0 : ‖f‖ = 0 := le_antisymm
      ((norm_le_iff le_rfl).mpr fun x y ↦ by simp [Subsingleton.elim x y]) (norm_nonneg f)
    have hinner : ∀ x : X, (⨆ y : {y : X // x ≠ y}, ‖f x - f y‖ / ‖x - y‖) = 0 := fun x ↦ by
      have : IsEmpty {y : X // x ≠ y} := ⟨fun y ↦ y.2 (Subsingleton.elim x y.1)⟩
      simp [iSup_of_empty']
    simp [hf0, hinner]
  · have hne : ∀ x : X, Nonempty {y : X // x ≠ y} := fun x ↦ by
      obtain ⟨y, hy⟩ := exists_ne x
      exact ⟨⟨y, hy.symm⟩⟩
    have hbdd_in : ∀ x : X,
        BddAbove (range fun y : {y : X // x ≠ y} ↦ ‖f x - f y‖ / ‖x - y‖) := fun x ↦
      ⟨‖f‖, by
        rintro _ ⟨y, rfl⟩
        exact (div_le_iff₀ (norm_sub_pos_iff.mpr y.2)).mpr (f.norm_sub_apply_le x y.1)⟩
    have hin_le : ∀ x : X, (⨆ y : {y : X // x ≠ y}, ‖f x - f y‖ / ‖x - y‖) ≤ ‖f‖ := fun x ↦ by
      have := hne x
      exact ciSup_le fun y ↦
        (div_le_iff₀ (norm_sub_pos_iff.mpr y.2)).mpr (f.norm_sub_apply_le x y.1)
    have hbdd_out : BddAbove
        (range fun x : X ↦ ⨆ y : {y : X // x ≠ y}, ‖f x - f y‖ / ‖x - y‖) :=
      ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact hin_le x⟩
    refine le_antisymm ?_ (ciSup_le hin_le)
    have hrhs_nonneg : 0 ≤ ⨆ (x : X) (y : {y : X // x ≠ y}), ‖f x - f y‖ / ‖x - y‖ := by
      obtain ⟨y₀⟩ := hne 0
      refine le_ciSup_of_le hbdd_out 0 (le_ciSup_of_le (hbdd_in 0) y₀ ?_)
      positivity
    refine (norm_le_iff hrhs_nonneg).mpr fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [dist_eq_norm, dist_eq_norm, ← div_le_iff₀ (norm_sub_pos_iff.mpr hxy)]
      exact (le_ciSup (hbdd_in x) ⟨y, hxy⟩).trans (le_ciSup hbdd_out x)

end NormedDomain

section Operations

/-- The identity map on a normed additive group `X` as a pointed Lipschitz map. -/
def id (X : Type u) [NormedAddCommGroup X] : PointedLipschitz X X :=
  mkOfLipschitzWith _root_.id rfl LipschitzWith.id

theorem id_def (X : Type u) [NormedAddCommGroup X] :
    PointedLipschitz.id X = mkOfLipschitzWith _root_.id rfl LipschitzWith.id := by
  rfl

@[simp]
theorem id_apply {X : Type u} [NormedAddCommGroup X] (x : X) :
    PointedLipschitz.id X x = x := by
  rfl

/-- The pointed Lipschitz norm of the identity map is at most `1`. -/
theorem norm_id_le {X : Type u} [NormedAddCommGroup X] : ‖PointedLipschitz.id X‖ ≤ 1 := by
  change ‖mkOfLipschitzWith (_root_.id : X → X) rfl LipschitzWith.id‖ ≤ ((1 : ℝ≥0) : ℝ)
  exact norm_mkOfLipschitzWith_le (_root_.id : X → X) rfl LipschitzWith.id

/-- On a nontrivial normed additive group, the identity map has pointed Lipschitz norm `1`. -/
@[simp]
theorem norm_id {X : Type u} [NormedAddCommGroup X] [Nontrivial X] :
    ‖PointedLipschitz.id X‖ = 1 := by
  refine le_antisymm norm_id_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : 1 * ‖x‖ ≤ ‖PointedLipschitz.id X‖ * ‖x‖ := by
    simpa only [one_mul, id_apply] using (PointedLipschitz.id X).norm_apply_le_norm x
  exact le_of_mul_le_mul_right hle hxpos

/-- Composition of pointed Lipschitz maps. -/
def comp {X : Type u} {Y : Type v} {F : Type w} [MetricSpace X] [Zero X] [NormedAddCommGroup Y]
    [SeminormedAddCommGroup F] (g : PointedLipschitz Y F) (f : PointedLipschitz X Y) :
    PointedLipschitz X F where
  toFun := g ∘ f
  map_zero' := by simp
  lipschitz' :=
    let ⟨Kg, hKg⟩ := g.lipschitz'
    let ⟨Kf, hKf⟩ := f.lipschitz'
    ⟨Kg * Kf, hKg.comp hKf⟩

theorem comp_def {X : Type u} {Y : Type v} {F : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup Y] [SeminormedAddCommGroup F] (g : PointedLipschitz Y F)
    (f : PointedLipschitz X Y) :
    g.comp f = mkOfBound (g ∘ f) (by simp) (mul_nonneg (norm_nonneg g) (norm_nonneg f))
      fun x y ↦ (g.dist_apply_le_mul (f x) (f y)).trans
        ((mul_le_mul_of_nonneg_left (f.dist_apply_le_mul x y) (norm_nonneg g)).trans_eq
          (mul_assoc _ _ _).symm) := by
  ext x
  rfl

@[simp]
theorem comp_apply {X : Type u} {Y : Type v} {F : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup Y] [SeminormedAddCommGroup F] (g : PointedLipschitz Y F)
    (f : PointedLipschitz X Y) (x : X) : g.comp f x = g (f x) := by
  rfl

@[simp]
theorem comp_id {X : Type u} {E : Type v} [NormedAddCommGroup X] [SeminormedAddCommGroup E]
    (f : PointedLipschitz X E) : f.comp (PointedLipschitz.id X) = f :=
  ext fun _ ↦ by simp

@[simp]
theorem id_comp {X : Type u} {Y : Type v} [MetricSpace X] [Zero X] [NormedAddCommGroup Y]
    (f : PointedLipschitz X Y) : (PointedLipschitz.id Y).comp f = f :=
  ext fun _ ↦ by simp

/-- Submultiplicativity of the pointed Lipschitz norm under composition. -/
theorem norm_comp_le {X : Type u} {Y : Type v} {F : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup Y] [SeminormedAddCommGroup F] (g : PointedLipschitz Y F)
    (f : PointedLipschitz X Y) : ‖g.comp f‖ ≤ ‖g‖ * ‖f‖ :=
  (norm_le_iff (mul_nonneg (norm_nonneg g) (norm_nonneg f))).mpr fun x y ↦ by
    rw [comp_apply, comp_apply]
    calc
      dist (g (f x)) (g (f y)) ≤ ‖g‖ * dist (f x) (f y) := g.dist_apply_le_mul (f x) (f y)
      _ ≤ ‖g‖ * (‖f‖ * dist x y) :=
          mul_le_mul_of_nonneg_left (f.dist_apply_le_mul x y) (norm_nonneg g)
      _ = (‖g‖ * ‖f‖) * dist x y := (mul_assoc _ _ _).symm

/-- Rank-one pointed Lipschitz map `x ↦ h x • y` built from a scalar pointed Lipschitz function `h`
and a vector `y : E`. -/
noncomputable def smulRight {X : Type u} [MetricSpace X] [Zero X] {𝕜 : Type*} [NormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h : PointedLipschitz X 𝕜) (y : E) :
    PointedLipschitz X E :=
  mkOfBound (fun x ↦ h x • y) (by simp) (mul_nonneg (norm_nonneg h) (norm_nonneg y)) fun x₁ x₂ ↦ by
    calc
      dist (h x₁ • y) (h x₂ • y) = ‖(h x₁ - h x₂) • y‖ := by rw [dist_eq_norm, sub_smul]
      _ = dist (h x₁) (h x₂) * ‖y‖ := by rw [norm_smul, dist_eq_norm]
      _ ≤ (‖h‖ * dist x₁ x₂) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (h.dist_apply_le_mul x₁ x₂) (norm_nonneg y)
      _ = (‖h‖ * ‖y‖) * dist x₁ x₂ := by ring

theorem smulRight_def {X : Type u} [MetricSpace X] [Zero X] {𝕜 : Type*} [NormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h : PointedLipschitz X 𝕜) (y : E) :
    h.smulRight y =
      mkOfBound (fun x ↦ h x • y) (by simp) (mul_nonneg (norm_nonneg h) (norm_nonneg y))
        fun x₁ x₂ ↦ by
          calc
            dist (h x₁ • y) (h x₂ • y) = dist (h x₁) (h x₂) * ‖y‖ := by
              rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
            _ ≤ (‖h‖ * ‖y‖) * dist x₁ x₂ := by
              calc
                dist (h x₁) (h x₂) * ‖y‖
                    ≤ (‖h‖ * dist x₁ x₂) * ‖y‖ :=
                        mul_le_mul_of_nonneg_right (h.dist_apply_le_mul x₁ x₂) (norm_nonneg y)
                _ = (‖h‖ * ‖y‖) * dist x₁ x₂ := by ring := by
  rfl

@[simp]
theorem smulRight_apply {X : Type u} [MetricSpace X] [Zero X] {𝕜 : Type*} [NormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h : PointedLipschitz X 𝕜) (y : E)
    (x : X) : h.smulRight y x = h x • y := by
  rfl

/-- Exact norm identity `‖h.smulRight y‖ = ‖h‖ * ‖y‖` for scalar-vector products. -/
@[simp]
theorem norm_smulRight {X : Type u} [MetricSpace X] [Zero X] {𝕜 : Type*} [NormedField 𝕜]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h : PointedLipschitz X 𝕜) (y : E) :
    ‖h.smulRight y‖ = ‖h‖ * ‖y‖ := by
  refine le_antisymm ?_ ?_
  · refine (norm_le_iff (mul_nonneg (norm_nonneg h) (norm_nonneg y))).mpr fun x₁ x₂ ↦ ?_
    calc
      dist (h.smulRight y x₁) (h.smulRight y x₂)
          = dist (h x₁) (h x₂) * ‖y‖ := by
              rw [smulRight_apply, smulRight_apply, dist_eq_norm, ← sub_smul, norm_smul,
                dist_eq_norm]
      _ ≤ (‖h‖ * dist x₁ x₂) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (h.dist_apply_le_mul x₁ x₂) (norm_nonneg y)
      _ = (‖h‖ * ‖y‖) * dist x₁ x₂ := by ring
  · rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
    · rw [← hy, mul_zero]
      exact norm_nonneg _
    · rw [← le_div_iff₀ hy]
      refine (norm_le_iff (div_nonneg (norm_nonneg _) hy.le)).mpr fun x₁ x₂ ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hy]
      calc
        dist (h x₁) (h x₂) * ‖y‖ = ‖(h x₁ - h x₂) • y‖ := by rw [norm_smul, dist_eq_norm]
        _ = dist (h.smulRight y x₁) (h.smulRight y x₂) := by
            rw [smulRight_apply, smulRight_apply, dist_eq_norm, sub_smul]
        _ ≤ ‖h.smulRight y‖ * dist x₁ x₂ := (h.smulRight y).dist_apply_le_mul x₁ x₂

end Operations

end PointedLipschitz

end PointedLipschitz

end NormedSpace

namespace ContinuousLinearMap

/-- Every continuous linear map `T : X →L[𝕜] E` is a pointed Lipschitz map of the same norm. -/
noncomputable def toPointedLipschitz {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type u}
    {E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : X →L[𝕜] E) : NormedSpace.PointedLipschitz X E :=
  NormedSpace.PointedLipschitz.mkOfBound T (map_zero T) (norm_nonneg T) fun x y ↦ by
    simpa only [dist_eq_norm, ← map_sub] using T.le_opNorm (x - y)

@[simp]
theorem toPointedLipschitz_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type u}
    {E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : X →L[𝕜] E) (x : X) : T.toPointedLipschitz x = T x := by
  rfl

/-- The pointed Lipschitz norm of a continuous linear operator coincides with its operator norm. -/
@[simp]
theorem norm_toPointedLipschitz {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type u}
    {E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : X →L[𝕜] E) : ‖T.toPointedLipschitz‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · exact (NormedSpace.PointedLipschitz.norm_le_iff (norm_nonneg T)).mpr fun x y ↦ by
      simpa only [toPointedLipschitz_apply, dist_eq_norm, ← map_sub] using T.le_opNorm (x - y)
  · refine T.opNorm_le_bound (norm_nonneg T.toPointedLipschitz) fun x ↦ ?_
    simpa only [toPointedLipschitz_apply] using T.toPointedLipschitz.norm_apply_le_norm x

end ContinuousLinearMap

namespace NormedSpace

namespace PointedLipschitz

/-- Post-composition by a continuous linear map `T : E →L[𝕜] F` as a continuous linear operator
`PointedLipschitz X E →L[𝕜] PointedLipschitz X F`. -/
noncomputable def postcompCLM (X : Type u) [MetricSpace X] [Zero X] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    PointedLipschitz X E →L[𝕜] PointedLipschitz X F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ T.toPointedLipschitz.comp f
      map_add' := fun f g ↦ ext fun x ↦ by simp [map_add]
      map_smul' := fun c f ↦ ext fun x ↦ by simp [map_smul] }
    ‖T‖
    fun f ↦ by
      dsimp
      simpa only [ContinuousLinearMap.norm_toPointedLipschitz] using
        T.toPointedLipschitz.norm_comp_le f

theorem postcompCLM_def (X : Type u) [MetricSpace X] [Zero X] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (f : PointedLipschitz X E) : postcompCLM X T f = T.toPointedLipschitz.comp f := by
  rfl

@[simp]
theorem postcompCLM_apply_apply (X : Type u) [MetricSpace X] [Zero X] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (f : PointedLipschitz X E) (x : X) : postcompCLM X T f x = T (f x) := by
  rfl

/-- Operator-norm bound `‖postcompCLM X T‖ ≤ ‖T‖`. -/
theorem norm_postcompCLM_le (X : Type u) [MetricSpace X] [Zero X] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type v} {F : Type w} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    ‖postcompCLM X T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

end PointedLipschitz

section LipschitzFree

/-! ### Molecular Normed Space and Dual-Evaluation Norm -/

/-- The Arens–Eells molecular vector space of finitely supported `𝕜`-linear combinations on
`{x : X // x ≠ 0}`, equipped with the dual-evaluation norm against the unit ball of
`PointedLipschitz X 𝕜`. -/
structure LipschitzMolecule (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [MetricSpace X]
    [Zero X] : Type (max u v) where
  /-- Construct a molecule from a finitely supported function on `{x : X // x ≠ 0}`. -/
  ofFinsupp ::
  /-- Underlying finitely supported coefficient function on `{x : X // x ≠ 0}`. -/
  toFinsupp : {x : X // x ≠ 0} →₀ 𝕜

namespace LipschitzMolecule

variable {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X]

private lemma toFinsupp_injective :
    Function.Injective (toFinsupp : LipschitzMolecule 𝕜 X → ({x : X // x ≠ 0} →₀ 𝕜)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ofFinsupp h

/-- Zero molecule on `(X, 0)`. -/
noncomputable instance instZero : Zero (LipschitzMolecule 𝕜 X) where
  zero := ⟨0⟩

/-- Addition of molecules on `(X, 0)`. -/
noncomputable instance instAdd : Add (LipschitzMolecule 𝕜 X) where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩

/-- Negation of a molecule on `(X, 0)`. -/
noncomputable instance instNeg : Neg (LipschitzMolecule 𝕜 X) where
  neg a := ⟨-a.toFinsupp⟩

/-- Subtraction of molecules on `(X, 0)`. -/
noncomputable instance instSub : Sub (LipschitzMolecule 𝕜 X) where
  sub a b := ⟨a.toFinsupp - b.toFinsupp⟩

/-- Natural-number scalar multiplication on molecules. -/
noncomputable instance instSMulNat : SMul ℕ (LipschitzMolecule 𝕜 X) where
  smul n a := ⟨n • a.toFinsupp⟩

/-- Integer scalar multiplication on molecules. -/
noncomputable instance instSMulInt : SMul ℤ (LipschitzMolecule 𝕜 X) where
  smul z a := ⟨z • a.toFinsupp⟩

/-- Scalar multiplication by `𝕜` on molecules. -/
noncomputable instance instSMul : SMul 𝕜 (LipschitzMolecule 𝕜 X) where
  smul c a := ⟨c • a.toFinsupp⟩

/-- Additive commutative group structure on `LipschitzMolecule 𝕜 X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (LipschitzMolecule 𝕜 X) where
  add_assoc a b c := by exact toFinsupp_injective (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := by exact toFinsupp_injective (zero_add a.toFinsupp)
  add_zero a := by exact toFinsupp_injective (add_zero a.toFinsupp)
  nsmul n a := n • a
  nsmul_zero a := by exact toFinsupp_injective (zero_nsmul a.toFinsupp)
  nsmul_succ n a := by exact toFinsupp_injective (succ_nsmul a.toFinsupp n)
  zsmul z a := z • a
  zsmul_zero' a := by exact toFinsupp_injective (zero_zsmul a.toFinsupp)
  zsmul_succ' n a := by exact toFinsupp_injective (SubNegMonoid.zsmul_succ' n a.toFinsupp)
  zsmul_neg' n a := by exact toFinsupp_injective (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel a := by exact toFinsupp_injective (neg_add_cancel a.toFinsupp)
  add_comm a b := by exact toFinsupp_injective (add_comm a.toFinsupp b.toFinsupp)
  sub_eq_add_neg a b := by exact toFinsupp_injective (sub_eq_add_neg a.toFinsupp b.toFinsupp)

/-- `𝕜`-module structure on `LipschitzMolecule 𝕜 X`. -/
noncomputable instance instModule : Module 𝕜 (LipschitzMolecule 𝕜 X) where
  one_smul a := by exact toFinsupp_injective (one_smul 𝕜 a.toFinsupp)
  mul_smul c₁ c₂ a := by exact toFinsupp_injective (mul_smul c₁ c₂ a.toFinsupp)
  smul_zero c := by exact toFinsupp_injective (smul_zero c)
  smul_add c a b := by exact toFinsupp_injective (smul_add c a.toFinsupp b.toFinsupp)
  add_smul c₁ c₂ a := by exact toFinsupp_injective (add_smul c₁ c₂ a.toFinsupp)
  zero_smul a := by exact toFinsupp_injective (zero_smul 𝕜 a.toFinsupp)

private noncomputable def toFinsuppLinearMap :
    LipschitzMolecule 𝕜 X →ₗ[𝕜] ({x : X // x ≠ 0} →₀ 𝕜) where
  toFun := toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def evalLinear {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : PointedLipschitz X E) : LipschitzMolecule 𝕜 X →ₗ[𝕜] E :=
  (Finsupp.linearCombination 𝕜 fun x : {x : X // x ≠ 0} ↦ f x.1).comp toFinsuppLinearMap

private lemma evalLinear_apply {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : PointedLipschitz X E) (m : LipschitzMolecule 𝕜 X) :
    evalLinear f m = ∑ x ∈ m.toFinsupp.support, m.toFinsupp x • f x.1 := by
  change Finsupp.linearCombination 𝕜 (fun x : {x : X // x ≠ 0} ↦ f x.1) m.toFinsupp = _
  rw [Finsupp.linearCombination_apply]
  rfl

private lemma evalLinear_smul_fun (m : LipschitzMolecule 𝕜 X) (c : 𝕜)
    (g : PointedLipschitz X 𝕜) :
    evalLinear (c • g) m = c * evalLinear g m := by
  rw [evalLinear_apply, evalLinear_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [PointedLipschitz.smul_apply, smul_eq_mul]
  ring

private noncomputable def molBound (m : LipschitzMolecule 𝕜 X) : ℝ :=
  ∑ x ∈ m.toFinsupp.support, ‖m.toFinsupp x‖ * dist x.1 0

private lemma norm_eval_le_molBound (m : LipschitzMolecule 𝕜 X)
    (g : Metric.closedBall (0 : PointedLipschitz X 𝕜) 1) :
    ‖evalLinear g.1 m‖ ≤ molBound m := by
  have hg1 : ‖g.1‖ ≤ 1 := mem_closedBall_zero_iff.mp g.2
  rw [evalLinear_apply]
  calc
    ‖∑ x ∈ m.toFinsupp.support, m.toFinsupp x • g.1 x.1‖
        ≤ ∑ x ∈ m.toFinsupp.support, ‖m.toFinsupp x • g.1 x.1‖ := norm_sum_le _ _
    _ = ∑ x ∈ m.toFinsupp.support, ‖m.toFinsupp x‖ * ‖g.1 x.1‖ := by
        refine Finset.sum_congr rfl fun x _ ↦ norm_smul _ _
    _ ≤ ∑ x ∈ m.toFinsupp.support, ‖m.toFinsupp x‖ * dist x.1 0 := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (g.1.norm_apply_le x.1).trans
          (by simpa using mul_le_mul_of_nonneg_right hg1 dist_nonneg)

private lemma bddAbove_eval (m : LipschitzMolecule 𝕜 X) :
    BddAbove
      (range fun g : Metric.closedBall (0 : PointedLipschitz X 𝕜) 1 ↦ ‖evalLinear g.1 m‖) :=
  ⟨molBound m, by rintro _ ⟨g, rfl⟩; exact norm_eval_le_molBound m g⟩

/-- Dual-evaluation norm on `LipschitzMolecule 𝕜 X` against the unit ball of
`PointedLipschitz X 𝕜`. -/
noncomputable instance instNorm : Norm (LipschitzMolecule 𝕜 X) where
  norm m := ⨆ g : Metric.closedBall (0 : PointedLipschitz X 𝕜) 1,
    ‖∑ x ∈ m.toFinsupp.support, m.toFinsupp x * g.1 x.1‖

/-- Distance induced by the dual-evaluation norm on `LipschitzMolecule 𝕜 X`. -/
noncomputable instance instDist : Dist (LipschitzMolecule 𝕜 X) where
  dist m₁ m₂ := ‖m₁ - m₂‖

private lemma norm_eq_iSup_eval (m : LipschitzMolecule 𝕜 X) :
    ‖m‖ = ⨆ g : Metric.closedBall (0 : PointedLipschitz X 𝕜) 1, ‖evalLinear g.1 m‖ := by
  change (⨆ g : Metric.closedBall (0 : PointedLipschitz X 𝕜) 1,
    ‖∑ x ∈ m.toFinsupp.support, m.toFinsupp x * g.1 x.1‖) = _
  refine iSup_congr fun g ↦ ?_
  rw [evalLinear_apply]
  rfl

private lemma closedBall_nonempty :
    Nonempty (Metric.closedBall (0 : PointedLipschitz X 𝕜) 1) :=
  ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

private lemma norm_nonneg' (m : LipschitzMolecule 𝕜 X) : 0 ≤ ‖m‖ := by
  rw [norm_eq_iSup_eval]
  refine le_ciSup_of_le (bddAbove_eval m) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ ?_
  exact norm_nonneg _

private lemma norm_eval_le_of_norm_le_one (m : LipschitzMolecule 𝕜 X)
    {g : PointedLipschitz X 𝕜} (hg : ‖g‖ ≤ 1) : ‖evalLinear g m‖ ≤ ‖m‖ := by
  rw [norm_eq_iSup_eval]
  exact le_ciSup (bddAbove_eval m) ⟨g, mem_closedBall_zero_iff.mpr hg⟩

private lemma norm_le_of_forall_eval {m : LipschitzMolecule 𝕜 X} {C : ℝ}
    (h : ∀ g : PointedLipschitz X 𝕜, ‖g‖ ≤ 1 → ‖evalLinear g m‖ ≤ C) : ‖m‖ ≤ C := by
  have := closedBall_nonempty (𝕜 := 𝕜) (X := X)
  rw [norm_eq_iSup_eval]
  exact ciSup_le fun g ↦ h g.1 (mem_closedBall_zero_iff.mp g.2)

private lemma norm_eval_le_mul (m : LipschitzMolecule 𝕜 X) (g : PointedLipschitz X 𝕜) :
    ‖evalLinear g m‖ ≤ ‖m‖ * ‖g‖ := by
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hgpos
  · have hg : g = 0 := norm_eq_zero.mp hg0.symm
    subst hg
    have h0 : evalLinear (0 : PointedLipschitz X 𝕜) m = 0 := by simp [evalLinear_apply]
    simp [h0]
  · let c : 𝕜 := algebraMap ℝ 𝕜 ‖g‖⁻¹
    have hc_norm : ‖c‖ = ‖g‖⁻¹ := by
      simp only [c, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_of_pos hgpos]
    have hcg_norm : ‖c • g‖ ≤ 1 := by
      calc
        ‖c • g‖ ≤ ‖c‖ * ‖g‖ := norm_smul_le c g
        _ = ‖g‖⁻¹ * ‖g‖ := by rw [hc_norm]
        _ = 1 := inv_mul_cancel₀ hgpos.ne'
    have hle := norm_eval_le_of_norm_le_one m hcg_norm
    rw [evalLinear_smul_fun, norm_mul, hc_norm, inv_mul_le_iff₀ hgpos, mul_comm] at hle
    exact hle

private lemma eq_zero_of_norm_eq_zero {m : LipschitzMolecule 𝕜 X} (hm : ‖m‖ = 0) : m = 0 := by
  classical
  by_contra hne
  have hsupp : m.toFinsupp.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hne (toFinsupp_injective h0)
  obtain ⟨x₀, hx₀⟩ := hsupp
  let S : Finset X := (m.toFinsupp.support.erase x₀).image Subtype.val ∪ {0}
  have h0S : (0 : X) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  let r : ℝ := S.inf' hS_ne fun z ↦ dist z x₀.1
  have hr_pos : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro z hz
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hz
    rcases hz with ⟨y, hy, rfl⟩ | rfl
    · exact dist_pos.mpr fun hval ↦ (Finset.ne_of_mem_erase hy) (Subtype.ext hval)
    · exact dist_pos.mpr x₀.2.symm
  let φ : X → 𝕜 := fun x ↦ algebraMap ℝ 𝕜 (max 0 (r - dist x x₀.1))
  have hφS : ∀ z ∈ S, φ z = 0 := fun z hz ↦ by
    have hrz : r ≤ dist z x₀.1 := Finset.inf'_le _ hz
    have hmax : max (0 : ℝ) (r - dist z x₀.1) = 0 := max_eq_left (sub_nonpos.mpr hrz)
    simp [φ, hmax]
  have hφ_lip : ∀ x y : X, dist (φ x) (φ y) ≤ 1 * dist x y := fun x y ↦ by
    rw [one_mul, dist_eq_norm, ← map_sub, norm_algebraMap', Real.norm_eq_abs, ← Real.dist_eq]
    refine ((LipschitzWith.id.const_max 0).dist_le_mul
      (r - dist x x₀.1) (r - dist y x₀.1)).trans ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le x y x₀.1
  let g : PointedLipschitz X 𝕜 := PointedLipschitz.mkOfBound φ (hφS 0 h0S) zero_le_one hφ_lip
  have hg_le : ‖g‖ ≤ 1 := PointedLipschitz.norm_mkOfBound_le _ _ _ _
  have heval_zero : evalLinear g m = 0 := by
    have h := norm_eval_le_of_norm_le_one m hg_le
    rw [hm, norm_le_zero_iff] at h
    exact h
  have heval_eq : evalLinear g m = m.toFinsupp x₀ * algebraMap ℝ 𝕜 r := by
    rw [evalLinear_apply, Finset.sum_eq_single x₀]
    · simp [g, φ, max_eq_right hr_pos.le]
    · intro y hy hyx₀
      have hyS : y.1 ∈ S := Finset.mem_union_left _
        (Finset.mem_image_of_mem Subtype.val (Finset.mem_erase.mpr ⟨hyx₀, hy⟩))
      simp [g, hφS y.1 hyS]
    · intro hx₀_not; exact absurd hx₀ hx₀_not
  rw [heval_eq, mul_eq_zero] at heval_zero
  rcases heval_zero with hmx₀ | hr0
  · exact (Finsupp.mem_support_iff.mp hx₀) hmx₀
  · exact hr_pos.ne' ((RingHom.injective (algebraMap ℝ 𝕜)) (hr0.trans (map_zero _).symm))

private lemma norm_zero' : ‖(0 : LipschitzMolecule 𝕜 X)‖ = 0 :=
  le_antisymm (norm_le_of_forall_eval fun g _ ↦ by simp) (norm_nonneg' 0)

private lemma norm_add_le' (m₁ m₂ : LipschitzMolecule 𝕜 X) : ‖m₁ + m₂‖ ≤ ‖m₁‖ + ‖m₂‖ :=
  norm_le_of_forall_eval fun g hg ↦ by
    calc
      ‖evalLinear g (m₁ + m₂)‖ = ‖evalLinear g m₁ + evalLinear g m₂‖ := by rw [map_add]
      _ ≤ ‖evalLinear g m₁‖ + ‖evalLinear g m₂‖ := norm_add_le _ _
      _ ≤ ‖m₁‖ + ‖m₂‖ :=
          add_le_add (norm_eval_le_of_norm_le_one m₁ hg) (norm_eval_le_of_norm_le_one m₂ hg)

private lemma norm_neg' (m : LipschitzMolecule 𝕜 X) : ‖-m‖ = ‖m‖ :=
  le_antisymm
    (norm_le_of_forall_eval fun g hg ↦ by
      simpa only [map_neg, norm_neg] using norm_eval_le_of_norm_le_one m hg)
    (norm_le_of_forall_eval fun g hg ↦ by
      simpa only [map_neg, norm_neg] using norm_eval_le_of_norm_le_one (-m) hg)

/-- Normed additive commutative group structure on `LipschitzMolecule 𝕜 X`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (LipschitzMolecule 𝕜 X) where
  dist_self m := by change ‖m - m‖ = 0; rw [sub_self]; exact norm_zero'
  dist_comm m₁ m₂ := by
    change ‖m₁ - m₂‖ = ‖m₂ - m₁‖
    rw [← neg_sub m₂ m₁]
    exact norm_neg' (m₂ - m₁)
  dist_triangle m₁ m₂ m₃ := by
    change ‖m₁ - m₃‖ ≤ ‖m₁ - m₂‖ + ‖m₂ - m₃‖
    have hsub : m₁ - m₃ = (m₁ - m₂) + (m₂ - m₃) := (sub_add_sub_cancel m₁ m₂ m₃).symm
    rw [hsub]
    exact norm_add_le' (m₁ - m₂) (m₂ - m₃)
  dist_eq m₁ m₂ := by
    change ‖m₁ - m₂‖ = ‖-m₁ + m₂‖
    rw [← neg_sub, norm_neg', sub_eq_neg_add]
  eq_of_dist_eq_zero {m₁ m₂} h := by exact sub_eq_zero.mp (eq_zero_of_norm_eq_zero h)

/-- Normed `𝕜`-vector space structure on `LipschitzMolecule 𝕜 X`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (LipschitzMolecule 𝕜 X) where
  norm_smul_le c m := by
    refine norm_le_of_forall_eval fun g hg ↦ ?_
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_eval_le_of_norm_le_one m hg) (norm_nonneg c)

private noncomputable def preDelta (x : X) : LipschitzMolecule 𝕜 X := by
  classical
  exact if hx : x = 0 then 0 else ⟨Finsupp.single ⟨x, hx⟩ 1⟩

private lemma preDelta_zero : preDelta (𝕜 := 𝕜) (0 : X) = 0 := by
  simp [preDelta]

private lemma evalLinear_preDelta {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : PointedLipschitz X E) (x : X) :
    evalLinear f (preDelta (𝕜 := 𝕜) x) = f x := by
  classical
  unfold preDelta
  split_ifs with hx
  · subst hx
    simp
  · change Finsupp.linearCombination 𝕜 (fun y : {y : X // y ≠ 0} ↦ f y.1)
      (Finsupp.single ⟨x, hx⟩ 1) = f x
    rw [Finsupp.linearCombination_single, one_smul]

private lemma eq_sum_smul_preDelta (m : LipschitzMolecule 𝕜 X) :
    m = ∑ x ∈ m.toFinsupp.support, m.toFinsupp x • preDelta (𝕜 := 𝕜) x.1 := by
  classical
  apply toFinsupp_injective
  change m.toFinsupp = toFinsuppLinearMap (𝕜 := 𝕜) (X := X)
    (∑ x ∈ m.toFinsupp.support, m.toFinsupp x • preDelta (𝕜 := 𝕜) x.1)
  rw [map_sum]
  conv_lhs => rw [← Finsupp.sum_single m.toFinsupp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change Finsupp.single x (m.toFinsupp x) = m.toFinsupp x • (preDelta (𝕜 := 𝕜) x.1).toFinsupp
  unfold preDelta
  split_ifs with hx
  · exact absurd hx x.2
  · simp [Finsupp.smul_single]

private lemma dist_preDelta (x y : X) :
    dist (preDelta (𝕜 := 𝕜) x) (preDelta (𝕜 := 𝕜) y) = dist x y := by
  rw [dist_eq_norm]
  refine le_antisymm ?_ ?_
  · refine norm_le_of_forall_eval fun g hg ↦ ?_
    rw [map_sub, evalLinear_preDelta, evalLinear_preDelta, ← dist_eq_norm]
    exact (g.dist_apply_le_mul x y).trans
      (by simpa using mul_le_mul_of_nonneg_right hg dist_nonneg)
  · let ψ : X → 𝕜 := fun z ↦ algebraMap ℝ 𝕜 (dist z y - dist 0 y)
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ_lip : ∀ z₁ z₂ : X, dist (ψ z₁) (ψ z₂) ≤ 1 * dist z₁ z₂ := fun z₁ z₂ ↦ by
      rw [one_mul, dist_eq_norm, ← map_sub, norm_algebraMap', Real.norm_eq_abs,
        sub_sub_sub_cancel_right]
      exact abs_dist_sub_le z₁ z₂ y
    let g : PointedLipschitz X 𝕜 := PointedLipschitz.mkOfBound ψ hψ0 zero_le_one hψ_lip
    have hg_le : ‖g‖ ≤ 1 := PointedLipschitz.norm_mkOfBound_le _ _ _ _
    have hle := norm_eval_le_of_norm_le_one (preDelta (𝕜 := 𝕜) x - preDelta (𝕜 := 𝕜) y) hg_le
    rw [map_sub, evalLinear_preDelta, evalLinear_preDelta] at hle
    have hgx : g x - g y = algebraMap ℝ 𝕜 (dist x y) := by simp [g, ψ]
    rw [hgx, norm_algebraMap', Real.norm_of_nonneg dist_nonneg] at hle
    exact hle

private lemma norm_evalLinear_le {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : PointedLipschitz X E) (m : LipschitzMolecule 𝕜 X) :
    ‖evalLinear f m‖ ≤ ‖f‖ * ‖m‖ := by
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' 𝕜 (evalLinear f m)
  have hnorm_eq : ‖φ (evalLinear f m)‖ = ‖evalLinear f m‖ := by
    rw [hφ_val, norm_algebraMap', norm_norm]
  have hφ_sum : φ (evalLinear f m) = evalLinear (φ.toPointedLipschitz.comp f) m := by
    rw [evalLinear_apply, evalLinear_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [map_smul]
  rw [← hnorm_eq, hφ_sum]
  calc
    ‖evalLinear (φ.toPointedLipschitz.comp f) m‖
        ≤ ‖m‖ * ‖φ.toPointedLipschitz.comp f‖ := norm_eval_le_mul m _
    _ ≤ ‖m‖ * (‖φ.toPointedLipschitz‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (φ.toPointedLipschitz.norm_comp_le f) (norm_nonneg m)
    _ = ‖m‖ * (‖φ‖ * ‖f‖) := by rw [ContinuousLinearMap.norm_toPointedLipschitz]
    _ ≤ ‖m‖ * (1 * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg f)) (norm_nonneg m)
    _ = ‖f‖ * ‖m‖ := by ring

private noncomputable def evalCLM {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : PointedLipschitz X E) : LipschitzMolecule 𝕜 X →L[𝕜] E :=
  (evalLinear f).mkContinuous ‖f‖ (norm_evalLinear_le f)

end LipschitzMolecule

/-! ### Public API for Kalton's Lipschitz-Free Banach Space -/

/-- Kalton's and Weaver's Lipschitz-free Banach space `\mathcal{F}_𝕜(X)` (Arens–Eells space) over
`𝕜` (`ℝ` or `ℂ`) associated to a pointed metric space `(X, 0)`. -/
def LipschitzFree (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [MetricSpace X] [Zero X] :
    Type (max u v) :=
  UniformSpace.Completion (LipschitzMolecule 𝕜 X)

/-- Normed additive commutative group structure on `LipschitzFree 𝕜 X`. -/
noncomputable instance instNormedAddCommGroupLipschitzFree (𝕜 : Type u) (X : Type v) [RCLike 𝕜]
    [MetricSpace X] [Zero X] : NormedAddCommGroup (LipschitzFree 𝕜 X) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (LipschitzMolecule 𝕜 X)))

/-- Normed `𝕜`-vector space structure on `LipschitzFree 𝕜 X`. -/
noncomputable instance instNormedSpaceLipschitzFree (𝕜 : Type u) (X : Type v) [RCLike 𝕜]
    [MetricSpace X] [Zero X] : NormedSpace 𝕜 (LipschitzFree 𝕜 X) :=
  inferInstanceAs (NormedSpace 𝕜 (UniformSpace.Completion (LipschitzMolecule 𝕜 X)))

/-- Completeness of the Lipschitz-free space `LipschitzFree 𝕜 X`. -/
instance instCompleteSpaceLipschitzFree (𝕜 : Type u) (X : Type v) [RCLike 𝕜]
    [MetricSpace X] [Zero X] : CompleteSpace (LipschitzFree 𝕜 X) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq (u : ℕ → UniformSpace.Completion (LipschitzMolecule 𝕜 X)) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    have hcomp : @CompleteSpace (UniformSpace.Completion (LipschitzMolecule 𝕜 X))
        (UniformSpace.Completion.uniformSpace (LipschitzMolecule 𝕜 X)) :=
      UniformSpace.Completion.completeSpace (LipschitzMolecule 𝕜 X)
    obtain ⟨z, hz⟩ := @cauchySeq_tendsto_of_complete
      (UniformSpace.Completion (LipschitzMolecule 𝕜 X)) ℕ
      (UniformSpace.Completion.uniformSpace (LipschitzMolecule 𝕜 X)) _ hcomp _ hu'
    refine ⟨(z : LipschitzFree 𝕜 X), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
    exact ⟨N, fun n hn ↦ hN n hn⟩

namespace LipschitzFree

private noncomputable def ofMolecule {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X]
    [Zero X] (m : LipschitzMolecule 𝕜 X) : LipschitzFree 𝕜 X :=
  (m : UniformSpace.Completion (LipschitzMolecule 𝕜 X))

private lemma ofMolecule_add {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X]
    (m₁ m₂ : LipschitzMolecule 𝕜 X) :
    ofMolecule (m₁ + m₂) = ofMolecule m₁ + ofMolecule m₂ :=
  UniformSpace.Completion.coe_add m₁ m₂

private lemma ofMolecule_smul {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X]
    (c : 𝕜) (m : LipschitzMolecule 𝕜 X) :
    ofMolecule (c • m) = c • ofMolecule m :=
  UniformSpace.Completion.coe_smul c m

private lemma ofMolecule_zero {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X] :
    ofMolecule (0 : LipschitzMolecule 𝕜 X) = 0 :=
  UniformSpace.Completion.coe_zero

private lemma dist_ofMolecule {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X]
    (m₁ m₂ : LipschitzMolecule 𝕜 X) :
    dist (ofMolecule m₁) (ofMolecule m₂) = dist m₁ m₂ :=
  UniformSpace.Completion.dist_eq m₁ m₂

private lemma ofMolecule_sum {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X]
    {ι : Type*} (s : Finset ι) (g : ι → LipschitzMolecule 𝕜 X) :
    ofMolecule (∑ i ∈ s, g i) = ∑ i ∈ s, ofMolecule (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ofMolecule_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ofMolecule_add, ih]

/-- The canonical pointed isometric Dirac embedding `\delta : X → \mathcal{F}_𝕜(X)` sending `0`
to `0`. -/
noncomputable def delta (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [MetricSpace X] [Zero X] :
    PointedLipschitz X (LipschitzFree 𝕜 X) :=
  PointedLipschitz.mkOfBound
    (fun x ↦ ofMolecule (LipschitzMolecule.preDelta (𝕜 := 𝕜) x))
    (by simp [LipschitzMolecule.preDelta_zero, ofMolecule_zero])
    zero_le_one
    fun x y ↦ by rw [one_mul, dist_ofMolecule, LipschitzMolecule.dist_preDelta]

/-- The Dirac map `LipschitzFree.delta 𝕜 X` is an exact metric isometry. -/
theorem dist_delta {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X] (x y : X) :
    dist (LipschitzFree.delta 𝕜 X x) (LipschitzFree.delta 𝕜 X y) = dist x y := by
  change dist (ofMolecule (LipschitzMolecule.preDelta (𝕜 := 𝕜) x))
    (ofMolecule (LipschitzMolecule.preDelta (𝕜 := 𝕜) y)) = dist x y
  rw [dist_ofMolecule, LipschitzMolecule.dist_preDelta]

/-- Norm of a difference of Dirac masses when `X` is a normed additive group. -/
theorem norm_delta_sub {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] (x y : X) :
    ‖LipschitzFree.delta 𝕜 X x - LipschitzFree.delta 𝕜 X y‖ = ‖x - y‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, dist_delta]

/-- The norm of the Dirac evaluation `\delta(x)` equals `dist x 0`. -/
@[simp]
theorem norm_delta {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X] (x : X) :
    ‖LipschitzFree.delta 𝕜 X x‖ = dist x 0 := by
  simpa using dist_delta (𝕜 := 𝕜) x 0

/-- The pointed Lipschitz norm of `LipschitzFree.delta 𝕜 X` is at most `1`. -/
theorem norm_delta_le {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X] :
    ‖LipschitzFree.delta 𝕜 X‖ ≤ 1 :=
  (PointedLipschitz.norm_le_iff zero_le_one).mpr fun x y ↦ by rw [dist_delta, one_mul]

/-- Whenever `X` has at least two points, `LipschitzFree.delta 𝕜 X` has norm `1`. -/
theorem norm_delta_eq_one {𝕜 : Type u} {X : Type v} [RCLike 𝕜] [MetricSpace X] [Zero X]
    [Nontrivial X] : ‖LipschitzFree.delta 𝕜 X‖ = 1 := by
  refine le_antisymm norm_delta_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hxpos : 0 < dist x 0 := dist_pos.mpr hx
  have hle : 1 * dist x 0 ≤ ‖LipschitzFree.delta 𝕜 X‖ * dist x 0 := by
    simpa only [one_mul, norm_delta] using (LipschitzFree.delta 𝕜 X).norm_apply_le x
  exact le_of_mul_le_mul_right hle hxpos

/-- Continuous linear operators out of `LipschitzFree 𝕜 X` into a Banach space are uniquely
determined by their values on `LipschitzFree.delta 𝕜 X x`. -/
theorem ext_delta {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [MetricSpace X] [Zero X] {E : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S T : LipschitzFree 𝕜 X →L[𝕜] E}
    (h : ∀ x : X, S (LipschitzFree.delta 𝕜 X x) = T (LipschitzFree.delta 𝕜 X x)) : S = T := by
  have hmol : ∀ m : LipschitzMolecule 𝕜 X, S (ofMolecule m) = T (ofMolecule m) := fun m ↦ by
    rw [LipschitzMolecule.eq_sum_smul_preDelta m, ofMolecule_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ofMolecule_smul, map_smul, map_smul]
    exact congrArg (m.toFinsupp x • ·) (h x.1)
  ext z
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hd : DenseRange ((↑) : LipschitzMolecule 𝕜 X →
      UniformSpace.Completion (LipschitzMolecule 𝕜 X)) :=
    UniformSpace.Completion.denseRange_coe
  have hpos : 0 < ε / (‖S - T‖ + 1) := div_pos hε (by positivity)
  obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd z) (ε / (‖S - T‖ + 1)) hpos
  have hm_dist : ‖z - ofMolecule m‖ ≤ ε / (‖S - T‖ + 1) := by
    rw [← dist_eq_norm]
    exact hm.le
  have hST_m : (S - T) (ofMolecule m) = 0 := by simp [hmol m]
  calc
    ‖S z - T z‖ = ‖(S - T) (z - ofMolecule m)‖ := by rw [map_sub, hST_m, sub_zero]; rfl
    _ ≤ ‖S - T‖ * ‖z - ofMolecule m‖ := (S - T).le_opNorm _
    _ ≤ (‖S - T‖ + 1) * (ε / (‖S - T‖ + 1)) := by
        refine mul_le_mul (by linarith) hm_dist (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

end LipschitzFree

namespace PointedLipschitz

private lemma norm_fromCompletion_evalCLM_le {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [MetricSpace X] [Zero X] {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (f : PointedLipschitz X E) (z : LipschitzFree 𝕜 X) :
    ‖(LipschitzMolecule.evalCLM (𝕜 := 𝕜) f).fromCompletion z‖ ≤ ‖f‖ * ‖z‖ := by
  let L := (LipschitzMolecule.evalCLM (𝕜 := 𝕜) f).fromCompletion
  refine UniformSpace.Completion.induction_on (α := LipschitzMolecule 𝕜 X) z
    (isClosed_le (continuous_norm.comp L.continuous) (continuous_const.mul continuous_norm))
    fun m ↦ ?_
  change ‖L (m : UniformSpace.Completion (LipschitzMolecule 𝕜 X))‖ ≤
    ‖f‖ * ‖(m : UniformSpace.Completion (LipschitzMolecule 𝕜 X))‖
  rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
  exact LipschitzMolecule.norm_evalLinear_le f m

/-- Universal linearization of a pointed Lipschitz map `f : PointedLipschitz X E` into a `𝕜`-Banach
space `E` as a continuous linear operator `LipschitzFree 𝕜 X →L[𝕜] E`. -/
noncomputable def lift (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [MetricSpace X] [Zero X]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) : LipschitzFree 𝕜 X →L[𝕜] E :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ (LipschitzMolecule.evalCLM (𝕜 := 𝕜) f).fromCompletion z
      map_add' := fun z₁ z₂ ↦ (LipschitzMolecule.evalCLM (𝕜 := 𝕜) f).fromCompletion.map_add z₁ z₂
      map_smul' := fun c z ↦ (LipschitzMolecule.evalCLM (𝕜 := 𝕜) f).fromCompletion.map_smul c z }
    ‖f‖
    (norm_fromCompletion_evalCLM_le f)

/-- The linearized operator `f.lift 𝕜` extends `f` along `LipschitzFree.delta 𝕜 X`. -/
@[simp]
theorem lift_delta {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [MetricSpace X] [Zero X] {E : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E)
    (x : X) : f.lift 𝕜 (LipschitzFree.delta 𝕜 X x) = f x := by
  change (LipschitzMolecule.evalCLM (𝕜 := 𝕜) f).fromCompletion
    (LipschitzMolecule.preDelta (𝕜 := 𝕜) x : UniformSpace.Completion (LipschitzMolecule 𝕜 X)) = f x
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact LipschitzMolecule.evalLinear_preDelta f x

/-- Operator-level factorization `(f.lift 𝕜) ∘ δ = f` in `PointedLipschitz X E`. -/
theorem lift_comp_delta {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [MetricSpace X] [Zero X]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) :
    (f.lift 𝕜).toPointedLipschitz.comp (LipschitzFree.delta 𝕜 X) = f :=
  ext fun x ↦ lift_delta f x

/-- Universal linearization preserves norms: `‖f.lift 𝕜‖ = ‖f‖`. -/
@[simp]
theorem norm_lift {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [MetricSpace X] [Zero X] {E : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : PointedLipschitz X E) :
    ‖f.lift 𝕜‖ = ‖f‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _) ?_
  calc
    ‖f‖ = ‖(f.lift 𝕜).toPointedLipschitz.comp (LipschitzFree.delta 𝕜 X)‖ := by
      rw [lift_comp_delta]
    _ ≤ ‖(f.lift 𝕜).toPointedLipschitz‖ * ‖LipschitzFree.delta 𝕜 X‖ :=
      ((f.lift 𝕜).toPointedLipschitz).norm_comp_le _
    _ = ‖f.lift 𝕜‖ * ‖LipschitzFree.delta 𝕜 X‖ := by
      rw [ContinuousLinearMap.norm_toPointedLipschitz]
    _ ≤ ‖f.lift 𝕜‖ * 1 :=
      mul_le_mul_of_nonneg_left LipschitzFree.norm_delta_le (norm_nonneg _)
    _ = ‖f.lift 𝕜‖ := mul_one _

/-- Kalton–Weaver isometric Banach-space isomorphism between `PointedLipschitz X E` and
`LipschitzFree 𝕜 X →L[𝕜] E` for any `𝕜`-Banach space `E`. -/
noncomputable def liftLinearIsometryEquiv (𝕜 : Type u) (X : Type v) (E : Type w) [RCLike 𝕜]
    [MetricSpace X] [Zero X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    PointedLipschitz X E ≃ₗᵢ[𝕜] (LipschitzFree 𝕜 X →L[𝕜] E) where
  toFun f := f.lift 𝕜
  map_add' f g := LipschitzFree.ext_delta fun x ↦ by simp
  map_smul' c f := LipschitzFree.ext_delta fun x ↦ by simp
  invFun T := T.toPointedLipschitz.comp (LipschitzFree.delta 𝕜 X)
  left_inv f := f.lift_comp_delta
  right_inv T := LipschitzFree.ext_delta fun x ↦ by simp
  norm_map' f := f.norm_lift

theorem liftLinearIsometryEquiv_def (𝕜 : Type u) (X : Type v) (E : Type w) [RCLike 𝕜]
    [MetricSpace X] [Zero X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    (liftLinearIsometryEquiv 𝕜 X E : PointedLipschitz X E → (LipschitzFree 𝕜 X →L[𝕜] E)) =
      fun f ↦ f.lift 𝕜 := by
  rfl

@[simp]
theorem liftLinearIsometryEquiv_apply {𝕜 : Type u} {X : Type v} {E : Type w} [RCLike 𝕜]
    [MetricSpace X] [Zero X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) :
    liftLinearIsometryEquiv 𝕜 X E f = f.lift 𝕜 := by
  rfl

@[simp]
theorem liftLinearIsometryEquiv_symm_apply {𝕜 : Type u} {X : Type v} {E : Type w} [RCLike 𝕜]
    [MetricSpace X] [Zero X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (T : LipschitzFree 𝕜 X →L[𝕜] E) :
    (liftLinearIsometryEquiv 𝕜 X E).symm T =
      T.toPointedLipschitz.comp (LipschitzFree.delta 𝕜 X) := by
  rfl

end PointedLipschitz

end LipschitzFree

end NormedSpace
