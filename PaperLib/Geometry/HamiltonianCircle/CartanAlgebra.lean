module

public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Geometry.Manifold.DeRham.Algebra

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Graded Commutative Even Cartan Algebra

Constructs the exterior Cauchy wedge product on Cartan equivariant cohomology and the graded
commutative `ℝ[X]`-algebra $H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$ of even-degree Cartan
equivariant cohomology classes.

## Main declarations

- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanWedge`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanConst`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanConstLinear`: bilinear cohomology
  wedge product and constant degree-zero classes.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanEvenSubmodule`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.CartanEvenPiece`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.CartanEvenEquivAlgebra`:
  even-degree submodule family, homogeneous pieces, and graded commutative `ℝ[X]`-algebra
  $H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$.
- `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanEvenOf`,
  `PaperLib.Geometry.Symplectic.HamiltonianCircle.cartanAlgebraU`: homogeneous even-degree
  embedding and degree-two Euler generator.
-/

@[expose] public section

noncomputable section

open Bundle Manifold Polynomial Set TauCeti
open scoped ContDiff DirectSum Manifold Topology

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Raw Cauchy Wedge Product and Constant Families -/

section RawWedgeAndConst

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Graded Leibniz rule for `mextDerivₗ` across a degree-cast wedge product. -/
theorem SmoothForm.mextDerivₗ_castDegree_wedge {k l r : ℕ} (h : k + l = r)
    (α : SmoothForm I M ℝ k) (β : SmoothForm I M ℝ l) :
    mextDerivₗ I r (SmoothForm.castDegree h (α.wedge β)) =
      SmoothForm.castDegree (by omega : k + 1 + l = r + 1) ((mextDerivₗ I k α).wedge β) +
      (-1 : ℝ) ^ k • SmoothForm.castDegree (by omega : k + (l + 1) = r + 1)
        (α.wedge (mextDerivₗ I l β)) := by
  subst h
  rw [SmoothForm.castDegree_self, SmoothForm.mextDerivₗ_wedge, SmoothForm.cast_eq_castDegree,
    SmoothForm.cast_eq_castDegree]

/-- Pointwise evaluation of a finite sum of smooth forms. -/
theorem smoothForm_sum_eval {ι : Type*} (S : Finset ι) {d : ℕ}
    (f : ι → SmoothForm I M ℝ d) (x : M) (v : Fin d → TangentSpace I x) :
    (∑ i ∈ S, f i : SmoothForm I M ℝ d).1 x v = ∑ i ∈ S, (f i).1 x v := by
  simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]

/-- Constant unit smooth `0`-form $1_M \in \Omega^0(M)$. -/
def cartanOneForm0 : SmoothForm I M ℝ 0 :=
  ⟨RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ)),
    (isSmoothForm_ofFunction_iff.mpr contMDiff_const).mem_smoothBundleForms⟩

@[simp]
theorem cartanOneForm0_val :
    (cartanOneForm0 I M).1 = RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ)) := rfl

theorem cartanOneForm0_eval (x : M) (v : Fin 0 → TangentSpace I x) :
    (cartanOneForm0 I M).1 x v = 1 := by
  rw [cartanOneForm0_val, RoughForm.ofFunction_apply]

theorem mextDerivₗ_cartanOneForm0 : mextDerivₗ I 0 (cartanOneForm0 I M) = 0 := by
  apply Subtype.val_injective; funext x; ext v
  rw [mextDerivₗ_apply, cartanOneForm0_val, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_const]
  rfl

/-- Cauchy wedge product $(\eta \star \tau)_r = \sum_{p=0}^r \eta_p \wedge \tau_{r-p}$ of two form
families. -/
def cartanRawWedge (η τ : CartanFormFamily I M) : CartanFormFamily I M :=
  fun r ↦ ∑ p : Fin (r + 1),
    SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
      ((η p.1).wedge (τ (r - p.1)))

theorem cartanRawWedge_apply (η τ : CartanFormFamily I M) (r : ℕ) :
    cartanRawWedge I M η τ r = ∑ p : Fin (r + 1),
      SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        ((η p.1).wedge (τ (r - p.1))) := rfl

@[simp]
theorem cartanRawWedge_zero (η τ : CartanFormFamily I M) :
    cartanRawWedge I M η τ 0 = (η 0).wedge (τ 0) := by simp [cartanRawWedge]

/-- Pointwise degree-zero evaluation of `cartanRawWedge` multiplies degree-zero evaluations. -/
theorem cartanRawWedge_zero_eval (η τ : CartanFormFamily I M) (x : M) :
    (cartanRawWedge I M η τ 0).1 x 0 = (η 0).1 x 0 * (τ 0).1 x 0 := by
  rw [cartanRawWedge_zero]; exact SmoothForm.wedge_apply_zero_right (η 0) (τ 0) x 0

@[simp]
theorem cartanRawWedge_zero_left (τ : CartanFormFamily I M) :
    cartanRawWedge I M 0 τ = 0 := by funext r; simp [cartanRawWedge]

@[simp]
theorem cartanRawWedge_zero_right (η : CartanFormFamily I M) :
    cartanRawWedge I M η 0 = 0 := by funext r; simp [cartanRawWedge]

theorem cartanRawWedge_add_left (η₁ η₂ τ : CartanFormFamily I M) :
    cartanRawWedge I M (η₁ + η₂) τ = cartanRawWedge I M η₁ τ + cartanRawWedge I M η₂ τ := by
  funext r; simp [cartanRawWedge, ← Finset.sum_add_distrib]

theorem cartanRawWedge_add_right (η τ₁ τ₂ : CartanFormFamily I M) :
    cartanRawWedge I M η (τ₁ + τ₂) = cartanRawWedge I M η τ₁ + cartanRawWedge I M η τ₂ := by
  funext r; simp [cartanRawWedge, ← Finset.sum_add_distrib]

theorem cartanRawWedge_smul_left (c : ℝ) (η τ : CartanFormFamily I M) :
    cartanRawWedge I M (c • η) τ = c • cartanRawWedge I M η τ := by
  funext r; simp [cartanRawWedge, Finset.smul_sum]

theorem cartanRawWedge_smul_right (c : ℝ) (η τ : CartanFormFamily I M) :
    cartanRawWedge I M η (c • τ) = c • cartanRawWedge I M η τ := by
  funext r; simp [cartanRawWedge, Finset.smul_sum]

/-- Raw degree-zero constant form family $r \cdot 1_M$. -/
def cartanConstRaw (r : ℝ) : CartanFormFamily I M
  | 0 => r • cartanOneForm0 I M
  | _ + 1 => 0

@[simp]
theorem cartanConstRaw_zero (r : ℝ) : cartanConstRaw I M r 0 = r • cartanOneForm0 I M := rfl

@[simp]
theorem cartanConstRaw_succ (r : ℝ) (s : ℕ) : cartanConstRaw I M r (s + 1) = 0 := rfl

end RawWedgeAndConst

/-! ### 2. Cartan Cohomology Wedge Product -/

section WedgeAndEvenAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- `cartanRawWedge` maps Cartan cochains of degrees $k$ and $l$ into degree $k + l$. -/
theorem cartanRawWedge_mem_cochains {k l : ℕ} (η : cartanCochains I M k)
    (τ : cartanCochains I M l) :
    cartanRawWedge I M η.1 τ.1 ∈ cartanCochains I M (k + l) := by
  rw [mem_cartanCochains_iff]
  refine ⟨fun r hr ↦ Finset.sum_eq_zero fun p _ ↦ ?_, fun r ↦ ?_⟩
  · by_cases hp : p.1 ≤ k ∧ Even (k - p.1)
    · have hq : ¬ (r - p.1 ≤ l ∧ Even (l - (r - p.1))) := fun ⟨hqle, n, hn⟩ ↦ by
        rcases hp.2 with ⟨m, hm⟩
        have hp_le : p.1 ≤ r := Nat.le_of_lt_succ p.2
        exact hr ⟨by omega, ⟨m + n, by omega⟩⟩
      simp [τ.2.1 (r - p.1) hq]
    · simp [η.2.1 p.1 hp]
  · have hη_lie : ∀ q, SmoothForm.lieDeriv (circleIntegralVectorField I M) (η.1 q) = 0 :=
      fun q ↦ Subtype.ext (by rw [SmoothForm.coe_lieDeriv]; exact η.2.2 q)
    have hτ_lie : ∀ q, SmoothForm.lieDeriv (circleIntegralVectorField I M) (τ.1 q) = 0 :=
      fun q ↦ Subtype.ext (by rw [SmoothForm.coe_lieDeriv]; exact τ.2.2 q)
    simp [cartanRawWedge, map_sum, SmoothForm.lieDeriv_castDegree, SmoothForm.lieDeriv_wedge,
      hη_lie, hτ_lie]

/-- Parity sign identity $(-1)^p \eta_p = (-1)^k \eta_p$ for a degree-$k$ Cartan cochain. -/
theorem cartanCochains_sign_smul {k : ℕ} (η : cartanCochains I M k) (p : ℕ) :
    (-1 : ℝ) ^ p • η.1 p = (-1 : ℝ) ^ k • η.1 p := by
  by_cases hp : p ≤ k ∧ Even (k - p)
  · rcases hp.2 with ⟨m, hm⟩
    have hpow : (-1 : ℝ) ^ p = (-1 : ℝ) ^ k := by
      have hk : k = p + 2 * m := by omega
      rw [hk, pow_add, pow_mul]; simp
    rw [hpow]
  · simp [η.2.1 p hp]

/-- Abstract module identity used to assemble the graded Leibniz rule. -/
theorem cartan_leibniz_linear_rearrange {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B C D : V) (c : ℝ) :
    (A + c • B) - (C + c • D) = (A - C) + c • (B - D) := by
  rw [smul_sub]; abel

/-- Graded Leibniz rule in degree $0$. -/
theorem cartanDiffRaw_cartanRawWedge_zero {k l : ℕ} (η : cartanCochains I M k)
    (τ : cartanCochains I M l) :
    cartanDiffRaw I M (cartanRawWedge I M η.1 τ.1) 0 =
      (cartanRawWedge I M (cartanDiffRaw I M η.1) τ.1 +
        (-1 : ℝ) ^ k • cartanRawWedge I M η.1 (cartanDiffRaw I M τ.1)) 0 := by
  let X := circleIntegralVectorField I M
  have hw1 : cartanRawWedge I M η.1 τ.1 1 =
      SmoothForm.castDegree (by omega : 0 + 1 = 1) ((η.1 0).wedge (τ.1 1)) +
      SmoothForm.castDegree (by omega : 1 + 0 = 1) ((η.1 1).wedge (τ.1 0)) := by
    simp [cartanRawWedge, Fin.sum_univ_two]
  have h0 := SmoothForm.interior_wedge_castDegree (r := 0) (by omega : 0 + 1 = 1) X
    (η.1 0) (τ.1 1)
  have h1 := SmoothForm.interior_wedge_castDegree (r := 0) (by omega : 1 + 0 = 1) X
    (η.1 1) (τ.1 0)
  have hparity : (η.1 0).wedge ((τ.1 1).interior X) =
      (-1 : ℝ) ^ k • ((η.1 0).wedge ((τ.1 1).interior X)) := by
    rw [← LinearMap.map_smul₂, ← cartanCochains_sign_smul I M η 0, pow_zero, one_smul]
  rw [cartanDiffRaw_zero, Pi.add_apply, Pi.smul_apply, hw1, SmoothForm.interior_add, h0, h1]
  simp only [SmoothForm.interiorWedgeLeft_zero, SmoothForm.interiorWedgeRight_succ,
    SmoothForm.interiorWedgeLeft_succ, SmoothForm.interiorWedgeRight_zero,
    SmoothForm.castDegree_self, pow_zero, one_smul, zero_add, smul_zero, add_zero,
    cartanRawWedge_zero, cartanDiffRaw_zero, map_neg, LinearMap.neg_apply, smul_neg]
  rw [← hparity, neg_add_rev, add_comm]

/-- Left-differential Cauchy wedge decomposition in positive degree $s + 1$. -/
theorem cartanRawWedge_cartanDiffRaw_left_succ {k l : ℕ} (η : cartanCochains I M k)
    (τ : cartanCochains I M l) (s : ℕ) :
    cartanRawWedge I M (cartanDiffRaw I M η.1) τ.1 (s + 1) =
      (∑ p : Fin (s + 1), SmoothForm.castDegree (by omega)
        ((mextDerivₗ I p.1 (η.1 p.1)).wedge (τ.1 (s - p.1)))) -
      ∑ q : Fin (s + 2), SmoothForm.castDegree (by omega)
        (((η.1 (q.1 + 1)).interior (circleIntegralVectorField I M)).wedge
          (τ.1 (s + 1 - q.1))) := by
  let X := circleIntegralVectorField I M
  apply Subtype.val_injective; funext x; ext v
  change (cartanRawWedge I M (cartanDiffRaw I M η.1) τ.1 (s + 1)).1 x v =
    (∑ p : Fin (s + 1), SmoothForm.castDegree _ _).1 x v -
      (∑ q : Fin (s + 2), SmoothForm.castDegree _ _).1 x v
  simp only [cartanRawWedge]
  rw [smoothForm_sum_eval, smoothForm_sum_eval, smoothForm_sum_eval,
    Fin.sum_univ_succ (f := fun p : Fin (s + 2) ↦
      (SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        ((cartanDiffRaw I M η.1 p.1).wedge (τ.1 (s + 1 - p.1)))).1 x v),
    Fin.sum_univ_succ (f := fun q : Fin (s + 2) ↦
      (SmoothForm.castDegree _ (((η.1 (q.1 + 1)).interior X).wedge (τ.1 (s + 1 - q.1)))).1 x v)]
  simp only [SmoothForm.castDegree_apply_eval]
  have h0_l : ((cartanDiffRaw I M η.1 (0 : Fin (s + 2)).1).wedge
      (τ.1 (s + 1 - (0 : Fin (s + 2)).1))).1 x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (s + 2)).2))) =
      -(((η.1 ((0 : Fin (s + 2)).1 + 1)).interior X).wedge
        (τ.1 (s + 1 - (0 : Fin (s + 2)).1))).1 x (v ∘ Fin.cast (by simp)) := by
    change ((cartanDiffRaw I M η.1 0).wedge (τ.1 (s + 1))).1 x _ = _
    rw [cartanDiffRaw_zero, LinearMap.map_neg₂]; rfl
  have hstep_l : ∀ (a u d : ℕ) (h1 : (a + 1) + u = s + 1) (h2 : (a + 1) + d = s + 1), u = d →
      ((cartanDiffRaw I M η.1 (a + 1)).wedge (τ.1 u)).1 x (v ∘ Fin.cast h1) =
        ((mextDerivₗ I a (η.1 a)).wedge (τ.1 d)).1 x (v ∘ Fin.cast h2) -
        (((η.1 (a + 2)).interior X).wedge (τ.1 u)).1 x (v ∘ Fin.cast h1) := by
    rintro a _ d h1 h2 rfl; rw [cartanDiffRaw_succ, LinearMap.map_sub₂]; rfl
  have hsum_l : ∑ p : Fin (s + 1),
      ((cartanDiffRaw I M η.1 p.succ.1).wedge (τ.1 (s + 1 - p.succ.1))).1 x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.succ.2))) =
      (∑ p : Fin (s + 1), ((mextDerivₗ I p.1 (η.1 p.1)).wedge (τ.1 (s - p.1))).1 x
        (v ∘ Fin.cast (by have := p.isLt; omega))) -
      ∑ p : Fin (s + 1), (((η.1 (p.succ.1 + 1)).interior X).wedge
        (τ.1 (s + 1 - p.succ.1))).1 x (v ∘ Fin.cast (by have := p.isLt; simp; omega)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hstep_l p.1 (s + 1 - (p.1 + 1)) (s - p.1) _ _ (by omega)
  rw [h0_l, hsum_l]; ring

/-- Right-differential Cauchy wedge decomposition in positive degree $s + 1$. -/
theorem cartanRawWedge_cartanDiffRaw_right_succ {k l : ℕ} (η : cartanCochains I M k)
    (τ : cartanCochains I M l) (s : ℕ) :
    cartanRawWedge I M η.1 (cartanDiffRaw I M τ.1) (s + 1) =
      (∑ p : Fin (s + 1), SmoothForm.castDegree (by omega)
        ((η.1 p.1).wedge (mextDerivₗ I (s - p.1) (τ.1 (s - p.1))))) -
      ∑ q : Fin (s + 2), SmoothForm.castDegree (by omega)
        ((η.1 q.1).wedge
          ((τ.1 (s + 1 - q.1 + 1)).interior (circleIntegralVectorField I M))) := by
  let X := circleIntegralVectorField I M
  apply Subtype.val_injective; funext x; ext v
  change (cartanRawWedge I M η.1 (cartanDiffRaw I M τ.1) (s + 1)).1 x v =
    (∑ p : Fin (s + 1), SmoothForm.castDegree _ _).1 x v -
      (∑ q : Fin (s + 2), SmoothForm.castDegree _ _).1 x v
  simp only [cartanRawWedge]
  rw [smoothForm_sum_eval, smoothForm_sum_eval, smoothForm_sum_eval,
    Fin.sum_univ_castSucc (f := fun p : Fin (s + 2) ↦
      (SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        ((η.1 p.1).wedge (cartanDiffRaw I M τ.1 (s + 1 - p.1)))).1 x v),
    Fin.sum_univ_castSucc (f := fun q : Fin (s + 2) ↦
      (SmoothForm.castDegree _ ((η.1 q.1).wedge ((τ.1 (s + 1 - q.1 + 1)).interior X))).1 x v)]
  simp only [SmoothForm.castDegree_apply_eval]
  have hlast_r : ((η.1 (Fin.last (s + 1)).1).wedge
      (cartanDiffRaw I M τ.1 (s + 1 - (Fin.last (s + 1)).1))).1 x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last (s + 1)).2))) =
      -(((η.1 (Fin.last (s + 1)).1).wedge
        ((τ.1 (s + 1 - (Fin.last (s + 1)).1 + 1)).interior X)).1 x (v ∘ Fin.cast (by simp))) := by
    have h0 : ∀ (u : ℕ) (h1 : (s + 1) + u = s + 1), u = 0 →
        ((η.1 (s + 1)).wedge (cartanDiffRaw I M τ.1 u)).1 x (v ∘ Fin.cast h1) =
          -(((η.1 (s + 1)).wedge ((τ.1 (u + 1)).interior X)).1 x (v ∘ Fin.cast h1)) := by
      rintro _ h1 rfl; rw [cartanDiffRaw_zero, map_neg]; rfl
    exact h0 (s + 1 - (s + 1)) _ (Nat.sub_self _)
  have hstep_r : ∀ (a u d : ℕ) (h1 : a + u = s + 1) (h2 : a + (d + 1) = s + 1), u = d + 1 →
      ((η.1 a).wedge (cartanDiffRaw I M τ.1 u)).1 x (v ∘ Fin.cast h1) =
        ((η.1 a).wedge (mextDerivₗ I d (τ.1 d))).1 x (v ∘ Fin.cast h2) -
        ((η.1 a).wedge ((τ.1 (u + 1)).interior X)).1 x (v ∘ Fin.cast h1) := by
    rintro a _ d h1 h2 rfl; rw [cartanDiffRaw_succ, map_sub]; rfl
  have hsum_r : ∑ p : Fin (s + 1),
      ((η.1 (Fin.castSucc p).1).wedge
        (cartanDiffRaw I M τ.1 (s + 1 - (Fin.castSucc p).1))).1 x
          (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc p).2))) =
      (∑ p : Fin (s + 1), ((η.1 p.1).wedge (mextDerivₗ I (s - p.1) (τ.1 (s - p.1)))).1 x
        (v ∘ Fin.cast (by have := p.isLt; omega))) -
      ∑ p : Fin (s + 1), ((η.1 (Fin.castSucc p).1).wedge
        ((τ.1 (s + 1 - (Fin.castSucc p).1 + 1)).interior X)).1 x (v ∘ Fin.cast (by simp)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦
      hstep_r p.1 (s + 1 - p.1) (s - p.1) _ _ (by have := p.isLt; omega)
  rw [hlast_r, hsum_r]; ring

/-- Graded Leibniz rule
$d_{S^1}(\eta \star \tau) = (d_{S^1}\eta)\star\tau + (-1)^k \eta\star(d_{S^1}\tau)$ for
`cartanRawWedge`. -/
theorem cartanDiffRaw_cartanRawWedge {k l : ℕ} (η : cartanCochains I M k)
    (τ : cartanCochains I M l) :
    cartanDiffRaw I M (cartanRawWedge I M η.1 τ.1) =
      cartanRawWedge I M (cartanDiffRaw I M η.1) τ.1 +
        (-1 : ℝ) ^ k • cartanRawWedge I M η.1 (cartanDiffRaw I M τ.1) := by
  funext r
  cases r with
  | zero => exact cartanDiffRaw_cartanRawWedge_zero I M η τ
  | succ s =>
    let X := circleIntegralVectorField I M
    have hd_part : mextDerivₗ I s (cartanRawWedge I M η.1 τ.1 s) =
        (∑ p : Fin (s + 1), SmoothForm.castDegree (by omega)
          ((mextDerivₗ I p.1 (η.1 p.1)).wedge (τ.1 (s - p.1)))) +
        (-1 : ℝ) ^ k • ∑ p : Fin (s + 1), SmoothForm.castDegree (by omega)
          ((η.1 p.1).wedge (mextDerivₗ I (s - p.1) (τ.1 (s - p.1)))) := by
      simp only [cartanRawWedge, map_sum]
      have hstep (p : Fin (s + 1)) :
          mextDerivₗ I s (SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
            ((η.1 p.1).wedge (τ.1 (s - p.1)))) =
          SmoothForm.castDegree (by omega)
            ((mextDerivₗ I p.1 (η.1 p.1)).wedge (τ.1 (s - p.1))) +
          (-1 : ℝ) ^ k • SmoothForm.castDegree (by omega)
            ((η.1 p.1).wedge (mextDerivₗ I (s - p.1) (τ.1 (s - p.1)))) := by
        rw [SmoothForm.mextDerivₗ_castDegree_wedge I M]; congr 1
        rw [← (SmoothForm.castDegree _).map_smul, ← (SmoothForm.castDegree _).map_smul,
          ← LinearMap.map_smul₂, cartanCochains_sign_smul I M η p.1, LinearMap.map_smul₂]
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hi_part : (cartanRawWedge I M η.1 τ.1 (s + 2)).interior X =
        (∑ p : Fin (s + 3), SmoothForm.interiorWedgeLeft
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) X (η.1 p.1) (τ.1 (s + 2 - p.1))) +
        (-1 : ℝ) ^ k • ∑ p : Fin (s + 3), SmoothForm.interiorWedgeRight
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) X (η.1 p.1) (τ.1 (s + 2 - p.1)) := by
      have hsum_int : ∀ S : Finset (Fin (s + 3)),
          (∑ p ∈ S, SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
              ((η.1 p.1).wedge (τ.1 (s + 2 - p.1)))).interior X =
          ∑ p ∈ S, (SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
              ((η.1 p.1).wedge (τ.1 (s + 2 - p.1)))).interior X := fun S ↦ by
        classical
        refine Finset.induction_on S (by simp) fun a T ha ih ↦ ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.interior_add, ih]
      rw [cartanRawWedge, hsum_int]
      have hterm (p : Fin (s + 3)) :
          (SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
            ((η.1 p.1).wedge (τ.1 (s + 2 - p.1)))).interior X =
          SmoothForm.interiorWedgeLeft
            (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) X (η.1 p.1) (τ.1 (s + 2 - p.1)) +
          (-1 : ℝ) ^ k • SmoothForm.interiorWedgeRight
            (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) X (η.1 p.1) (τ.1 (s + 2 - p.1)) := by
        rw [SmoothForm.interior_wedge_castDegree]; congr 1
        have hright_sign : ∀ (q : ℕ) (hq : p.1 + q = s + 1 + 1) (ψ : SmoothForm I M ℝ q),
            (-1 : ℝ) ^ p.1 • SmoothForm.interiorWedgeRight hq X (η.1 p.1) ψ =
              (-1 : ℝ) ^ k • SmoothForm.interiorWedgeRight hq X (η.1 p.1) ψ := by
          intro q hq ψ
          cases q with
          | zero => simp
          | succ q' =>
            rw [SmoothForm.interiorWedgeRight_succ, ← (SmoothForm.castDegree _).map_smul,
              ← (SmoothForm.castDegree _).map_smul, ← LinearMap.map_smul₂,
              cartanCochains_sign_smul I M η p.1, LinearMap.map_smul₂]
        exact hright_sign (s + 2 - p.1) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
          (τ.1 (s + 2 - p.1))
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hi_left : (∑ p : Fin (s + 3), SmoothForm.interiorWedgeLeft
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) X (η.1 p.1) (τ.1 (s + 2 - p.1))) =
        ∑ q : Fin (s + 2), SmoothForm.castDegree (by omega)
          (((η.1 (q.1 + 1)).interior X).wedge (τ.1 (s + 1 - q.1))) := by
      rw [Fin.sum_univ_succ]
      have hz0 : SmoothForm.interiorWedgeLeft
          (Nat.add_sub_of_le (Nat.le_of_lt_succ (0 : Fin (s + 3)).2)) X
          (η.1 (0 : Fin (s + 3)).1) (τ.1 (s + 2 - (0 : Fin (s + 3)).1)) = 0 := rfl
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsucc : ∀ (m : ℕ) (hm : (q.1 + 1) + m = s + 1 + 1), m = s + 1 - q.1 →
          SmoothForm.interiorWedgeLeft hm X (η.1 (q.1 + 1)) (τ.1 m) =
            SmoothForm.castDegree (by have := q.isLt; omega)
              (((η.1 (q.1 + 1)).interior X).wedge (τ.1 (s + 1 - q.1))) := by
        rintro _ hm rfl; rfl
      exact hsucc (s + 2 - (q.1 + 1)) _ (by omega)
    have hi_right : (∑ p : Fin (s + 3), SmoothForm.interiorWedgeRight
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) X (η.1 p.1) (τ.1 (s + 2 - p.1))) =
        ∑ q : Fin (s + 2), SmoothForm.castDegree (by omega)
          ((η.1 q.1).wedge ((τ.1 (s + 1 - q.1 + 1)).interior X)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : SmoothForm.interiorWedgeRight
          (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last (s + 2)).2)) X
          (η.1 (Fin.last (s + 2)).1) (τ.1 (s + 2 - (Fin.last (s + 2)).1)) = 0 := by
        have h0 : ∀ (m : ℕ) (hm : (s + 2) + m = s + 1 + 1), m = 0 →
            SmoothForm.interiorWedgeRight hm X (η.1 (s + 2)) (τ.1 m) = 0 := by
          rintro _ hm rfl; rfl
        exact h0 (s + 2 - (s + 2)) _ (Nat.sub_self _)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsucc : ∀ (m : ℕ) (hm : q.1 + m = s + 1 + 1), m = (s + 1 - q.1) + 1 →
          SmoothForm.interiorWedgeRight hm X (η.1 q.1) (τ.1 m) =
            SmoothForm.castDegree (by have := q.isLt; omega)
              ((η.1 q.1).wedge ((τ.1 (s + 1 - q.1 + 1)).interior X)) := by
        rintro _ hm rfl; rfl
      exact hsucc (s + 2 - q.1) _ (by have := q.isLt; omega)
    rw [cartanDiffRaw_succ, Pi.add_apply, Pi.smul_apply, hd_part, hi_part, hi_left, hi_right,
      cartanRawWedge_cartanDiffRaw_left_succ, cartanRawWedge_cartanDiffRaw_right_succ]
    exact cartan_leibniz_linear_rearrange _ _ _ _ _

/-- The Cauchy wedge product of two Cartan cocycles is a Cartan cocycle. -/
theorem cartanRawWedge_mem_cocycles {k l : ℕ} (η : cartanCocycles I M k)
    (τ : cartanCocycles I M l) :
    (⟨cartanRawWedge I M η.1.1 τ.1.1, cartanRawWedge_mem_cochains I M η.1 τ.1⟩ :
      cartanCochains I M (k + l)) ∈ cartanCocycles I M (k + l) := by
  rw [mem_cartanCocycles_iff]; apply Subtype.ext
  have h := cartanDiffRaw_cartanRawWedge I M η.1 τ.1
  have hη0 : cartanDiffRaw I M η.1.1 = 0 :=
    congrArg Subtype.val ((mem_cartanCocycles_iff I M k η.1).mp η.2)
  have hτ0 : cartanDiffRaw I M τ.1.1 = 0 :=
    congrArg Subtype.val ((mem_cartanCocycles_iff I M l τ.1).mp τ.2)
  simpa [coe_cartanDiff, hη0, hτ0] using h

/-- Cocycle-level Cauchy wedge product. -/
def cartanCocycleWedge (k l : ℕ) (η : cartanCocycles I M k) (τ : cartanCocycles I M l) :
    cartanCocycles I M (k + l) :=
  ⟨⟨cartanRawWedge I M η.1.1 τ.1.1, cartanRawWedge_mem_cochains I M η.1 τ.1⟩,
    cartanRawWedge_mem_cocycles I M η τ⟩

@[simp]
theorem coe_cartanCocycleWedge_apply (k l : ℕ) (η : cartanCocycles I M k)
    (τ : cartanCocycles I M l) (r : ℕ) :
    (cartanCocycleWedge I M k l η τ).1.1 r = cartanRawWedge I M η.1.1 τ.1.1 r := rfl

/-- Right coboundary vanishing for `cartanCocycleWedge`. -/
theorem cartanCocycleWedge_mem_coboundaries_right {k l : ℕ} (η : cartanCocycles I M k)
    {τ : cartanCocycles I M l} (hτ : τ ∈ cartanCoboundaries I M l) :
    cartanEquivCohomology.mk I M (k + l) (cartanCocycleWedge I M k l η τ) = 0 := by
  rw [cartanEquivCohomology.mk_eq_zero_iff]
  rw [mem_cartanCoboundaries_iff] at hτ
  cases l with
  | zero =>
    simp only [cartanCoboundariesData_zero, Submodule.mem_bot] at hτ
    have hz : (cartanCocycleWedge I M k 0 η τ).1 = 0 := by
      apply Subtype.ext; simp [cartanCocycleWedge, hτ]
    rw [hz]; exact zero_mem _
  | succ l' =>
    obtain ⟨σ, hσ⟩ := hτ
    let prim : cartanCochains I M (k + l') :=
      (-1 : ℝ) ^ k • ⟨cartanRawWedge I M η.1.1 σ.1, cartanRawWedge_mem_cochains I M η.1 σ⟩
    have hη0 : cartanDiffRaw I M η.1.1 = 0 :=
      congrArg Subtype.val ((mem_cartanCocycles_iff I M k η.1).mp η.2)
    have hdiff_prim : cartanDiffRaw I M prim.1 = cartanRawWedge I M η.1.1 τ.1.1 := by
      have h1 := cartanDiffRaw_cartanRawWedge I M η.1 σ
      have hσ' : cartanDiffRaw I M σ.1 = τ.1.1 := congrArg Subtype.val hσ
      rw [hη0, cartanRawWedge_zero_left, zero_add, hσ'] at h1
      change cartanDiffRaw I M ((-1 : ℝ) ^ k • cartanRawWedge I M η.1.1 σ.1) = _
      rw [map_smul, h1, smul_smul, ← pow_add, show k + k = 2 * k by omega]
      simp [pow_mul]
    exact ⟨prim, Subtype.ext hdiff_prim⟩

/-- Left coboundary vanishing for `cartanCocycleWedge`. -/
theorem cartanCocycleWedge_mem_coboundaries_left {k l : ℕ} {η : cartanCocycles I M k}
    (hη : η ∈ cartanCoboundaries I M k) (τ : cartanCocycles I M l) :
    cartanEquivCohomology.mk I M (k + l) (cartanCocycleWedge I M k l η τ) = 0 := by
  rw [cartanEquivCohomology.mk_eq_zero_iff]
  rw [mem_cartanCoboundaries_iff] at hη
  cases k with
  | zero =>
    simp only [cartanCoboundariesData_zero, Submodule.mem_bot] at hη
    have hz : (cartanCocycleWedge I M 0 l η τ).1 = 0 := by
      apply Subtype.ext; simp [cartanCocycleWedge, hη]
    rw [hz]; exact zero_mem _
  | succ k' =>
    obtain ⟨σ, hσ⟩ := hη
    have hτ0 : cartanDiffRaw I M τ.1.1 = 0 :=
      congrArg Subtype.val ((mem_cartanCocycles_iff I M l τ.1).mp τ.2)
    have h1 := cartanDiffRaw_cartanRawWedge I M σ τ.1
    have hσ' : cartanDiffRaw I M σ.1 = η.1.1 := congrArg Subtype.val hσ
    rw [hτ0, cartanRawWedge_zero_right, smul_zero, add_zero, hσ'] at h1
    have hmem_range : ∀ (d : ℕ) (_ : d = (k' + l) + 1) (c : cartanCochains I M d)
        (ψ : cartanCochains I M (k' + l)),
        cartanDiffRaw I M ψ.1 = c.1 → c ∈ cartanCoboundariesData I M d := by
      rintro _ rfl c ψ hψ; exact ⟨ψ, Subtype.ext hψ⟩
    exact hmem_range (k' + 1 + l) (by omega) _
      ⟨cartanRawWedge I M σ.1 τ.1.1, cartanRawWedge_mem_cochains I M σ τ.1⟩ h1

/-- Partially descended right-linear wedge product with a fixed Cartan cocycle `η`. -/
def cartanWedgeRight (k l : ℕ) (η : cartanCocycles I M k) :
    cartanEquivCohomology I M l →ₗ[ℝ] cartanEquivCohomology I M (k + l) :=
  Submodule.liftQ (cartanCoboundaries I M l)
    { toFun := fun τ ↦ cartanEquivCohomology.mk I M (k + l) (cartanCocycleWedge I M k l η τ)
      map_add' := fun τ₁ τ₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; apply Subtype.ext
        exact cartanRawWedge_add_right I M η.1.1 τ₁.1.1 τ₂.1.1
      map_smul' := fun c τ ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; apply Subtype.ext
        exact cartanRawWedge_smul_right I M c η.1.1 τ.1.1 }
    fun _ hτ ↦ cartanCocycleWedge_mem_coboundaries_right I M η hτ

@[simp]
theorem cartanWedgeRight_mk (k l : ℕ) (η : cartanCocycles I M k) (τ : cartanCocycles I M l) :
    cartanWedgeRight I M k l η (cartanEquivCohomology.mk I M l τ) =
      cartanEquivCohomology.mk I M (k + l) (cartanCocycleWedge I M k l η τ) := rfl

/-- Bilinear cohomology wedge product
$H^k_{S^1,\mathrm{dR}}(M) \times H^l_{S^1,\mathrm{dR}}(M) \to H^{k+l}_{S^1,\mathrm{dR}}(M)$. -/
def cartanWedge (k l : ℕ) :
    cartanEquivCohomology I M k →ₗ[ℝ]
      cartanEquivCohomology I M l →ₗ[ℝ] cartanEquivCohomology I M (k + l) :=
  Submodule.liftQ (cartanCoboundaries I M k)
    { toFun := cartanWedgeRight I M k l
      map_add' := fun η₁ η₂ ↦ LinearMap.ext fun β ↦ by
        obtain ⟨τ, rfl⟩ := cartanEquivCohomology.mk_surjective I M l β
        rw [LinearMap.add_apply, cartanWedgeRight_mk, cartanWedgeRight_mk, cartanWedgeRight_mk,
          ← map_add]
        congr 1; apply Subtype.ext; apply Subtype.ext
        exact cartanRawWedge_add_left I M η₁.1.1 η₂.1.1 τ.1.1
      map_smul' := fun c η ↦ LinearMap.ext fun β ↦ by
        obtain ⟨τ, rfl⟩ := cartanEquivCohomology.mk_surjective I M l β
        rw [RingHom.id_apply, LinearMap.smul_apply, cartanWedgeRight_mk, cartanWedgeRight_mk,
          ← map_smul]
        congr 1; apply Subtype.ext; apply Subtype.ext
        exact cartanRawWedge_smul_left I M c η.1.1 τ.1.1 }
    fun η hη ↦ by
      rw [LinearMap.mem_ker]; ext β
      obtain ⟨τ, rfl⟩ := cartanEquivCohomology.mk_surjective I M l β
      change cartanWedgeRight I M k l η (cartanEquivCohomology.mk I M l τ) = 0
      rw [cartanWedgeRight_mk]; exact cartanCocycleWedge_mem_coboundaries_left I M hη τ

@[simp]
theorem cartanWedge_mk (k l : ℕ) (η : cartanCocycles I M k) (τ : cartanCocycles I M l) :
    cartanWedge I M k l (cartanEquivCohomology.mk I M k η) (cartanEquivCohomology.mk I M l τ) =
      cartanEquivCohomology.mk I M (k + l) (cartanCocycleWedge I M k l η τ) := rfl

/-- Constant form families lie in `cartanCochains I M 0`. -/
theorem cartanConstRaw_mem_cartanCochains (r : ℝ) :
    cartanConstRaw I M r ∈ cartanCochains I M 0 := by
  rw [mem_cartanCochains_iff]
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_⟩
  · cases q with
    | zero => exact False.elim (hq ⟨le_rfl, ⟨0, rfl⟩⟩)
    | succ _ => rfl
  · cases q with
    | zero =>
      rw [cartanConstRaw_zero, map_smul, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
        mextDerivₗ_cartanOneForm0, SmoothForm.interior_zero, smul_zero]
    | succ _ => exact map_zero _

/-- Constant Cartan cocycle $r \cdot 1_M \in H^0_{S^1,\mathrm{dR}}(M)$. -/
def cartanConstCocycle (r : ℝ) : cartanCocycles I M 0 :=
  ⟨⟨cartanConstRaw I M r, cartanConstRaw_mem_cartanCochains I M r⟩,
    by
      rw [mem_cartanCocycles_iff]; apply Subtype.ext; funext q
      cases q with
      | zero => simp
      | succ s =>
        simp only [coe_cartanDiff, cartanDiffRaw_succ, Submodule.coe_zero, Pi.zero_apply]
        cases s with
        | zero => simp [mextDerivₗ_cartanOneForm0]
        | succ _ => simp⟩

@[simp]
theorem coe_cartanConstCocycle_apply (r : ℝ) (q : ℕ) :
    (cartanConstCocycle I M r).1.1 q = cartanConstRaw I M r q := rfl

/-- Constant Cartan cohomology class $r \cdot 1_M \in H^0_{S^1,\mathrm{dR}}(M)$. -/
def cartanConst (r : ℝ) : cartanEquivCohomology I M 0 :=
  cartanEquivCohomology.mk I M 0 (cartanConstCocycle I M r)

theorem cartanConst_def (r : ℝ) :
    cartanConst I M r = cartanEquivCohomology.mk I M 0 (cartanConstCocycle I M r) := rfl

/-- Linear embedding $\mathbb{R} \to H^0_{S^1,\mathrm{dR}}(M)$ sending $r$ to $r \cdot 1_M$. -/
def cartanConstLinear : ℝ →ₗ[ℝ] cartanEquivCohomology I M 0 where
  toFun := cartanConst I M
  map_add' r s := by
    rw [cartanConst_def, cartanConst_def, cartanConst_def, ← map_add]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext q
    cases q with
    | zero => exact add_smul r s (cartanOneForm0 I M)
    | succ _ => exact (zero_add 0).symm
  map_smul' c r := by
    rw [RingHom.id_apply, cartanConst_def, cartanConst_def, ← map_smul]
    congr 1; apply Subtype.ext; apply Subtype.ext; funext q
    cases q with
    | zero => exact mul_smul c r (cartanOneForm0 I M)
    | succ _ => exact (smul_zero c).symm

theorem cartanConstLinear_apply (r : ℝ) : cartanConstLinear I M r = cartanConst I M r := rfl

@[simp]
theorem cartanConst_zero : cartanConst I M 0 = 0 := (cartanConstLinear I M).map_zero

/-! ### 3. Graded Commutative `ℝ[X]`-Algebra $H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$ -/

/-- Even-degree submodule family $\mathcal{A}_k(M) \subseteq H^k_{S^1,\mathrm{dR}}(M)$ (`⊤` when
`Even k`, `⊥` when `Odd k`). -/
def cartanEvenSubmodule (k : ℕ) : Submodule ℝ (cartanEquivCohomology I M k) :=
  if Even k then ⊤ else ⊥

theorem cartanEvenSubmodule_of_even {k : ℕ} (hk : Even k) :
    cartanEvenSubmodule I M k = ⊤ := ite_eq_left hk

theorem cartanEvenSubmodule_of_not_even {k : ℕ} (hk : ¬ Even k) :
    cartanEvenSubmodule I M k = ⊥ := ite_eq_right hk

@[simp]
theorem cartanEvenSubmodule_even (m : ℕ) : cartanEvenSubmodule I M (2 * m) = ⊤ := by
  simp [cartanEvenSubmodule]

@[simp]
theorem cartanEvenSubmodule_odd (m : ℕ) : cartanEvenSubmodule I M (2 * m + 1) = ⊥ := by
  have hnot : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
  simp [cartanEvenSubmodule, hnot]

/-- Homogeneous even-degree piece $\mathcal{A}_k(M)$. -/
abbrev CartanEvenPiece (k : ℕ) : Type _ := ↥(cartanEvenSubmodule I M k)

/-- Linear equivalence $\mathcal{A}_{2m}(M) \simeq_{\mathbb{R}} H^{2m}_{S^1,\mathrm{dR}}(M)$. -/
def cartanEvenPieceEquiv (m : ℕ) :
    CartanEvenPiece I M (2 * m) ≃ₗ[ℝ] cartanEquivCohomology I M (2 * m) :=
  LinearEquiv.ofTop (cartanEvenSubmodule I M (2 * m)) (cartanEvenSubmodule_even I M m)

@[simp]
theorem cartanEvenPieceEquiv_apply (m : ℕ) (x : CartanEvenPiece I M (2 * m)) :
    cartanEvenPieceEquiv I M m x = x.1 := rfl

@[simp]
theorem cartanEvenPieceEquiv_symm_coe (m : ℕ) (α : cartanEquivCohomology I M (2 * m)) :
    ((cartanEvenPieceEquiv I M m).symm α).1 = α := rfl

/-- The graded commutative even equivariant de Rham algebra
$H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M) = \bigoplus_{k \in \mathbb{N}} \mathcal{A}_k(M)$. -/
abbrev CartanEvenEquivAlgebra : Type _ := ⨁ k : ℕ, CartanEvenPiece I M k

/-- Wedge product of even-submodule elements stays in `cartanEvenSubmodule`. -/
theorem cartanWedge_mem_even {k l : ℕ} (a : CartanEvenPiece I M k)
    (b : CartanEvenPiece I M l) :
    cartanWedge I M k l a.1 b.1 ∈ cartanEvenSubmodule I M (k + l) := by
  by_cases hk : Even k
  · by_cases hl : Even l
    · have hkl : Even (k + l) := hk.add hl; simp [cartanEvenSubmodule, hkl]
    · have hb0 : b.1 = 0 := by simpa [cartanEvenSubmodule, hl] using b.2
      rw [hb0, map_zero]; exact zero_mem _
  · have ha0 : a.1 = 0 := by simpa [cartanEvenSubmodule, hk] using a.2
    rw [ha0, LinearMap.map_zero₂]; exact zero_mem _

/-- Heterogeneous equality of `CartanEvenPiece` elements from equality of indices and classes. -/
theorem evenPiece_mk_heq {a b : ℕ} (h : a = b)
    (x : CartanEvenPiece I M a) (y : CartanEvenPiece I M b) (hxy : HEq x.1 y.1) : HEq x y := by
  subst h; exact heq_of_eq (Subtype.ext (eq_of_heq hxy))

/-- Heterogeneous equality of Cartan cohomology classes from componentwise cocycle equality. -/
theorem cartanCohomology_mk_heq {a b : ℕ} (h : a = b)
    (η : cartanCocycles I M a) (τ : cartanCocycles I M b) (hητ : ∀ q, η.1.1 q = τ.1.1 q) :
    HEq (cartanEquivCohomology.mk I M a η) (cartanEquivCohomology.mk I M b τ) := by
  subst h
  refine heq_of_eq (congrArg (cartanEquivCohomology.mk I M a) ?_)
  apply Subtype.ext; apply Subtype.ext; funext q; exact hητ q

namespace CartanEvenEquivAlgebra

/-- Graded multiplication on `CartanEvenPiece I M`. -/
instance instGMul : GradedMonoid.GMul (CartanEvenPiece I M) where
  mul a b := ⟨cartanWedge I M _ _ a.1 b.1, cartanWedge_mem_even I M a b⟩

/-- Graded multiplicative identity $1 \in \mathcal{A}_0(M)$. -/
instance instGOne : GradedMonoid.GOne (CartanEvenPiece I M) where
  one := ⟨cartanConst I M 1, by simp [cartanEvenSubmodule]⟩

@[simp]
theorem gMul_val {k l : ℕ} (a : CartanEvenPiece I M k) (b : CartanEvenPiece I M l) :
    (GradedMonoid.GMul.mul a b).1 = cartanWedge I M k l a.1 b.1 := rfl

@[simp]
theorem gMul_coe {k l : ℕ} (a : CartanEvenPiece I M k) (b : CartanEvenPiece I M l) :
    ((GradedMonoid.GMul.mul a b : CartanEvenPiece I M (k + l)) :
      cartanEquivCohomology I M (k + l)) = cartanWedge I M k l a.1 b.1 := rfl

@[simp]
theorem gOne_val : (GradedMonoid.GOne.one : CartanEvenPiece I M 0).1 = cartanConst I M 1 := rfl

@[simp]
theorem gOne_coe :
    ((GradedMonoid.GOne.one : CartanEvenPiece I M 0) : cartanEquivCohomology I M 0) =
      cartanConst I M 1 := rfl

/-- Right multiplication by a degree-zero constant class scales by that constant. -/
theorem cartanConst_wedge_right {k : ℕ} (a : cartanEquivCohomology I M k) (r : ℝ) :
    cartanWedge I M k 0 a (cartanConst I M r) = r • a := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k a
  rw [cartanConst_def, cartanWedge_mk, ← map_smul]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  simp only [cartanCocycleWedge, cartanConstCocycle, Submodule.coe_smul, Pi.smul_apply,
    cartanRawWedge]
  rw [Fin.sum_univ_castSucc]
  have hinit : ∑ i : Fin q,
      SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.castSucc i).2))
        ((η.1.1 (Fin.castSucc i).1).wedge (cartanConstRaw I M r (q - (Fin.castSucc i).1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (Fin.castSucc i).1 = i.1 := rfl
    obtain ⟨m, hm⟩ : ∃ m, q - (Fin.castSucc i).1 = m + 1 :=
      ⟨q - i.1 - 1, by rw [hi]; have := i.isLt; omega⟩
    have hc0 : ∀ u : ℕ, u = m + 1 → cartanConstRaw I M r u = 0 := by rintro _ rfl; rfl
    rw [hc0 _ hm, map_zero, map_zero]
  rw [hinit, zero_add]
  have hlast : ∀ (u : ℕ) (hu : (Fin.last q).1 + u = q), u = 0 →
      SmoothForm.castDegree hu ((η.1.1 (Fin.last q).1).wedge (cartanConstRaw I M r u)) =
        r • η.1.1 q := by
    rintro _ hu rfl
    change SmoothForm.castDegree hu ((η.1.1 q).wedge (r • cartanOneForm0 I M)) = r • η.1.1 q
    rw [SmoothForm.castDegree_self, map_smul]
    apply Subtype.val_injective; funext x; ext v
    change r * ((η.1.1 q).wedge (cartanOneForm0 I M)).1 x v = r * (η.1.1 q).1 x v
    rw [SmoothForm.wedge_apply_zero_right, cartanOneForm0_eval, mul_one]
  exact hlast (q - (Fin.last q).1) _ (Nat.sub_self q)

/-- Left multiplication by a degree-zero constant class scales by that constant. -/
theorem cartanConst_wedge_left {k : ℕ} (r : ℝ) (a : cartanEquivCohomology I M k) :
    HEq (cartanWedge I M 0 k (cartanConst I M r) a) (r • a) := by
  obtain ⟨η, rfl⟩ := cartanEquivCohomology.mk_surjective I M k a
  rw [cartanConst_def, cartanWedge_mk, ← map_smul]
  refine cartanCohomology_mk_heq I M (Nat.zero_add k) _ _ fun q ↦ ?_
  simp only [cartanCocycleWedge, cartanConstCocycle, Submodule.coe_smul, Pi.smul_apply,
    cartanRawWedge]
  rw [Fin.sum_univ_succ]
  have htail : ∑ i : Fin q,
      SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ i.succ.2))
        ((cartanConstRaw I M r i.succ.1).wedge (η.1.1 (q - i.succ.1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change SmoothForm.castDegree _ ((cartanConstRaw I M r (i.1 + 1)).wedge _) = 0
    rw [cartanConstRaw_succ, LinearMap.map_zero₂, map_zero]
  rw [htail, add_zero]
  have hhead : ∀ (u w : ℕ) (huw : u + w = q), u = 0 → q = w →
      SmoothForm.castDegree huw ((cartanConstRaw I M r u).wedge (η.1.1 w)) = r • η.1.1 q := by
    rintro _ _ huw rfl rfl
    rw [cartanConstRaw_zero, LinearMap.map_smul₂, map_smul]
    apply Subtype.val_injective; funext x; ext v
    change r * (SmoothForm.castDegree huw ((cartanOneForm0 I M).wedge (η.1.1 q))).1 x v =
      r * (η.1.1 q).1 x v
    rw [SmoothForm.castDegree_apply_eval, SmoothForm.coe_wedge, cartanOneForm0_val,
      RoughForm.ofFunction_wedge_apply, one_mul]
    exact congrArg (r * ·) (congrArg _ (funext fun _ ↦ rfl))
  exact hhead (0 : Fin (q + 1)).1 (q - (0 : Fin (q + 1)).1) _ rfl (Nat.sub_zero q).symm

/-- Commutativity of `cartanWedge` on even-degree pieces. -/
theorem cartanWedge_even_comm {k l : ℕ} (a : CartanEvenPiece I M k) (b : CartanEvenPiece I M l) :
    GradedMonoid.mk (k + l) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.mk (l + k) (GradedMonoid.GMul.mul b a) := by
  refine Sigma.ext (Nat.add_comm k l) (evenPiece_mk_heq I M (Nat.add_comm k l) _ _ ?_)
  by_cases hk : Even k
  · by_cases hl : Even l
    · obtain ⟨η, hη⟩ := cartanEquivCohomology.mk_surjective I M k a.1
      obtain ⟨τ, hτ⟩ := cartanEquivCohomology.mk_surjective I M l b.1
      change HEq (cartanWedge I M k l a.1 b.1) (cartanWedge I M l k b.1 a.1)
      rw [← hη, ← hτ, cartanWedge_mk, cartanWedge_mk]
      refine cartanCohomology_mk_heq I M (Nat.add_comm k l) _ _ fun r ↦ ?_
      simp only [cartanCocycleWedge, cartanRawWedge]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hrev : (Fin.revPerm p).1 = r - p.1 := by simp [Fin.val_rev]
      have hswap : ∀ (u w : ℕ) (huw : u + w = r), u = r - p.1 → w = p.1 →
          SmoothForm.castDegree huw ((η.1.1 u).wedge (τ.1.1 w)) =
            SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
              ((τ.1.1 p.1).wedge (η.1.1 (r - p.1))) := by
        rintro _ _ huw rfl rfl
        by_cases hp : p.1 ≤ l ∧ Even (l - p.1)
        · by_cases hq : r - p.1 ≤ k ∧ Even (k - (r - p.1))
          · have hp_even : Even p.1 := by
              rcases hl with ⟨m₁, rfl⟩; rcases hp.2 with ⟨m₂, hm₂⟩; exact ⟨m₁ - m₂, by omega⟩
            have hsign : (-1 : ℝ) ^ ((r - p.1) * p.1) = 1 := by
              rcases hp_even with ⟨u, hu⟩
              rw [show (r - p.1) * p.1 = 2 * ((r - p.1) * u) by rw [hu, mul_add, two_mul], pow_mul]
              simp
            apply Subtype.val_injective; funext x; ext v
            change (SmoothForm.castDegree _ _).1 x v = (SmoothForm.castDegree _ _).1 x v
            simp only [SmoothForm.castDegree_apply_eval]
            have hcomm := SmoothForm.wedge_comm (η.1.1 (r - p.1)) (τ.1.1 p.1) x (v ∘ Fin.cast huw)
            rw [hsign, one_smul] at hcomm
            simpa only [Function.comp_def, Fin.cast_cast] using hcomm
          · simp [η.1.2.1 (r - p.1) hq]
        · simp [τ.1.2.1 p.1 hp]
      exact hswap _ _ _ hrev (by rw [hrev]; have := p.isLt; omega)
    · have hb0 : b.1 = 0 := by simpa [cartanEvenSubmodule, hl] using b.2
      change HEq (cartanWedge I M k l a.1 b.1) (cartanWedge I M l k b.1 a.1)
      rw [hb0, map_zero, LinearMap.map_zero₂, ← (cartanEquivCohomology.mk I M (k + l)).map_zero,
        ← (cartanEquivCohomology.mk I M (l + k)).map_zero]
      exact cartanCohomology_mk_heq I M (Nat.add_comm k l) 0 0 fun _ ↦ rfl
  · have ha0 : a.1 = 0 := by simpa [cartanEvenSubmodule, hk] using a.2
    change HEq (cartanWedge I M k l a.1 b.1) (cartanWedge I M l k b.1 a.1)
    rw [ha0, LinearMap.map_zero₂, map_zero, ← (cartanEquivCohomology.mk I M (k + l)).map_zero,
      ← (cartanEquivCohomology.mk I M (l + k)).map_zero]
    exact cartanCohomology_mk_heq I M (Nat.add_comm k l) 0 0 fun _ ↦ rfl

/-- Associativity of `cartanWedge` on even-degree pieces. -/
theorem cartanWedge_even_assoc {k l m : ℕ} (a : CartanEvenPiece I M k)
    (b : CartanEvenPiece I M l) (c : CartanEvenPiece I M m) :
    GradedMonoid.mk (k + l + m) (GradedMonoid.GMul.mul (GradedMonoid.GMul.mul a b) c) =
      GradedMonoid.mk (k + (l + m)) (GradedMonoid.GMul.mul a (GradedMonoid.GMul.mul b c)) := by
  refine Sigma.ext (Nat.add_assoc k l m) (evenPiece_mk_heq I M (Nat.add_assoc k l m) _ _ ?_)
  obtain ⟨η, hη⟩ := cartanEquivCohomology.mk_surjective I M k a.1
  obtain ⟨τ, hτ⟩ := cartanEquivCohomology.mk_surjective I M l b.1
  obtain ⟨ρ, hρ⟩ := cartanEquivCohomology.mk_surjective I M m c.1
  change HEq (cartanWedge I M (k + l) m (cartanWedge I M k l a.1 b.1) c.1)
    (cartanWedge I M k (l + m) a.1 (cartanWedge I M l m b.1 c.1))
  rw [← hη, ← hτ, ← hρ, cartanWedge_mk, cartanWedge_mk, cartanWedge_mk, cartanWedge_mk]
  refine cartanCohomology_mk_heq I M (Nat.add_assoc k l m) _ _ fun r ↦ ?_
  apply Subtype.val_injective; funext x; ext v
  change (cartanRawWedge I M (cartanRawWedge I M η.1.1 τ.1.1) ρ.1.1 r).1 x v =
    (cartanRawWedge I M η.1.1 (cartanRawWedge I M τ.1.1 ρ.1.1) r).1 x v
  simp only [cartanRawWedge]
  rw [smoothForm_sum_eval, smoothForm_sum_eval]
  simp only [SmoothForm.castDegree_apply_eval]
  have hlhs : ∀ s : Fin (r + 1),
      (((∑ p : Fin (s.1 + 1), SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
          ((η.1.1 p.1).wedge (τ.1.1 (s.1 - p.1)))).wedge (ρ.1.1 (r - s.1))).1 x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ s.2)))) =
      ∑ p : Fin (s.1 + 1), (((η.1.1 p.1).wedge (τ.1.1 (s.1 - p.1))).wedge (ρ.1.1 (r - s.1))).1 x
          (v ∘ Fin.cast (by have := p.isLt; have := s.isLt; omega)) := fun s ↦ by
    have hsum : (∑ p : Fin (s.1 + 1), SmoothForm.castDegree
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        ((η.1.1 p.1).wedge (τ.1.1 (s.1 - p.1)))).wedge (ρ.1.1 (r - s.1)) =
      ∑ p : Fin (s.1 + 1), (SmoothForm.castDegree (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))
        ((η.1.1 p.1).wedge (τ.1.1 (s.1 - p.1)))).wedge (ρ.1.1 (r - s.1)) := by simp [map_sum]
    rw [hsum, smoothForm_sum_eval]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcast_eq : ∀ (d : ℕ) (hd : p.1 + (s.1 - p.1) = d)
        (φ : SmoothForm I M ℝ (p.1 + (s.1 - p.1))) (w : Fin (d + (r - s.1)) → TangentSpace I x),
        ((SmoothForm.castDegree hd φ).wedge (ρ.1.1 (r - s.1))).1 x w =
          (φ.wedge (ρ.1.1 (r - s.1))).1 x (w ∘ Fin.cast (by omega)) := by
      intro d hd _ _; subst hd; rfl
    rw [hcast_eq s.1 (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2))]; rfl
  have hrhs : ∀ p : Fin (r + 1),
      (((η.1.1 p.1).wedge (∑ q : Fin (r - p.1 + 1), SmoothForm.castDegree
          (Nat.add_sub_of_le (Nat.le_of_lt_succ q.2))
          ((τ.1.1 q.1).wedge (ρ.1.1 (r - p.1 - q.1))))).1 x
        (v ∘ Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)))) =
      ∑ q : Fin (r - p.1 + 1),
        ((η.1.1 p.1).wedge ((τ.1.1 q.1).wedge (ρ.1.1 (r - p.1 - q.1)))).1 x
          (v ∘ Fin.cast (by have := p.isLt; have := q.isLt; omega)) := fun p ↦ by
    rw [map_sum, smoothForm_sum_eval]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcast_eq : ∀ (d : ℕ) (hd : q.1 + (r - p.1 - q.1) = d)
        (ψ : SmoothForm I M ℝ (q.1 + (r - p.1 - q.1))) (w : Fin (p.1 + d) → TangentSpace I x),
        ((η.1.1 p.1).wedge (SmoothForm.castDegree hd ψ)).1 x w =
          ((η.1.1 p.1).wedge ψ).1 x (w ∘ Fin.cast (by omega)) := by intro d hd _ _; subst hd; rfl
    rw [hcast_eq (r - p.1) (Nat.add_sub_of_le (Nat.le_of_lt_succ q.2))]; rfl
  simp_rw [hlhs, hrhs]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  have hsigma_ext : ∀ {a : ℕ} {b : Fin a → ℕ} {u w : Σ i : Fin a, Fin (b i)},
      u.1.1 = w.1.1 → u.2.1 = w.2.1 → u = w := by
    rintro a b ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ h1 h2; dsimp at h1 h2; subst h1 h2; rfl
  let e : (Σ s : Fin (r + 1), Fin (s.1 + 1)) ≃ Σ p : Fin (r + 1), Fin (r - p.1 + 1) :=
    { toFun := fun ⟨s, p⟩ ↦ ⟨⟨p.1, by have := p.isLt; have := s.isLt; omega⟩,
        ⟨s.1 - p.1, by dsimp; have := p.isLt; have := s.isLt; omega⟩⟩
      invFun := fun ⟨p, q⟩ ↦ ⟨⟨p.1 + q.1, by have := p.isLt; have := q.isLt; omega⟩,
        ⟨p.1, by dsimp; omega⟩⟩
      left_inv := fun ⟨s, p⟩ ↦ hsigma_ext (by dsimp; have := p.isLt; omega) rfl
      right_inv := fun ⟨p, q⟩ ↦ hsigma_ext rfl (by dsimp; omega) }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun ⟨p, q⟩ _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_symm_mk]
  have hterm : ∀ (u w : ℕ) (huw : p.1 + u + w = r), q.1 = u → r - p.1 - q.1 = w →
      (((η.1.1 p.1).wedge (τ.1.1 u)).wedge (ρ.1.1 w)).1 x (v ∘ Fin.cast huw) =
        ((η.1.1 p.1).wedge ((τ.1.1 q.1).wedge (ρ.1.1 (r - p.1 - q.1)))).1 x
          (v ∘ Fin.cast (by have := p.isLt; have := q.isLt; omega)) := by
    rintro _ _ huw rfl rfl
    exact (SmoothForm.wedge_assoc_apply (η.1.1 p.1) (τ.1.1 q.1) (ρ.1.1 (r - p.1 - q.1)) x
      (v ∘ Fin.cast huw)).trans (congrArg _ (funext fun _ ↦ rfl))
  exact hterm (p.1 + q.1 - p.1) (r - (p.1 + q.1)) _ (by omega) (by omega)

/-- Graded monoid structure on `CartanEvenPiece I M`. -/
instance instGMonoid : GradedMonoid.GMonoid (CartanEvenPiece I M) where
  one_mul a := Sigma.ext (Nat.zero_add a.1) <|
    evenPiece_mk_heq I M (Nat.zero_add a.1)
      (GradedMonoid.GMul.mul GradedMonoid.GOne.one a.2) a.2 <| by
      have h := cartanConst_wedge_left I M 1 a.2.1
      rw [one_smul] at h; exact h
  mul_one a := Sigma.ext (Nat.add_zero a.1) <|
    evenPiece_mk_heq I M (Nat.add_zero a.1)
      (GradedMonoid.GMul.mul a.2 GradedMonoid.GOne.one) a.2 <| by
      change HEq (cartanWedge I M a.1 0 a.2.1 (cartanConst I M 1)) a.2.1
      rw [cartanConst_wedge_right, one_smul]
  mul_assoc a b c := cartanWedge_even_assoc I M a.2 b.2 c.2

/-- Graded commutative monoid structure on `CartanEvenPiece I M`. -/
instance instGCommMonoid : GradedMonoid.GCommMonoid (CartanEvenPiece I M) where
  toGMonoid := instGMonoid I M
  mul_comm a b := cartanWedge_even_comm I M a.2 b.2

/-- Graded commutative ring structure on `CartanEvenPiece I M`. -/
instance instGCommRing : DirectSum.GCommRing (CartanEvenPiece I M) where
  toGMonoid := instGMonoid I M
  mul_comm a b := cartanWedge_even_comm I M a.2 b.2
  mul_zero _ := Subtype.ext (map_zero _)
  zero_mul _ := Subtype.ext (LinearMap.map_zero₂ _ _)
  mul_add _ _ _ := Subtype.ext (map_add _ _ _)
  add_mul _ _ _ := Subtype.ext (LinearMap.map_add₂ _ _ _ _)
  natCast n := ⟨cartanConstLinear I M n, by simp [cartanEvenSubmodule]⟩
  natCast_zero := Subtype.ext <| by rw [Nat.cast_zero]; exact (cartanConstLinear I M).map_zero
  natCast_succ n := Subtype.ext <| by
    rw [Nat.cast_add, Nat.cast_one, (cartanConstLinear I M).map_add]; rfl
  intCast n := ⟨cartanConstLinear I M n, by simp [cartanEvenSubmodule]⟩
  intCast_ofNat n := Subtype.ext <| by rw [Int.cast_natCast]
  intCast_negSucc_ofNat n := Subtype.ext <| by
    rw [Int.cast_negSucc, (cartanConstLinear I M).map_neg]; rfl

/-- Additive homomorphism $\mathbb{R} \to \mathcal{A}_0(M)$ sending $r$ to $r \cdot 1_M$. -/
def cartanConstAddHom : ℝ →+ CartanEvenPiece I M 0 where
  toFun r := ⟨cartanConstLinear I M r, by simp [cartanEvenSubmodule]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' r s := Subtype.ext (map_add _ r s)

@[simp]
theorem cartanConstAddHom_val (r : ℝ) :
    (cartanConstAddHom I M r).1 = cartanConst I M r := rfl

/-- Graded `ℝ`-algebra structure on `CartanEvenPiece I M`. -/
instance instGAlgebra : DirectSum.GAlgebra ℝ (CartanEvenPiece I M) where
  toFun := cartanConstAddHom I M
  map_one := rfl
  map_mul r s := congrArg (GradedMonoid.mk 0) <| Subtype.ext <| by
    rw [gMul_val, cartanConstAddHom_val, cartanConstAddHom_val, cartanConstAddHom_val,
      cartanConst_wedge_right, ← cartanConstLinear_apply I M r,
      ← (cartanConstLinear I M).map_smul, smul_eq_mul, mul_comm, cartanConstLinear_apply]
  commutes r a := cartanWedge_even_comm I M (cartanConstAddHom I M r) a.2
  smul_def r a := (Sigma.ext (Nat.zero_add a.1) <|
    evenPiece_mk_heq I M (Nat.zero_add a.1)
      (GradedMonoid.GMul.mul (cartanConstAddHom I M r) a.2) (r • a.2) <|
      cartanConst_wedge_left I M r a.2.1).symm

end CartanEvenEquivAlgebra

/-- Canonical `ℝ`-linear homogeneous inclusion
$H^{2m}_{S^1,\mathrm{dR}}(M) \hookrightarrow H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$ into degree
$2m$. -/
def cartanEvenOf (m : ℕ) :
    cartanEquivCohomology I M (2 * m) →ₗ[ℝ] CartanEvenEquivAlgebra I M :=
  (DirectSum.lof ℝ ℕ (CartanEvenPiece I M) (2 * m)).comp
    (cartanEvenPieceEquiv I M m).symm.toLinearMap

/-- Definitional evaluation of `cartanEvenOf`. -/
theorem cartanEvenOf_apply (m : ℕ) (α : cartanEquivCohomology I M (2 * m)) :
    cartanEvenOf I M m α =
      DirectSum.of (CartanEvenPiece I M) (2 * m) ((cartanEvenPieceEquiv I M m).symm α) := rfl

/-- Injectivity of `cartanEvenOf`. -/
theorem cartanEvenOf_injective (m : ℕ) : Function.Injective (cartanEvenOf I M m) :=
  (DirectSum.of_injective (β := CartanEvenPiece I M) (2 * m)).comp
    (cartanEvenPieceEquiv I M m).symm.injective

/-- Degree-two Euler generator $u_M = [1_M \cdot u] \in H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$. -/
def cartanAlgebraU : CartanEvenEquivAlgebra I M :=
  DirectSum.of (CartanEvenPiece I M) 2
    ⟨cartanMulU I M 0 (cartanConst I M 1), by simp [cartanEvenSubmodule]⟩

theorem cartanAlgebraU_def :
    cartanAlgebraU I M =
      DirectSum.of (CartanEvenPiece I M) 2
        ⟨cartanMulU I M 0 (cartanConst I M 1),
          by simp [cartanEvenSubmodule_of_even _ _ even_two]⟩ :=
  rfl

/-- Euler multiplication preserves `cartanEvenSubmodule`. -/
theorem cartanMulU_mem_even {k : ℕ} (a : CartanEvenPiece I M k) :
    cartanMulU I M k a.1 ∈ cartanEvenSubmodule I M (k + 2) := by
  by_cases hk : Even k
  · have hk2 : Even (k + 2) := ⟨hk.choose + 1, by have := hk.choose_spec; omega⟩
    simp [cartanEvenSubmodule, hk2]
  · have ha0 : a.1 = 0 := by simpa [cartanEvenSubmodule, hk] using a.2
    rw [ha0, map_zero]; exact zero_mem _

/-- Multiplication by `cartanAlgebraU` on homogeneous elements agrees with `cartanMulU`. -/
theorem cartanAlgebraU_mul_of (k : ℕ) (a : CartanEvenPiece I M k) :
    cartanAlgebraU I M * DirectSum.of (CartanEvenPiece I M) k a =
      DirectSum.of (CartanEvenPiece I M) (k + 2)
        ⟨cartanMulU I M k a.1, cartanMulU_mem_even I M a⟩ := by
  rw [mul_comm, cartanAlgebraU, DirectSum.of_mul_of]
  congr 1; apply Subtype.ext
  rw [CartanEvenEquivAlgebra.gMul_val]; dsimp only
  obtain ⟨η, hη⟩ := cartanEquivCohomology.mk_surjective I M k a.1
  have h0 := CartanEvenEquivAlgebra.cartanConst_wedge_right I M a.1 1
  rw [one_smul] at h0
  rw [← hη, cartanConst_def, cartanMulU_mk, cartanMulU_mk, cartanWedge_mk]
  rw [← hη, cartanConst_def, cartanWedge_mk] at h0
  exact (cartanMulU I M k).congr_arg h0

/-- Canonical `ℝ[X]`-algebra structure on `CartanEvenEquivAlgebra I M` sending `X` to
`cartanAlgebraU I M`. -/
instance instAlgebraPolynomialCartanEvenEquivAlgebra :
    Algebra ℝ[X] (CartanEvenEquivAlgebra I M) :=
  (Polynomial.aeval (cartanAlgebraU I M)).toRingHom.toAlgebra

/-- Scalar tower `ℝ → ℝ[X] → CartanEvenEquivAlgebra I M`. -/
instance instIsScalarTowerPolynomialCartanEvenEquivAlgebra :
    IsScalarTower ℝ ℝ[X] (CartanEvenEquivAlgebra I M) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (Polynomial.aeval_C (cartanAlgebraU I M) r).symm

@[simp]
theorem algebraMap_polynomial_X_cartanEvenEquivAlgebra :
    algebraMap ℝ[X] (CartanEvenEquivAlgebra I M) Polynomial.X = cartanAlgebraU I M :=
  Polynomial.aeval_X (cartanAlgebraU I M)

/-- The `ℝ[X]`-algebra structure map on `CartanEvenEquivAlgebra I M` evaluates polynomials at
`cartanAlgebraU I M`. -/
theorem algebraMap_polynomial_eq_aeval (P : ℝ[X]) :
    algebraMap ℝ[X] (CartanEvenEquivAlgebra I M) P = Polynomial.aeval (cartanAlgebraU I M) P := rfl

end WedgeAndEvenAlgebra

end PaperLib.Geometry.Symplectic.HamiltonianCircle

end
