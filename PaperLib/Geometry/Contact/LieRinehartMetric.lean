module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Pseudo-Riemannian Geometry on Lie–Rinehart Algebras

Pseudo-Riemannian geometry directly on real Lie–Rinehart algebras `(ℝ, A, L)`
(`Mathlib.Algebra.LieRinehartAlgebra.Defs`, `PaperLib.Algebra.LieRinehartAlgebra`), covering
both left-invariant metrics on real Lie algebras (`A = ℝ`, `L = LieRinehartAlgebra.Trivial ℝ g`)
and genuine pseudo-Riemannian manifolds (`A = C^∞⟮I, M; ℝ⟯`,
`L = (TauCeti.LieAlgebroid.tangent I M).Sections`).

## Main declarations

- `LieRinehartAlgebra.lie_algebraMap`, `two_nsmul_eq_zero_iff`, `cancel_two`
- `LieRinehartAlgebra.bilinTrace`, `koszulRHS`, `koszulRHSLinear`
- `LieRinehartAlgebra.PseudoRiemannianMetric`, `two_mul_g_conn_eq_koszul`, `conn_unique`, `ext`,
  `IsDualFrame`, `ofDualFrame`, `riemann`, `first_bianchi`, `g_riemann_skew_right`,
  `g_riemann_swap_pairs`, `frameTrace`, `ricciOfFrame`, `scalarCurvOfFrame`, `covDerivEnd`
- `LieRinehartAlgebra.lieDerivEnd`, `lieDerivForm`, `nijenhuisTorsion`, `extDerivOne`,
  `extDerivOneBilinear`, `extDerivTwo`, `extDerivTwo_extDerivOne`, `wedgeOneTwo`
- `LieRinehartAlgebra.IsPseudoRiemannianIso`, `isReduced_contMDiffMap`,
  `minkowskiMetric`, `sl2Metric`

-:
  reusable pseudo-Riemannian Lie–Rinehart geometry underlying Section 2 and Section 4 of
  `arXiv:2009.00372`.
-/

public section

open scoped LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### Algebraic helpers -/

/-- Any element of a Lie–Rinehart algebra `(R, A, L)` annihilates scalar images from `R`. -/
@[simp, grind =] theorem lie_algebraMap {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] (X : L) (r : R) :
    ⁅X, algebraMap R A r⁆ = 0 := (anchor R A L X).map_algebraMap r

/-- In any real module, `2 • x = 0` holds if and only if `x = 0`. -/
theorem two_nsmul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module ℝ M] (x : M) :
    (2 : ℕ) • x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by
    have h' : (2 : ℝ) • x = 0 := by rwa [show (2 : ℝ) • x = (2 : ℕ) • x by rw [two_smul, two_nsmul]]
    simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) h', fun h ↦ by rw [h, smul_zero]⟩

/-- In a commutative `ℝ`-algebra `A`, multiplication by `2` is left-cancellative. -/
theorem cancel_two {A : Type*} [CommRing A] [Algebra ℝ A] {a b : A}
    (h : (2 : A) * a = (2 : A) * b) : a = b :=
  sub_eq_zero.mp <| (two_nsmul_eq_zero_iff (a - b)).mp <| by
    rw [two_nsmul, sub_add_sub_comm, ← two_mul, ← two_mul, h, sub_self]

private lemma half_smul_two_mul {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) :
    (1 / 2 : ℝ) • ((2 : A) * a) = a := by
  rw [show (2 : A) * a = (2 : ℝ) • a by rw [two_mul, two_smul], smul_smul]; norm_num

/-! ### Bilinear trace and Koszul right-hand side -/

section BilinBasic
variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
/-- Contraction trace of an `A`-bilinear form `B : L →ₗ[A] L →ₗ[A] A`: `∑ i, B (e i) (eDual i)`. -/
def bilinTrace {ι : Type*} [Fintype ι] (e eDual : ι → L) (B : L →ₗ[A] L →ₗ[A] A) : A :=
  ∑ i : ι, B (e i) (eDual i)

theorem bilinTrace_def {ι : Type*} [Fintype ι] (e eDual : ι → L) (B : L →ₗ[A] L →ₗ[A] A) :
    bilinTrace e eDual B = ∑ i : ι, B (e i) (eDual i) := (rfl)

private theorem separating_of_expand (g : L →ₗ[A] L →ₗ[A] A) {ι : Type*} [Fintype ι]
    (e eDual : ι → L) (h_expand : ∀ X : L, ∑ i : ι, g X (eDual i) • e i = X)
    (X : L) (hX : ∀ Y : L, g X Y = 0) : X = 0 := by
  rw [← h_expand X]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hX (eDual i), zero_smul]

private theorem expand_swap_of_expand (g : L →ₗ[A] L →ₗ[A] A) (hs : ∀ U V : L, g U V = g V U)
    {ι : Type*} [Fintype ι] (e eDual : ι → L)
    (h_expand : ∀ X : L, ∑ i : ι, g X (eDual i) • e i = X) (X : L) :
    ∑ i : ι, g X (e i) • eDual i = X := by
  refine sub_eq_zero.mp (separating_of_expand g e eDual h_expand _ fun Z ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply]
  have ht : ∀ i, g (g X (e i) • eDual i) Z = g X (g Z (eDual i) • e i) := fun i ↦ by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hs (eDual i) Z, mul_comm]
  simp_rw [ht]; rw [← map_sum, h_expand Z]
end BilinBasic

section KoszulBasic
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  (g : L →ₗ[A] L →ₗ[A] A)
/-- The Koszul right-hand side associated to `g : L →ₗ[A] L →ₗ[A] A`:
`⁅X, g Y Z⁆ + ⁅Y, g Z X⁆ - ⁅Z, g X Y⁆ + g ⁅X, Y⁆ Z - g ⁅X, Z⁆ Y - g ⁅Y, Z⁆ X`. -/
def koszulRHS (X Y Z : L) : A :=
  ⁅X, g Y Z⁆ + ⁅Y, g Z X⁆ - ⁅Z, g X Y⁆ + g ⁅X, Y⁆ Z - g ⁅X, Z⁆ Y - g ⁅Y, Z⁆ X

theorem koszulRHS_def (X Y Z : L) : koszulRHS g X Y Z =
    ⁅X, g Y Z⁆ + ⁅Y, g Z X⁆ - ⁅Z, g X Y⁆ + g ⁅X, Y⁆ Z - g ⁅X, Z⁆ Y - g ⁅Y, Z⁆ X := (rfl)

theorem koszulRHS_add_left (X₁ X₂ Y Z : L) : koszulRHS g (X₁ + X₂) Y Z =
    koszulRHS g X₁ Y Z + koszulRHS g X₂ Y Z := by
  simp only [koszulRHS, add_lie, lie_add, map_add, LinearMap.add_apply]; ring

theorem koszulRHS_add_mid (X Y₁ Y₂ Z : L) : koszulRHS g X (Y₁ + Y₂) Z =
    koszulRHS g X Y₁ Z + koszulRHS g X Y₂ Z := by
  simp only [koszulRHS, add_lie, lie_add, map_add, LinearMap.add_apply]; ring

theorem koszulRHS_add_right (X Y Z₁ Z₂ : L) : koszulRHS g X Y (Z₁ + Z₂) =
    koszulRHS g X Y Z₁ + koszulRHS g X Y Z₂ := by
  simp only [koszulRHS, add_lie, lie_add, map_add, LinearMap.add_apply]; ring

/-- Antisymmetrizing `koszulRHS` in the first two slots recovers `2 * g ⁅X, Y⁆ Z`. -/
theorem koszulRHS_sub_swap (hs : ∀ U V : L, g U V = g V U) (X Y Z : L) :
    koszulRHS g X Y Z - koszulRHS g Y X Z = 2 * g ⁅X, Y⁆ Z := by
  simp only [koszulRHS]
  rw [hs Z Y, hs Y X, hs X Z, ← lie_skew X Y, map_neg, LinearMap.neg_apply]; ring

/-- Symmetrizing `koszulRHS` in the last two slots recovers `2 * ⁅X, g Y Z⁆`. -/
theorem koszulRHS_add_swap_yz (hs : ∀ U V : L, g U V = g V U) (X Y Z : L) :
    koszulRHS g X Y Z + koszulRHS g X Z Y = 2 * ⁅X, g Y Z⁆ := by
  simp only [koszulRHS]
  rw [hs Z Y, hs Y X, hs X Z, ← lie_skew Y Z, map_neg, LinearMap.neg_apply]; ring
end KoszulBasic

section KoszulRing
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] (g : L →ₗ[A] L →ₗ[A] A) (hs : ∀ U V : L, g U V = g V U)
include hs
theorem koszulRHS_smul_left (a : A) (X Y Z : L) :
    koszulRHS g (a • X) Y Z = a * koszulRHS g X Y Z := by
  simp only [koszulRHS, LieRinehartRing.lie_smul_eq_mul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, LieRinehartRing.leibniz_mul_right, LieRinehartRing.smul_lie_left, map_sub,
    LinearMap.sub_apply]; rw [hs Z X, hs X Y]; ring

theorem koszulRHS_smul_mid (a : A) (X Y Z : L) :
    koszulRHS g X (a • Y) Z = a * koszulRHS g X Y Z + 2 * ⁅X, a⁆ * g Y Z := by
  simp only [koszulRHS, LieRinehartRing.lie_smul_eq_mul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, LieRinehartRing.leibniz_mul_right, LieRinehartRing.leibniz_smul_right,
    LieRinehartRing.smul_lie_left, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [hs X Y]; ring

theorem koszulRHS_smul_right (a : A) (X Y Z : L) :
    koszulRHS g X Y (a • Z) = a * koszulRHS g X Y Z := by
  simp only [koszulRHS, LieRinehartRing.lie_smul_eq_mul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, LieRinehartRing.leibniz_mul_right, LieRinehartRing.leibniz_smul_right,
    map_add, LinearMap.add_apply]; rw [hs Y Z]; ring

/-- `koszulRHS g X Y` packaged as an `A`-linear functional `L →ₗ[A] A` in its third slot. -/
def koszulRHSLinear (X Y : L) : L →ₗ[A] A where
  toFun := koszulRHS g X Y
  map_add' := koszulRHS_add_right g X Y
  map_smul' a Z := koszulRHS_smul_right g hs a X Y Z

@[simp, grind =] theorem koszulRHSLinear_apply (X Y Z : L) :
    koszulRHSLinear g hs X Y Z = koszulRHS g X Y Z := (rfl)
end KoszulRing

section KoszulReal
variable {A L : Type*} [CommRing A] [Algebra ℝ A] [LieRing L] [LieAlgebra ℝ L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra ℝ A L]
  (g : L →ₗ[A] L →ₗ[A] A) (hs : ∀ U V : L, g U V = g V U)
include hs
theorem koszulRHS_real_smul_left (r : ℝ) (X Y Z : L) :
    koszulRHS g (r • X) Y Z = r • koszulRHS g X Y Z := by
  rw [← algebraMap_smul A r X, koszulRHS_smul_left g hs, Algebra.smul_def]

theorem koszulRHS_real_smul_mid (r : ℝ) (X Y Z : L) :
    koszulRHS g X (r • Y) Z = r • koszulRHS g X Y Z := by
  rw [← algebraMap_smul A r Y, koszulRHS_smul_mid g hs, lie_algebraMap, mul_zero, zero_mul,
    add_zero, Algebra.smul_def]
end KoszulReal

/-! ### `PseudoRiemannianMetric` and Levi-Civita uniqueness -/

/-- A pseudo-Riemannian metric on a real Lie–Rinehart algebra `(ℝ, A, L)` consists of a
symmetric, separating `A`-bilinear form `g : L →ₗ[A] L →ₗ[A] A` together with its Levi-Civita
`(A, L)`-connection `conn : Connection ℝ A L L`. By `PseudoRiemannianMetric.ext`, `conn` is
uniquely determined by `g`. -/
structure PseudoRiemannianMetric (A L : Type*)
    [CommRing A] [Algebra ℝ A] [LieRing L] [LieAlgebra ℝ L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra ℝ A L] where
  /-- The symmetric `A`-bilinear metric tensor `g : L × L → A`. -/
  g : L →ₗ[A] L →ₗ[A] A
  /-- Symmetry `g X Y = g Y X`. -/
  g_symm : ∀ X Y : L, g X Y = g Y X
  /-- Nondegeneracy (separating on the left): if `g X Y = 0` for all `Y`, then `X = 0`. -/
  g_separating : ∀ X : L, (∀ Y : L, g X Y = 0) → X = 0
  /-- The Levi-Civita `(A, L)`-connection on `L`. -/
  conn : Connection ℝ A L L
  /-- Torsion-freeness `∇_X Y - ∇_Y X = [X, Y]`. -/
  torsion_free : ∀ X Y : L, conn X Y - conn Y X = ⁅X, Y⁆
  /-- Metric compatibility `X(g(Y, Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)`. -/
  metric_compat : ∀ X Y Z : L, ⁅X, g Y Z⁆ = g (conn X Y) Z + g Y (conn X Z)

namespace PseudoRiemannianMetric

private theorem two_mul_g_eq_koszul_of_axioms {A L : Type*} [CommRing A] [LieRing L]
    [LieAlgebra ℝ L] [Module A L] [LieRingModule L A] (g : L →ₗ[A] L →ₗ[A] A)
    (hs : ∀ U V : L, g U V = g V U) (conn' : Connection ℝ A L L)
    (htf : ∀ X Y : L, conn' X Y - conn' Y X = ⁅X, Y⁆)
    (hmc : ∀ X Y Z : L, ⁅X, g Y Z⁆ = g (conn' X Y) Z + g Y (conn' X Z)) (X Y Z : L) :
    (2 : A) * g (conn' X Y) Z = koszulRHS g X Y Z := by
  have h : ∀ U V W : L, g ⁅U, V⁆ W = g (conn' U V) W - g (conn' V U) W := fun U V W ↦ by
    rw [← htf U V, map_sub, LinearMap.sub_apply]
  simp only [koszulRHS, hmc X Y Z, hmc Y Z X, hmc Z X Y, h]
  rw [hs Z (conn' Y X), hs Y (conn' X Z), hs X (conn' Z Y)]; ring

section MetricAPI
variable {A L : Type*} [CommRing A] [Algebra ℝ A] [LieRing L] [LieAlgebra ℝ L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra ℝ A L]

section WithMetric
variable (M : PseudoRiemannianMetric A L)

/-- Nondegeneracy on the right: if `M.g Y X = 0` for all `Y`, then `X = 0`. -/
theorem g_separating_right (X : L) (h : ∀ Y : L, M.g Y X = 0) : X = 0 :=
  M.g_separating X fun Y ↦ by rw [M.g_symm, h Y]

/-- Equality of elements tested against the metric on the left slot. -/
theorem ext_g_left {X Y : L} (h : ∀ Z : L, M.g X Z = M.g Y Z) : X = Y :=
  sub_eq_zero.mp <| M.g_separating _ fun Z ↦ by rw [map_sub, LinearMap.sub_apply, h Z, sub_self]

/-- Equality of elements tested against the metric on the right slot. -/
theorem ext_g_right {X Y : L} (h : ∀ Z : L, M.g Z X = M.g Z Y) : X = Y :=
  M.ext_g_left fun Z ↦ by rw [M.g_symm X Z, M.g_symm Y Z, h Z]

/-- Koszul formula `2 * g (∇_X Y) Z = koszulRHS g X Y Z` for the Levi-Civita connection. -/
theorem two_mul_g_conn_eq_koszul (X Y Z : L) :
    (2 : A) * M.g (M.conn X Y) Z = koszulRHS M.g X Y Z :=
  two_mul_g_eq_koszul_of_axioms M.g M.g_symm M.conn M.torsion_free M.metric_compat X Y Z

/-- Uniqueness of the Levi-Civita connection: any torsion-free, metric-compatible
`(A, L)`-connection equals `M.conn`. -/
theorem conn_unique (conn' : Connection ℝ A L L)
    (htf : ∀ X Y : L, conn' X Y - conn' Y X = ⁅X, Y⁆)
    (hmc : ∀ X Y Z : L, ⁅X, M.g Y Z⁆ = M.g (conn' X Y) Z + M.g Y (conn' X Z)) :
    conn' = M.conn := by
  ext X Y; refine M.ext_g_left fun Z ↦ cancel_two ?_
  rw [two_mul_g_eq_koszul_of_axioms M.g M.g_symm conn' htf hmc X Y Z,
    ← M.two_mul_g_conn_eq_koszul X Y Z]

/-! ### Dual frames -/

/-- A finite pair of frames `(e, eDual)` is a dual frame for `M` if `M.g (e i) (eDual i) = 1`,
`M.g (e i) (eDual j) = 0` for `i ≠ j`, and `∑ i, M.g X (eDual i) • e i = X` for all `X : L`. -/
def IsDualFrame {ι : Type*} [Fintype ι] (e eDual : ι → L) : Prop :=
  (∀ i : ι, M.g (e i) (eDual i) = 1) ∧
    (∀ i j : ι, i ≠ j → M.g (e i) (eDual j) = 0) ∧
    (∀ X : L, ∑ i : ι, M.g X (eDual i) • e i = X)

@[simp, grind =] theorem isDualFrame_iff {ι : Type*} [Fintype ι] (e eDual : ι → L) :
    M.IsDualFrame e eDual ↔ (∀ i : ι, M.g (e i) (eDual i) = 1) ∧
      (∀ i j : ι, i ≠ j → M.g (e i) (eDual j) = 0) ∧
      (∀ X : L, ∑ i : ι, M.g X (eDual i) • e i = X) := Iff.rfl

/-- Characterization of `IsDualFrame` via `if i = j then 1 else 0` with `[DecidableEq ι]`. -/
theorem isDualFrame_iff_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (e eDual : ι → L) :
    M.IsDualFrame e eDual ↔ (∀ i j : ι, M.g (e i) (eDual j) = if i = j then 1 else 0) ∧
      (∀ X : L, ∑ i : ι, M.g X (eDual i) • e i = X) :=
  ⟨fun ⟨hd, ho, he⟩ ↦ ⟨fun i j ↦ by split_ifs with hij; { subst hij; exact hd i }; exact ho i j hij,
    he⟩, fun ⟨h, he⟩ ↦ ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j, he⟩⟩
end WithMetric

/-- Two `PseudoRiemannianMetric` structures with the same metric tensor `g` are equal. -/
@[ext] theorem ext {M₁ M₂ : PseudoRiemannianMetric A L} (h : M₁.g = M₂.g) : M₁ = M₂ := by
  cases M₁ with | mk g₁ symm₁ sep₁ conn₁ tf₁ mc₁ =>
  cases M₂ with | mk g₂ symm₂ sep₂ conn₂ tf₂ mc₂ =>
  dsimp at h; subst h
  have hc : conn₂ = conn₁ :=
    (PseudoRiemannianMetric.mk g₁ symm₁ sep₁ conn₁ tf₁ mc₁).conn_unique conn₂ tf₂ mc₂
  subst hc; rfl

section DualFrameAPI
variable {M : PseudoRiemannianMetric A L} {ι : Type*} [Fintype ι] {e eDual : ι → L}
theorem IsDualFrame.diag (h : M.IsDualFrame e eDual) (i : ι) : M.g (e i) (eDual i) = 1 := h.1 i

theorem IsDualFrame.offDiag (h : M.IsDualFrame e eDual) {i j : ι} (hij : i ≠ j) :
    M.g (e i) (eDual j) = 0 := h.2.1 i j hij

theorem IsDualFrame.g_eq_ite [DecidableEq ι] (h : M.IsDualFrame e eDual) (i j : ι) :
    M.g (e i) (eDual j) = if i = j then 1 else 0 := ((M.isDualFrame_iff_ite e eDual).mp h).1 i j

theorem IsDualFrame.expand (h : M.IsDualFrame e eDual) (X : L) :
    ∑ i : ι, M.g X (eDual i) • e i = X := h.2.2 X

/-- Swapped expansion `∑ i, M.g X (e i) • eDual i = X`, derived from `g_symm`. -/
theorem IsDualFrame.expand_swap (h : M.IsDualFrame e eDual) (X : L) :
    ∑ i : ι, M.g X (e i) • eDual i = X := expand_swap_of_expand M.g M.g_symm e eDual h.expand X

/-- Swapping `(e, eDual)` to `(eDual, e)` preserves `IsDualFrame`. -/
theorem IsDualFrame.swap (h : M.IsDualFrame e eDual) : M.IsDualFrame eDual e :=
  ⟨fun i ↦ by rw [M.g_symm, h.diag i], fun i j hij ↦ by rw [M.g_symm, h.offDiag hij.symm],
   h.expand_swap⟩
end DualFrameAPI

/-! ### Curvature, Bianchi identity, symmetries, traces, Ricci, and scalar curvature -/

section Curvature
variable (M : PseudoRiemannianMetric A L)

/-- The Riemann curvature operator `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
def riemann (X Y Z : L) : L := M.conn.curvatureEnd X Y Z

theorem riemann_def (X Y Z : L) :
    M.riemann X Y Z = M.conn X (M.conn Y Z) - M.conn Y (M.conn X Z) - M.conn ⁅X, Y⁆ Z := (rfl)

theorem riemann_skew_left (X Y Z : L) : M.riemann Y X Z = -M.riemann X Y Z := by
  change M.conn.curvatureEnd Y X Z = _; rw [M.conn.curvatureEnd_skew X Y, LinearMap.neg_apply]; rfl

@[simp, grind =] theorem riemann_self_left (X Z : L) : M.riemann X X Z = 0 := by
  change M.conn.curvatureEnd X X Z = 0; rw [M.conn.curvatureEnd_self X, LinearMap.zero_apply]

theorem riemann_smul_first (a : A) (X Y Z : L) : M.riemann (a • X) Y Z = a • M.riemann X Y Z := by
  change (M.conn.curvatureBilinear (a • X) Y) Z = _; rw [map_smul, LinearMap.smul_apply]; rfl

theorem riemann_smul_second (a : A) (X Y Z : L) : M.riemann X (a • Y) Z = a • M.riemann X Y Z := by
  change (M.conn.curvatureBilinear X (a • Y)) Z = _; rw [map_smul]; rfl

theorem riemann_smul_third (a : A) (X Y Z : L) : M.riemann X Y (a • Z) = a • M.riemann X Y Z :=
  (M.conn.curvatureEnd X Y).map_smul a Z

theorem riemann_add_first (X₁ X₂ Y Z : L) :
    M.riemann (X₁ + X₂) Y Z = M.riemann X₁ Y Z + M.riemann X₂ Y Z := by
  change (M.conn.curvatureBilinear (X₁ + X₂) Y) Z = _; rw [map_add, LinearMap.add_apply]; rfl

theorem riemann_add_second (X Y₁ Y₂ Z : L) :
    M.riemann X (Y₁ + Y₂) Z = M.riemann X Y₁ Z + M.riemann X Y₂ Z := by
  change (M.conn.curvatureBilinear X (Y₁ + Y₂)) Z = _; rw [map_add]; rfl

theorem riemann_add_third (X Y Z₁ Z₂ : L) :
    M.riemann X Y (Z₁ + Z₂) = M.riemann X Y Z₁ + M.riemann X Y Z₂ :=
  (M.conn.curvatureEnd X Y).map_add Z₁ Z₂

@[simp, grind =] theorem riemann_zero_first (Y Z : L) : M.riemann 0 Y Z = 0 := by
  simpa using M.riemann_smul_first (0 : A) 0 Y Z

@[simp, grind =] theorem riemann_zero_second (X Z : L) : M.riemann X 0 Z = 0 := by
  simpa using M.riemann_smul_second (0 : A) X 0 Z

@[simp, grind =] theorem riemann_zero_third (X Y : L) : M.riemann X Y 0 = 0 :=
  (M.conn.curvatureEnd X Y).map_zero

/-- The map `v ↦ M.riemann v X Y` packaged as an `A`-linear endomorphism of `L`. -/
def riemannFirstLinear (X Y : L) : L →ₗ[A] L where
  toFun v := M.riemann v X Y
  map_add' v₁ v₂ := M.riemann_add_first v₁ v₂ X Y
  map_smul' a v := M.riemann_smul_first a v X Y

@[simp, grind =] theorem riemannFirstLinear_apply (X Y v : L) :
    M.riemannFirstLinear X Y v = M.riemann v X Y := (rfl)

/-- Algebraic (first) Bianchi identity `R(X, Y) Z + R(Y, Z) X + R(Z, X) Y = 0`. -/
theorem first_bianchi (X Y Z : L) : M.riemann X Y Z + M.riemann Y Z X + M.riemann Z X Y = 0 := by
  have hsum : M.riemann X Y Z + M.riemann Y Z X + M.riemann Z X Y =
      (M.conn X (M.conn Y Z - M.conn Z Y) - M.conn ⁅Y, Z⁆ X) +
      (M.conn Y (M.conn Z X - M.conn X Z) - M.conn ⁅Z, X⁆ Y) +
      (M.conn Z (M.conn X Y - M.conn Y X) - M.conn ⁅X, Y⁆ Z) := by
    simp only [riemann_def, map_sub]; abel
  rw [hsum, M.torsion_free Y Z, M.torsion_free Z X, M.torsion_free X Y,
    M.torsion_free X ⁅Y, Z⁆, M.torsion_free Y ⁅Z, X⁆, M.torsion_free Z ⁅X, Y⁆]
  exact lie_jacobi X Y Z

/-- Skew-symmetry of the lowered Riemann curvature in its last two slots. -/
theorem g_riemann_skew_right (X Y Z W : L) :
    M.g (M.riemann X Y Z) W + M.g (M.riemann X Y W) Z = 0 := by
  have h2 : ∀ U V : L, ⁅U, ⁅V, M.g Z W⁆⁆ =
      M.g (M.conn U (M.conn V Z)) W + M.g (M.conn V Z) (M.conn U W) +
      M.g (M.conn U Z) (M.conn V W) + M.g Z (M.conn U (M.conn V W)) := fun U V ↦ by
    rw [M.metric_compat V Z W, lie_add, M.metric_compat U (M.conn V Z) W,
      M.metric_compat U Z (M.conn V W)]; ring
  have hjac : ⁅X, ⁅Y, M.g Z W⁆⁆ - ⁅Y, ⁅X, M.g Z W⁆⁆ - ⁅⁅X, Y⁆, M.g Z W⁆ = 0 := by
    rw [leibniz_lie X Y (M.g Z W)]; abel
  rw [h2 X Y, h2 Y X, M.metric_compat ⁅X, Y⁆ Z W] at hjac
  rw [riemann_def, riemann_def, M.g_symm _ Z]; simp only [map_sub, LinearMap.sub_apply]
  linear_combination hjac

theorem g_riemann_skew_right' (X Y Z W : L) :
    M.g (M.riemann X Y W) Z = -M.g (M.riemann X Y Z) W :=
  eq_neg_of_add_eq_zero_right (M.g_riemann_skew_right X Y Z W)

@[simp, grind =] theorem g_riemann_self_right (X Y Z : L) : M.g (M.riemann X Y Z) Z = 0 :=
  cancel_two <| by rw [two_mul, M.g_riemann_skew_right X Y Z Z, mul_zero]

theorem g_riemann_skew_left (X Y Z W : L) :
    M.g (M.riemann Y X Z) W = -M.g (M.riemann X Y Z) W := by
  rw [M.riemann_skew_left, map_neg, LinearMap.neg_apply]

/-- Pair-exchange symmetry `g (R(X, Y) Z) W = g (R(Z, W) X) Y` of the Riemann curvature tensor. -/
theorem g_riemann_swap_pairs (X Y Z W : L) :
    M.g (M.riemann X Y Z) W = M.g (M.riemann Z W X) Y := by
  let K (a b c d : L) : A := M.g (M.riemann a b c) d
  have hb : ∀ a b c d : L, K a b c d + K b c a d + K c a b d = 0 := fun a b c d ↦ by
    dsimp [K]; rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add,
      M.first_bianchi, map_zero, LinearMap.zero_apply]
  have hs1 : ∀ a b c d : L, K b a c d = -K a b c d := fun a b c d ↦ M.g_riemann_skew_left a b c d
  have hs2 : ∀ a b c d : L, K a b d c = -K a b c d := fun a b c d ↦ M.g_riemann_skew_right' a b c d
  have hcomb : (K X Y Z W + K Y Z X W + K Z X Y W) + (K Y Z W X + K Z W Y X + K W Y Z X) -
      (K Z W X Y + K W X Z Y + K X Z W Y) - (K W X Y Z + K X Y W Z + K Y W X Z) = 0 := by
    rw [hb X Y Z W, hb Y Z W X, hb Z W X Y, hb W X Y Z]; ring
  rw [hs2 Y Z X W, hs2 Z W X Y, hs2 X Y Z W, hs2 W X Y Z,
      hs1 Z X W Y, hs2 Z X Y W, hs1 Y W Z X, hs2 Y W X Z] at hcomb
  exact cancel_two <| sub_eq_zero.mp <| by linear_combination hcomb

section FrameTraces
variable {ι : Type*} [Fintype ι]

/-- Metric trace of an `A`-linear endomorphism `T : L →ₗ[A] L`: `∑ i, M.g (T (e i)) (eDual i)`. -/
def frameTrace (e eDual : ι → L) (T : L →ₗ[A] L) : A := ∑ i : ι, M.g (T (e i)) (eDual i)

theorem frameTrace_def (e eDual : ι → L) (T : L →ₗ[A] L) :
    M.frameTrace e eDual T = ∑ i : ι, M.g (T (e i)) (eDual i) := (rfl)

theorem frameTrace_eq_bilinTrace (e eDual : ι → L) (T : L →ₗ[A] L) :
    M.frameTrace e eDual T = bilinTrace e eDual (M.g.comp T) := (rfl)

@[simp, grind =] theorem frameTrace_zero (e eDual : ι → L) : M.frameTrace e eDual 0 = 0 := by
  simp [frameTrace]

theorem frameTrace_add (e eDual : ι → L) (S T : L →ₗ[A] L) :
    M.frameTrace e eDual (S + T) = M.frameTrace e eDual S + M.frameTrace e eDual T := by
  simp only [frameTrace, LinearMap.add_apply, map_add, Finset.sum_add_distrib]

theorem frameTrace_smul (e eDual : ι → L) (a : A) (T : L →ₗ[A] L) :
    M.frameTrace e eDual (a • T) = a * M.frameTrace e eDual T := by
  simp only [frameTrace, LinearMap.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]

/-- Frame-independence of `bilinTrace` for any two dual generating frames. -/
theorem bilinTrace_eq_of_expand {κ : Type*} [Fintype κ] {e eDual : ι → L} {f fDual : κ → L}
    (he : ∀ X : L, ∑ i : ι, M.g X (eDual i) • e i = X)
    (hf : ∀ X : L, ∑ j : κ, M.g X (fDual j) • f j = X) (B : L →ₗ[A] L →ₗ[A] A) :
    bilinTrace e eDual B = bilinTrace f fDual B := by
  have h1 : bilinTrace e eDual B =
      ∑ i : ι, ∑ j : κ, M.g (e i) (fDual j) * B (f j) (eDual i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      conv_lhs => rw [← hf (e i)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← expand_swap_of_expand M.g M.g_symm e eDual he (fDual j)]
  simp only [map_sum, map_smul, smul_eq_mul, M.g_symm _ (fDual j)]

/-- Frame-independence of `bilinTrace` between any two dual frames. -/
theorem bilinTrace_eq_of_isDualFrame {κ : Type*} [Fintype κ] {e eDual : ι → L} {f fDual : κ → L}
    (he : M.IsDualFrame e eDual) (hf : M.IsDualFrame f fDual) (B : L →ₗ[A] L →ₗ[A] A) :
    bilinTrace e eDual B = bilinTrace f fDual B := M.bilinTrace_eq_of_expand he.expand hf.expand B

/-- Frame-independence of `frameTrace` for any two dual generating frames. -/
theorem frameTrace_eq_of_expand {κ : Type*} [Fintype κ] {e eDual : ι → L} {f fDual : κ → L}
    (he : ∀ X : L, ∑ i : ι, M.g X (eDual i) • e i = X)
    (hf : ∀ X : L, ∑ j : κ, M.g X (fDual j) • f j = X) (T : L →ₗ[A] L) :
    M.frameTrace e eDual T = M.frameTrace f fDual T := M.bilinTrace_eq_of_expand he hf (M.g.comp T)

/-- Frame-independence of `frameTrace` between any two dual frames. -/
theorem frameTrace_eq_of_isDualFrame {κ : Type*} [Fintype κ] {e eDual : ι → L} {f fDual : κ → L}
    (he : M.IsDualFrame e eDual) (hf : M.IsDualFrame f fDual) (T : L →ₗ[A] L) :
    M.frameTrace e eDual T = M.frameTrace f fDual T :=
  M.frameTrace_eq_of_expand he.expand hf.expand T

/-- Ricci curvature with respect to `(e, eDual)`: `Ric(X, Y) = ∑ i, g (R(e i, X) Y) (eDual i)`. -/
def ricciOfFrame (e eDual : ι → L) (X Y : L) : A := ∑ i : ι, M.g (M.riemann (e i) X Y) (eDual i)

theorem ricciOfFrame_def (e eDual : ι → L) (X Y : L) :
    M.ricciOfFrame e eDual X Y = ∑ i : ι, M.g (M.riemann (e i) X Y) (eDual i) := (rfl)

theorem ricciOfFrame_eq_frameTrace (e eDual : ι → L) (X Y : L) :
    M.ricciOfFrame e eDual X Y = M.frameTrace e eDual (M.riemannFirstLinear X Y) := (rfl)

/-- `ricciOfFrame` packaged as an `A`-bilinear form `L →ₗ[A] L →ₗ[A] A`. -/
def ricciOfFrameBilinear (e eDual : ι → L) : L →ₗ[A] L →ₗ[A] A :=
  LinearMap.mk₂ A (M.ricciOfFrame e eDual)
    (fun _ _ _ ↦ by simp [ricciOfFrame, M.riemann_add_second, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [ricciOfFrame, M.riemann_smul_second, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [ricciOfFrame, M.riemann_add_third, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [ricciOfFrame, M.riemann_smul_third, Finset.mul_sum])

@[simp, grind =] theorem ricciOfFrameBilinear_apply (e eDual : ι → L) (X Y : L) :
    M.ricciOfFrameBilinear e eDual X Y = M.ricciOfFrame e eDual X Y := (rfl)

/-- Frame-independence of `ricciOfFrame` between any two dual frames. -/
theorem ricciOfFrame_eq_of_isDualFrame {κ : Type*} [Fintype κ] {e eDual : ι → L} {f fDual : κ → L}
    (he : M.IsDualFrame e eDual) (hf : M.IsDualFrame f fDual) (X Y : L) :
    M.ricciOfFrame e eDual X Y = M.ricciOfFrame f fDual X Y :=
  M.frameTrace_eq_of_isDualFrame he hf (M.riemannFirstLinear X Y)

/-- Symmetry `Ric(X, Y) = Ric(Y, X)` of the Ricci curvature tensor in any dual frame. -/
theorem ricciOfFrame_symm {e eDual : ι → L} (he : M.IsDualFrame e eDual) (X Y : L) :
    M.ricciOfFrame e eDual X Y = M.ricciOfFrame e eDual Y X := by
  have h1 : M.ricciOfFrame e eDual X Y = M.ricciOfFrame eDual e Y X :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [M.g_riemann_swap_pairs (e i) X Y (eDual i), M.g_riemann_skew_left (eDual i) Y (e i) X,
        M.g_riemann_skew_right' (eDual i) Y X (e i), neg_neg]
  rw [h1, M.ricciOfFrame_eq_of_isDualFrame he.swap he Y X]

/-- Scalar curvature with respect to `(e, eDual)`: `s = ∑ j, Ric(e j, eDual j)`. -/
def scalarCurvOfFrame (e eDual : ι → L) : A := ∑ j : ι, M.ricciOfFrame e eDual (e j) (eDual j)

theorem scalarCurvOfFrame_def (e eDual : ι → L) :
    M.scalarCurvOfFrame e eDual = ∑ j : ι, M.ricciOfFrame e eDual (e j) (eDual j) := (rfl)

/-- Frame-independence of `scalarCurvOfFrame` between any two dual frames. -/
theorem scalarCurvOfFrame_eq_of_isDualFrame {κ : Type*} [Fintype κ]
    {e eDual : ι → L} {f fDual : κ → L} (he : M.IsDualFrame e eDual) (hf : M.IsDualFrame f fDual) :
    M.scalarCurvOfFrame e eDual = M.scalarCurvOfFrame f fDual := by
  have hB : M.ricciOfFrameBilinear e eDual = M.ricciOfFrameBilinear f fDual :=
    LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ M.ricciOfFrame_eq_of_isDualFrame he hf X Y
  change bilinTrace e eDual (M.ricciOfFrameBilinear e eDual) =
    bilinTrace f fDual (M.ricciOfFrameBilinear f fDual)
  rw [hB]; exact M.bilinTrace_eq_of_isDualFrame he hf (M.ricciOfFrameBilinear f fDual)
end FrameTraces

/-- Covariant derivative of an `A`-linear endomorphism `S` along `X`:
`(∇_X S) Y = ∇_X (S Y) - S (∇_X Y)`. -/
def covDerivEnd (X : L) (S : L →ₗ[A] L) : L →ₗ[A] L where
  toFun Y := M.conn X (S Y) - S (M.conn X Y)
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' _ _ := by
    simp only [map_smul, Connection.leibniz, map_add, RingHom.id_apply, smul_sub]; abel

@[simp, grind =] theorem covDerivEnd_apply (X : L) (S : L →ₗ[A] L) (Y : L) :
    M.covDerivEnd X S Y = M.conn X (S Y) - S (M.conn X Y) := (rfl)

@[simp, grind =] theorem covDerivEnd_zero (X : L) : M.covDerivEnd X 0 = 0 := by ext Y; simp

@[simp, grind =] theorem covDerivEnd_id (X : L) : M.covDerivEnd X LinearMap.id = 0 := by ext Y; simp

theorem covDerivEnd_smul_left (a : A) (X : L) (S : L →ₗ[A] L) :
    M.covDerivEnd (a • X) S = a • M.covDerivEnd X S := by
  ext Y; simp only [covDerivEnd_apply, Connection.map_smul_left, map_smul, LinearMap.smul_apply,
    smul_sub]

theorem covDerivEnd_add_left (X₁ X₂ : L) (S : L →ₗ[A] L) :
    M.covDerivEnd (X₁ + X₂) S = M.covDerivEnd X₁ S + M.covDerivEnd X₂ S := by
  ext Y; simp only [covDerivEnd_apply, map_add, LinearMap.add_apply]; abel

/-- Leibniz product rule for covariant derivatives of composed endomorphisms. -/
theorem covDerivEnd_comp (X : L) (S T : L →ₗ[A] L) :
    M.covDerivEnd X (S ∘ₗ T) = M.covDerivEnd X S ∘ₗ T + S ∘ₗ M.covDerivEnd X T := by
  ext Y; simp only [covDerivEnd_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]; abel
end Curvature

/-! ### Explicit Koszul builder `ofDualFrame` -/

section Builder
variable (g : L →ₗ[A] L →ₗ[A] A) (g_symm : ∀ X Y : L, g X Y = g Y X)
  {ι : Type*} [Fintype ι] (e eDual : ι → L)
  (h_expand : ∀ X : L, ∑ i : ι, g X (eDual i) • e i = X)

/-- Construct a `PseudoRiemannianMetric A L` directly from any symmetric `A`-bilinear form `g`
and a finite dual generating frame `(e, eDual)` satisfying `∑ i, g X (eDual i) • e i = X`.
Its Levi-Civita connection is `conn X Y = (1 / 2 : ℝ) • ∑ i, koszulRHS g X Y (eDual i) • e i`. -/
noncomputable def ofDualFrame : PseudoRiemannianMetric A L :=
  let connFun (X Y : L) : L := (1 / 2 : ℝ) • ∑ i : ι, koszulRHS g X Y (eDual i) • e i
  have hsep := separating_of_expand g e eDual h_expand
  have hext : ∀ {X Y : L}, (∀ Z : L, g X Z = g Y Z) → X = Y := fun h ↦
    sub_eq_zero.mp <| hsep _ fun Z ↦ by rw [map_sub, LinearMap.sub_apply, h Z, sub_self]
  have hg : ∀ X Y Z : L, g (connFun X Y) Z = (1 / 2 : ℝ) • koszulRHS g X Y Z := fun X Y Z ↦ by
    dsimp only [connFun]
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]; congr 1
    have ht : ∀ i, g (koszulRHS g X Y (eDual i) • e i) Z =
        koszulRHSLinear g g_symm X Y (g Z (e i) • eDual i) := fun i ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, koszulRHSLinear_apply,
        g_symm (e i) Z, mul_comm]
    simp_rw [ht]
    rw [← map_sum, expand_swap_of_expand g g_symm e eDual h_expand Z, koszulRHSLinear_apply]
  { g := g, g_symm := g_symm, g_separating := hsep
    conn :=
      { toFun := fun X ↦
          { toFun := connFun X
            map_add' := fun _ _ ↦ hext fun _ ↦ by
              rw [hg, map_add, LinearMap.add_apply, hg, hg, koszulRHS_add_mid, smul_add]
            map_smul' := fun _ _ ↦ hext fun _ ↦ by
              rw [hg, RingHom.id_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
                hg, koszulRHS_real_smul_mid g g_symm, smul_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ hext fun _ ↦ by
          dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hg, map_add, LinearMap.add_apply, hg, hg, koszulRHS_add_left, smul_add]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ hext fun _ ↦ by
          dsimp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hg, LinearMap.map_smul_of_tower, LinearMap.smul_apply, hg,
            koszulRHS_real_smul_left g g_symm, smul_comm]
        map_smul_left' := fun _ _ _ ↦ hext fun _ ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hg, map_smul, LinearMap.smul_apply, smul_eq_mul, hg,
            koszulRHS_smul_left g g_symm, mul_smul_comm]
        leibniz' := fun X a Y ↦ hext fun Z ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hg, koszulRHS_smul_mid g g_symm, smul_add, ← mul_smul_comm,
            show (2 : A) * ⁅X, a⁆ * g Y Z = (2 : A) * (⁅X, a⁆ * g Y Z) by ring,
            half_smul_two_mul, map_add, LinearMap.add_apply, map_smul, map_smul,
            LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hg, add_comm] }
    torsion_free := fun X Y ↦ hext fun Z ↦ by
      change g (connFun X Y - connFun Y X) Z = g ⁅X, Y⁆ Z
      rw [map_sub, LinearMap.sub_apply, hg, hg, ← smul_sub,
        koszulRHS_sub_swap g g_symm, half_smul_two_mul]
    metric_compat := fun X Y Z ↦ by
      change ⁅X, g Y Z⁆ = g (connFun X Y) Z + g Y (connFun X Z)
      rw [g_symm Y (connFun X Z), hg, hg, ← smul_add,
        koszulRHS_add_swap_yz g g_symm, half_smul_two_mul] }

theorem ofDualFrame_conn_apply (X Y : L) : (ofDualFrame g g_symm e eDual h_expand).conn X Y =
    (1 / 2 : ℝ) • ∑ i : ι, koszulRHS g X Y (eDual i) • e i := (rfl)

@[simp, grind =] theorem ofDualFrame_g : (ofDualFrame g g_symm e eDual h_expand).g = g := (rfl)

/-- If `(e, eDual)` is also biorthogonal for `g`, it is a dual frame for `ofDualFrame`. -/
theorem ofDualFrame_isDualFrame (h_diag : ∀ i : ι, g (e i) (eDual i) = 1)
    (h_off : ∀ i j : ι, i ≠ j → g (e i) (eDual j) = 0) :
    (ofDualFrame g g_symm e eDual h_expand).IsDualFrame e eDual := ⟨h_diag, h_off, h_expand⟩

/-- Kronecker-delta form of `ofDualFrame_isDualFrame` with `[DecidableEq ι]`. -/
theorem ofDualFrame_isDualFrame_of_ite [DecidableEq ι]
    (h_ortho : ∀ i j : ι, g (e i) (eDual j) = if i = j then 1 else 0) :
    (ofDualFrame g g_symm e eDual h_expand).IsDualFrame e eDual :=
  ((ofDualFrame g g_symm e eDual h_expand).isDualFrame_iff_ite e eDual).mpr ⟨h_ortho, h_expand⟩
end Builder
end MetricAPI
end PseudoRiemannianMetric

/-! ### Differential calculus helpers (Kobayashi–Nomizu / Blair / Dacko convention) -/

section LieDeriv
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]
/-- Lie derivative of an `A`-linear endomorphism `S`: `(L_X S) Y = ⁅X, S Y⁆ - S ⁅X, Y⁆`. -/
def lieDerivEnd (X : L) (S : L →ₗ[A] L) : L →ₗ[A] L where
  toFun Y := ⁅X, S Y⁆ - S ⁅X, Y⁆
  map_add' _ _ := by simp only [map_add, lie_add]; abel
  map_smul' _ _ := by
    simp only [map_smul, LieRinehartRing.leibniz_smul_right, map_add, RingHom.id_apply, smul_sub]
    abel

@[simp, grind =] theorem lieDerivEnd_apply (X : L) (S : L →ₗ[A] L) (Y : L) :
    lieDerivEnd X S Y = ⁅X, S Y⁆ - S ⁅X, Y⁆ := (rfl)

@[simp, grind =] theorem lieDerivEnd_zero (X : L) : lieDerivEnd (A := A) X 0 = 0 := by ext Y; simp

@[simp, grind =] theorem lieDerivEnd_id (X : L) : lieDerivEnd (A := A) X LinearMap.id = 0 := by
  ext Y; simp

theorem lieDerivEnd_add (X : L) (S T : L →ₗ[A] L) :
    lieDerivEnd X (S + T) = lieDerivEnd X S + lieDerivEnd X T := by
  ext Y; simp only [lieDerivEnd_apply, LinearMap.add_apply, lie_add]; abel

/-- Leibniz product rule for Lie derivatives of composed endomorphisms. -/
theorem lieDerivEnd_comp (X : L) (S T : L →ₗ[A] L) :
    lieDerivEnd X (S ∘ₗ T) = lieDerivEnd X S ∘ₗ T + S ∘ₗ lieDerivEnd X T := by
  ext Y; simp only [lieDerivEnd_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]; abel

/-- Lie derivative of an `A`-linear `1`-form `ω`: `(L_X ω) Y = ⁅X, ω Y⁆ - ω ⁅X, Y⁆`. -/
def lieDerivForm (X : L) (ω : L →ₗ[A] A) : L →ₗ[A] A where
  toFun Y := ⁅X, ω Y⁆ - ω ⁅X, Y⁆
  map_add' _ _ := by simp only [map_add, lie_add]; abel
  map_smul' _ _ := by
    simp only [map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
      LieRinehartRing.leibniz_smul_right, map_add, RingHom.id_apply]; ring

@[simp, grind =] theorem lieDerivForm_apply (X : L) (ω : L →ₗ[A] A) (Y : L) :
    lieDerivForm X ω Y = ⁅X, ω Y⁆ - ω ⁅X, Y⁆ := (rfl)

@[simp, grind =] theorem lieDerivForm_zero (X : L) : lieDerivForm (A := A) X 0 = 0 := by ext Y; simp

theorem lieDerivForm_add (X : L) (ω₁ ω₂ : L →ₗ[A] A) :
    lieDerivForm X (ω₁ + ω₂) = lieDerivForm X ω₁ + lieDerivForm X ω₂ := by
  ext Y; simp only [lieDerivForm_apply, LinearMap.add_apply, lie_add]; abel

/-- Leibniz rule `L_X (a • ω) = ⁅X, a⁆ • ω + a • L_X ω` for `1`-forms. -/
theorem lieDerivForm_smul_right (X : L) (a : A) (ω : L →ₗ[A] A) :
    lieDerivForm X (a • ω) = ⁅X, a⁆ • ω + a • lieDerivForm X ω := by
  ext Y; simp only [lieDerivForm_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LieRinehartRing.leibniz_mul_right]; ring

/-- Relation `(L_X S) Y = (∇_X S) Y - ∇_{S Y} X + S (∇_Y X)` via torsion-freeness. -/
theorem lieDerivEnd_eq_covDerivEnd [Algebra ℝ A] [LieAlgebra ℝ L] [LieRinehartAlgebra ℝ A L]
    (M : PseudoRiemannianMetric A L) (X : L) (S : L →ₗ[A] L) (Y : L) :
    lieDerivEnd X S Y = M.covDerivEnd X S Y - M.conn (S Y) X + S (M.conn Y X) := by
  rw [lieDerivEnd_apply, M.covDerivEnd_apply, ← M.torsion_free X (S Y), ← M.torsion_free X Y,
    map_sub]; abel
end LieDeriv

section Nijenhuis
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] (S : L →ₗ[A] L)
/-- The Nijenhuis torsion `[S, S](X, Y) = S² ⁅X, Y⁆ + ⁅S X, S Y⁆ - S (⁅S X, Y⁆ + ⁅X, S Y⁆)`. -/
def nijenhuisTorsion (X Y : L) : L := S (S ⁅X, Y⁆) + ⁅S X, S Y⁆ - S (⁅S X, Y⁆ + ⁅X, S Y⁆)

theorem nijenhuisTorsion_def (X Y : L) :
    nijenhuisTorsion S X Y = S (S ⁅X, Y⁆) + ⁅S X, S Y⁆ - S (⁅S X, Y⁆ + ⁅X, S Y⁆) := (rfl)

@[simp, grind =] theorem nijenhuisTorsion_self (X : L) : nijenhuisTorsion S X X = 0 := by
  simp only [nijenhuisTorsion, lie_self, map_zero, zero_add]
  rw [← lie_skew (S X) X, neg_add_cancel, map_zero, sub_zero]

/-- Skew-symmetry of the Nijenhuis torsion in its arguments. -/
theorem nijenhuisTorsion_skew (X Y : L) : nijenhuisTorsion S Y X = -nijenhuisTorsion S X Y := by
  simp only [nijenhuisTorsion]
  rw [← lie_skew X Y, ← lie_skew (S X) (S Y), ← lie_skew X (S Y), ← lie_skew (S X) Y]
  simp only [map_neg, map_add]; abel

theorem nijenhuisTorsion_add_right (X Y₁ Y₂ : L) :
    nijenhuisTorsion S X (Y₁ + Y₂) = nijenhuisTorsion S X Y₁ + nijenhuisTorsion S X Y₂ := by
  simp only [nijenhuisTorsion, map_add, lie_add]; abel

theorem nijenhuisTorsion_add_left (X₁ X₂ Y : L) :
    nijenhuisTorsion S (X₁ + X₂) Y = nijenhuisTorsion S X₁ Y + nijenhuisTorsion S X₂ Y := by
  rw [nijenhuisTorsion_skew, nijenhuisTorsion_add_right, nijenhuisTorsion_skew S Y X₁,
    nijenhuisTorsion_skew S Y X₂]; abel

theorem nijenhuisTorsion_smul_right [LieRingModule L A] [LieRinehartRing A L] (a : A) (X Y : L) :
    nijenhuisTorsion S X (a • Y) = a • nijenhuisTorsion S X Y := by
  simp only [nijenhuisTorsion, map_smul, LieRinehartRing.leibniz_smul_right, map_add, smul_sub,
    smul_add]; abel

theorem nijenhuisTorsion_smul_left [LieRingModule L A] [LieRinehartRing A L] (a : A) (X Y : L) :
    nijenhuisTorsion S (a • X) Y = a • nijenhuisTorsion S X Y := by
  rw [← neg_neg (nijenhuisTorsion S (a • X) Y), ← nijenhuisTorsion_skew,
    nijenhuisTorsion_smul_right, nijenhuisTorsion_skew, smul_neg, neg_neg]
end Nijenhuis

section ExtDeriv
variable {A L : Type*} [CommRing A] [Algebra ℝ A] [LieRing L] [Module A L] [LieRingModule L A]

section OneForm
variable (ω : L →ₗ[A] A)
/-- Exterior derivative of a `1`-form `ω` (Kobayashi–Nomizu / Blair / Dacko convention):
`dω(X, Y) = (1 / 2) • (⁅X, ω Y⁆ - ⁅Y, ω X⁆ - ω ⁅X, Y⁆)`. -/
noncomputable def extDerivOne (X Y : L) : A := (1 / 2 : ℝ) • (⁅X, ω Y⁆ - ⁅Y, ω X⁆ - ω ⁅X, Y⁆)

theorem extDerivOne_def (X Y : L) :
    extDerivOne ω X Y = (1 / 2 : ℝ) • (⁅X, ω Y⁆ - ⁅Y, ω X⁆ - ω ⁅X, Y⁆) := (rfl)

@[simp, grind =] theorem extDerivOne_self (X : L) : extDerivOne ω X X = 0 := by simp [extDerivOne]

theorem extDerivOne_skew (X Y : L) : extDerivOne ω Y X = -extDerivOne ω X Y := by
  simp only [extDerivOne, ← smul_neg]; congr 1; rw [← lie_skew X Y, map_neg]; abel

theorem extDerivOne_add_right (X Y₁ Y₂ : L) :
    extDerivOne ω X (Y₁ + Y₂) = extDerivOne ω X Y₁ + extDerivOne ω X Y₂ := by
  simp only [extDerivOne, map_add, lie_add, add_lie, ← smul_add]; congr 1; abel

theorem extDerivOne_add_left (X₁ X₂ Y : L) :
    extDerivOne ω (X₁ + X₂) Y = extDerivOne ω X₁ Y + extDerivOne ω X₂ Y := by
  rw [← neg_neg (extDerivOne ω (X₁ + X₂) Y), ← extDerivOne_skew, extDerivOne_add_right,
    extDerivOne_skew ω Y X₁, extDerivOne_skew ω Y X₂]; abel

theorem extDerivOne_smul_right [LieRinehartRing A L] (a : A) (X Y : L) :
    extDerivOne ω X (a • Y) = a * extDerivOne ω X Y := by
  simp only [extDerivOne, map_smul, smul_eq_mul, LieRinehartRing.leibniz_mul_right,
    LieRinehartRing.lie_smul_eq_mul, LieRinehartRing.leibniz_smul_right, map_add, mul_smul_comm]
  congr 1; ring

theorem extDerivOne_smul_left [LieRinehartRing A L] (a : A) (X Y : L) :
    extDerivOne ω (a • X) Y = a * extDerivOne ω X Y := by
  rw [← neg_neg (extDerivOne ω (a • X) Y), ← extDerivOne_skew, extDerivOne_smul_right,
    extDerivOne_skew, mul_neg, neg_neg]

/-- `extDerivOne ω` packaged as an `A`-bilinear form `L →ₗ[A] L →ₗ[A] A`. -/
noncomputable def extDerivOneBilinear [LieRinehartRing A L] : L →ₗ[A] L →ₗ[A] A :=
  LinearMap.mk₂ A (extDerivOne ω) (extDerivOne_add_left ω) (extDerivOne_smul_left ω)
    (extDerivOne_add_right ω) (fun a X Y ↦ extDerivOne_smul_right ω a X Y)

@[simp, grind =] theorem extDerivOneBilinear_apply [LieRinehartRing A L] (X Y : L) :
    extDerivOneBilinear ω X Y = extDerivOne ω X Y := (rfl)
end OneForm

section TwoForm
variable (B : L →ₗ[A] L →ₗ[A] A)
/-- Exterior derivative of a `2`-form `B` (Kobayashi–Nomizu / Blair / Dacko convention):
`dB(X, Y, Z) = (1 / 3) • (⁅X, B Y Z⁆ + ⁅Y, B Z X⁆ + ⁅Z, B X Y⁆ - B ⁅X, Y⁆ Z - ...)`. -/
noncomputable def extDerivTwo (X Y Z : L) : A :=
  (1 / 3 : ℝ) • (⁅X, B Y Z⁆ + ⁅Y, B Z X⁆ + ⁅Z, B X Y⁆ - B ⁅X, Y⁆ Z - B ⁅Y, Z⁆ X - B ⁅Z, X⁆ Y)

theorem extDerivTwo_def (X Y Z : L) : extDerivTwo B X Y Z = (1 / 3 : ℝ) •
    (⁅X, B Y Z⁆ + ⁅Y, B Z X⁆ + ⁅Z, B X Y⁆ - B ⁅X, Y⁆ Z - B ⁅Y, Z⁆ X - B ⁅Z, X⁆ Y) := (rfl)

theorem extDerivTwo_cycle (X Y Z : L) : extDerivTwo B Y Z X = extDerivTwo B X Y Z := by
  simp only [extDerivTwo]; congr 1; ring

theorem extDerivTwo_add_first (X₁ X₂ Y Z : L) :
    extDerivTwo B (X₁ + X₂) Y Z = extDerivTwo B X₁ Y Z + extDerivTwo B X₂ Y Z := by
  simp only [extDerivTwo, add_lie, lie_add, map_add, LinearMap.add_apply, ← smul_add]; congr 1; ring

theorem extDerivTwo_add_second (X Y₁ Y₂ Z : L) :
    extDerivTwo B X (Y₁ + Y₂) Z = extDerivTwo B X Y₁ Z + extDerivTwo B X Y₂ Z := by
  rw [← extDerivTwo_cycle B X (Y₁ + Y₂) Z, extDerivTwo_add_first, extDerivTwo_cycle B X Y₁ Z,
    extDerivTwo_cycle B X Y₂ Z]

theorem extDerivTwo_add_third (X Y Z₁ Z₂ : L) :
    extDerivTwo B X Y (Z₁ + Z₂) = extDerivTwo B X Y Z₁ + extDerivTwo B X Y Z₂ := by
  rw [← extDerivTwo_cycle B X Y (Z₁ + Z₂), extDerivTwo_add_second, extDerivTwo_cycle B X Y Z₁,
    extDerivTwo_cycle B X Y Z₂]

/-- Skew-symmetry of `extDerivTwo B` in its first two slots when `B` is skew-symmetric. -/
theorem extDerivTwo_skew_first_second (hB : ∀ U V : L, B V U = -B U V) (X Y Z : L) :
    extDerivTwo B Y X Z = -extDerivTwo B X Y Z := by
  simp only [extDerivTwo, ← smul_neg]; congr 1
  rw [hB Z X, hB Y Z, hB X Y, ← lie_skew X Y, ← lie_skew X Z, ← lie_skew Y Z]
  simp only [lie_neg, map_neg, LinearMap.neg_apply, hB Y ⁅Z, X⁆]; ring

theorem extDerivTwo_self_first_second (hB : ∀ U V : L, B V U = -B U V) (X Z : L) :
    extDerivTwo B X X Z = 0 := cancel_two <| by
  rw [two_mul, mul_zero]; exact eq_neg_iff_add_eq_zero.mp (extDerivTwo_skew_first_second B hB X X Z)

theorem extDerivTwo_smul_first [LieRinehartRing A L] (hB : ∀ U V : L, B V U = -B U V)
    (a : A) (X Y Z : L) : extDerivTwo B (a • X) Y Z = a * extDerivTwo B X Y Z := by
  simp only [extDerivTwo, LieRinehartRing.lie_smul_eq_mul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, LieRinehartRing.leibniz_mul_right, LieRinehartRing.smul_lie_left,
    LieRinehartRing.leibniz_smul_right, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, mul_smul_comm]; congr 1; rw [hB X Z]; ring

theorem extDerivTwo_smul_second [LieRinehartRing A L] (hB : ∀ U V : L, B V U = -B U V)
    (a : A) (X Y Z : L) : extDerivTwo B X (a • Y) Z = a * extDerivTwo B X Y Z := by
  rw [← extDerivTwo_cycle B X (a • Y) Z, extDerivTwo_smul_first B hB, extDerivTwo_cycle]

theorem extDerivTwo_smul_third [LieRinehartRing A L] (hB : ∀ U V : L, B V U = -B U V)
    (a : A) (X Y Z : L) : extDerivTwo B X Y (a • Z) = a * extDerivTwo B X Y Z := by
  rw [← extDerivTwo_cycle B X Y (a • Z), extDerivTwo_smul_second B hB, extDerivTwo_cycle]
end TwoForm

/-- Complex identity `d(dω) = 0` for any `1`-form `ω : L →ₗ[A] A`. -/
theorem extDerivTwo_extDerivOne [LieRinehartRing A L] [LieAlgebra ℝ L] [LieModule ℝ L A]
    (ω : L →ₗ[A] A) (X Y Z : L) : extDerivTwo (extDerivOneBilinear ω) X Y Z = 0 := by
  simp only [extDerivTwo, extDerivOneBilinear_apply, extDerivOne, lie_smul, ← smul_add,
    ← smul_sub, smul_smul]
  have hjac : ω (⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆) = 0 := by rw [lie_jacobi, map_zero]
  have hjac' : ω ⁅⁅X, Y⁆, Z⁆ + ω ⁅⁅Y, Z⁆, X⁆ + ω ⁅⁅Z, X⁆, Y⁆ = 0 := by
    rw [← lie_skew ⁅X, Y⁆ Z, ← lie_skew ⁅Y, Z⁆ X, ← lie_skew ⁅Z, X⁆ Y]
    simp only [map_neg]; simp only [map_add] at hjac; linear_combination -hjac
  rw [show (⁅X, ⁅Y, ω Z⁆ - ⁅Z, ω Y⁆ - ω ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, ω X⁆ - ⁅X, ω Z⁆ - ω ⁅Z, X⁆⁆ +
      ⁅Z, ⁅X, ω Y⁆ - ⁅Y, ω X⁆ - ω ⁅X, Y⁆⁆ - (⁅⁅X, Y⁆, ω Z⁆ - ⁅Z, ω ⁅X, Y⁆⁆ - ω ⁅⁅X, Y⁆, Z⁆) -
      (⁅⁅Y, Z⁆, ω X⁆ - ⁅X, ω ⁅Y, Z⁆⁆ - ω ⁅⁅Y, Z⁆, X⁆) -
      (⁅⁅Z, X⁆, ω Y⁆ - ⁅Y, ω ⁅Z, X⁆⁆ - ω ⁅⁅Z, X⁆, Y⁆)) = 0 by
    simp only [lie_sub]
    linear_combination leibniz_lie X Y (ω Z) + leibniz_lie Y Z (ω X) + leibniz_lie Z X (ω Y) +
      hjac', smul_zero]
end ExtDeriv

section Wedge
variable {A L : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup L] [Module A L]
  (η : L →ₗ[A] A) (Φ : L →ₗ[A] L →ₗ[A] A)
/-- Wedge product `(η ∧ Φ)(X, Y, Z) = (1 / 3) • (η X * Φ Y Z + η Y * Φ Z X + η Z * Φ X Y)`. -/
noncomputable def wedgeOneTwo (X Y Z : L) : A :=
  (1 / 3 : ℝ) • (η X * Φ Y Z + η Y * Φ Z X + η Z * Φ X Y)

theorem wedgeOneTwo_def (X Y Z : L) :
    wedgeOneTwo η Φ X Y Z = (1 / 3 : ℝ) • (η X * Φ Y Z + η Y * Φ Z X + η Z * Φ X Y) := (rfl)

theorem wedgeOneTwo_cycle (X Y Z : L) : wedgeOneTwo η Φ Y Z X = wedgeOneTwo η Φ X Y Z := by
  simp only [wedgeOneTwo]; congr 1; ring

theorem wedgeOneTwo_smul_first (a : A) (X Y Z : L) :
    wedgeOneTwo η Φ (a • X) Y Z = a * wedgeOneTwo η Φ X Y Z := by
  simp only [wedgeOneTwo, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul_comm]; congr 1; ring

theorem wedgeOneTwo_smul_second (a : A) (X Y Z : L) :
    wedgeOneTwo η Φ X (a • Y) Z = a * wedgeOneTwo η Φ X Y Z := by
  rw [← wedgeOneTwo_cycle η Φ X (a • Y) Z, wedgeOneTwo_smul_first, wedgeOneTwo_cycle]

theorem wedgeOneTwo_smul_third (a : A) (X Y Z : L) :
    wedgeOneTwo η Φ X Y (a • Z) = a * wedgeOneTwo η Φ X Y Z := by
  rw [← wedgeOneTwo_cycle η Φ X Y (a • Z), wedgeOneTwo_smul_second, wedgeOneTwo_cycle]

theorem wedgeOneTwo_add_first (X₁ X₂ Y Z : L) :
    wedgeOneTwo η Φ (X₁ + X₂) Y Z = wedgeOneTwo η Φ X₁ Y Z + wedgeOneTwo η Φ X₂ Y Z := by
  simp only [wedgeOneTwo, map_add, LinearMap.add_apply, ← smul_add]; congr 1; ring

/-- Skew-symmetry of `wedgeOneTwo η Φ` in its first two slots when `Φ` is skew-symmetric. -/
theorem wedgeOneTwo_skew_first_second (hΦ : ∀ U V : L, Φ V U = -Φ U V) (X Y Z : L) :
    wedgeOneTwo η Φ Y X Z = -wedgeOneTwo η Φ X Y Z := by
  simp only [wedgeOneTwo, ← smul_neg]; congr 1; rw [hΦ Z X, hΦ Y Z, hΦ X Y]; ring
end Wedge

/-! ### Isometries along Lie–Rinehart equivalences -/

section Isometry
variable {A₁ L₁ A₂ L₂ : Type*}
  [CommRing A₁] [Algebra ℝ A₁] [LieRing L₁] [LieAlgebra ℝ L₁]
  [Module A₁ L₁] [LieRingModule L₁ A₁] [LieRinehartRing A₁ L₁] [LieRinehartAlgebra ℝ A₁ L₁]
  [CommRing A₂] [Algebra ℝ A₂] [LieRing L₂] [LieAlgebra ℝ L₂]
  [Module A₂ L₂] [LieRingModule L₂ A₂] [LieRinehartRing A₂ L₂] [LieRinehartAlgebra ℝ A₂ L₂]

/-- A Lie–Rinehart equivalence `F : L₁ ≃ₗ⁅σ⁆ L₂` over `σ : A₁ ≃ₐ[ℝ] A₂` is a pseudo-Riemannian
isometry between `M₁` and `M₂` if `M₂.g (F X) (F Y) = σ (M₁.g X Y)` for all `X, Y : L₁`. -/
def IsPseudoRiemannianIso {σ : A₁ ≃ₐ[ℝ] A₂} (F : L₁ ≃ₗ⁅σ⁆ L₂)
    (M₁ : PseudoRiemannianMetric A₁ L₁) (M₂ : PseudoRiemannianMetric A₂ L₂) : Prop :=
  ∀ X Y : L₁, M₂.g (F X) (F Y) = σ (M₁.g X Y)

@[simp, grind =] theorem isPseudoRiemannianIso_iff {σ : A₁ ≃ₐ[ℝ] A₂} (F : L₁ ≃ₗ⁅σ⁆ L₂)
    (M₁ : PseudoRiemannianMetric A₁ L₁) (M₂ : PseudoRiemannianMetric A₂ L₂) :
    IsPseudoRiemannianIso F M₁ M₂ ↔ ∀ X Y : L₁, M₂.g (F X) (F Y) = σ (M₁.g X Y) := Iff.rfl

namespace IsPseudoRiemannianIso
/-- The identity equivalence is a pseudo-Riemannian isometry. -/
theorem refl (M₁ : PseudoRiemannianMetric A₁ L₁) :
    IsPseudoRiemannianIso (Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[ℝ] A₁)⁆ L₁) M₁ M₁ :=
  fun _ _ ↦ rfl

/-- Composition of pseudo-Riemannian isometries is a pseudo-Riemannian isometry. -/
theorem trans {A₃ L₃ : Type*} [CommRing A₃] [Algebra ℝ A₃] [LieRing L₃] [LieAlgebra ℝ L₃]
    [Module A₃ L₃] [LieRingModule L₃ A₃] [LieRinehartRing A₃ L₃] [LieRinehartAlgebra ℝ A₃ L₃]
    {σ₁₂ : A₁ ≃ₐ[ℝ] A₂} {σ₂₃ : A₂ ≃ₐ[ℝ] A₃} {F₁₂ : L₁ ≃ₗ⁅σ₁₂⁆ L₂} {F₂₃ : L₂ ≃ₗ⁅σ₂₃⁆ L₃}
    {M₁ : PseudoRiemannianMetric A₁ L₁} {M₂ : PseudoRiemannianMetric A₂ L₂}
    {M₃ : PseudoRiemannianMetric A₃ L₃}
    (h₁₂ : IsPseudoRiemannianIso F₁₂ M₁ M₂) (h₂₃ : IsPseudoRiemannianIso F₂₃ M₂ M₃) :
    IsPseudoRiemannianIso (F₁₂.trans F₂₃) M₁ M₃ := fun X Y ↦ by
  change M₃.g (F₂₃ (F₁₂ X)) (F₂₃ (F₁₂ Y)) = σ₂₃ (σ₁₂ (M₁.g X Y))
  rw [h₂₃ (F₁₂ X) (F₁₂ Y), h₁₂ X Y]

section Preserved
variable {σ : A₁ ≃ₐ[ℝ] A₂} {F : L₁ ≃ₗ⁅σ⁆ L₂}
  {M₁ : PseudoRiemannianMetric A₁ L₁} {M₂ : PseudoRiemannianMetric A₂ L₂}
/-- The inverse of a pseudo-Riemannian isometry is a pseudo-Riemannian isometry. -/
theorem symm (h : IsPseudoRiemannianIso F M₁ M₂) : IsPseudoRiemannianIso F.symm M₂ M₁ :=
  fun X Y ↦ σ.injective <| by
    rw [σ.apply_symm_apply, ← h (F.symm X) (F.symm Y), F.apply_symm_apply, F.apply_symm_apply]

/-- Every pseudo-Riemannian isometry preserves the Koszul right-hand side. -/
theorem map_koszulRHS (h : IsPseudoRiemannianIso F M₁ M₂) (X Y Z : L₁) :
    koszulRHS M₂.g (F X) (F Y) (F Z) = σ (koszulRHS M₁.g X Y Z) := by
  have hg : ∀ U V : L₁, M₂.g (F U) (F V) = σ (M₁.g U V) := h
  simp only [koszulRHS, ← F.map_lie, hg, F.apply_lie, map_add, map_sub]

/-- Every pseudo-Riemannian isometry preserves the Levi-Civita connection. -/
theorem map_conn (h : IsPseudoRiemannianIso F M₁ M₂) (X Y : L₁) :
    M₂.conn (F X) (F Y) = F (M₁.conn X Y) := by
  refine M₂.ext_g_left fun W ↦ ?_; obtain ⟨Z, rfl⟩ := F.surjective W
  exact cancel_two <| by
    rw [M₂.two_mul_g_conn_eq_koszul, h.map_koszulRHS, ← M₁.two_mul_g_conn_eq_koszul,
      map_mul, map_ofNat, ← h (M₁.conn X Y) Z]

/-- Every pseudo-Riemannian isometry preserves the Riemann curvature operator. -/
theorem map_riemann (h : IsPseudoRiemannianIso F M₁ M₂) (X Y Z : L₁) :
    M₂.riemann (F X) (F Y) (F Z) = F (M₁.riemann X Y Z) := by
  simp only [PseudoRiemannianMetric.riemann_def, h.map_conn, ← F.map_lie, F.map_sub]
variable {ι : Type*} [Fintype ι]
/-- Every pseudo-Riemannian isometry pushes forward dual frames. -/
theorem map_isDualFrame (h : IsPseudoRiemannianIso F M₁ M₂) {e eDual : ι → L₁}
    (he : M₁.IsDualFrame e eDual) : M₂.IsDualFrame (F ∘ e) (F ∘ eDual) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun Y ↦ ?_⟩
  · change M₂.g (F (e i)) (F (eDual i)) = 1; rw [h, he.diag i, map_one]
  · change M₂.g (F (e i)) (F (eDual j)) = 0; rw [h, he.offDiag hij, map_zero]
  · obtain ⟨X, rfl⟩ := F.surjective Y
    have hterm : ∀ i, M₂.g (F X) (F (eDual i)) • F (e i) = F (M₁.g X (eDual i) • e i) := fun i ↦ by
      rw [h, F.map_smul_apply]
    change ∑ i, M₂.g (F X) (F (eDual i)) • F (e i) = F X
    simp_rw [hterm]; rw [← F.coe_toLieEquiv, ← map_sum F.toLieEquiv, he.expand X]

/-- Every pseudo-Riemannian isometry preserves `frameTrace` of intertwined endomorphisms. -/
theorem map_frameTrace (h : IsPseudoRiemannianIso F M₁ M₂) (e eDual : ι → L₁)
    (T₁ : L₁ →ₗ[A₁] L₁) (T₂ : L₂ →ₗ[A₂] L₂) (hT : ∀ X : L₁, T₂ (F X) = F (T₁ X)) :
    M₂.frameTrace (F ∘ e) (F ∘ eDual) T₂ = σ (M₁.frameTrace e eDual T₁) := by
  have hg : ∀ U V : L₁, M₂.g (F U) (F V) = σ (M₁.g U V) := h
  simp only [PseudoRiemannianMetric.frameTrace, Function.comp_apply, hT, hg, map_sum]

/-- Every pseudo-Riemannian isometry preserves the Ricci curvature tensor. -/
theorem map_ricciOfFrame (h : IsPseudoRiemannianIso F M₁ M₂) (e eDual : ι → L₁) (X Y : L₁) :
    M₂.ricciOfFrame (F ∘ e) (F ∘ eDual) (F X) (F Y) = σ (M₁.ricciOfFrame e eDual X Y) := by
  have hg : ∀ U V : L₁, M₂.g (F U) (F V) = σ (M₁.g U V) := h
  simp only [PseudoRiemannianMetric.ricciOfFrame, Function.comp_apply, h.map_riemann, hg, map_sum]

/-- Every pseudo-Riemannian isometry preserves the scalar curvature. -/
theorem map_scalarCurvOfFrame (h : IsPseudoRiemannianIso F M₁ M₂) (e eDual : ι → L₁) :
    M₂.scalarCurvOfFrame (F ∘ e) (F ∘ eDual) = σ (M₁.scalarCurvOfFrame e eDual) := by
  simp only [PseudoRiemannianMetric.scalarCurvOfFrame, Function.comp_apply, h.map_ricciOfFrame,
    map_sum]
end Preserved
end IsPseudoRiemannianIso
end Isometry

/-! ### Reducedness of smooth function rings -/

section SmoothReduced
open scoped ContDiff Manifold
/-- Any ring of `C^n` manifold maps valued in a reduced target `G` (in particular
`C^∞⟮I, M; ℝ⟯`) is reduced (`IsReduced`). -/
theorem isReduced_contMDiffMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H' G]
    {n : ℕ∞ω} [MonoidWithZero G] [ContMDiffMul I' n G] [IsReduced G] :
    IsReduced C^n⟮I, M; I', G⟯ :=
  ⟨fun f ⟨k, hk⟩ ↦ ContMDiffMap.ext fun x ↦ eq_zero_of_pow_eq_zero (n := k) (by
    simpa only [ContMDiffMap.coe_pow, Pi.pow_apply, ContMDiffMap.coe_zero, Pi.zero_apply] using
      DFunLike.congr_fun hk x)⟩
end SmoothReduced

/-! ### `[Nontrivial]` non-vacuity and separation witnesses -/

section MinkowskiWitness
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Standard coordinate frame `e i = ⟨Pi.single i 1⟩` on `Trivial ℝ (Fin 3 → ℝ)`. -/
def minkowskiFrame (i : Fin 3) : Trivial ℝ (Fin 3 → ℝ) := ⟨Pi.single i (1 : ℝ)⟩

/-- Dual coordinate frame `(-e₀, e₁, e₂)` on `Trivial ℝ (Fin 3 → ℝ)`. -/
def minkowskiDualFrame : Fin 3 → Trivial ℝ (Fin 3 → ℝ)
  | 0 => ⟨-(Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)⟩ | 1 => minkowskiFrame 1 | 2 => minkowskiFrame 2

/-- The `3`-dimensional Minkowski bilinear form `g(u, v) = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2`. -/
def minkowskiBilinear : Trivial ℝ (Fin 3 → ℝ) →ₗ[ℝ] Trivial ℝ (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  let toL : Trivial ℝ (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    (Trivial.lieEquiv (R := ℝ) (g := Fin 3 → ℝ)).symm.toLinearEquiv.toLinearMap
  LinearMap.compl₁₂
    (LinearMap.mk₂ ℝ (fun u v : Fin 3 → ℝ ↦ -u 0 * v 0 + u 1 * v 1 + u 2 * v 2)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)) toL toL

@[simp, grind =] theorem minkowskiBilinear_apply (u v : Trivial ℝ (Fin 3 → ℝ)) :
    minkowskiBilinear u v =
      -u.toLie 0 * v.toLie 0 + u.toLie 1 * v.toLie 1 + u.toLie 2 * v.toLie 2 := (rfl)

private theorem minkowskiBilinear_dual (u : Trivial ℝ (Fin 3 → ℝ)) (j : Fin 3) :
    minkowskiBilinear u (minkowskiDualFrame j) = u.toLie j := by
  fin_cases j <;> simp [minkowskiDualFrame, minkowskiFrame]

private theorem minkowski_expand (u : Trivial ℝ (Fin 3 → ℝ)) :
    ∑ i : Fin 3, minkowskiBilinear u (minkowskiDualFrame i) • minkowskiFrame i = u := by
  apply Trivial.ext; ext j; simp_rw [minkowskiBilinear_dual]
  change (∑ i : Fin 3, u.toLie i * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = u.toLie j
  rw [Fin.sum_univ_three]; fin_cases j <;> simp

/-- Flat `3`-dimensional Minkowski metric on `Trivial ℝ (Fin 3 → ℝ)` built via `ofDualFrame`. -/
noncomputable def minkowskiMetric : PseudoRiemannianMetric ℝ (Trivial ℝ (Fin 3 → ℝ)) :=
  PseudoRiemannianMetric.ofDualFrame minkowskiBilinear
    (fun _ _ ↦ by simp only [minkowskiBilinear_apply]; ring)
    minkowskiFrame minkowskiDualFrame minkowski_expand

/-- `(minkowskiFrame, minkowskiDualFrame)` is a dual frame for `minkowskiMetric`. -/
theorem minkowskiMetric_isDualFrame :
    minkowskiMetric.IsDualFrame minkowskiFrame minkowskiDualFrame := by
  refine PseudoRiemannianMetric.ofDualFrame_isDualFrame_of_ite _ _ _ _ _ fun i j ↦ ?_
  rw [minkowskiBilinear_dual]; fin_cases i <;> fin_cases j <;> simp [minkowskiFrame]

/-- Negative `IsDualFrame` witness: `(minkowskiFrame, minkowskiFrame)` fails `g(e₀, e₀) = 1`. -/
theorem minkowskiMetric_not_isDualFrame_self :
    ¬ minkowskiMetric.IsDualFrame minkowskiFrame minkowskiFrame := fun h ↦ by
  have h0 := h.diag 0
  have : minkowskiMetric.g (minkowskiFrame 0) (minkowskiFrame 0) = -1 := by
    norm_num [minkowskiMetric, minkowskiFrame]
  linarith

private theorem trivial_fin3_lie_eq_zero (X Y : Trivial ℝ (Fin 3 → ℝ)) : ⁅X, Y⁆ = 0 := by
  apply Trivial.ext; ext i; change X.toLie i * Y.toLie i - Y.toLie i * X.toLie i = 0; ring

@[simp, grind =] theorem minkowskiMetric_conn (X Y : Trivial ℝ (Fin 3 → ℝ)) :
    minkowskiMetric.conn X Y = 0 := by
  rw [minkowskiMetric, PseudoRiemannianMetric.ofDualFrame_conn_apply]
  have hz : ∀ Z, koszulRHS minkowskiBilinear X Y Z = 0 := fun Z ↦ by
    simp only [koszulRHS, Trivial.lie_apply_eq_zero, trivial_fin3_lie_eq_zero, map_zero,
      LinearMap.zero_apply, add_zero, sub_zero]
  simp [hz]

@[simp, grind =] theorem minkowskiMetric_riemann (X Y Z : Trivial ℝ (Fin 3 → ℝ)) :
    minkowskiMetric.riemann X Y Z = 0 := by simp [PseudoRiemannianMetric.riemann_def]

@[simp, grind =] theorem minkowskiMetric_ricci (X Y : Trivial ℝ (Fin 3 → ℝ)) :
    minkowskiMetric.ricciOfFrame minkowskiFrame minkowskiDualFrame X Y = 0 := by
  simp [PseudoRiemannianMetric.ricciOfFrame]

@[simp, grind =] theorem minkowskiMetric_scalarCurv :
    minkowskiMetric.scalarCurvOfFrame minkowskiFrame minkowskiDualFrame = 0 := by
  simp [PseudoRiemannianMetric.scalarCurvOfFrame]

/-- Negative `IsPseudoRiemannianIso` witness: scaling by `2` is a Lie–Rinehart equivalence of
`Trivial ℝ (Fin 3 → ℝ)` that is not an isometry of `minkowskiMetric`. -/
theorem exists_equiv_not_isPseudoRiemannianIso :
    ∃ F : Trivial ℝ (Fin 3 → ℝ) ≃ₗ⁅(AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ)⁆ Trivial ℝ (Fin 3 → ℝ),
      ¬ IsPseudoRiemannianIso F minkowskiMetric minkowskiMetric := by
  let F : Trivial ℝ (Fin 3 → ℝ) ≃ₗ⁅(AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ)⁆ Trivial ℝ (Fin 3 → ℝ) :=
    { toFun := ((2 : ℝ) • ·), invFun := ((1 / 2 : ℝ) • ·)
      left_inv := fun _ ↦ by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun _ ↦ by dsimp only; rw [smul_smul]; norm_num
      map_add' := smul_add (2 : ℝ)
      map_smul' := fun r u ↦ by simp only [RingHom.id_apply]; exact smul_comm (2 : ℝ) r u
      map_lie' := fun {_ _} ↦ by rw [trivial_fin3_lie_eq_zero, trivial_fin3_lie_eq_zero, smul_zero]
      map_smul_apply' := fun a u ↦ smul_comm (2 : ℝ) a u, apply_lie' := fun _ _ ↦ rfl }
  refine ⟨F, fun h ↦ ?_⟩
  have h1 := h (minkowskiFrame 1) (minkowskiFrame 1)
  have hg1 : minkowskiMetric.g (minkowskiFrame 1) (minkowskiFrame 1) = 1 := by
    norm_num [minkowskiMetric, minkowskiFrame]
  have hF1 : minkowskiMetric.g (F (minkowskiFrame 1)) (F (minkowskiFrame 1)) = 4 := by
    change minkowskiMetric.g ((2 : ℝ) • minkowskiFrame 1) ((2 : ℝ) • minkowskiFrame 1) = 4
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hg1]; norm_num
  simp [hF1, hg1] at h1
end MinkowskiWitness

section SL2Witness
open LieAlgebra.SpecialLinear
local notation "SL2" => Trivial ℝ (sl (Fin 2) ℝ)
private def sl2Mat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private def sl2Mk (a b c : ℝ) : SL2 :=
  ⟨⟨sl2Mat a b c (-a), LinearMap.mem_ker.mpr <| by
    change Matrix.trace (sl2Mat a b c (-a)) = 0
    simp [Matrix.trace, Matrix.diag, sl2Mat, Fin.sum_univ_two]⟩⟩

/-- Cartan generator `h = diag(1, -1)` in `Trivial ℝ (sl (Fin 2) ℝ)`. -/
def sl2H : SL2 := sl2Mk 1 0 0

/-- Raising generator `e = E₀₁` in `Trivial ℝ (sl (Fin 2) ℝ)`. -/
def sl2E : SL2 := sl2Mk 0 1 0

/-- Lowering generator `f = E₁₀` in `Trivial ℝ (sl (Fin 2) ℝ)`. -/
def sl2F : SL2 := sl2Mk 0 0 1

/-- Standard frame `(h, e, f)` of `Trivial ℝ (sl (Fin 2) ℝ)`. -/
def sl2Frame : Fin 3 → SL2 | 0 => sl2H | 1 => sl2E | 2 => sl2F

/-- Dual frame `((1 / 2) • h, f, e)` of `Trivial ℝ (sl (Fin 2) ℝ)` for the trace form. -/
noncomputable def sl2DualFrame : Fin 3 → SL2
  | 0 => (1 / 2 : ℝ) • sl2H | 1 => sl2F | 2 => sl2E

/-- The ad-invariant trace bilinear form `g(X, Y) = tr(X Y)` on `Trivial ℝ (sl (Fin 2) ℝ)`. -/
def sl2TraceForm : SL2 →ₗ[ℝ] SL2 →ₗ[ℝ] ℝ :=
  let toL : SL2 →ₗ[ℝ] sl (Fin 2) ℝ :=
    (Trivial.lieEquiv (R := ℝ) (g := sl (Fin 2) ℝ)).symm.toLinearEquiv.toLinearMap
  LinearMap.compl₁₂ (LinearMap.mk₂ ℝ (fun X Y : sl (Fin 2) ℝ ↦ Matrix.trace (X.val * Y.val))
    (fun X₁ X₂ _ ↦ by rw [show (X₁ + X₂).val = X₁.val + X₂.val from rfl, add_mul, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun _ Y₁ Y₂ ↦ by rw [show (Y₁ + Y₂).val = Y₁.val + Y₂.val from rfl, mul_add, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul])) toL toL

@[simp, grind =] theorem sl2TraceForm_apply (X Y : SL2) :
    sl2TraceForm X Y = Matrix.trace (X.toLie.val * Y.toLie.val) := (rfl)

private theorem sl2_trace_zero (X : SL2) : X.toLie.val 0 0 + X.toLie.val 1 1 = 0 := by
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using LinearMap.mem_ker.mp X.toLie.property

private theorem sl2TraceForm_mk (X : SL2) (a b c : ℝ) : sl2TraceForm X (sl2Mk a b c) =
    2 * a * X.toLie.val 0 0 + b * X.toLie.val 1 0 + c * X.toLie.val 0 1 := by
  have ht := sl2_trace_zero X
  simp only [sl2TraceForm_apply, sl2Mk, sl2Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Trivial.toLie_mk, Matrix.of_apply]; linear_combination (-a) * ht

private theorem sl2TraceForm_h (X : SL2) : sl2TraceForm X sl2H = 2 * X.toLie.val 0 0 := by
  simpa [sl2H] using sl2TraceForm_mk X 1 0 0

private theorem sl2TraceForm_e (X : SL2) : sl2TraceForm X sl2E = X.toLie.val 1 0 := by
  simpa [sl2E] using sl2TraceForm_mk X 0 1 0

private theorem sl2TraceForm_f (X : SL2) : sl2TraceForm X sl2F = X.toLie.val 0 1 := by
  simpa [sl2F] using sl2TraceForm_mk X 0 0 1

private theorem sl2_expand (X : SL2) :
    ∑ i : Fin 3, sl2TraceForm X (sl2DualFrame i) • sl2Frame i = X := by
  rw [Fin.sum_univ_three]
  simp only [sl2Frame, sl2DualFrame, map_smul, smul_eq_mul, sl2TraceForm_h, sl2TraceForm_e,
    sl2TraceForm_f]
  apply Trivial.ext; apply Subtype.ext; ext i j; have ht := sl2_trace_zero X
  change ((1 / 2 : ℝ) * (2 * X.toLie.val 0 0)) * sl2H.toLie.val i j +
      X.toLie.val 0 1 * sl2E.toLie.val i j + X.toLie.val 1 0 * sl2F.toLie.val i j = X.toLie.val i j
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, sl2Mk, sl2Mat]; linarith

private theorem sl2TraceForm_ad_invariant (X Y Z : SL2) :
    sl2TraceForm ⁅X, Y⁆ Z = sl2TraceForm X ⁅Y, Z⁆ := by
  let A := X.toLie.val; let B := Y.toLie.val; let C := Z.toLie.val
  change Matrix.trace ((A * B - B * A) * C) = Matrix.trace (A * (B * C - C * B))
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc A B C, mul_assoc B A C,
    Matrix.trace_mul_comm B (A * C), mul_assoc A C B]

/-- Bi-invariant Lorentzian metric on `Trivial ℝ (sl (Fin 2) ℝ)` built via `ofDualFrame` with
metric tensor `g(X, Y) = tr(X Y)` and Levi-Civita connection `∇_X Y = (1 / 2) • ⁅X, Y⁆`. -/
noncomputable def sl2Metric : PseudoRiemannianMetric ℝ SL2 :=
  PseudoRiemannianMetric.ofDualFrame sl2TraceForm
    (fun X Y ↦ Matrix.trace_mul_comm X.toLie.val Y.toLie.val) sl2Frame sl2DualFrame sl2_expand

@[simp, grind =] theorem sl2Metric_g : sl2Metric.g = sl2TraceForm := (rfl)

/-- `(sl2Frame, sl2DualFrame)` is a dual frame for `sl2Metric`. -/
theorem sl2Metric_isDualFrame : sl2Metric.IsDualFrame sl2Frame sl2DualFrame := by
  refine PseudoRiemannianMetric.ofDualFrame_isDualFrame_of_ite _ _ _ _ _ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [sl2Frame, sl2DualFrame, map_smul, smul_eq_mul, sl2TraceForm_h, sl2TraceForm_e,
      sl2TraceForm_f, Fin.isValue] <;> simp [sl2H, sl2E, sl2F, sl2Mk, sl2Mat]

/-- Explicit Levi-Civita connection `∇_X Y = (1 / 2) • ⁅X, Y⁆` on `sl₂(ℝ)`. -/
@[simp, grind =] theorem sl2Metric_conn (X Y : SL2) :
    sl2Metric.conn X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ := by
  refine sl2Metric.ext_g_left fun Z ↦ cancel_two ?_
  rw [sl2Metric.two_mul_g_conn_eq_koszul, sl2Metric_g, koszulRHS_def]
  simp only [Trivial.lie_apply_eq_zero, add_zero, zero_add, sub_zero, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  have hc : sl2TraceForm ⁅X, Z⁆ Y = -sl2TraceForm ⁅Y, Z⁆ X := by
    rw [sl2TraceForm_ad_invariant X Z Y, show ⁅Z, Y⁆ = -⁅Y, Z⁆ from (lie_skew Z Y).symm,
      map_neg, sl2TraceForm_apply, sl2TraceForm_apply, Matrix.trace_mul_comm]
  rw [hc]; ring

/-- Curvature formula `R(X, Y) Z = -(1 / 4) • ⁅⁅X, Y⁆, Z⁆` on `sl₂(ℝ)`. -/
theorem sl2Metric_riemann (X Y Z : SL2) :
    sl2Metric.riemann X Y Z = (-(1 / 4 : ℝ)) • ⁅⁅X, Y⁆, Z⁆ := by
  rw [PseudoRiemannianMetric.riemann_def, sl2Metric_conn, sl2Metric_conn, sl2Metric_conn,
    sl2Metric_conn, sl2Metric_conn, lie_smul, lie_smul, leibniz_lie X Y Z]; module

private theorem sl2_bracket_he : ⁅sl2H, sl2E⁆ = (2 : ℝ) • sl2E := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (sl2H.toLie.val * sl2E.toLie.val - sl2E.toLie.val * sl2H.toLie.val) i j =
    (2 : ℝ) * sl2E.toLie.val i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2Mk, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private theorem sl2_bracket_hf : ⁅sl2H, sl2F⁆ = (-2 : ℝ) • sl2F := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (sl2H.toLie.val * sl2F.toLie.val - sl2F.toLie.val * sl2H.toLie.val) i j =
    (-2 : ℝ) * sl2F.toLie.val i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2F, sl2Mk, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private theorem sl2_bracket_ef : ⁅sl2E, sl2F⁆ = sl2H := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (sl2E.toLie.val * sl2F.toLie.val - sl2F.toLie.val * sl2E.toLie.val) i j =
    sl2H.toLie.val i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2F, sl2Mk, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-flatness witness: `sl2Metric.riemann sl2E sl2F sl2E ≠ 0` on `sl₂(ℝ)`. -/
theorem sl2Metric_riemann_ne_zero : sl2Metric.riemann sl2E sl2F sl2E ≠ 0 := by
  rw [sl2Metric_riemann, sl2_bracket_ef, sl2_bracket_he, smul_smul]; intro h
  have h01 := congrArg (fun X : SL2 ↦ X.toLie.val 0 1) h
  change (-(1 / 4 : ℝ) * 2) * (1 : ℝ) = 0 at h01; norm_num at h01

/-- Curvature-nonzero Ricci witness on `sl₂(ℝ)`: `Ric(h, h) = -2`. -/
theorem sl2Metric_ricci_h_h : sl2Metric.ricciOfFrame sl2Frame sl2DualFrame sl2H sl2H = -2 := by
  rw [PseudoRiemannianMetric.ricciOfFrame, Fin.sum_univ_three]
  simp only [sl2Metric_g, sl2Frame, sl2DualFrame, sl2Metric_riemann, lie_self, zero_lie, smul_zero,
    map_zero, LinearMap.zero_apply, zero_add]
  have heh : ⁅sl2E, sl2H⁆ = (-2 : ℝ) • sl2E := by
    rw [show ⁅sl2E, sl2H⁆ = -⁅sl2H, sl2E⁆ from (lie_skew _ _).symm, sl2_bracket_he, neg_smul]
  have hfh : ⁅sl2F, sl2H⁆ = (2 : ℝ) • sl2F := by
    rw [show ⁅sl2F, sl2H⁆ = -⁅sl2H, sl2F⁆ from (lie_skew _ _).symm, sl2_bracket_hf,
      neg_smul, neg_neg]
  rw [heh, hfh, smul_lie, smul_lie, heh, hfh, smul_smul, smul_smul, smul_smul, smul_smul,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, sl2TraceForm_f,
    sl2TraceForm_e, smul_eq_mul, smul_eq_mul]
  change (-(1 / 4 : ℝ) * -2 * -2) * 1 + (-(1 / 4 : ℝ) * 2 * 2) * 1 = -2; norm_num

/-- Scalar curvature witness: `sl2Metric` on `sl₂(ℝ)` has constant scalar curvature `-3`. -/
theorem sl2Metric_scalarCurv : sl2Metric.scalarCurvOfFrame sl2Frame sl2DualFrame = -3 := by
  have hric_ef : sl2Metric.ricciOfFrame sl2Frame sl2DualFrame sl2E sl2F = -1 := by
    rw [PseudoRiemannianMetric.ricciOfFrame, Fin.sum_univ_three]
    simp only [sl2Metric_g, sl2Frame, sl2DualFrame, sl2Metric_riemann, lie_self, zero_lie,
      smul_zero, map_zero, LinearMap.zero_apply, add_zero]
    rw [sl2_bracket_he, smul_lie, sl2_bracket_ef,
      show ⁅sl2F, sl2E⁆ = -sl2H by rw [(lie_skew sl2F sl2E).symm, sl2_bracket_ef],
      neg_lie, sl2_bracket_hf, smul_neg, smul_smul, smul_smul]
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
      sl2TraceForm_h, sl2TraceForm_e]
    simp only [sl2H, sl2F, sl2Mk, sl2Mat, Trivial.toLie_mk, Matrix.of_apply]; norm_num
  have hhh : sl2Metric.ricciOfFrame sl2Frame sl2DualFrame sl2H ((1 / 2 : ℝ) • sl2H) = -1 := by
    change sl2Metric.ricciOfFrameBilinear sl2Frame sl2DualFrame sl2H ((1 / 2 : ℝ) • sl2H) = -1
    rw [map_smul, PseudoRiemannianMetric.ricciOfFrameBilinear_apply, sl2Metric_ricci_h_h]; norm_num
  rw [PseudoRiemannianMetric.scalarCurvOfFrame, Fin.sum_univ_three]
  change sl2Metric.ricciOfFrame sl2Frame sl2DualFrame sl2H ((1 / 2 : ℝ) • sl2H) +
      sl2Metric.ricciOfFrame sl2Frame sl2DualFrame sl2E sl2F +
      sl2Metric.ricciOfFrame sl2Frame sl2DualFrame sl2F sl2E = -3
  rw [hhh, sl2Metric.ricciOfFrame_symm sl2Metric_isDualFrame sl2F sl2E, hric_ef]; norm_num
end SL2Witness

end LieRinehartAlgebra
