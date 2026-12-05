module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Int.MulPred
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Point-Blowup Intersection Extensions, Castelnuovo `(-1)`-Curves, and Contraction Termination

When a smooth algebraic surface is blown up at a smooth rational point, its Picard and
Néron–Severi lattice extends orthogonally to $N \times \mathbb{Z}$ by the exceptional class
$e_{\mathrm{exc}} = (0, 1)$, satisfying $\widetilde{B}(e_{\mathrm{exc}}, e_{\mathrm{exc}}) = -1$,
orthogonality to total transforms $\pi^*(x) = (x, 0)$, strict transforms $\mathrm{st}_m(x) =
(x, -m)$, and canonical discrepancy $\widetilde{\kappa}(\kappa) = (\kappa, 1)$. Conversely,
Castelnuovo's numerical `(-1)`-criterion $B(c, c) = -1 \land B(\kappa, c) = -1$ splits $(N, B,
\kappa)$ isometrically as the point blowup of $(c^\perp, B|_{c^\perp}, \kappa_c)$ with
$\kappa_c = \kappa - c$ and $B(\kappa_c, \kappa_c) = B(\kappa, \kappa) + 1$.

## Main declarations

* `LinearMap.BilinForm.pointBlowupForm`, `LinearMap.BilinForm.pointBlowupExceptional`,
  `LinearMap.BilinForm.pointBlowupTotalTransform`, `LinearMap.BilinForm.pointBlowupPushforward`,
  `LinearMap.BilinForm.pointBlowupStrictTransform`, `LinearMap.BilinForm.pointBlowupCanonical`,
  `LinearMap.BilinForm.IsMinusOneClass`, `LinearMap.BilinForm.blowdownProj`,
  `LinearMap.BilinForm.contractCanonical`, `LinearMap.BilinForm.bilinVirtualGenus`.
* `LinearMap.BilinForm.isSymm_pointBlowupForm_iff`,
  `LinearMap.BilinForm.nondegenerate_pointBlowupForm_iff`,
  `LinearMap.BilinForm.isMinusOneClass_pointBlowupExceptional`,
  `LinearMap.BilinForm.pointBlowupForm_pointBlowupCanonical_self`,
  `LinearMap.BilinForm.pointBlowupForm_strictTransform_adjunction`,
  `LinearMap.BilinForm.bilinVirtualGenus_pointBlowupStrictTransform`,
  `LinearMap.BilinForm.bilinVirtualGenus_pointBlowupStrictTransform_lt_of_two_le`,
  `LinearMap.BilinForm.bilinVirtualGenus_pointBlowupStrictTransform_lt_of_le_neg_one`.
* `LinearMap.BilinForm.blowdownProj_mem_orthogonal`, `LinearMap.BilinForm.blowdownProj_eq_self_iff`,
  `LinearMap.BilinForm.isCompl_orthogonal_span_of_apply_self_eq_neg_one`,
  `LinearMap.BilinForm.blowdownSplitEquiv`, `LinearMap.BilinForm.blowdownSplitIsometryEquiv`,
  `LinearMap.BilinForm.pointBlowupForm_restrict_orthogonal_eq`,
  `LinearMap.BilinForm.contractCanonical_self_apply`.
* `LinearMap.BilinForm.finrank_orthogonal_add_one_of_apply_self_eq_neg_one`,
  `LinearMap.BilinForm.contractCanonical_self_add_finrank_orthogonal`,
  `LinearMap.BilinForm.IsCastelnuovoStep`, `LinearMap.BilinForm.IsCastelnuovoChain`,
  `LinearMap.BilinForm.IsCastelnuovoChain.finrank_add`,
  `LinearMap.BilinForm.IsCastelnuovoChain.canonical_self_eq`,
  `LinearMap.BilinForm.IsCastelnuovoChain.add_one_le_finrank`,
  `LinearMap.BilinForm.IsCastelnuovoChain.le_finrank_sub_one`.
* `LinearMap.BilinForm.blownUpPlaneForm`, `LinearMap.BilinForm.blownUpPlaneCanonical`,
  `LinearMap.BilinForm.isMinusOneClass_blownUpPlane_exceptional`,
  `LinearMap.BilinForm.not_isMinusOneClass_blownUpPlane_line`,
  `LinearMap.BilinForm.not_isMinusOneClass_blownUpPlane_double_exceptional`,
  `LinearMap.BilinForm.exists_isCastelnuovoStep_and_not_blownUpPlane`.
-/

public section

namespace LinearMap.BilinForm

/-! ### Point-blowup bilinear forms, transforms, canonical discrepancy, and `(-1)`-classes -/

section BlowupVectors

/-- The **exceptional class** $e_{\mathrm{exc}} := (0, 1) \in N \times R$ of a point blowup. -/
def pointBlowupExceptional {R N : Type*} [Zero N] [One R] : N × R := (0, 1)

/-- Definitional unfolding of `pointBlowupExceptional` as `(0, 1)`. -/
theorem pointBlowupExceptional_def {R N : Type*} [Zero N] [One R] :
    (pointBlowupExceptional : N × R) = (0, 1) := by rfl

/-- The first component of `pointBlowupExceptional` is `0`. -/
@[simp, grind =] theorem pointBlowupExceptional_fst {R N : Type*} [Zero N] [One R] :
    (pointBlowupExceptional : N × R).1 = 0 := by rfl

/-- The second component of `pointBlowupExceptional` is `1`. -/
@[simp, grind =] theorem pointBlowupExceptional_snd {R N : Type*} [Zero N] [One R] :
    (pointBlowupExceptional : N × R).2 = 1 := by rfl

/-- The **strict transform** $\mathrm{st}_m(x) := (x, -m) \in N \times R$ of $x \in N$ with
multiplicity $m \in R$ at the blown-up point. -/
def pointBlowupStrictTransform {R N : Type*} [Neg R] (m : R) (x : N) : N × R := (x, -m)

/-- Definitional unfolding of `pointBlowupStrictTransform m x` as `(x, -m)`. -/
theorem pointBlowupStrictTransform_def {R N : Type*} [Neg R] (m : R) (x : N) :
    pointBlowupStrictTransform m x = (x, -m) := by rfl

/-- The first component of `pointBlowupStrictTransform m x` is `x`. -/
@[simp, grind =] theorem pointBlowupStrictTransform_fst {R N : Type*} [Neg R] (m : R) (x : N) :
    (pointBlowupStrictTransform m x).1 = x := by rfl

/-- The second component of `pointBlowupStrictTransform m x` is `-m`. -/
@[simp, grind =] theorem pointBlowupStrictTransform_snd {R N : Type*} [Neg R] (m : R) (x : N) :
    (pointBlowupStrictTransform m x).2 = -m := by rfl

/-- Additivity $\mathrm{st}_{m_1 + m_2}(x + y) = \mathrm{st}_{m_1}(x) + \mathrm{st}_{m_2}(y)$. -/
theorem pointBlowupStrictTransform_add {R N : Type*} [CommRing R] [AddCommGroup N]
    (m₁ m₂ : R) (x y : N) :
    pointBlowupStrictTransform (m₁ + m₂) (x + y) =
      pointBlowupStrictTransform m₁ x + pointBlowupStrictTransform m₂ y := by
  ext; · simp
  · simp; ring

/-- The **blown-up canonical class** $\widetilde{\kappa}(\kappa) := (\kappa, 1) \in N \times R$
associated to a canonical element $\kappa \in N$. -/
def pointBlowupCanonical {R N : Type*} [One R] (κ : N) : N × R := (κ, 1)

/-- Definitional unfolding of `pointBlowupCanonical κ` as `(κ, 1)`. -/
theorem pointBlowupCanonical_def {R N : Type*} [One R] (κ : N) :
    (pointBlowupCanonical κ : N × R) = (κ, 1) := by rfl

/-- The first component of `pointBlowupCanonical κ` is `κ`. -/
@[simp, grind =] theorem pointBlowupCanonical_fst {R N : Type*} [One R] (κ : N) :
    (pointBlowupCanonical κ : N × R).1 = κ := by rfl

/-- The second component of `pointBlowupCanonical κ` is `1`. -/
@[simp, grind =] theorem pointBlowupCanonical_snd {R N : Type*} [One R] (κ : N) :
    (pointBlowupCanonical κ : N × R).2 = (1 : R) := by rfl

end BlowupVectors

section BlowupDefs
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- The **point-blowup bilinear form** $\widetilde{B}$ on $N \times R$ associated to an
$R$-bilinear form $B$ on $N$, sending $((x_1, a_1), (x_2, a_2)) \mapsto B(x_1, x_2) - a_1 a_2$. -/
def pointBlowupForm (B : LinearMap.BilinForm R N) : LinearMap.BilinForm R (N × R) :=
  B.prod (-LinearMap.mul R R)

/-- Definitional unfolding of `B.pointBlowupForm` as `B.prod (-LinearMap.mul R R)`. -/
theorem pointBlowupForm_def (B : LinearMap.BilinForm R N) :
    B.pointBlowupForm = B.prod (-LinearMap.mul R R) := by rfl

/-- Evaluation formula $\widetilde{B}(p, q) = B(p_1, q_1) - p_2 q_2$ for `pointBlowupForm`. -/
@[simp, grind =] theorem pointBlowupForm_apply (B : LinearMap.BilinForm R N) (p q : N × R) :
    B.pointBlowupForm p q = B p.1 q.1 - p.2 * q.2 := by simp [pointBlowupForm, sub_eq_add_neg]

/-- The **total transform** (pullback) $\pi^* \colon N \to_{R} N \times R$ ($x \mapsto (x, 0)$). -/
def pointBlowupTotalTransform : N →ₗ[R] N × R := LinearMap.inl R N R

/-- Definitional unfolding of `pointBlowupTotalTransform` as `LinearMap.inl R N R`. -/
theorem pointBlowupTotalTransform_def :
    (pointBlowupTotalTransform : N →ₗ[R] N × R) = LinearMap.inl R N R := by rfl

/-- Evaluation of `pointBlowupTotalTransform` on `x` equals `(x, 0)`. -/
@[simp, grind =] theorem pointBlowupTotalTransform_apply (x : N) :
    (pointBlowupTotalTransform x : N × R) = (x, 0) := by rfl

/-- The **blowup pushforward** $\pi_* \colon N \times R \to_{R} N$ ($(x, a) \mapsto x$). -/
def pointBlowupPushforward : N × R →ₗ[R] N := LinearMap.fst R N R

/-- Definitional unfolding of `pointBlowupPushforward` as `LinearMap.fst R N R`. -/
theorem pointBlowupPushforward_def :
    (pointBlowupPushforward : N × R →ₗ[R] N) = LinearMap.fst R N R := by rfl

/-- Evaluation of `pointBlowupPushforward` on `p` returns its first component `p.1`. -/
@[simp, grind =] theorem pointBlowupPushforward_apply (p : N × R) :
    pointBlowupPushforward p = p.1 := by rfl

/-- The linear composition $\pi_* \circ \pi^*$ equals the identity map on $N$. -/
@[simp] theorem pointBlowupPushforward_comp_totalTransform :
    (pointBlowupPushforward : N × R →ₗ[R] N).comp pointBlowupTotalTransform =
      LinearMap.id := by rfl

/-- Pushing forward the total transform $\pi^*(x)$ recovers $x$. -/
theorem pointBlowupPushforward_totalTransform (x : N) :
    pointBlowupPushforward (pointBlowupTotalTransform x : N × R) = x := by rfl

/-- The blowup pushforward $\pi_*$ annihilates the exceptional class $e_{\mathrm{exc}}$. -/
theorem pointBlowupPushforward_exceptional :
    pointBlowupPushforward (pointBlowupExceptional : N × R) = 0 := by rfl

/-- Decomposition $p = \pi^*(p_1) + p_2 e_{\mathrm{exc}}$ of every $p \in N \times R$. -/
theorem pointBlowupTotalTransform_add_smul_exceptional (p : N × R) :
    pointBlowupTotalTransform p.1 + p.2 • (pointBlowupExceptional : N × R) = p := by ext <;> simp

/-- Expansion $\mathrm{st}_m(x) = \pi^*(x) - m \cdot e_{\mathrm{exc}}$ in $N \times R$. -/
theorem pointBlowupStrictTransform_eq_sub_smul (m : R) (x : N) :
    pointBlowupStrictTransform m x =
      pointBlowupTotalTransform x - m • pointBlowupExceptional := by
  ext <;> simp

/-- Multiplicity-zero strict transform $\mathrm{st}_0(x)$ coincides with the total transform
$\pi^*(x)$. -/
@[simp] theorem pointBlowupStrictTransform_zero (x : N) :
    pointBlowupStrictTransform (0 : R) x = pointBlowupTotalTransform x := by ext <;> simp

/-- Pushing forward the strict transform $\mathrm{st}_m(x)$ recovers $x$. -/
theorem pointBlowupPushforward_strictTransform (m : R) (x : N) :
    pointBlowupPushforward (pointBlowupStrictTransform m x) = x := by rfl

/-- Canonical discrepancy formula $\widetilde{\kappa}(\kappa) = \pi^*(\kappa) + e_{\mathrm{exc}}$.
-/
theorem pointBlowupCanonical_eq_add_exceptional (κ : N) :
    (pointBlowupCanonical κ : N × R) = pointBlowupTotalTransform κ + pointBlowupExceptional := by
  ext <;> simp

/-- Pushing forward the blown-up canonical class $\widetilde{\kappa}(\kappa)$ recovers $\kappa$. -/
theorem pointBlowupPushforward_canonical (κ : N) :
    pointBlowupPushforward (pointBlowupCanonical κ : N × R) = κ := by rfl

/-- An element $c \in N$ is a **Castelnuovo `(-1)`-class** with respect to $(B, \kappa)$ if
$B(c, c) = -1$ and $B(\kappa, c) = -1$. -/
def IsMinusOneClass (B : LinearMap.BilinForm R N) (κ c : N) : Prop := B c c = -1 ∧ B κ c = -1

/-- Definitional unfolding of `IsMinusOneClass`. -/
theorem isMinusOneClass_def (B : LinearMap.BilinForm R N) (κ c : N) :
    B.IsMinusOneClass κ c = (B c c = -1 ∧ B κ c = -1) := by rfl

/-- Characterization of a Castelnuovo `(-1)`-class as `B c c = -1 ∧ B κ c = -1`. -/
@[simp, grind =] theorem isMinusOneClass_iff {B : LinearMap.BilinForm R N} {κ c : N} :
    B.IsMinusOneClass κ c ↔ B c c = -1 ∧ B κ c = -1 := Iff.rfl

/-- The self-pairing of a Castelnuovo `(-1)`-class equals `-1`. -/
theorem IsMinusOneClass.apply_self {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) : B c c = -1 := hc.1

/-- The canonical pairing $B(\kappa, c)$ of a Castelnuovo `(-1)`-class equals `-1`. -/
theorem IsMinusOneClass.apply_canonical_left {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) : B κ c = -1 := hc.2

/-- For symmetric $B$, a Castelnuovo `(-1)`-class also satisfies $B(c, \kappa) = -1$. -/
theorem IsMinusOneClass.apply_canonical_right {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {κ c : N} (hc : B.IsMinusOneClass κ c) : B c κ = -1 := by rw [hB.eq, hc.apply_canonical_left]

/-- Every Castelnuovo `(-1)`-class has unit self-pairing in $R$. -/
theorem IsMinusOneClass.isUnit_apply_self {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) : IsUnit (B c c) := hc.apply_self ▸ isUnit_one.neg

/-- Over a nontrivial commutative ring, every Castelnuovo `(-1)`-class is nonzero. -/
theorem IsMinusOneClass.ne_zero [Nontrivial R] {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) : c ≠ 0 := by rintro rfl; have h := hc.apply_self; simp at h

/-- Over a nontrivial commutative ring, `0` is never a Castelnuovo `(-1)`-class. -/
theorem not_isMinusOneClass_zero [Nontrivial R] (B : LinearMap.BilinForm R N) (κ : N) :
    ¬ B.IsMinusOneClass κ 0 := fun hc ↦ hc.ne_zero rfl

/-- Transfer of `IsMinusOneClass` across `LinearMap.BilinForm.congr` along a linear equivalence. -/
theorem isMinusOneClass_congr {N' : Type*} [AddCommGroup N'] [Module R N']
    (e : N ≃ₗ[R] N') (B : LinearMap.BilinForm R N) (κ c : N) :
    (B.congr e).IsMinusOneClass (e κ) (e c) ↔ B.IsMinusOneClass κ c := by
  simp [isMinusOneClass_iff]

/-- Transfer of `IsMinusOneClass` across a bundled bilinear `IsometryEquiv`. -/
theorem isMinusOneClass_isometryEquiv {N' : Type*} [AddCommGroup N'] [Module R N']
    {B : LinearMap.BilinForm R N} {B' : LinearMap.BilinForm R N'}
    (e : B.IsometryEquiv B') (κ c : N) :
    B'.IsMinusOneClass (e κ) (e c) ↔ B.IsMinusOneClass κ c := by simp [isMinusOneClass_iff]

/-- Transfer of `IsMinusOneClass` along any bilinear `Isometry`. -/
theorem IsMinusOneClass.map_isometry {N' : Type*} [AddCommGroup N'] [Module R N']
    {B : LinearMap.BilinForm R N} {B' : LinearMap.BilinForm R N'}
    (f : B →bᵢ B') {κ c : N} (hc : B.IsMinusOneClass κ c) :
    B'.IsMinusOneClass (f κ) (f c) :=
  ⟨by rw [f.map_app, hc.apply_self], by rw [f.map_app, hc.apply_canonical_left]⟩

/-- The **blowdown projection** $\beta_c \colon N \to_{R} N$ along $c \in N$, defined by
$\beta_c(x) := x + B(x, c) c$. -/
def blowdownProj (B : LinearMap.BilinForm R N) (c : N) : N →ₗ[R] N :=
  LinearMap.id + (B.flip c).smulRight c

/-- Definitional unfolding of `B.blowdownProj c`. -/
theorem blowdownProj_def (B : LinearMap.BilinForm R N) (c : N) :
    B.blowdownProj c = LinearMap.id + (B.flip c).smulRight c := by rfl

/-- Evaluation formula `B.blowdownProj c x = x + B x c • c`. -/
@[simp, grind =] theorem blowdownProj_apply (B : LinearMap.BilinForm R N) (c x : N) :
    B.blowdownProj c x = x + B x c • c := by rfl

/-- Blowing down along `0` is the identity linear map on `N`. -/
@[simp] theorem blowdownProj_zero (B : LinearMap.BilinForm R N) :
    B.blowdownProj 0 = LinearMap.id := by ext x; simp

/-- The **contracted canonical class** $\kappa_c := \beta_c(\kappa) = \kappa + B(\kappa, c) c$
obtained by blowing down $c \in N$. -/
def contractCanonical (B : LinearMap.BilinForm R N) (κ c : N) : N := B.blowdownProj c κ

/-- Definitional unfolding of `B.contractCanonical κ c` as `B.blowdownProj c κ`. -/
theorem contractCanonical_def (B : LinearMap.BilinForm R N) (κ c : N) :
    B.contractCanonical κ c = B.blowdownProj c κ := by rfl

/-- Evaluation formula `B.contractCanonical κ c = κ + B κ c • c`. -/
@[simp, grind =] theorem contractCanonical_apply (B : LinearMap.BilinForm R N) (κ c : N) :
    B.contractCanonical κ c = κ + B κ c • c := by rfl

/-- When $B(\kappa, c) = -1$, the contracted canonical class equals $\kappa - c$. -/
theorem contractCanonical_eq_sub_of_apply_eq_neg_one {B : LinearMap.BilinForm R N} {κ c : N}
    (hκc : B κ c = -1) : B.contractCanonical κ c = κ - c := by
  rw [contractCanonical_apply, hκc, neg_one_smul, sub_eq_add_neg]

/-- For a Castelnuovo `(-1)`-class $c$, $\kappa_c = \kappa - c$. -/
theorem IsMinusOneClass.contractCanonical_eq_sub {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) : B.contractCanonical κ c = κ - c :=
  contractCanonical_eq_sub_of_apply_eq_neg_one hc.apply_canonical_left

end BlowupDefs

section VirtualGenusDef
variable {N : Type*} [AddCommGroup N]

/-- The **virtual arithmetic genus** $p_a(B, \kappa, x) := 1 + \lfloor (B(x, x) + B(x, \kappa)) / 2
\rfloor$ of $x \in N$ with respect to a $\mathbb{Z}$-bilinear form $B$ and $\kappa \in N$. -/
def bilinVirtualGenus (B : LinearMap.BilinForm ℤ N) (κ x : N) : ℤ := 1 + (B x x + B x κ) / 2

/-- Definitional unfolding of `B.bilinVirtualGenus κ x`. -/
theorem bilinVirtualGenus_def (B : LinearMap.BilinForm ℤ N) (κ x : N) :
    B.bilinVirtualGenus κ x = 1 + (B x x + B x κ) / 2 := by rfl

/-- The zero class has virtual arithmetic genus `1`. -/
@[simp] theorem bilinVirtualGenus_zero (B : LinearMap.BilinForm ℤ N) (κ : N) :
    B.bilinVirtualGenus κ 0 = 1 := by simp [bilinVirtualGenus]

/-- For symmetric $B$ over $\mathbb{Z}$, every Castelnuovo `(-1)`-class $c$ has virtual arithmetic
genus $p_a(B, \kappa, c) = 0$ (matching $c \cong \mathbb{P}^1$). -/
theorem IsMinusOneClass.bilinVirtualGenus_eq_zero {B : LinearMap.BilinForm ℤ N} (hB : B.IsSymm)
    {κ c : N} (hc : B.IsMinusOneClass κ c) : B.bilinVirtualGenus κ c = 0 := by
  rw [bilinVirtualGenus_def, hc.apply_self, hc.apply_canonical_right hB]; norm_num

end VirtualGenusDef

/-! ### Symmetry, nondegeneracy, strict-transform adjunction, and virtual genus drop -/

section BlowupProperties
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

private theorem isSymm_neg_mul :
    LinearMap.BilinForm.IsSymm (-LinearMap.mul R R : LinearMap.BilinForm R R) :=
  ⟨fun a b ↦ by simp [mul_comm]⟩

private theorem nondegenerate_neg_mul :
    LinearMap.BilinForm.Nondegenerate (-LinearMap.mul R R : LinearMap.BilinForm R R) :=
  ⟨fun a ha ↦ by simpa using ha 1, fun a ha ↦ by simpa using ha 1⟩

/-- The point-blowup bilinear form $\widetilde{B}$ is symmetric if and only if $B$ is symmetric. -/
@[simp, grind =] theorem isSymm_pointBlowupForm_iff {B : LinearMap.BilinForm R N} :
    B.pointBlowupForm.IsSymm ↔ B.IsSymm := by
  rw [pointBlowupForm_def, isSymm_prod_iff]; exact and_iff_left isSymm_neg_mul

/-- Forward implication from `B.IsSymm` to `B.pointBlowupForm.IsSymm`. -/
theorem IsSymm.pointBlowupForm {B : LinearMap.BilinForm R N} (hB : B.IsSymm) :
    B.pointBlowupForm.IsSymm := isSymm_pointBlowupForm_iff.mpr hB

/-- The point-blowup bilinear form $\widetilde{B}$ is left-separating iff $B$ is. -/
@[simp] theorem separatingLeft_pointBlowupForm_iff {B : LinearMap.BilinForm R N} :
    B.pointBlowupForm.SeparatingLeft ↔ B.SeparatingLeft := by
  rw [pointBlowupForm_def, separatingLeft_prod_iff]; exact and_iff_left nondegenerate_neg_mul.1

/-- The point-blowup bilinear form $\widetilde{B}$ is right-separating iff $B$ is. -/
@[simp] theorem separatingRight_pointBlowupForm_iff {B : LinearMap.BilinForm R N} :
    B.pointBlowupForm.SeparatingRight ↔ B.SeparatingRight := by
  rw [pointBlowupForm_def, separatingRight_prod_iff]; exact and_iff_left nondegenerate_neg_mul.2

/-- The point-blowup bilinear form $\widetilde{B}$ is nondegenerate if and only if $B$ is
nondegenerate. -/
@[simp, grind =] theorem nondegenerate_pointBlowupForm_iff {B : LinearMap.BilinForm R N} :
    B.pointBlowupForm.Nondegenerate ↔ B.Nondegenerate := by
  rw [pointBlowupForm_def, nondegenerate_prod_iff]; exact and_iff_left nondegenerate_neg_mul

/-- The total transform $\pi^* \colon N \to N \times R$ preserves all pairings:
$\widetilde{B}(\pi^*(x), \pi^*(y)) = B(x, y)$. -/
@[grind =] theorem pointBlowupForm_totalTransform_totalTransform
    (B : LinearMap.BilinForm R N) (x y : N) :
    B.pointBlowupForm (pointBlowupTotalTransform x) (pointBlowupTotalTransform y) = B x y := by simp

/-- Bundled isometric embedding $\pi^* \colon (N, B) \to (N \times R, \widetilde{B})$ given by the
total transform. -/
def pointBlowupTotalTransformIsometry (B : LinearMap.BilinForm R N) :
    B →bᵢ B.pointBlowupForm where
  toLinearMap := pointBlowupTotalTransform
  map_app' x y := B.pointBlowupForm_totalTransform_totalTransform x y

/-- Definitional unfolding of the underlying linear map of `pointBlowupTotalTransformIsometry`. -/
theorem pointBlowupTotalTransformIsometry_def (B : LinearMap.BilinForm R N) :
    (B.pointBlowupTotalTransformIsometry : N →ₗ[R] N × R) = pointBlowupTotalTransform := by rfl

/-- Evaluation of `pointBlowupTotalTransformIsometry` on `x` equals `pointBlowupTotalTransform x`.
-/
@[simp] theorem pointBlowupTotalTransformIsometry_apply (B : LinearMap.BilinForm R N) (x : N) :
    B.pointBlowupTotalTransformIsometry x = pointBlowupTotalTransform x := by rfl

/-- Every total transform $\pi^*(x)$ is orthogonal on the right to $e_{\mathrm{exc}} = (0, 1)$. -/
@[grind =] theorem pointBlowupForm_totalTransform_exceptional
    (B : LinearMap.BilinForm R N) (x : N) :
    B.pointBlowupForm (pointBlowupTotalTransform x) pointBlowupExceptional = 0 := by simp

/-- Every total transform $\pi^*(x)$ is orthogonal on the left to $e_{\mathrm{exc}} = (0, 1)$. -/
@[grind =] theorem pointBlowupForm_exceptional_totalTransform
    (B : LinearMap.BilinForm R N) (x : N) :
    B.pointBlowupForm pointBlowupExceptional (pointBlowupTotalTransform x) = 0 := by simp

/-- The exceptional class $e_{\mathrm{exc}} = (0, 1)$ has self-intersection $-1$. -/
@[grind =] theorem pointBlowupForm_exceptional_self (B : LinearMap.BilinForm R N) :
    B.pointBlowupForm pointBlowupExceptional pointBlowupExceptional = -1 := by simp

/-- Pairing of $\widetilde{\kappa}(\kappa)$ with $e_{\mathrm{exc}}$ equals $-1$. -/
@[grind =] theorem pointBlowupForm_pointBlowupCanonical_exceptional
    (B : LinearMap.BilinForm R N) (κ : N) :
    B.pointBlowupForm (pointBlowupCanonical κ) pointBlowupExceptional = -1 := by simp

/-- Left pairing of $e_{\mathrm{exc}}$ with $\widetilde{\kappa}(\kappa)$ equals $-1$. -/
@[grind =] theorem pointBlowupForm_exceptional_pointBlowupCanonical
    (B : LinearMap.BilinForm R N) (κ : N) :
    B.pointBlowupForm pointBlowupExceptional (pointBlowupCanonical κ) = -1 := by simp

/-- The exceptional class $e_{\mathrm{exc}} = (0, 1)$ is unconditionally a Castelnuovo `(-1)`-class
with respect to $(\widetilde{B}, \widetilde{\kappa}(\kappa))$. -/
theorem isMinusOneClass_pointBlowupExceptional (B : LinearMap.BilinForm R N) (κ : N) :
    B.pointBlowupForm.IsMinusOneClass (pointBlowupCanonical κ) pointBlowupExceptional :=
  ⟨B.pointBlowupForm_exceptional_self, B.pointBlowupForm_pointBlowupCanonical_exceptional κ⟩

/-- Pairing of two strict transforms:
$\widetilde{B}(\mathrm{st}_{m_1}(x), \mathrm{st}_{m_2}(y)) = B(x, y) - m_1 m_2$. -/
@[grind =] theorem pointBlowupForm_strictTransform_strictTransform
    (B : LinearMap.BilinForm R N) (m₁ m₂ : R) (x y : N) :
    B.pointBlowupForm (pointBlowupStrictTransform m₁ x) (pointBlowupStrictTransform m₂ y) =
      B x y - m₁ * m₂ := by simp

/-- Pairing of $\mathrm{st}_m(x)$ with $e_{\mathrm{exc}}$ recovers the multiplicity $m$. -/
@[grind =] theorem pointBlowupForm_strictTransform_exceptional
    (B : LinearMap.BilinForm R N) (m : R) (x : N) :
    B.pointBlowupForm (pointBlowupStrictTransform m x) pointBlowupExceptional = m := by simp

/-- Left pairing of $e_{\mathrm{exc}}$ with $\mathrm{st}_m(x)$ equals $m$. -/
@[grind =] theorem pointBlowupForm_exceptional_strictTransform
    (B : LinearMap.BilinForm R N) (m : R) (x : N) :
    B.pointBlowupForm pointBlowupExceptional (pointBlowupStrictTransform m x) = m := by simp

/-- Pairing of $\mathrm{st}_m(x)$ with $\widetilde{\kappa}(\kappa)$ equals $B(x, \kappa) + m$. -/
@[grind =] theorem pointBlowupForm_strictTransform_pointBlowupCanonical
    (B : LinearMap.BilinForm R N) (m : R) (x κ : N) :
    B.pointBlowupForm (pointBlowupStrictTransform m x) (pointBlowupCanonical κ) = B x κ + m := by
  simp [sub_neg_eq_add]

/-- Pairing of $\widetilde{\kappa}(\kappa)$ with $\mathrm{st}_m(x)$ equals $B(\kappa, x) + m$. -/
@[grind =] theorem pointBlowupForm_pointBlowupCanonical_strictTransform
    (B : LinearMap.BilinForm R N) (m : R) (κ x : N) :
    B.pointBlowupForm (pointBlowupCanonical κ) (pointBlowupStrictTransform m x) = B κ x + m := by
  simp [sub_neg_eq_add]

/-- A Castelnuovo `(-1)`-class $c \in N$ missing the blown-up point ($m = 0$) lifts via
$\pi^*(c) = \mathrm{st}_0(c)$ to a Castelnuovo `(-1)`-class on $N \times R$. -/
theorem IsMinusOneClass.pointBlowupTotalTransform {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) :
    B.pointBlowupForm.IsMinusOneClass (pointBlowupCanonical κ) (pointBlowupTotalTransform c) := by
  rw [isMinusOneClass_iff]; simp [hc.apply_self, hc.apply_canonical_left]

/-- **Canonical self-intersection drop under a point blowup**:
$\widetilde{B}(\widetilde{\kappa}(\kappa), \widetilde{\kappa}(\kappa)) = B(\kappa, \kappa) - 1$. -/
@[grind =] theorem pointBlowupForm_pointBlowupCanonical_self
    (B : LinearMap.BilinForm R N) (κ : N) :
    B.pointBlowupForm (pointBlowupCanonical κ) (pointBlowupCanonical κ) = B κ κ - 1 := by simp

/-- **Noether sum conservation under a point blowup**: for any $r \in R$,
$\widetilde{B}(\widetilde{\kappa}(\kappa), \widetilde{\kappa}(\kappa)) + (r + 1) =
B(\kappa, \kappa) + r$. -/
theorem pointBlowupForm_pointBlowupCanonical_add_add_one (B : LinearMap.BilinForm R N) (κ : N)
    (r : R) :
    B.pointBlowupForm (pointBlowupCanonical κ) (pointBlowupCanonical κ) + (r + 1) =
      B κ κ + r := by
  rw [pointBlowupForm_pointBlowupCanonical_self]; ring

/-- **Strict-transform adjunction drop**: for every $x \in N$ and multiplicity $m \in R$,
$\widetilde{B}(\mathrm{st}_m(x), \mathrm{st}_m(x)) +
\widetilde{B}(\mathrm{st}_m(x), \widetilde{\kappa}(\kappa)) = (B(x, x) + B(x, \kappa)) - m(m - 1)$.
-/
theorem pointBlowupForm_strictTransform_adjunction (B : LinearMap.BilinForm R N) (κ x : N)
    (m : R) :
    B.pointBlowupForm (pointBlowupStrictTransform m x) (pointBlowupStrictTransform m x) +
        B.pointBlowupForm (pointBlowupStrictTransform m x) (pointBlowupCanonical κ) =
      (B x x + B x κ) - m * (m - 1) := by
  rw [pointBlowupForm_strictTransform_strictTransform,
    pointBlowupForm_strictTransform_pointBlowupCanonical]
  ring

end BlowupProperties

section VirtualGenusDrop
variable {N : Type*} [AddCommGroup N]

/-- **Exact virtual arithmetic genus drop under a point blowup**: over $\mathbb{Z}$, for every
$x \in N$ and multiplicity $m \in \mathbb{Z}$,
$p_a(\widetilde{B}, \widetilde{\kappa}(\kappa), \mathrm{st}_m(x)) =
p_a(B, \kappa, x) - m(m - 1) / 2$. -/
theorem bilinVirtualGenus_pointBlowupStrictTransform (B : LinearMap.BilinForm ℤ N) (κ x : N)
    (m : ℤ) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupStrictTransform m x) =
      B.bilinVirtualGenus κ x - m * (m - 1) / 2 := by
  rw [bilinVirtualGenus_def, bilinVirtualGenus_def,
    B.pointBlowupForm_strictTransform_adjunction κ x m]
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) := Int.two_mul_mul_sub_one_ediv_two m
  omega

/-- Smooth passage missing the blown-up point ($m = 0$) preserves the virtual arithmetic genus. -/
theorem bilinVirtualGenus_pointBlowupStrictTransform_zero (B : LinearMap.BilinForm ℤ N)
    (κ x : N) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupStrictTransform 0 x) =
      B.bilinVirtualGenus κ x := by
  rw [B.bilinVirtualGenus_pointBlowupStrictTransform κ x 0]; norm_num

/-- Total transform $\pi^*(x)$ preserves the virtual arithmetic genus under a point blowup. -/
theorem bilinVirtualGenus_pointBlowupTotalTransform (B : LinearMap.BilinForm ℤ N)
    (κ x : N) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupTotalTransform x) =
      B.bilinVirtualGenus κ x := by
  rw [← pointBlowupStrictTransform_zero, B.bilinVirtualGenus_pointBlowupStrictTransform_zero]

/-- Smooth passage through the blown-up point ($m = 1$) preserves the virtual arithmetic genus. -/
@[simp] theorem bilinVirtualGenus_pointBlowupStrictTransform_one (B : LinearMap.BilinForm ℤ N)
    (κ x : N) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupStrictTransform 1 x) =
      B.bilinVirtualGenus κ x := by
  rw [B.bilinVirtualGenus_pointBlowupStrictTransform κ x 1]; norm_num

/-- Non-increase of virtual arithmetic genus for arbitrary integral multiplicity $m \in \mathbb{Z}$:
$p_a(\widetilde{B}, \widetilde{\kappa}(\kappa), \mathrm{st}_m(x)) \le p_a(B, \kappa, x)$. -/
theorem bilinVirtualGenus_pointBlowupStrictTransform_le (B : LinearMap.BilinForm ℤ N) (κ x : N)
    (m : ℤ) :
    B.pointBlowupForm.bilinVirtualGenus
        (pointBlowupCanonical κ) (pointBlowupStrictTransform m x) ≤
      B.bilinVirtualGenus κ x := by
  rw [B.bilinVirtualGenus_pointBlowupStrictTransform κ x m]
  have hnonneg : 0 ≤ m * (m - 1) := Int.zero_le_mul_sub_one m
  omega

/-- Characterization of virtual arithmetic genus preservation: equality holds iff $m = 0$ or
$m = 1$. -/
theorem bilinVirtualGenus_pointBlowupStrictTransform_eq_iff (B : LinearMap.BilinForm ℤ N)
    (κ x : N) (m : ℤ) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupStrictTransform m x) =
      B.bilinVirtualGenus κ x ↔ m = 0 ∨ m = 1 := by
  rw [B.bilinVirtualGenus_pointBlowupStrictTransform κ x m]
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) := Int.two_mul_mul_sub_one_ediv_two m
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩
  rcases mul_eq_zero.mp (by omega : m * (m - 1) = 0) with rfl | hm1
  · exact Or.inl rfl
  · exact Or.inr (sub_eq_zero.mp hm1)

/-- **Strict virtual genus drop for singular multiplicity $m \ge 2$**: when $2 \le m$,
$p_a(\widetilde{B}, \widetilde{\kappa}(\kappa), \mathrm{st}_m(x)) < p_a(B, \kappa, x)$. -/
theorem bilinVirtualGenus_pointBlowupStrictTransform_lt_of_two_le (B : LinearMap.BilinForm ℤ N)
    (κ x : N) {m : ℤ} (hm : 2 ≤ m) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupStrictTransform m x) <
      B.bilinVirtualGenus κ x := by
  rw [B.bilinVirtualGenus_pointBlowupStrictTransform κ x m]
  have hge : 2 ≤ m * (m - 1) := by nlinarith
  omega

/-- **Strict virtual genus drop for negative multiplicity $m \le -1$**: when $m \le -1$,
$p_a(\widetilde{B}, \widetilde{\kappa}(\kappa), \mathrm{st}_m(x)) < p_a(B, \kappa, x)$. -/
theorem bilinVirtualGenus_pointBlowupStrictTransform_lt_of_le_neg_one
    (B : LinearMap.BilinForm ℤ N) (κ x : N) {m : ℤ} (hm : m ≤ -1) :
    B.pointBlowupForm.bilinVirtualGenus (pointBlowupCanonical κ) (pointBlowupStrictTransform m x) <
      B.bilinVirtualGenus κ x := by
  rw [B.bilinVirtualGenus_pointBlowupStrictTransform κ x m]
  have hge : 2 ≤ m * (m - 1) := by nlinarith
  omega

end VirtualGenusDrop

/-! ### Castelnuovo blowdown splitting and inverse isometric equivalence -/

section CastelnuovoSplitting
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- Membership criterion for the orthogonal complement $c^\perp = B.\mathrm{orthogonal}(R \cdot c)$
when $B$ is symmetric: $z \in c^\perp \iff B(z, c) = 0$. -/
theorem mem_orthogonal_span_singleton_iff_right {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c z : N} : z ∈ B.orthogonal (R ∙ c) ↔ B z c = 0 := by
  rw [mem_orthogonal_iff]
  refine ⟨fun hz ↦ ?_, fun hzc y hy ↦ ?_⟩
  · rw [hB.eq]; exact hz c (Submodule.mem_span_singleton_self c)
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [hB.eq c z, hzc]

/-- If $B(c, c) = -1$, the blowdown projection $\beta_c$ annihilates $c$: $\beta_c(c) = 0$. -/
theorem blowdownProj_self {B : LinearMap.BilinForm R N} {c : N} (hc : B c c = -1) :
    B.blowdownProj c c = 0 := by rw [blowdownProj_apply, hc, neg_one_smul, add_neg_cancel]

/-- If $B(c, c) = -1$, $\beta_c$ annihilates every scalar multiple of $c$. -/
theorem blowdownProj_smul_self {B : LinearMap.BilinForm R N} {c : N} (hc : B c c = -1) (a : R) :
    B.blowdownProj c (a • c) = 0 := by rw [map_smul, B.blowdownProj_self hc, smul_zero]

/-- If $B(c, c) = -1$, pairing $\beta_c(x)$ on the right with $c$ vanishes. -/
theorem apply_blowdownProj_self_right {B : LinearMap.BilinForm R N} {c : N} (hc : B c c = -1)
    (x : N) : B (B.blowdownProj c x) c = 0 := by
  rw [blowdownProj_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hc, mul_neg_one, add_neg_cancel]

/-- If $B(c, c) = -1$, the blowdown projection $\beta_c$ is idempotent:
$\beta_c(\beta_c(x)) = \beta_c(x)$. -/
theorem blowdownProj_idem {B : LinearMap.BilinForm R N} {c : N} (hc : B c c = -1) (x : N) :
    B.blowdownProj c (B.blowdownProj c x) = B.blowdownProj c x := by
  rw [blowdownProj_apply, B.apply_blowdownProj_self_right hc x, zero_smul, add_zero]

/-- Endomorphism idempotence $\beta_c \circ \beta_c = \beta_c$ when $B(c, c) = -1$. -/
theorem blowdownProj_comp_self {B : LinearMap.BilinForm R N} {c : N} (hc : B c c = -1) :
    (B.blowdownProj c).comp (B.blowdownProj c) = B.blowdownProj c := by
  ext x; exact B.blowdownProj_idem hc x

/-- For symmetric $B$ and $B(c, c) = -1$, every value $\beta_c(x)$ lies in the orthogonal
complement $c^\perp = B.\mathrm{orthogonal}(R \cdot c)$. -/
theorem blowdownProj_mem_orthogonal {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) (x : N) : B.blowdownProj c x ∈ B.orthogonal (R ∙ c) :=
  (mem_orthogonal_span_singleton_iff_right hB).mpr (B.apply_blowdownProj_self_right hc x)

/-- Fixed-point characterization of $\beta_c$: for symmetric $B$ and $B(c, c) = -1$,
$\beta_c(z) = z \iff z \in c^\perp$. -/
theorem blowdownProj_eq_self_iff {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) {z : N} : B.blowdownProj c z = z ↔ z ∈ B.orthogonal (R ∙ c) := by
  refine ⟨fun hz ↦ hz ▸ B.blowdownProj_mem_orthogonal hB hc z, fun hz ↦ ?_⟩
  rw [blowdownProj_apply, (mem_orthogonal_span_singleton_iff_right hB).mp hz, zero_smul, add_zero]

/-- Orthogonal decomposition identity $x = \beta_c(x) + (-B(x, c)) \cdot c$. -/
theorem blowdownProj_sub_smul (B : LinearMap.BilinForm R N) (c x : N) :
    B.blowdownProj c x + (-B x c) • c = x := by
  rw [blowdownProj_apply, neg_smul, add_neg_cancel_right]

/-- Whenever $B(c, c) = -1$, the orthogonal complement $c^\perp = B.\mathrm{orthogonal}(R \cdot c)$
and the line $R \cdot c$ are complementary submodules ($N = c^\perp \oplus R c$). -/
theorem isCompl_orthogonal_span_of_apply_self_eq_neg_one {B : LinearMap.BilinForm R N} {c : N}
    (hc : B c c = -1) : IsCompl (B.orthogonal (R ∙ c)) (R ∙ c) :=
  (B.isCompl_span_singleton_orthogonal_of_isUnit c (hc ▸ isUnit_one.neg)).symm

/-- For any Castelnuovo `(-1)`-class $c$, $c^\perp$ and $R \cdot c$ are complementary submodules. -/
theorem IsMinusOneClass.isCompl_orthogonal_span {B : LinearMap.BilinForm R N} {κ c : N}
    (hc : B.IsMinusOneClass κ c) : IsCompl (B.orthogonal (R ∙ c)) (R ∙ c) :=
  isCompl_orthogonal_span_of_apply_self_eq_neg_one hc.apply_self

/-- **Castelnuovo blowdown splitting equivalence** $\Phi_c \colon c^\perp \times R \simeq_{R} N$
for symmetric $B$ and $B(c, c) = -1$, sending $(z, a) \mapsto z + a c$ with explicit inverse
$x \mapsto (\beta_c(x), -B(x, c))$. -/
def blowdownSplitEquiv {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) : (B.orthogonal (R ∙ c) × R) ≃ₗ[R] N where
  toFun p := p.1.1 + p.2 • c
  map_add' p q := by simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, add_smul]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, SetLike.val_smul, Prod.smul_snd, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add]
  invFun x := (⟨B.blowdownProj c x, B.blowdownProj_mem_orthogonal hB hc x⟩, -B x c)
  left_inv p := by
    have hp1 : B p.1.1 c = 0 := (mem_orthogonal_span_singleton_iff_right hB).mp p.1.2
    ext <;> simp [blowdownProj_apply, hp1, hc]
  right_inv x := B.blowdownProj_sub_smul c x

/-- Evaluation of `blowdownSplitEquiv` on `(z, a)` equals `z + a • c`. -/
@[simp, grind =] theorem blowdownSplitEquiv_apply {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c : N} (hc : B c c = -1) (p : B.orthogonal (R ∙ c) × R) :
    B.blowdownSplitEquiv hB hc p = p.1.1 + p.2 • c := by rfl

/-- Evaluation of `(blowdownSplitEquiv hB hc).symm` on `x` equals `(⟨β_c(x), _⟩, -B x c)`. -/
@[simp, grind =] theorem blowdownSplitEquiv_symm_apply {B : LinearMap.BilinForm R N}
    (hB : B.IsSymm) {c : N} (hc : B c c = -1) (x : N) :
    (B.blowdownSplitEquiv hB hc).symm x =
      (⟨B.blowdownProj c x, B.blowdownProj_mem_orthogonal hB hc x⟩, -B x c) := by rfl

/-- First component of $\Phi_c^{-1}(x)$ equals $\beta_c(x)$. -/
theorem blowdownSplitEquiv_symm_apply_fst_coe {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c : N} (hc : B c c = -1) (x : N) :
    (((B.blowdownSplitEquiv hB hc).symm x).1 : N) = B.blowdownProj c x := by rfl

/-- Second component of $\Phi_c^{-1}(x)$ equals $-B(x, c)$. -/
theorem blowdownSplitEquiv_symm_apply_snd {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c : N} (hc : B c c = -1) (x : N) :
    ((B.blowdownSplitEquiv hB hc).symm x).2 = -B x c := by rfl

/-- **Castelnuovo blowdown isometric identity**: under $\Phi_c(z, a) = z + a c$, the point-blowup
form $\widetilde{B|_{c^\perp}}$ on $c^\perp \times R$ matches $B$ on $N$:
$\widetilde{B|_{c^\perp}}(p, q) = B(\Phi_c(p), \Phi_c(q))$. -/
theorem pointBlowupForm_restrict_orthogonal_eq {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c : N} (hc : B c c = -1) (p q : B.orthogonal (R ∙ c) × R) :
    (B.restrict (B.orthogonal (R ∙ c))).pointBlowupForm p q =
      B (B.blowdownSplitEquiv hB hc p) (B.blowdownSplitEquiv hB hc q) := by
  have hp : B p.1.1 c = 0 := (mem_orthogonal_span_singleton_iff_right hB).mp p.1.2
  have hq : B c q.1.1 = 0 := hB.eq c q.1.1 ▸ (mem_orthogonal_span_singleton_iff_right hB).mp q.1.2
  simp only [pointBlowupForm_apply, restrict_apply, LinearMap.domRestrict_apply,
    blowdownSplitEquiv_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hp, hq, hc]
  ring

/-- Bundled **Castelnuovo blowdown isometry equivalence**
$(c^\perp \times R, \widetilde{B|_{c^\perp}}) \simeq_{b_i} (N, B)$ for symmetric $B$ and
$B(c, c) = -1$. -/
def blowdownSplitIsometryEquiv {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) :
    (B.restrict (B.orthogonal (R ∙ c))).pointBlowupForm.IsometryEquiv B where
  toLinearEquiv := B.blowdownSplitEquiv hB hc
  map_app' p q := (B.pointBlowupForm_restrict_orthogonal_eq hB hc p q).symm

/-- Definitional unfolding of the underlying linear equivalence of `blowdownSplitIsometryEquiv`. -/
theorem blowdownSplitIsometryEquiv_def {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) :
    (B.blowdownSplitIsometryEquiv hB hc).toLinearEquiv = B.blowdownSplitEquiv hB hc := by rfl

/-- Evaluation of `blowdownSplitIsometryEquiv` on `(z, a)` equals `z + a • c`. -/
@[simp] theorem blowdownSplitIsometryEquiv_apply {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c : N} (hc : B c c = -1) (p : B.orthogonal (R ∙ c) × R) :
    B.blowdownSplitIsometryEquiv hB hc p = p.1.1 + p.2 • c := by rfl

/-- Evaluation of `(blowdownSplitIsometryEquiv hB hc).symm` on `x` equals
`(⟨β_c(x), _⟩, -B x c)`. -/
@[simp] theorem blowdownSplitIsometryEquiv_symm_apply {B : LinearMap.BilinForm R N}
    (hB : B.IsSymm) {c : N} (hc : B c c = -1) (x : N) :
    (B.blowdownSplitIsometryEquiv hB hc).symm x =
      (⟨B.blowdownProj c x, B.blowdownProj_mem_orthogonal hB hc x⟩, -B x c) := by rfl

/-- The blowdown splitting $\Phi_c$ sends $e_{\mathrm{exc}} = (0, 1)$ to $c$. -/
@[grind =] theorem blowdownSplitEquiv_exceptional {B : LinearMap.BilinForm R N}
    (hB : B.IsSymm) {c : N} (hc : B c c = -1) :
    B.blowdownSplitEquiv hB hc pointBlowupExceptional = c := by simp

/-- The inverse blowdown splitting $\Phi_c^{-1}$ sends $c$ to $e_{\mathrm{exc}} = (0, 1)$. -/
theorem blowdownSplitEquiv_symm_self {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) :
    (B.blowdownSplitEquiv hB hc).symm c = pointBlowupExceptional := by
  apply (B.blowdownSplitEquiv hB hc).injective
  rw [LinearEquiv.apply_symm_apply, blowdownSplitEquiv_exceptional]

/-- The blowdown splitting $\Phi_c$ sends $\pi^*(z) = (z, 0)$ ($z \in c^\perp$) to $z \in N$. -/
theorem blowdownSplitEquiv_totalTransform {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {c : N} (hc : B c c = -1) (z : B.orthogonal (R ∙ c)) :
    B.blowdownSplitEquiv hB hc (pointBlowupTotalTransform z) = z.1 := by simp

/-- For symmetric $B$ and $B(c, c) = -1$, the contracted canonical class $\beta_c(\kappa)$ lies in
$c^\perp = B.\mathrm{orthogonal}(R \cdot c)$. -/
theorem contractCanonical_mem_orthogonal {B : LinearMap.BilinForm R N} (hB : B.IsSymm) (κ : N)
    {c : N} (hc : B c c = -1) : B.contractCanonical κ c ∈ B.orthogonal (R ∙ c) :=
  B.blowdownProj_mem_orthogonal hB hc κ

/-- For symmetric $B$ and a Castelnuovo `(-1)`-class $c$, $\Phi_c$ carries the blown-up canonical
class $\widetilde{\kappa}(\kappa_c) = (\kappa_c, 1)$ to $\kappa$. -/
theorem blowdownSplitEquiv_pointBlowupCanonical {B : LinearMap.BilinForm R N}
    (hB : B.IsSymm) {κ c : N} (hc : B.IsMinusOneClass κ c) :
    B.blowdownSplitEquiv hB hc.apply_self
        (pointBlowupCanonical ⟨B.contractCanonical κ c,
          B.contractCanonical_mem_orthogonal hB κ hc.apply_self⟩) = κ := by
  simp [hc.apply_canonical_left]

/-- Inverse canonical recovery: $\Phi_c^{-1}(\kappa) = \widetilde{\kappa}(\kappa_c)$ when $c$ is a
Castelnuovo `(-1)`-class. -/
theorem blowdownSplitEquiv_symm_canonical {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {κ c : N} (hc : B.IsMinusOneClass κ c) :
    (B.blowdownSplitEquiv hB hc.apply_self).symm κ =
      pointBlowupCanonical ⟨B.contractCanonical κ c,
        B.contractCanonical_mem_orthogonal hB κ hc.apply_self⟩ := by
  apply (B.blowdownSplitEquiv hB hc.apply_self).injective
  rw [LinearEquiv.apply_symm_apply, B.blowdownSplitEquiv_pointBlowupCanonical hB hc]

/-- **Canonical self-intersection increase under Castelnuovo blowdown**: for symmetric $B$ and a
Castelnuovo `(-1)`-class $c$, $B(\kappa_c, \kappa_c) = B(\kappa, \kappa) + 1$. -/
theorem contractCanonical_self_apply {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {κ c : N}
    (hc : B.IsMinusOneClass κ c) :
    B (B.contractCanonical κ c) (B.contractCanonical κ c) = B κ κ + 1 := by
  have hiso := B.pointBlowupForm_restrict_orthogonal_eq hB hc.apply_self
    (pointBlowupCanonical ⟨B.contractCanonical κ c,
      B.contractCanonical_mem_orthogonal hB κ hc.apply_self⟩)
    (pointBlowupCanonical ⟨B.contractCanonical κ c,
      B.contractCanonical_mem_orthogonal hB κ hc.apply_self⟩)
  rw [B.blowdownSplitEquiv_pointBlowupCanonical hB hc,
    pointBlowupForm_pointBlowupCanonical_self, restrict_apply, LinearMap.domRestrict_apply] at hiso
  change B (B.contractCanonical κ c) (B.contractCanonical κ c) - 1 = B κ κ at hiso
  linear_combination hiso

/-- General self-pairing formula $B(\beta_c(x), \beta_c(x)) = B(x, x) + B(x, c)^2$ when $B$ is
symmetric and $B(c, c) = -1$. -/
theorem apply_blowdownProj_self {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) (x : N) :
    B (B.blowdownProj c x) (B.blowdownProj c x) = B x x + B x c ^ 2 := by
  simp only [blowdownProj_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hB.eq c x, hc]
  ring

end CastelnuovoSplitting

/-! ### Picard rank drop and iterated contraction termination over `ℤ` -/

section BlowdownTermination

/-- **Picard rank drop under unit-`(-1)` splitting**: on a free finite-rank $\mathbb{Z}$-module
$N$ equipped with a symmetric bilinear form $B$, any $c \in N$ with $B(c, c) = -1$ satisfies
$\mathrm{rk}_{\mathbb{Z}}(c^\perp) + 1 = \mathrm{rk}_{\mathbb{Z}}(N)$. -/
theorem finrank_orthogonal_add_one_of_apply_self_eq_neg_one {N : Type*} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {B : LinearMap.BilinForm ℤ N}
    (hB : B.IsSymm) {c : N}
    (hc : B c c = -1) :
    Module.finrank ℤ (B.orthogonal (ℤ ∙ c)) + 1 = Module.finrank ℤ N := by
  have heq := (B.blowdownSplitEquiv hB hc).finrank_eq
  rwa [Module.finrank_prod, Module.finrank_self] at heq

/-- **Picard rank drop for a Castelnuovo `(-1)`-class**: on a free finite-rank $\mathbb{Z}$-module
$N$, every Castelnuovo `(-1)`-class $c$ satisfies
$\mathrm{rk}_{\mathbb{Z}}(c^\perp) + 1 = \mathrm{rk}_{\mathbb{Z}}(N)$. -/
theorem finrank_orthogonal_add_one_of_isMinusOneClass {N : Type*} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {B : LinearMap.BilinForm ℤ N}
    (hB : B.IsSymm) {κ c : N}
    (hc : B.IsMinusOneClass κ c) :
    Module.finrank ℤ (B.orthogonal (ℤ ∙ c)) + 1 = Module.finrank ℤ N :=
  finrank_orthogonal_add_one_of_apply_self_eq_neg_one hB hc.apply_self

/-- **Noether sum conservation under Castelnuovo contraction**: on a free finite-rank
$\mathbb{Z}$-module $N$ with symmetric form $B$ and Castelnuovo `(-1)`-class $c$,
$B(\kappa_c, \kappa_c) + \mathrm{rk}_{\mathbb{Z}}(c^\perp) =
B(\kappa, \kappa) + \mathrm{rk}_{\mathbb{Z}}(N)$. -/
theorem contractCanonical_self_add_finrank_orthogonal {N : Type*} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {B : LinearMap.BilinForm ℤ N}
    (hB : B.IsSymm) {κ c : N}
    (hc : B.IsMinusOneClass κ c) :
    B (B.contractCanonical κ c) (B.contractCanonical κ c) +
        (Module.finrank ℤ (B.orthogonal (ℤ ∙ c)) : ℤ) =
      B κ κ + (Module.finrank ℤ N : ℤ) := by
  have hrk := B.finrank_orthogonal_add_one_of_isMinusOneClass hB hc
  have hsq := B.contractCanonical_self_apply hB hc
  omega

universe u v

/-- A **single Castelnuovo contraction step** from $(N_{\mathrm{up}}, B_{\mathrm{up}},
\kappa_{\mathrm{up}})$ down to $(N_{\mathrm{dn}}, B_{\mathrm{dn}}, \kappa_{\mathrm{dn}})$ over a
commutative ring $R$, witnessed by an isometry equivalence
$e \colon (N_{\mathrm{dn}} \times R, \widetilde{B_{\mathrm{dn}}}) \simeq_{b_i}
(N_{\mathrm{up}}, B_{\mathrm{up}})$ sending $\widetilde{\kappa}(\kappa_{\mathrm{dn}})$ to
$\kappa_{\mathrm{up}}$. -/
def IsCastelnuovoStep {R : Type*} [CommRing R]
    {N_dn : Type u} [AddCommGroup N_dn] [Module R N_dn]
    (B_dn : LinearMap.BilinForm R N_dn) (κ_dn : N_dn)
    {N_up : Type v} [AddCommGroup N_up] [Module R N_up]
    (B_up : LinearMap.BilinForm R N_up) (κ_up : N_up) : Prop :=
  ∃ e : B_dn.pointBlowupForm.IsometryEquiv B_up, e (pointBlowupCanonical κ_dn) = κ_up

/-- Definitional unfolding of `IsCastelnuovoStep`. -/
theorem isCastelnuovoStep_def {R : Type*} [CommRing R]
    {N_dn : Type u} [AddCommGroup N_dn] [Module R N_dn]
    (B_dn : LinearMap.BilinForm R N_dn) (κ_dn : N_dn)
    {N_up : Type v} [AddCommGroup N_up] [Module R N_up]
    (B_up : LinearMap.BilinForm R N_up) (κ_up : N_up) :
    IsCastelnuovoStep B_dn κ_dn B_up κ_up =
      (∃ e : B_dn.pointBlowupForm.IsometryEquiv B_up,
        e (pointBlowupCanonical κ_dn) = κ_up) := by rfl

/-- Existential characterization of `IsCastelnuovoStep` via a canonical-preserving isometry
equivalence. -/
@[grind =] theorem isCastelnuovoStep_iff {R : Type*} [CommRing R]
    {N_dn : Type u} [AddCommGroup N_dn] [Module R N_dn]
    {B_dn : LinearMap.BilinForm R N_dn} {κ_dn : N_dn}
    {N_up : Type v} [AddCommGroup N_up] [Module R N_up]
    {B_up : LinearMap.BilinForm R N_up} {κ_up : N_up} :
    IsCastelnuovoStep B_dn κ_dn B_up κ_up ↔
      ∃ e : B_dn.pointBlowupForm.IsometryEquiv B_up, e (pointBlowupCanonical κ_dn) = κ_up :=
  Iff.rfl

/-- Every point blowup $(N \times R, \widetilde{B}, \widetilde{\kappa}(\kappa))$ is a Castelnuovo
contraction step over $(N, B, \kappa)$. -/
theorem isCastelnuovoStep_pointBlowupForm {R : Type*} [CommRing R]
    {N : Type u} [AddCommGroup N] [Module R N] (B : LinearMap.BilinForm R N) (κ : N) :
    IsCastelnuovoStep B κ B.pointBlowupForm (pointBlowupCanonical κ) :=
  ⟨IsometryEquiv.refl B.pointBlowupForm, rfl⟩

/-- Contracting any Castelnuovo `(-1)`-class $c \in N$ for a symmetric form $B$ produces a
Castelnuovo contraction step from $(N, B, \kappa)$ down to $(c^\perp, B|_{c^\perp}, \kappa_c)$. -/
theorem IsMinusOneClass.isCastelnuovoStep_restrict_orthogonal {R : Type*} [CommRing R]
    {N : Type u} [AddCommGroup N] [Module R N] {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {κ c : N} (hc : B.IsMinusOneClass κ c) :
    IsCastelnuovoStep (B.restrict (B.orthogonal (R ∙ c)))
      ⟨B.contractCanonical κ c, B.contractCanonical_mem_orthogonal hB κ hc.apply_self⟩ B κ :=
  ⟨B.blowdownSplitIsometryEquiv hB hc.apply_self,
    B.blowdownSplitEquiv_pointBlowupCanonical hB hc⟩

/-- Conversely, every Castelnuovo contraction step exhibits a Castelnuovo `(-1)`-class
$e(e_{\mathrm{exc}})$ in $N_{\mathrm{up}}$. -/
theorem IsCastelnuovoStep.exists_isMinusOneClass {R : Type*} [CommRing R]
    {N_dn : Type u} [AddCommGroup N_dn] [Module R N_dn]
    {B_dn : LinearMap.BilinForm R N_dn} {κ_dn : N_dn}
    {N_up : Type v} [AddCommGroup N_up] [Module R N_up]
    {B_up : LinearMap.BilinForm R N_up} {κ_up : N_up}
    (h : IsCastelnuovoStep B_dn κ_dn B_up κ_up) :
    ∃ c : N_up, B_up.IsMinusOneClass κ_up c := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e pointBlowupExceptional,
    (isMinusOneClass_isometryEquiv e (pointBlowupCanonical κ_dn) pointBlowupExceptional).mpr
      (B_dn.isMinusOneClass_pointBlowupExceptional κ_dn)⟩

/-- Canonical self-intersection relation across a single Castelnuovo contraction step:
$B_{\mathrm{dn}}(\kappa_{\mathrm{dn}}, \kappa_{\mathrm{dn}}) =
B_{\mathrm{up}}(\kappa_{\mathrm{up}}, \kappa_{\mathrm{up}}) + 1$. -/
theorem IsCastelnuovoStep.canonical_self_eq {R : Type*} [CommRing R]
    {N_dn : Type u} [AddCommGroup N_dn] [Module R N_dn]
    {B_dn : LinearMap.BilinForm R N_dn} {κ_dn : N_dn}
    {N_up : Type v} [AddCommGroup N_up] [Module R N_up]
    {B_up : LinearMap.BilinForm R N_up} {κ_up : N_up}
    (h : IsCastelnuovoStep B_dn κ_dn B_up κ_up) :
    B_dn κ_dn κ_dn = B_up κ_up κ_up + 1 := by
  obtain ⟨e, rfl⟩ := h
  rw [e.map_app, pointBlowupForm_pointBlowupCanonical_self, sub_add_cancel]

/-- Rank shift $\mathrm{rk}_{\mathbb{Z}}(N_{\mathrm{dn}}) + 1 =
\mathrm{rk}_{\mathbb{Z}}(N_{\mathrm{up}})$ across one contraction step on free finite-rank
$\mathbb{Z}$-modules. -/
theorem IsCastelnuovoStep.finrank_add_one
    {N_dn : Type u} [AddCommGroup N_dn] [Module.Free ℤ N_dn] [Module.Finite ℤ N_dn]
    {B_dn : LinearMap.BilinForm ℤ N_dn} {κ_dn : N_dn}
    {N_up : Type v} [AddCommGroup N_up]
    {B_up : LinearMap.BilinForm ℤ N_up} {κ_up : N_up}
    (h : IsCastelnuovoStep B_dn κ_dn B_up κ_up) :
    Module.finrank ℤ N_dn + 1 = Module.finrank ℤ N_up := by
  obtain ⟨e, -⟩ := h
  have heq := e.toLinearEquiv.finrank_eq
  rwa [Module.finrank_prod, Module.finrank_self] at heq

/-- Inductive predicate characterizing a **$k$-step Castelnuovo contraction chain** from an upper
intersection triple $(N_k, B_k, \kappa_k)$ down to a base triple $(N_0, B_0, \kappa_0)$ across
free finite-rank $\mathbb{Z}$-modules. -/
inductive IsCastelnuovoChain :
    (k : ℕ) →
    {N₀ : Type u} → [AddCommGroup N₀] → [Module.Free ℤ N₀] →
      [Module.Finite ℤ N₀] → LinearMap.BilinForm ℤ N₀ → N₀ →
    {Nₖ : Type u} → [AddCommGroup Nₖ] → [Module.Free ℤ Nₖ] →
      [Module.Finite ℤ Nₖ] → LinearMap.BilinForm ℤ Nₖ → Nₖ → Prop
  /-- The trivial `0`-step Castelnuovo contraction chain from $(N_0, B_0, \kappa_0)$ to itself. -/
  | zero {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
      (B₀ : LinearMap.BilinForm ℤ N₀) (κ₀ : N₀) :
      IsCastelnuovoChain 0 B₀ κ₀ B₀ κ₀
  /-- Extending a `k`-step Castelnuovo contraction chain from $(N_m, B_m, \kappa_m)$ down to
  $(N_0, B_0, \kappa_0)$ by a single contraction step from $(N_k, B_k, \kappa_k)$ down to
  $(N_m, B_m, \kappa_m)$. -/
  | succ {k : ℕ}
      {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
      {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
      {Nₘ : Type u} [AddCommGroup Nₘ] [Module.Free ℤ Nₘ] [Module.Finite ℤ Nₘ]
      {Bₘ : LinearMap.BilinForm ℤ Nₘ} {κₘ : Nₘ}
      {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
      {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
      (hchain : IsCastelnuovoChain k B₀ κ₀ Bₘ κₘ)
      (hstep : IsCastelnuovoStep Bₘ κₘ Bₖ κₖ) :
      IsCastelnuovoChain (k + 1) B₀ κ₀ Bₖ κₖ

/-- Every single Castelnuovo contraction step forms a `1`-step Castelnuovo contraction chain. -/
theorem IsCastelnuovoStep.toChain
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {N₁ : Type u} [AddCommGroup N₁] [Module.Free ℤ N₁] [Module.Finite ℤ N₁]
    {B₁ : LinearMap.BilinForm ℤ N₁} {κ₁ : N₁}
    (hstep : IsCastelnuovoStep B₀ κ₀ B₁ κ₁) :
    IsCastelnuovoChain 1 B₀ κ₀ B₁ κ₁ := .succ (.zero B₀ κ₀) hstep

/-- Prepending a contraction of a Castelnuovo `(-1)`-class $c \in N_k$ onto a $k$-step chain from
$(c^\perp, B_k|_{c^\perp}, (\kappa_k)_c)$ to $(N_0, B_0, \kappa_0)$ yields a $(k + 1)$-step chain
from $(N_k, B_k, \kappa_k)$ to $(N_0, B_0, \kappa_0)$. -/
theorem IsCastelnuovoChain.cons_isMinusOneClass {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} (hBₖ : Bₖ.IsSymm) {κₖ c : Nₖ}
    (hc : Bₖ.IsMinusOneClass κₖ c)
    (hchain : IsCastelnuovoChain k B₀ κ₀ (Bₖ.restrict (Bₖ.orthogonal (ℤ ∙ c)))
      ⟨Bₖ.contractCanonical κₖ c,
        Bₖ.contractCanonical_mem_orthogonal hBₖ κₖ hc.apply_self⟩) :
    IsCastelnuovoChain (k + 1) B₀ κ₀ Bₖ κₖ :=
  .succ hchain (hc.isCastelnuovoStep_restrict_orthogonal hBₖ)

/-- **Exact Picard rank formula across a $k$-step Castelnuovo contraction chain**:
$\mathrm{rk}_{\mathbb{Z}}(N_0) + k = \mathrm{rk}_{\mathbb{Z}}(N_k)$. -/
theorem IsCastelnuovoChain.finrank_add {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
    (hchain : IsCastelnuovoChain k B₀ κ₀ Bₖ κₖ) :
    Module.finrank ℤ N₀ + k = Module.finrank ℤ Nₖ := by
  induction hchain with
  | zero => simp
  | succ _ hstep ih => have hs := hstep.finrank_add_one; omega

/-- **Exact canonical self-intersection shift across a $k$-step Castelnuovo contraction chain**:
$B_0(\kappa_0, \kappa_0) = B_k(\kappa_k, \kappa_k) + k$. -/
theorem IsCastelnuovoChain.canonical_self_eq {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
    (hchain : IsCastelnuovoChain k B₀ κ₀ Bₖ κₖ) :
    B₀ κ₀ κ₀ = Bₖ κₖ κₖ + (k : ℤ) := by
  induction hchain with
  | zero => simp
  | succ _ hstep ih => have hs := hstep.canonical_self_eq; push_cast; omega

/-- **Noether sum conservation across a $k$-step Castelnuovo contraction chain**:
$B_0(\kappa_0, \kappa_0) + \mathrm{rk}_{\mathbb{Z}}(N_0) =
B_k(\kappa_k, \kappa_k) + \mathrm{rk}_{\mathbb{Z}}(N_k)$. -/
theorem IsCastelnuovoChain.canonical_self_add_finrank_eq {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
    (hchain : IsCastelnuovoChain k B₀ κ₀ Bₖ κₖ) :
    B₀ κ₀ κ₀ + (Module.finrank ℤ N₀ : ℤ) =
      Bₖ κₖ κₖ + (Module.finrank ℤ Nₖ : ℤ) := by
  have hrk := hchain.finrank_add; have hsq := hchain.canonical_self_eq; omega

/-- Unconditional Picard-rank upper bound $k \le \mathrm{rk}_{\mathbb{Z}}(N_k)$ on the length of any
$k$-step Castelnuovo contraction chain. -/
theorem IsCastelnuovoChain.le_finrank {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
    (hchain : IsCastelnuovoChain k B₀ κ₀ Bₖ κₖ) :
    k ≤ Module.finrank ℤ Nₖ := by have hrk := hchain.finrank_add; omega

/-- **Castelnuovo contraction termination bound** ($k + 1 \le \mathrm{rk}_{\mathbb{Z}}(N_k)$): if
the minimal base module $N_0$ is nontrivial, any $k$-step Castelnuovo contraction chain from
$(N_k, B_k, \kappa_k)$ down to $(N_0, B_0, \kappa_0)$ satisfies
$k + 1 \le \mathrm{rk}_{\mathbb{Z}}(N_k)$. -/
theorem IsCastelnuovoChain.add_one_le_finrank {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    [Nontrivial N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
    (hchain : IsCastelnuovoChain k B₀ κ₀ Bₖ κₖ) :
    k + 1 ≤ Module.finrank ℤ Nₖ := by
  have hpos : 0 < Module.finrank ℤ N₀ := Module.finrank_pos
  have hrk := hchain.finrank_add; omega

/-- Subtracted form $k \le \mathrm{rk}_{\mathbb{Z}}(N_k) - 1$ of the Castelnuovo contraction
termination bound when $N_0$ is nontrivial. -/
theorem IsCastelnuovoChain.le_finrank_sub_one {k : ℕ}
    {N₀ : Type u} [AddCommGroup N₀] [Module.Free ℤ N₀] [Module.Finite ℤ N₀]
    [Nontrivial N₀]
    {B₀ : LinearMap.BilinForm ℤ N₀} {κ₀ : N₀}
    {Nₖ : Type u} [AddCommGroup Nₖ] [Module.Free ℤ Nₖ] [Module.Finite ℤ Nₖ]
    {Bₖ : LinearMap.BilinForm ℤ Nₖ} {κₖ : Nₖ}
    (hchain : IsCastelnuovoChain k B₀ κ₀ Bₖ κₖ) :
    k ≤ Module.finrank ℤ Nₖ - 1 := by have hle := hchain.add_one_le_finrank; omega

end BlowdownTermination

/-! ### Domain-authentic witnesses on the blown-up projective plane $\mathrm{Bl}_p(\mathbb{P}^2)$ -/

section BlownUpPlaneWitnesses

/-- The intersection form $(x, y) \mapsto x_1 y_1 - x_2 y_2$ on $\mathbb{Z} \times \mathbb{Z}$,
representing the Néron–Severi lattice $\mathbb{Z} H \oplus \mathbb{Z} E$ of the one-point blowup
$\mathrm{Bl}_p(\mathbb{P}^2)$ of the projective plane. -/
def blownUpPlaneForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  pointBlowupForm (LinearMap.mul ℤ ℤ)

/-- Definitional unfolding of `blownUpPlaneForm` as `pointBlowupForm (LinearMap.mul ℤ ℤ)`. -/
theorem blownUpPlaneForm_def :
    blownUpPlaneForm = pointBlowupForm (LinearMap.mul ℤ ℤ) := by rfl

/-- Evaluation formula `blownUpPlaneForm x y = x.1 * y.1 - x.2 * y.2`. -/
@[simp, grind =] theorem blownUpPlaneForm_apply (x y : ℤ × ℤ) :
    blownUpPlaneForm x y = x.1 * y.1 - x.2 * y.2 := by simp [blownUpPlaneForm]

/-- The intersection form on $\mathrm{Bl}_p(\mathbb{P}^2)$ is symmetric. -/
theorem isSymm_blownUpPlaneForm : blownUpPlaneForm.IsSymm := by
  rw [blownUpPlaneForm_def, isSymm_pointBlowupForm_iff]; exact ⟨fun a b ↦ mul_comm a b⟩

/-- The intersection form on $\mathrm{Bl}_p(\mathbb{P}^2)$ is nondegenerate. -/
theorem nondegenerate_blownUpPlaneForm : blownUpPlaneForm.Nondegenerate := by
  rw [blownUpPlaneForm_def, nondegenerate_pointBlowupForm_iff]
  exact ⟨fun a ha ↦ by simpa using ha 1, fun a ha ↦ by simpa using ha 1⟩

/-- The canonical divisor class $\kappa = -3 H + E = (-3, 1) \in \mathbb{Z} \times \mathbb{Z}$ on
$\mathrm{Bl}_p(\mathbb{P}^2)$, of canonical degree $\kappa^2 = 8$. -/
def blownUpPlaneCanonical : ℤ × ℤ := pointBlowupCanonical (-3 : ℤ)

/-- Definitional unfolding of `blownUpPlaneCanonical` as `(-3, 1)`. -/
theorem blownUpPlaneCanonical_def : blownUpPlaneCanonical = (-3, 1) := by rfl

/-- The hyperplane coordinate of `blownUpPlaneCanonical` is `-3`. -/
@[simp, grind =] theorem blownUpPlaneCanonical_fst : blownUpPlaneCanonical.1 = -3 := by rfl

/-- The exceptional coordinate of `blownUpPlaneCanonical` is `1`. -/
@[simp, grind =] theorem blownUpPlaneCanonical_snd : blownUpPlaneCanonical.2 = 1 := by rfl

/-- Self-intersection $\kappa^2 = 8$ of the canonical class on $\mathrm{Bl}_p(\mathbb{P}^2)$. -/
theorem blownUpPlaneForm_canonical_self :
    blownUpPlaneForm blownUpPlaneCanonical blownUpPlaneCanonical = 8 := by simp

/-- **Positive witness**: the exceptional line $E = (0, 1) \in \mathbb{Z} \times \mathbb{Z}$ is a
Castelnuovo `(-1)`-class for `(blownUpPlaneForm, blownUpPlaneCanonical)` ($E^2 = -1$ and
$K \cdot E = -1$). -/
theorem isMinusOneClass_blownUpPlane_exceptional :
    blownUpPlaneForm.IsMinusOneClass blownUpPlaneCanonical (0, 1) := by simp

/-- **Negative witness**: the pullback hyperplane class $H = (1, 0) \in \mathbb{Z} \times
\mathbb{Z}$ is not a Castelnuovo `(-1)`-class ($H^2 = 1 \ne -1$ and $K \cdot H = -3 \ne -1$). -/
theorem not_isMinusOneClass_blownUpPlane_line :
    ¬ blownUpPlaneForm.IsMinusOneClass blownUpPlaneCanonical (1, 0) := by simp

/-- **Negative witness**: the doubled exceptional class $2 E = (0, 2) \in \mathbb{Z} \times
\mathbb{Z}$ is not a Castelnuovo `(-1)`-class ($(2 E)^2 = -4 \ne -1$ and $K \cdot (2 E) = -2 \ne
-1$). -/
theorem not_isMinusOneClass_blownUpPlane_double_exceptional :
    ¬ blownUpPlaneForm.IsMinusOneClass blownUpPlaneCanonical (0, 2) := by simp

/-- Existential non-vacuity and non-tautology witness on the nontrivial lattice
$\mathbb{Z} \times \mathbb{Z}$: `blownUpPlaneForm.IsMinusOneClass blownUpPlaneCanonical` admits both
satisfying and refuting classes, and `blownUpPlaneForm` arises via a `1`-step Castelnuovo
contraction chain down to the nontrivial rank-$1$ lattice $(\mathbb{Z}, \mathrm{mul}, -3)$ of
canonical square $9$. -/
theorem exists_isMinusOneClass_and_not_isMinusOneClass_blownUpPlane :
    (∃ c : ℤ × ℤ, blownUpPlaneForm.IsMinusOneClass blownUpPlaneCanonical c) ∧
      (∃ c : ℤ × ℤ, ¬ blownUpPlaneForm.IsMinusOneClass blownUpPlaneCanonical c) ∧
      IsCastelnuovoChain 1 (LinearMap.mul ℤ ℤ : LinearMap.BilinForm ℤ ℤ) (-3 : ℤ)
        blownUpPlaneForm blownUpPlaneCanonical :=
  ⟨⟨(0, 1), isMinusOneClass_blownUpPlane_exceptional⟩,
    ⟨(1, 0), not_isMinusOneClass_blownUpPlane_line⟩,
    (isCastelnuovoStep_pointBlowupForm
      (LinearMap.mul ℤ ℤ : LinearMap.BilinForm ℤ ℤ) (-3 : ℤ)).toChain⟩

/-- Non-vacuity and non-tautology witness for `IsCastelnuovoStep` and `IsCastelnuovoChain` on the
nontrivial lattices $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$:
`blownUpPlaneCanonical = (-3, 1)` forms a Castelnuovo contraction step over `(-3 : ℤ)`, whereas
the undiscrepanced pullback `(-3, 0)` (of self-intersection `9 ≠ 8`) fails both `IsCastelnuovoStep`
and `IsCastelnuovoChain 1`. -/
theorem exists_isCastelnuovoStep_and_not_blownUpPlane :
    (∃ κ_up : ℤ × ℤ,
      IsCastelnuovoStep (LinearMap.mul ℤ ℤ : LinearMap.BilinForm ℤ ℤ) (-3 : ℤ)
        blownUpPlaneForm κ_up) ∧
    (∃ κ_up : ℤ × ℤ,
      ¬ IsCastelnuovoStep (LinearMap.mul ℤ ℤ : LinearMap.BilinForm ℤ ℤ) (-3 : ℤ)
        blownUpPlaneForm κ_up) ∧
    (∃ κ_up : ℤ × ℤ,
      ¬ IsCastelnuovoChain 1 (LinearMap.mul ℤ ℤ : LinearMap.BilinForm ℤ ℤ) (-3 : ℤ)
        blownUpPlaneForm κ_up) := by
  refine ⟨⟨blownUpPlaneCanonical,
    isCastelnuovoStep_pointBlowupForm (LinearMap.mul ℤ ℤ : LinearMap.BilinForm ℤ ℤ) (-3 : ℤ)⟩,
    ⟨(-3, 0), fun h ↦ ?_⟩, ⟨(-3, 0), fun h ↦ ?_⟩⟩
  · have hsq := h.canonical_self_eq
    simp only [LinearMap.mul_apply', blownUpPlaneForm_apply] at hsq
    omega
  · have hsq := h.canonical_self_eq
    simp only [LinearMap.mul_apply', blownUpPlaneForm_apply, Nat.cast_one] at hsq
    omega

end BlownUpPlaneWitnesses

end LinearMap.BilinForm
