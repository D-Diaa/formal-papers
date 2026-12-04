/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.SiuMoriwakiPairing
public import PaperLib.AlgebraicGeometry.Arithmetic.SuccessiveMinimaNakai.CycleHeight

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Arakelov Cycle Heights, Semipositive Nonnegativity, and Projection Formula

Standalone textbook development of Bost--Gillet--Soulé Arakelov cycle height calculus
$$h_{\overline{L}}(Z) = \widehat{\deg}\bigl(\widehat{c}_1(\overline{L})^{\dim Z + 1} \mid
\mathcal{Z}\bigr)$$
for effective horizontal and vertical cycles on projective arithmetic varieties, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cycle height pairings (`ArakelovCyclePairing` / `IsArakelovCyclePairing`)**: pure-data
   carrier separated from its `Prop` axioms, encoding cycle-linear multilinear height pairings,
   generic-fiber geometric degrees, horizontal/vertical cycle projections, effective cycle cones,
   and semipositive Hermitian line-bundle cones, together with `arakelovMixedCycleHeight`,
   `arakelovCycleHeight`, `arakelovCycleGenericDeg`, and `arakelovNormalizedCycleHeight`.
2. **Additivity, multilinearity, scaling, and semipositive nonnegativity**: linearity and finite
   sums in cycles, horizontal-plus-vertical height splitting, permutation symmetry and slotwise
   multilinearity, degree-$(p + 1)$ scaling and binomial expansion in line bundles, nonnegativity
   and monotonicity under semipositive metrics, and constant-metric twist covariance with exact
   vertical invariance.
3. **Projection formula and functoriality**: `ArakelovCycleMorphism` / `IsArakelovCycleMorphism`
   (taking only diagonal cycle-height adjunction $h_{f^*\overline{L}}(Z) =
   h_{\overline{L}}(f_* Z)$), `arakelovCycleHeight_projection_formula` (deriving full mixed-height
   projection via symmetric multilinear polarization from `hX.mixedHeight_symm` and
   `hY.mixedHeight_symm`, degree-scaling corollary, and derived generic-fiber degree projection),
   normalized height pullback invariance, and morphism composition.
4. **Gillet--Soulé arithmetic Chow ring bridge**: canonical constructions `chowCyclePairing` and
   `chowCycleMorphism` on any `IsArithmeticChowRing`, verifying `IsArakelovCyclePairing`,
   `IsArakelovCycleMorphism`, `chowCycleHeight_projection_of_adj`, and the full
   `chowCycleHeight_projection_formula` solely from the 1-slot ring projection adjunction
   $f_*(x \cdot f^*(y)) = f_*(x) \cdot y$ and degree covariance $\widehat{\deg}_X =
   \widehat{\deg}_Y \circ f_*$.
5. **Concrete ground realizations and drop-one sharpness**: effective horizontal/vertical cycles on
   $\mathbb{P}^1_{\mathbb{Z}}$ ($p = 0$) with the squaring endomorphism $[x:y] \mapsto [x^2:y^2]$,
   effective 2-cycles on $\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$
   ($p = 1$) with power endomorphisms $(x, y) \mapsto (x^k, y^m)$ (including distinct-bundle mixed
   height projection), and drop-one sharpness checks for metric semipositivity, cycle
   effectiveness, vertical twist invariance, scaling exponents, and permutation symmetry in
   polarization.

## References
* H. Gillet, C. Soulé, *Invent. Math.* **110** (1992), 473--543 (MR1189489, Zbl 0777.14008).
* J.-B. Bost, H. Gillet, C. Soulé, *J. Amer. Math. Soc.* **7** (1994), 903--1027 (MR1260106).
* S. Zhang, *J. Amer. Math. Soc.* **8** (1995), 187--221 (MR1254133, Zbl 0861.14018).
* A. Moriwaki, *Invent. Math.* **140** (2000), 101--142 (MR1779799, Zbl 1007.11042);
  *J. Algebraic Geom.* **18** (2009), 407--457 (MR2496453, Zbl 1167.14014).
-/

public section

open AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.SuccessiveMinima
open scoped BigOperators

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Pure-Data Arakelov Cycle Height Pairings and Predicate Axioms -/

section CyclePairingDefs

/-- Pure-data Arakelov cycle height pairing for algebraic cycles of horizontal relative dimension
`p` (Krull dimension `p + 1`) on an arithmetic variety: couples a cycle space `Z`, arithmetic
Picard space `P`, and generic-fiber Picard space `PK` via cycle-linear multilinear height and
generic-degree pairings, generic-fiber restriction, constant-metric twists, horizontal projection,
and cones of effective cycles and semipositive Hermitian line bundles. -/
structure ArakelovCyclePairing (p : ℕ) (Z P PK : Type*)
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup P] [Module ℝ P]
    [AddCommGroup PK] [Module ℝ PK] where
  /-- Cycle-linear `(p + 1)`-multilinear mixed Arakelov height pairing
  `(z, L₀, ..., L_p) ↦ deg_hat(c_hat_1(L₀) · ... · c_hat_1(L_p) | z)`. -/
  mixedHeight : Z →ₗ[ℝ] ((Fin (p + 1) → P) →ₘₗ[ℝ] ℝ)
  /-- Cycle-linear `p`-multilinear generic-fiber degree pairing
  `(z, L_{K,0}, ..., L_{K,p-1}) ↦ deg(c_1(L_{K,0}) · ... · c_1(L_{K,p-1}) | z_K)`. -/
  genericDegree : Z →ₗ[ℝ] ((Fin p → PK) →ₘₗ[ℝ] ℝ)
  /-- Generic-fiber restriction `res : P →ₗ[ℝ] PK`. -/
  res : P →ₗ[ℝ] PK
  /-- Constant-metric twist embedding `c ↦ O_bar(c)`. -/
  constTwist : ℝ →ₗ[ℝ] P
  /-- Horizontal cycle projection `z ↦ z_hor` (its complementary projection is `z_vert`). -/
  horizProj : Z →ₗ[ℝ] Z
  /-- Pointed cone of effective cycles `Z_≥0`. -/
  effectiveCycles : PointedCone ℝ Z
  /-- Pointed cone of semipositive (arithmetically nef) Hermitian line bundles. -/
  semipositiveCone : PointedCone ℝ P

variable {p : ℕ} {Z P PK : Type*}
variable [AddCommGroup Z] [Module ℝ Z] [AddCommGroup P] [Module ℝ P]
variable [AddCommGroup PK] [Module ℝ PK]

/-- Predicate characterizing a Bost--Gillet--Soulé Arakelov cycle height pairing:
symmetry of mixed heights and generic degrees, constant-metric twist covariance, idempotence of the
horizontal projection with vanishing generic degree on vertical cycles, stability of effectiveness
under horizontal/vertical splitting, semipositivity of nonnegative constant twists, and
nonnegativity of mixed heights on effective cycles paired with semipositive Hermitian line bundles.
Multilinear generic-fiber degree nonnegativity is derived from these ten axioms in
`IsArakelovCyclePairing.genericDegree_nonneg`. -/
structure IsArakelovCyclePairing (C : ArakelovCyclePairing p Z P PK) : Prop where
  /-- Permutation symmetry of the `(p + 1)`-linear mixed height pairing for every cycle `z`. -/
  mixedHeight_symm : ∀ (z : Z) (σ : Equiv.Perm (Fin (p + 1))) (L : Fin (p + 1) → P),
    C.mixedHeight z (L ∘ σ) = C.mixedHeight z L
  /-- Permutation symmetry of the `p`-linear generic-fiber degree pairing for every cycle `z`. -/
  genericDegree_symm : ∀ (z : Z) (σ : Equiv.Perm (Fin p)) (L : Fin p → PK),
    C.genericDegree z (L ∘ σ) = C.genericDegree z L
  /-- Constant-metric twists restrict trivially to the generic fiber. -/
  res_constTwist : ∀ c : ℝ, C.res (C.constTwist c) = 0
  /-- Constant-metric pairing law: inserting `constTwist c` in slot `0` evaluates to `c` times the
  generic-fiber degree of the remaining `p` slots on `z`. -/
  mixedHeight_constTwist : ∀ (z : Z) (c : ℝ) (L : Fin p → P),
    C.mixedHeight z (Fin.cons (C.constTwist c) L) = c * C.genericDegree z (C.res ∘ L)
  /-- The horizontal cycle projection is idempotent. -/
  horizProj_idem : ∀ z : Z, C.horizProj (C.horizProj z) = C.horizProj z
  /-- Vertical cycles (`horizProj z = 0`) have vanishing generic-fiber degree. -/
  genericDegree_vertical : ∀ z : Z, C.horizProj z = 0 → C.genericDegree z = 0
  /-- The horizontal part of an effective cycle is effective. -/
  horiz_mem_effective : ∀ {z : Z}, z ∈ C.effectiveCycles → C.horizProj z ∈ C.effectiveCycles
  /-- The vertical part of an effective cycle is effective. -/
  vert_mem_effective : ∀ {z : Z}, z ∈ C.effectiveCycles → z - C.horizProj z ∈ C.effectiveCycles
  /-- Nonnegative constant-metric twists are semipositive. -/
  constTwist_nonneg_mem_semipositive : ∀ {c : ℝ}, 0 ≤ c → C.constTwist c ∈ C.semipositiveCone
  /-- Mixed Arakelov height of an effective cycle with semipositive bundles is nonnegative. -/
  mixedHeight_nonneg : ∀ {z : Z}, z ∈ C.effectiveCycles → ∀ L : Fin (p + 1) → P,
    (∀ i, L i ∈ C.semipositiveCone) → 0 ≤ C.mixedHeight z L

/-- Conjunction characterization of `IsArakelovCyclePairing`. -/
theorem isArakelovCyclePairing_iff (C : ArakelovCyclePairing p Z P PK) :
    IsArakelovCyclePairing C ↔
      (∀ (z : Z) (σ : Equiv.Perm (Fin (p + 1))) (L : Fin (p + 1) → P),
        C.mixedHeight z (L ∘ σ) = C.mixedHeight z L) ∧
      (∀ (z : Z) (σ : Equiv.Perm (Fin p)) (L : Fin p → PK),
        C.genericDegree z (L ∘ σ) = C.genericDegree z L) ∧
      (∀ c : ℝ, C.res (C.constTwist c) = 0) ∧
      (∀ (z : Z) (c : ℝ) (L : Fin p → P),
        C.mixedHeight z (Fin.cons (C.constTwist c) L) = c * C.genericDegree z (C.res ∘ L)) ∧
      (∀ z : Z, C.horizProj (C.horizProj z) = C.horizProj z) ∧
      (∀ z : Z, C.horizProj z = 0 → C.genericDegree z = 0) ∧
      (∀ {z : Z}, z ∈ C.effectiveCycles → C.horizProj z ∈ C.effectiveCycles) ∧
      (∀ {z : Z}, z ∈ C.effectiveCycles → z - C.horizProj z ∈ C.effectiveCycles) ∧
      (∀ {c : ℝ}, 0 ≤ c → C.constTwist c ∈ C.semipositiveCone) ∧
      (∀ {z : Z}, z ∈ C.effectiveCycles → ∀ L : Fin (p + 1) → P,
        (∀ i, L i ∈ C.semipositiveCone) → 0 ≤ C.mixedHeight z L) :=
  ⟨fun h ↦ ⟨h.mixedHeight_symm, h.genericDegree_symm, h.res_constTwist, h.mixedHeight_constTwist,
      h.horizProj_idem, h.genericDegree_vertical, h.horiz_mem_effective, h.vert_mem_effective,
      h.constTwist_nonneg_mem_semipositive, h.mixedHeight_nonneg⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Vertical cycle projection `z ↦ z - C.horizProj z`. -/
@[expose] def ArakelovCyclePairing.vertProj (C : ArakelovCyclePairing p Z P PK) : Z →ₗ[ℝ] Z :=
  LinearMap.id - C.horizProj
/-- Evaluation of `ArakelovCyclePairing.vertProj`. -/
@[simp] theorem ArakelovCyclePairing.vertProj_apply (C : ArakelovCyclePairing p Z P PK) (z : Z) :
    C.vertProj z = z - C.horizProj z := rfl
/-- Predicate that a cycle `z` is horizontal (`C.horizProj z = z`). -/
def ArakelovCyclePairing.IsHorizontal (C : ArakelovCyclePairing p Z P PK) (z : Z) : Prop :=
  C.horizProj z = z
/-- Characterization of `ArakelovCyclePairing.IsHorizontal`. -/
@[simp] theorem ArakelovCyclePairing.isHorizontal_iff (C : ArakelovCyclePairing p Z P PK) (z : Z) :
    C.IsHorizontal z ↔ C.horizProj z = z := Iff.rfl
/-- Predicate that a cycle `z` is vertical (`C.horizProj z = 0`). -/
def ArakelovCyclePairing.IsVertical (C : ArakelovCyclePairing p Z P PK) (z : Z) : Prop :=
  C.horizProj z = 0
/-- Characterization of `ArakelovCyclePairing.IsVertical`. -/
@[simp] theorem ArakelovCyclePairing.isVertical_iff (C : ArakelovCyclePairing p Z P PK) (z : Z) :
    C.IsVertical z ↔ C.horizProj z = 0 := Iff.rfl
/-- Constant-metric twist `L(c) := L + C.constTwist c`. -/
@[expose] def ArakelovCyclePairing.twist (C : ArakelovCyclePairing p Z P PK) (L : P) (c : ℝ) : P :=
  L + C.constTwist c
/-- Zero constant-metric twist leaves `L` unchanged. -/
@[simp] theorem ArakelovCyclePairing.twist_zero (C : ArakelovCyclePairing p Z P PK) (L : P) :
    C.twist L 0 = L := by simp [ArakelovCyclePairing.twist]
/-- Mixed Arakelov cycle height
$\widehat{\deg}(\widehat{c}_1(\overline{L}_0) \cdots \widehat{c}_1(\overline{L}_p) \mid z)$
of a cycle `z` with respect to a `(p + 1)`-tuple `L` of Hermitian line bundles. -/
@[expose] def arakelovMixedCycleHeight (C : ArakelovCyclePairing p Z P PK) (z : Z)
    (L : Fin (p + 1) → P) : ℝ := C.mixedHeight z L
/-- **Arakelov Cycle Height**
$h_{\overline{L}}(Z) := \widehat{\deg}(\widehat{c}_1(\overline{L})^{\dim Z + 1} \mid \mathcal{Z})$
of a cycle `z` of relative dimension `p` with respect to a Hermitian line bundle `L`. -/
@[expose] def arakelovCycleHeight (C : ArakelovCyclePairing p Z P PK) (z : Z) (L : P) : ℝ :=
  C.mixedHeight z (fun _ ↦ L)
/-- Generic-fiber geometric degree $\deg_L(z_K) = \deg(c_1(L_K)^p \mid z_K)$ of a cycle `z`. -/
@[expose] def arakelovCycleGenericDeg (C : ArakelovCyclePairing p Z P PK) (z : Z) (L : P) : ℝ :=
  C.genericDegree z (fun _ ↦ C.res L)
/-- Normalized Arakelov cycle height
$\widehat{h}_{\overline{L}}(Z) := h_{\overline{L}}(Z) / ((\dim Z + 1)\,\deg_L(Z_K))$. -/
@[expose] noncomputable def arakelovNormalizedCycleHeight (C : ArakelovCyclePairing p Z P PK)
    (z : Z) (L : P) : ℝ :=
  arakelovCycleHeight C z L / (((p + 1 : ℕ) : ℝ) * arakelovCycleGenericDeg C z L)

end CyclePairingDefs

/-! ### Section 2: Additivity, Multilinearity, Scaling, Nonnegativity, and Twist Covariance -/

section CycleHeightCalculus

variable {p : ℕ} {Z P PK : Type*}
variable [AddCommGroup Z] [Module ℝ Z] [AddCommGroup P] [Module ℝ P]
variable [AddCommGroup PK] [Module ℝ PK]

/-- The Arakelov cycle height of the zero cycle vanishes. -/
@[simp] theorem arakelovCycleHeight_zero_cycle (C : ArakelovCyclePairing p Z P PK) (L : P) :
    arakelovCycleHeight C 0 L = 0 := by simp [arakelovCycleHeight]
/-- **Additivity in Cycles**: $h_{\overline{L}}(Z_1 + Z_2) = h_{\overline{L}}(Z_1) +
h_{\overline{L}}(Z_2)$. -/
@[simp] theorem arakelovCycleHeight_add_cycle (C : ArakelovCyclePairing p Z P PK)
    (z₁ z₂ : Z) (L : P) :
    arakelovCycleHeight C (z₁ + z₂) L =
      arakelovCycleHeight C z₁ L + arakelovCycleHeight C z₂ L := by simp [arakelovCycleHeight]
/-- Subtraction law in cycles. -/
@[simp] theorem arakelovCycleHeight_sub_cycle (C : ArakelovCyclePairing p Z P PK)
    (z₁ z₂ : Z) (L : P) :
    arakelovCycleHeight C (z₁ - z₂) L =
      arakelovCycleHeight C z₁ L - arakelovCycleHeight C z₂ L := by simp [arakelovCycleHeight]
/-- Negation law in cycles. -/
@[simp] theorem arakelovCycleHeight_neg_cycle (C : ArakelovCyclePairing p Z P PK)
    (z : Z) (L : P) : arakelovCycleHeight C (-z) L = -arakelovCycleHeight C z L := by
  simp [arakelovCycleHeight]
/-- Scalar linearity in cycles: $h_{\overline{L}}(a \cdot Z) = a\,h_{\overline{L}}(Z)$. -/
@[simp] theorem arakelovCycleHeight_smul_cycle (C : ArakelovCyclePairing p Z P PK)
    (a : ℝ) (z : Z) (L : P) : arakelovCycleHeight C (a • z) L = a * arakelovCycleHeight C z L := by
  simp [arakelovCycleHeight]
/-- Finite linear combination additivity in cycles. -/
theorem arakelovCycleHeight_sum_cycle {ι : Type*} (C : ArakelovCyclePairing p Z P PK)
    (s : Finset ι) (a : ι → ℝ) (z : ι → Z) (L : P) :
    arakelovCycleHeight C (∑ i ∈ s, a i • z i) L =
      ∑ i ∈ s, a i * arakelovCycleHeight C (z i) L := by simp [arakelovCycleHeight, map_sum]
/-- Zero-bundle vanishing: $h_0(Z) = 0$. -/
@[simp] theorem arakelovCycleHeight_zero_bundle (C : ArakelovCyclePairing p Z P PK) (z : Z) :
    arakelovCycleHeight C z 0 = 0 := by
  rw [arakelovCycleHeight, show (fun _ : Fin (p + 1) ↦ (0 : P)) =
    Function.update (fun _ ↦ (0 : P)) 0 0 by simp, MultilinearMap.map_update_zero]
/-- **Degree-$(p + 1)$ Scaling in Line Bundles**:
$h_{t \overline{L}}(Z) = t^{p + 1}\,h_{\overline{L}}(Z)$. -/
@[simp] theorem arakelovCycleHeight_smul_bundle (C : ArakelovCyclePairing p Z P PK)
    (z : Z) (t : ℝ) (L : P) :
    arakelovCycleHeight C z (t • L) = t ^ (p + 1) * arakelovCycleHeight C z L := by
  rw [arakelovCycleHeight, arakelovCycleHeight]
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (C.mixedHeight z).map_smul_univ (fun _ : Fin (p + 1) ↦ t) (fun _ : Fin (p + 1) ↦ L)
/-- Generic degree of the zero cycle vanishes. -/
@[simp] theorem arakelovCycleGenericDeg_zero_cycle (C : ArakelovCyclePairing p Z P PK) (L : P) :
    arakelovCycleGenericDeg C 0 L = 0 := by simp [arakelovCycleGenericDeg]
/-- Additivity of generic degree in cycles. -/
@[simp] theorem arakelovCycleGenericDeg_add_cycle (C : ArakelovCyclePairing p Z P PK)
    (z₁ z₂ : Z) (L : P) :
    arakelovCycleGenericDeg C (z₁ + z₂) L =
      arakelovCycleGenericDeg C z₁ L + arakelovCycleGenericDeg C z₂ L := by
  simp [arakelovCycleGenericDeg]
/-- Scalar linearity of generic degree in cycles. -/
@[simp] theorem arakelovCycleGenericDeg_smul_cycle (C : ArakelovCyclePairing p Z P PK)
    (a : ℝ) (z : Z) (L : P) :
    arakelovCycleGenericDeg C (a • z) L = a * arakelovCycleGenericDeg C z L := by
  simp [arakelovCycleGenericDeg]
/-- Degree-`p` scaling of generic degree in the line bundle. -/
@[simp] theorem arakelovCycleGenericDeg_smul_bundle (C : ArakelovCyclePairing p Z P PK)
    (z : Z) (t : ℝ) (L : P) :
    arakelovCycleGenericDeg C z (t • L) = t ^ p * arakelovCycleGenericDeg C z L := by
  rw [arakelovCycleGenericDeg, arakelovCycleGenericDeg]; simp only [map_smul]
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (C.genericDegree z).map_smul_univ (fun _ : Fin p ↦ t) (fun _ : Fin p ↦ C.res L)

/-- Slotwise additivity and homogeneity of `arakelovMixedCycleHeight`, plus permutation symmetry
under `IsArakelovCyclePairing`. -/
theorem arakelovMixedCycleHeight_multilinear (C : ArakelovCyclePairing p Z P PK)
    (hC : IsArakelovCyclePairing C) (z : Z) (L : Fin (p + 1) → P) :
    (∀ (i : Fin (p + 1)) (A B : P),
      arakelovMixedCycleHeight C z (Function.update L i (A + B)) =
        arakelovMixedCycleHeight C z (Function.update L i A) +
          arakelovMixedCycleHeight C z (Function.update L i B)) ∧
    (∀ (i : Fin (p + 1)) (t : ℝ) (A : P),
      arakelovMixedCycleHeight C z (Function.update L i (t • A)) =
        t * arakelovMixedCycleHeight C z (Function.update L i A)) ∧
    (∀ σ : Equiv.Perm (Fin (p + 1)),
      arakelovMixedCycleHeight C z (L ∘ σ) = arakelovMixedCycleHeight C z L) :=
  ⟨fun i A B ↦ (C.mixedHeight z).map_update_add L i A B,
    fun i t A ↦ by simp [arakelovMixedCycleHeight],
    fun σ ↦ hC.mixedHeight_symm z σ L⟩

/-- Canonical bridge: every cycle `z` in an `IsArakelovCyclePairing` induces a Deligne
`IsArithmeticPairing p (C.mixedHeight z) (C.genericDegree z) C.res C.constTwist`. -/
theorem isArithmeticPairing_of_isArakelovCyclePairing {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) (z : Z) :
    IsArithmeticPairing p (C.mixedHeight z) (C.genericDegree z) C.res C.constTwist :=
  ⟨MultilinearMap.isSymmetric_iff.mpr (hC.mixedHeight_symm z),
    MultilinearMap.isSymmetric_iff.mpr (hC.genericDegree_symm z),
    hC.res_constTwist, hC.mixedHeight_constTwist z⟩

/-- Canonical horizontal-plus-vertical cycle decomposition and height splitting. -/
theorem arakelovCycleHeight_horiz_add_vert {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) (z : Z) (L : P) :
    C.horizProj z + C.vertProj z = z ∧
      C.IsHorizontal (C.horizProj z) ∧
      C.IsVertical (C.vertProj z) ∧
      arakelovCycleHeight C z L =
        arakelovCycleHeight C (C.horizProj z) L + arakelovCycleHeight C (C.vertProj z) L := by
  have hsum : C.horizProj z + C.vertProj z = z := by simp
  refine ⟨hsum, hC.horizProj_idem z, ?_, ?_⟩
  · rw [ArakelovCyclePairing.isVertical_iff, ArakelovCyclePairing.vertProj_apply, map_sub,
      hC.horizProj_idem, sub_self]
  · conv_lhs => rw [← hsum]
    rw [arakelovCycleHeight_add_cycle]

/-- **Binomial Expansion of Arakelov Cycle Height in Line Bundles** and polynomial ray expansion. -/
theorem arakelovCycleHeight_add_bundle {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) (z : Z) (L M : P) (t : ℝ) :
    arakelovCycleHeight C z (L + M) =
      ∑ k ∈ Finset.range (p + 2),
        (Nat.choose (p + 1) k : ℝ) * mixedIntersectionSeq (C.mixedHeight z) L M k ∧
    arakelovCycleHeight C z (L + t • M) =
      ∑ k ∈ Finset.range (p + 2),
        (Nat.choose (p + 1) k : ℝ) * t ^ k * mixedIntersectionSeq (C.mixedHeight z) M L k := by
  have hsymm := (isArithmeticPairing_of_isArakelovCyclePairing hC z).isSymmetric
  exact ⟨evalDiag_add_eq_sum_mixedIntersectionSeq hsymm L M,
    evalDiag_add_smul_eq_sum hsymm L M t⟩

/-- **Derived Multilinear Generic-Fiber Degree Nonnegativity**: for an effective cycle `z` and
semipositive Hermitian line bundles `L : Fin p → P`, `0 ≤ C.genericDegree z (C.res ∘ L)` is derived
from `mixedHeight_nonneg`, `constTwist_nonneg_mem_semipositive`, and `mixedHeight_constTwist` at
`c = 1`. -/
theorem IsArakelovCyclePairing.genericDegree_nonneg {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) {z : Z} (hz : z ∈ C.effectiveCycles) (L : Fin p → P)
    (hL : ∀ i, L i ∈ C.semipositiveCone) :
    0 ≤ C.genericDegree z (C.res ∘ L) := by
  have hnn := hC.mixedHeight_nonneg hz (Fin.cons (C.constTwist 1) L)
    (Fin.cases (hC.constTwist_nonneg_mem_semipositive zero_le_one) hL)
  rwa [hC.mixedHeight_constTwist, one_mul] at hnn

/-- **Semipositive Nonnegativity and Derived Bounds on Effective Cycles** (axiomatizing the
mixed-height positivity of Bost--Gillet--Soulé 1994, Prop. 3.2.1): for `z ∈ C.effectiveCycles` and
`L ∈ C.semipositiveCone`, the pairing positivity axioms give nonnegativity of `h_L(z)`,
`h_L(horizProj z)`, and `h_L(vertProj z)`, from which we derive nonnegativity of
`arakelovCycleGenericDeg C z L`, the component upper bounds `h_L(horizProj z) ≤ h_L(z)` and
`h_L(vertProj z) ≤ h_L(z)`, and monotonicity of `c ↦ h_{L(c)}(z)` under constant-metric twists. -/
theorem arakelovCycleHeight_nonneg {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) {z : Z} (hz : z ∈ C.effectiveCycles)
    {L : P} (hL : L ∈ C.semipositiveCone) :
    0 ≤ arakelovCycleHeight C z L ∧
      0 ≤ arakelovCycleHeight C (C.horizProj z) L ∧
      0 ≤ arakelovCycleHeight C (C.vertProj z) L ∧
      0 ≤ arakelovCycleGenericDeg C z L ∧
      arakelovCycleHeight C (C.horizProj z) L ≤ arakelovCycleHeight C z L ∧
      arakelovCycleHeight C (C.vertProj z) L ≤ arakelovCycleHeight C z L ∧
      ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ →
        arakelovCycleHeight C z (C.twist L c₁) ≤ arakelovCycleHeight C z (C.twist L c₂) := by
  have hz0 : 0 ≤ arakelovCycleHeight C z L :=
    hC.mixedHeight_nonneg hz (fun _ ↦ L) (fun _ ↦ hL)
  have hh0 : 0 ≤ arakelovCycleHeight C (C.horizProj z) L :=
    hC.mixedHeight_nonneg (hC.horiz_mem_effective hz) (fun _ ↦ L) (fun _ ↦ hL)
  have hv0 : 0 ≤ arakelovCycleHeight C (C.vertProj z) L :=
    hC.mixedHeight_nonneg (hC.vert_mem_effective hz) (fun _ ↦ L) (fun _ ↦ hL)
  have hd0 : 0 ≤ arakelovCycleGenericDeg C z L :=
    hC.genericDegree_nonneg hz (fun _ ↦ L) (fun _ ↦ hL)
  have hsplit := (arakelovCycleHeight_horiz_add_vert hC z L).2.2.2
  refine ⟨hz0, hh0, hv0, hd0, by linarith, by linarith, fun {c₁ c₂} hc ↦ ?_⟩
  have hpair := isArithmeticPairing_of_isArakelovCyclePairing hC z
  have ht1 : arakelovCycleHeight C z (C.twist L c₁) =
      arakelovCycleHeight C z L + ((p + 1 : ℕ) : ℝ) * c₁ * arakelovCycleGenericDeg C z L :=
    evalDiag_add_constTwist hpair L c₁
  have ht2 : arakelovCycleHeight C z (C.twist L c₂) =
      arakelovCycleHeight C z L + ((p + 1 : ℕ) : ℝ) * c₂ * arakelovCycleGenericDeg C z L :=
    evalDiag_add_constTwist hpair L c₂
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (p + 1)) hd0]

/-- **Cycle Monotonicity**: if `z₂ - z₁` is effective and `L` is semipositive, then
$h_{\overline{L}}(z_1) \le h_{\overline{L}}(z_2)$; in particular both horizontal and vertical
parts of an effective cycle are bounded above by the total cycle height. -/
theorem arakelovCycleHeight_mono_cycle {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) {z₁ z₂ : Z} (hsub : z₂ - z₁ ∈ C.effectiveCycles)
    {L : P} (hL : L ∈ C.semipositiveCone) :
    arakelovCycleHeight C z₁ L ≤ arakelovCycleHeight C z₂ L := by
  have hnn := (arakelovCycleHeight_nonneg hC hsub hL).1
  rw [arakelovCycleHeight_sub_cycle] at hnn; linarith

/-- **Line-Bundle Monotonicity and Superadditivity under Semipositivity**: for an effective cycle
`z` and semipositive bundles `L₁, L₂`, if `L₂ - L₁ ∈ C.semipositiveCone` then
$h_{\overline{L}_1}(z) \le h_{\overline{L}_2}(z)$, and for all semipositive `L, M`,
$h_{\overline{L}}(z) + h_{\overline{M}}(z) \le h_{\overline{L} + \overline{M}}(z)$. -/
theorem arakelovCycleHeight_mono_and_superadd_bundle {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) {z : Z} (hz : z ∈ C.effectiveCycles) :
    (∀ {L₁ L₂ : P}, L₁ ∈ C.semipositiveCone → L₂ - L₁ ∈ C.semipositiveCone →
      arakelovCycleHeight C z L₁ ≤ arakelovCycleHeight C z L₂) ∧
    (∀ {L M : P}, L ∈ C.semipositiveCone → M ∈ C.semipositiveCone →
      arakelovCycleHeight C z L + arakelovCycleHeight C z M ≤
        arakelovCycleHeight C z (L + M)) := by
  have hnef : IsArithNefCone p (C.mixedHeight z) (C.genericDegree z) C.res C.constTwist
      C.semipositiveCone.toConvexCone :=
    ⟨fun _ hc ↦ hC.constTwist_nonneg_mem_semipositive hc,
      fun L hL ↦ hC.genericDegree_nonneg hz L hL,
      fun L hL ↦ hC.mixedHeight_nonneg hz L hL⟩
  refine ⟨fun hL₁ hsub ↦ evalDiag_le_of_sub_mem hnef hL₁ hsub, fun {L M} hL hM ↦ ?_⟩
  rw [(arakelovCycleHeight_add_bundle hC z L M 0).1]
  have hpair : ({0, p + 1} : Finset ℕ) ⊆ Finset.range (p + 2) := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_range.mpr (by omega),
      Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))⟩
  have hnn : ∀ k ∈ Finset.range (p + 2), k ∉ ({0, p + 1} : Finset ℕ) →
      0 ≤ (Nat.choose (p + 1) k : ℝ) * mixedIntersectionSeq (C.mixedHeight z) L M k := fun k _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (by
      rw [mixedIntersectionSeq_def]
      exact hC.mixedHeight_nonneg hz _ fun _ ↦ by split_ifs <;> assumption)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair hnn
  rw [Finset.sum_pair (Nat.succ_ne_zero p).symm, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, one_mul, mixedIntersectionSeq_zero, mixedIntersectionSeq_self,
    MultilinearMap.evalDiag_apply, MultilinearMap.evalDiag_apply, add_comm] at hsum
  exact hsum

/-- **Constant-Metric Twist Covariance and Vertical Invariance** (Bost--Gillet--Soulé 1994,
Prop. 3.2.1): shifting `L` by `constTwist c` adds `(p + 1) * c * deg_L(z_hor)` to the cycle height,
leaving every vertical cycle strictly invariant. -/
theorem arakelovCycleHeight_constTwist {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) (z : Z) (L : P) (c : ℝ) :
    arakelovCycleHeight C z (C.twist L c) =
      arakelovCycleHeight C z L + ((p + 1 : ℕ) : ℝ) * c * arakelovCycleGenericDeg C z L ∧
    arakelovCycleGenericDeg C z L = arakelovCycleGenericDeg C (C.horizProj z) L ∧
    (C.IsVertical z → arakelovCycleGenericDeg C z L = 0 ∧
      arakelovCycleHeight C z (C.twist L c) = arakelovCycleHeight C z L) := by
  have hpair := isArithmeticPairing_of_isArakelovCyclePairing hC z
  have htw : arakelovCycleHeight C z (C.twist L c) =
      arakelovCycleHeight C z L + ((p + 1 : ℕ) : ℝ) * c * arakelovCycleGenericDeg C z L :=
    evalDiag_add_constTwist hpair L c
  have hvert_deg : arakelovCycleGenericDeg C (C.vertProj z) L = 0 := by
    have hv : C.horizProj (C.vertProj z) = 0 := (arakelovCycleHeight_horiz_add_vert hC z L).2.2.1
    rw [arakelovCycleGenericDeg, hC.genericDegree_vertical _ hv]; rfl
  have hdeg_eq : arakelovCycleGenericDeg C z L = arakelovCycleGenericDeg C (C.horizProj z) L := by
    have hsum := (arakelovCycleHeight_horiz_add_vert hC z L).1
    conv_lhs => rw [← hsum]
    rw [arakelovCycleGenericDeg_add_cycle, hvert_deg, add_zero]
  refine ⟨htw, hdeg_eq, fun hzv ↦ ?_⟩
  have h0 : arakelovCycleGenericDeg C z L = 0 := by
    rw [arakelovCycleGenericDeg, hC.genericDegree_vertical z hzv]; rfl
  exact ⟨h0, by rw [htw, h0, mul_zero, add_zero]⟩

/-- **Bridge to `SuccessiveMinima.normalizedArithHeight`**, shift covariance under constant twists,
and nonzero scaling homogeneity of `arakelovNormalizedCycleHeight`. -/
theorem arakelovNormalizedCycleHeight_eq_and_laws {C : ArakelovCyclePairing p Z P PK}
    (hC : IsArakelovCyclePairing C) (z : Z) (L : P) :
    arakelovNormalizedCycleHeight C z L =
      normalizedArithHeight (fun _ : Z ↦ p) (arakelovCycleHeight C)
        (arakelovCycleGenericDeg C) z L ∧
    (arakelovCycleGenericDeg C z L ≠ 0 → ∀ c : ℝ,
      arakelovNormalizedCycleHeight C z (C.twist L c) =
        arakelovNormalizedCycleHeight C z L + c) ∧
    (∀ t : ℝ, t ≠ 0 →
      arakelovNormalizedCycleHeight C z (t • L) = t * arakelovNormalizedCycleHeight C z L) := by
  refine ⟨rfl, fun hdeg c ↦ ?_, fun t ht ↦ ?_⟩
  · have hdeg_tw : arakelovCycleGenericDeg C z (C.twist L c) = arakelovCycleGenericDeg C z L := by
      simp [arakelovCycleGenericDeg, ArakelovCyclePairing.twist, hC.res_constTwist]
    exact normalizedArithHeight_constTwist (fun _ : Z ↦ p) (arakelovCycleHeight C)
      (arakelovCycleGenericDeg C) (twist := C.twist) c hdeg hdeg_tw
      (arakelovCycleHeight_constTwist hC z L c).1
  · exact normalizedArithHeight_smul (fun _ : Z ↦ p) (arakelovCycleHeight C)
      (arakelovCycleGenericDeg C) ht (arakelovCycleGenericDeg_smul_bundle C z t L)
      (arakelovCycleHeight_smul_bundle C z t L)

end CycleHeightCalculus

/-! ### Section 3: Morphisms, Projection Formula, and Functoriality -/

section ProjectionFormula

variable {p : ℕ}
variable {ZX PX PKX ZY PY PKY ZW PW PKW : Type*}
variable [AddCommGroup ZX] [Module ℝ ZX] [AddCommGroup PX] [Module ℝ PX]
variable [AddCommGroup PKX] [Module ℝ PKX]
variable [AddCommGroup ZY] [Module ℝ ZY] [AddCommGroup PY] [Module ℝ PY]
variable [AddCommGroup PKY] [Module ℝ PKY]
variable [AddCommGroup ZW] [Module ℝ ZW] [AddCommGroup PW] [Module ℝ PW]
variable [AddCommGroup PKW] [Module ℝ PKW]

/-- Pure-data morphism between Arakelov cycle height pairings, recording cycle pushforward `f_*`,
arithmetic Picard pullback `f^*`, and generic-fiber Picard pullback `f_K^*`. -/
structure ArakelovCycleMorphism (CX : ArakelovCyclePairing p ZX PX PKX)
    (CY : ArakelovCyclePairing p ZY PY PKY) where
  /-- Cycle pushforward $f_* : Z_X \to_{\mathbb{R}} Z_Y$. -/
  pushforward : ZX →ₗ[ℝ] ZY
  /-- Hermitian line-bundle pullback $f^* : P_Y \to_{\mathbb{R}} P_X$. -/
  pullback : PY →ₗ[ℝ] PX
  /-- Generic-fiber line-bundle pullback $f_K^* : P_{K,Y} \to_{\mathbb{R}} P_{K,X}$. -/
  pullbackK : PKY →ₗ[ℝ] PKX

/-- Predicate characterizing a proper morphism of arithmetic varieties compatible with Arakelov
cycle height pairings (Bost--Gillet--Soulé 1994, Prop. 2.3.1(iv); Moriwaki 2000, Prop. 1.2):
diagonal cycle-height adjunction $h_{f^*\overline{L}}(z) = h_{\overline{L}}(f_* z)$, generic-fiber
compatibility, preservation of constant-metric twists, and stability of effective cycles and
semipositive metrics. Mixed-height and generic-fiber projection formulas are derived non-trivially
via symmetric multilinear polarization in `arakelovCycleHeight_projection_formula`. -/
structure IsArakelovCycleMorphism {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY}
    (f : ArakelovCycleMorphism CX CY) : Prop where
  /-- Diagonal cycle-height adjunction:
  $h_{f^*\overline{L}}(z) = h_{\overline{L}}(f_* z)$. -/
  height_pullback : ∀ (z : ZX) (L : PY),
    CX.mixedHeight z (fun _ ↦ f.pullback L) = CY.mixedHeight (f.pushforward z) (fun _ ↦ L)
  /-- Compatibility of pullback with generic-fiber restriction. -/
  res_pullback : ∀ L : PY, CX.res (f.pullback L) = f.pullbackK (CY.res L)
  /-- Pullback preserves constant-metric twists. -/
  pullback_constTwist : ∀ c : ℝ, f.pullback (CY.constTwist c) = CX.constTwist c
  /-- Pushforward sends effective cycles to effective cycles. -/
  pushforward_effective : ∀ {z : ZX}, z ∈ CX.effectiveCycles → f.pushforward z ∈ CY.effectiveCycles
  /-- Pullback sends semipositive Hermitian line bundles to semipositive Hermitian line bundles. -/
  pullback_semipositive : ∀ {L : PY}, L ∈ CY.semipositiveCone → f.pullback L ∈ CX.semipositiveCone

/-- Conjunction characterization of `IsArakelovCycleMorphism`. -/
theorem isArakelovCycleMorphism_iff {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY} (f : ArakelovCycleMorphism CX CY) :
    IsArakelovCycleMorphism f ↔
      (∀ (z : ZX) (L : PY),
        CX.mixedHeight z (fun _ ↦ f.pullback L) = CY.mixedHeight (f.pushforward z) (fun _ ↦ L)) ∧
      (∀ L : PY, CX.res (f.pullback L) = f.pullbackK (CY.res L)) ∧
      (∀ c : ℝ, f.pullback (CY.constTwist c) = CX.constTwist c) ∧
      (∀ {z : ZX}, z ∈ CX.effectiveCycles → f.pushforward z ∈ CY.effectiveCycles) ∧
      (∀ {L : PY}, L ∈ CY.semipositiveCone → f.pullback L ∈ CX.semipositiveCone) :=
  ⟨fun h ↦ ⟨h.height_pullback, h.res_pullback, h.pullback_constTwist,
      h.pushforward_effective, h.pullback_semipositive⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Identity morphism on an `ArakelovCyclePairing`. -/
@[expose] def ArakelovCycleMorphism.id (C : ArakelovCyclePairing p ZX PX PKX) :
    ArakelovCycleMorphism C C where
  pushforward := LinearMap.id
  pullback := LinearMap.id
  pullbackK := LinearMap.id

/-- Composition `g.comp f` of Arakelov cycle morphisms `f : CX → CY` and `g : CY → CW`. -/
@[expose] def ArakelovCycleMorphism.comp {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY} {CW : ArakelovCyclePairing p ZW PW PKW}
    (g : ArakelovCycleMorphism CY CW) (f : ArakelovCycleMorphism CX CY) :
    ArakelovCycleMorphism CX CW where
  pushforward := g.pushforward.comp f.pushforward
  pullback := f.pullback.comp g.pullback
  pullbackK := f.pullbackK.comp g.pullbackK

/-- Pushforward evaluation for `ArakelovCycleMorphism.id`. -/
@[simp] theorem ArakelovCycleMorphism.id_pushforward (C : ArakelovCyclePairing p ZX PX PKX)
    (z : ZX) : (ArakelovCycleMorphism.id C).pushforward z = z := rfl
/-- Pullback evaluation for `ArakelovCycleMorphism.id`. -/
@[simp] theorem ArakelovCycleMorphism.id_pullback (C : ArakelovCyclePairing p ZX PX PKX)
    (L : PX) : (ArakelovCycleMorphism.id C).pullback L = L := rfl
/-- Generic-fiber pullback evaluation for `ArakelovCycleMorphism.id`. -/
@[simp] theorem ArakelovCycleMorphism.id_pullbackK (C : ArakelovCyclePairing p ZX PX PKX)
    (L : PKX) : (ArakelovCycleMorphism.id C).pullbackK L = L := rfl
/-- Pushforward evaluation for `ArakelovCycleMorphism.comp`. -/
@[simp] theorem ArakelovCycleMorphism.comp_pushforward {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY} {CW : ArakelovCyclePairing p ZW PW PKW}
    (g : ArakelovCycleMorphism CY CW) (f : ArakelovCycleMorphism CX CY) (z : ZX) :
    (g.comp f).pushforward z = g.pushforward (f.pushforward z) := rfl
/-- Pullback evaluation for `ArakelovCycleMorphism.comp`. -/
@[simp] theorem ArakelovCycleMorphism.comp_pullback {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY} {CW : ArakelovCyclePairing p ZW PW PKW}
    (g : ArakelovCycleMorphism CY CW) (f : ArakelovCycleMorphism CX CY) (L : PW) :
    (g.comp f).pullback L = f.pullback (g.pullback L) := rfl
/-- Generic-fiber pullback evaluation for `ArakelovCycleMorphism.comp`. -/
@[simp] theorem ArakelovCycleMorphism.comp_pullbackK {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY} {CW : ArakelovCyclePairing p ZW PW PKW}
    (g : ArakelovCycleMorphism CY CW) (f : ArakelovCycleMorphism CX CY) (L : PKW) :
    (g.comp f).pullbackK L = f.pullbackK (g.pullbackK L) := rfl

/-- Identity and composition preserve `IsArakelovCycleMorphism`. -/
theorem isArakelovCycleMorphism_id_and_comp {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY} {CW : ArakelovCyclePairing p ZW PW PKW}
    {f : ArakelovCycleMorphism CX CY} {g : ArakelovCycleMorphism CY CW}
    (hf : IsArakelovCycleMorphism f) (hg : IsArakelovCycleMorphism g) :
    IsArakelovCycleMorphism (ArakelovCycleMorphism.id CX) ∧
      IsArakelovCycleMorphism (g.comp f) := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ h, fun h ↦ h⟩,
    ⟨fun z L ↦ ?_, fun L ↦ ?_, fun c ↦ ?_, fun hz ↦ hg.pushforward_effective
      (hf.pushforward_effective hz), fun hL ↦ hf.pullback_semipositive
      (hg.pullback_semipositive hL)⟩⟩
  · change CX.mixedHeight z (fun _ ↦ f.pullback (g.pullback L)) =
      CW.mixedHeight (g.pushforward (f.pushforward z)) (fun _ ↦ L)
    rw [hf.height_pullback, hg.height_pullback]
  · change CX.res (f.pullback (g.pullback L)) = f.pullbackK (g.pullbackK (CW.res L))
    rw [hf.res_pullback, hg.res_pullback]
  · change f.pullback (g.pullback (CW.constTwist c)) = CX.constTwist c
    rw [hg.pullback_constTwist, hf.pullback_constTwist]

/-- **Arakelov Cycle Height Projection Formula** (Bost--Gillet--Soulé 1994, Prop. 2.3.1(iv);
Moriwaki 2000, Prop. 1.2): for any proper morphism `f` satisfying `IsArakelovCycleMorphism f`
between valid Arakelov cycle pairings `hX`, `hY`:
1. $h_{f^* \overline{L}}(Z) = h_{\overline{L}}(f_* Z)$,
2. **mixed-height projection via symmetric polarization**:
   $\widehat{\deg}(f^*\overline{L}_0 \cdots f^*\overline{L}_p \mid Z) =
   \widehat{\deg}(\overline{L}_0 \cdots \overline{L}_p \mid f_* Z)$, deduced non-trivially from
   diagonal height adjunction (`hf.height_pullback`) together with permutation symmetry (`hX`, `hY`)
   and multilinearity via `MultilinearMap.IsSymmetric.eq_of_evalDiag_eq`,
3. if $f_* Z = d_f \cdot W$, then $h_{f^* \overline{L}}(Z) = d_f \cdot h_{\overline{L}}(W)$, and
4. the generic-fiber degree projection formula $\deg_{f^* L}(Z_K) = \deg_L((f_* Z)_K)$ follows
   from the polarized mixed-height identity evaluated at `constTwist 1`. -/
theorem arakelovCycleHeight_projection_formula {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY}
    (hX : IsArakelovCyclePairing CX) (hY : IsArakelovCyclePairing CY)
    {f : ArakelovCycleMorphism CX CY} (hf : IsArakelovCycleMorphism f)
    (z : ZX) (L : PY) :
    arakelovCycleHeight CX z (f.pullback L) = arakelovCycleHeight CY (f.pushforward z) L ∧
      (∀ T : Fin (p + 1) → PY,
        arakelovMixedCycleHeight CX z (f.pullback ∘ T) =
          arakelovMixedCycleHeight CY (f.pushforward z) T) ∧
      (∀ {d_f : ℝ} {w : ZY}, f.pushforward z = d_f • w →
        arakelovCycleHeight CX z (f.pullback L) = d_f * arakelovCycleHeight CY w L) ∧
      arakelovCycleGenericDeg CX z (f.pullback L) =
        arakelovCycleGenericDeg CY (f.pushforward z) L := by
  have hself : arakelovCycleHeight CX z (f.pullback L) =
      arakelovCycleHeight CY (f.pushforward z) L :=
    hf.height_pullback z L
  let M₁ : (Fin (p + 1) → PY) →ₘₗ[ℝ] ℝ :=
    (CX.mixedHeight z).compLinearMap (fun _ : Fin (p + 1) ↦ f.pullback)
  let M₂ : (Fin (p + 1) → PY) →ₘₗ[ℝ] ℝ := CY.mixedHeight (f.pushforward z)
  have hM₁ : M₁.IsSymmetric := MultilinearMap.isSymmetric_iff.mpr fun σ T ↦ by
    simpa [M₁, Function.comp_def] using hX.mixedHeight_symm z σ (f.pullback ∘ T)
  have hM₂ : M₂.IsSymmetric := MultilinearMap.isSymmetric_iff.mpr (hY.mixedHeight_symm _)
  have hdiag : M₁.evalDiag = M₂.evalDiag := funext fun M ↦ hf.height_pullback z M
  have hM : M₁ = M₂ := MultilinearMap.IsSymmetric.eq_of_evalDiag_eq hM₁ hM₂ hdiag
  have hmixed : ∀ T : Fin (p + 1) → PY,
      arakelovMixedCycleHeight CX z (f.pullback ∘ T) =
        arakelovMixedCycleHeight CY (f.pushforward z) T := fun T ↦ by
    simpa [arakelovMixedCycleHeight, M₁, M₂, Function.comp_def] using DFunLike.congr_fun hM T
  have hdeg : arakelovCycleGenericDeg CX z (f.pullback L) =
      arakelovCycleGenericDeg CY (f.pushforward z) L := by
    have h1 := hmixed (Fin.cons (CY.constTwist 1) (fun _ : Fin p ↦ L))
    have hcomp : f.pullback ∘ Fin.cons (CY.constTwist 1) (fun _ : Fin p ↦ L) =
        Fin.cons (CX.constTwist 1) (fun _ : Fin p ↦ f.pullback L) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i
      · simp [hf.pullback_constTwist]
      · simp
    rw [arakelovMixedCycleHeight, arakelovMixedCycleHeight, hcomp,
      hX.mixedHeight_constTwist, hY.mixedHeight_constTwist, one_mul, one_mul] at h1
    simpa [arakelovCycleGenericDeg, Function.comp_def] using h1
  refine ⟨hself, hmixed, fun hw ↦ ?_, hdeg⟩
  rw [hself, hw, arakelovCycleHeight_smul_cycle]

/-- Normalized Arakelov cycle height projection invariance: $\widehat{h}_{f^* \overline{L}}(Z) =
\widehat{h}_{\overline{L}}(f_* Z)$, and if $f_* Z = d_f \cdot W$ with $d_f \ne 0$, then
$\widehat{h}_{f^* \overline{L}}(Z) = \widehat{h}_{\overline{L}}(W)$. -/
theorem arakelovNormalizedCycleHeight_projection_formula {CX : ArakelovCyclePairing p ZX PX PKX}
    {CY : ArakelovCyclePairing p ZY PY PKY}
    (hX : IsArakelovCyclePairing CX) (hY : IsArakelovCyclePairing CY)
    {f : ArakelovCycleMorphism CX CY} (hf : IsArakelovCycleMorphism f)
    (z : ZX) (L : PY) :
    arakelovNormalizedCycleHeight CX z (f.pullback L) =
        arakelovNormalizedCycleHeight CY (f.pushforward z) L ∧
      ∀ {d_f : ℝ} {w : ZY}, d_f ≠ 0 → f.pushforward z = d_f • w →
        arakelovNormalizedCycleHeight CX z (f.pullback L) =
          arakelovNormalizedCycleHeight CY w L := by
  have hproj := arakelovCycleHeight_projection_formula hX hY hf z L
  have heq : arakelovNormalizedCycleHeight CX z (f.pullback L) =
      arakelovNormalizedCycleHeight CY (f.pushforward z) L := by
    rw [arakelovNormalizedCycleHeight, arakelovNormalizedCycleHeight, hproj.1, hproj.2.2.2]
  refine ⟨heq, fun {d_f w} hdf hw ↦ ?_⟩
  rw [heq, hw, arakelovNormalizedCycleHeight, arakelovNormalizedCycleHeight,
    arakelovCycleHeight_smul_cycle, arakelovCycleGenericDeg_smul_cycle,
    show ((p + 1 : ℕ) : ℝ) * (d_f * arakelovCycleGenericDeg CY w L) =
      d_f * (((p + 1 : ℕ) : ℝ) * arakelovCycleGenericDeg CY w L) by ring,
    mul_div_mul_left _ _ hdf]

end ProjectionFormula

/-! ### Section 4: Canonical Gillet--Soulé Arithmetic Chow Ring Realization -/

section ArithmeticChowBridge

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]

/-- Canonical cycle height pairing built from a Gillet--Soulé arithmetic Chow ring
`(arithDeg, chern, complexInt, pureArchClosed)`, a horizontal cycle projection `horizProj`,
an effective cycle cone `effCycles`, and a semipositive bundle cone `semiCone`. -/
@[expose] def chowCyclePairing (p : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) (chern : R →ₐ[ℝ] Ω)
    (complexInt : Ω →ₗ[ℝ] ℝ) (pureArchClosed : Ω →ₗ[ℝ] R)
    (horizProj : R →ₗ[ℝ] R) (effCycles semiCone : PointedCone ℝ R) :
    ArakelovCyclePairing p R R Ω where
  mixedHeight :=
    { toFun := fun z ↦
        (arithDeg.comp (LinearMap.mulLeft ℝ z)).compMultilinearMap
          (MultilinearMap.mkPiAlgebra ℝ (Fin (p + 1)) R)
      map_add' := fun z₁ z₂ ↦ by ext L; simp [add_mul, map_add]
      map_smul' := fun a z ↦ by ext L; simp [map_smul] }
  genericDegree :=
    { toFun := fun z ↦
        (complexInt.comp (LinearMap.mulLeft ℝ (chern z))).compMultilinearMap
          (MultilinearMap.mkPiAlgebra ℝ (Fin p) Ω)
      map_add' := fun z₁ z₂ ↦ by ext L; simp [map_add, add_mul]
      map_smul' := fun a z ↦ by ext L; simp [map_smul] }
  res := chern.toLinearMap
  constTwist := constMetricLinearMap pureArchClosed
  horizProj := horizProj
  effectiveCycles := effCycles
  semipositiveCone := semiCone

/-- Explicit formula for `arakelovCycleHeight` in a Gillet--Soulé arithmetic Chow ring:
$h_{\overline{L}}(z) = \widehat{\deg}(z \cdot \overline{L}^{p + 1})$. -/
@[simp] theorem arakelovCycleHeight_chowCyclePairing (p : ℕ) (arithDeg : R →ₗ[ℝ] ℝ)
    (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ) (pureArchClosed : Ω →ₗ[ℝ] R)
    (horizProj : R →ₗ[ℝ] R) (effCycles semiCone : PointedCone ℝ R) (z L : R) :
    arakelovCycleHeight (chowCyclePairing p arithDeg chern complexInt pureArchClosed
        horizProj effCycles semiCone) z L = arithDeg (z * L ^ (p + 1)) := by
  simp [arakelovCycleHeight, chowCyclePairing]

/-- Explicit formula for `arakelovCycleGenericDeg` in an arithmetic Chow ring:
$\deg_L(z_K) = \int \mathrm{ch}(z)\,\mathrm{ch}(L)^p$. -/
@[simp] theorem arakelovCycleGenericDeg_chowCyclePairing (p : ℕ) (arithDeg : R →ₗ[ℝ] ℝ)
    (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ) (pureArchClosed : Ω →ₗ[ℝ] R)
    (horizProj : R →ₗ[ℝ] R) (effCycles semiCone : PointedCone ℝ R) (z L : R) :
    arakelovCycleGenericDeg (chowCyclePairing p arithDeg chern complexInt pureArchClosed
        horizProj effCycles semiCone) z L = complexInt (chern z * chern L ^ p) := by
  simp [arakelovCycleGenericDeg, chowCyclePairing]

/-- **Gillet--Soulé Arithmetic Chow Ring Cycle Pairing Verification**: any `IsArithmeticChowRing`
equipped with compatible horizontal projection and positivity cones satisfies
`IsArakelovCyclePairing`. -/
theorem isArakelovCyclePairing_chow {dim : ℕ} (p : ℕ)
    {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]
    {horizProj : R →ₗ[ℝ] R} {effCycles semiCone : PointedCone ℝ R}
    (hidem : ∀ z : R, horizProj (horizProj z) = horizProj z)
    (hvert : ∀ z : R, horizProj z = 0 → chern z = 0)
    (hheff : ∀ {z : R}, z ∈ effCycles → horizProj z ∈ effCycles)
    (hveff : ∀ {z : R}, z ∈ effCycles → z - horizProj z ∈ effCycles)
    (htw : ∀ {c : ℝ}, 0 ≤ c → constMetric pureArchClosed c ∈ semiCone)
    (hmnn : ∀ {z : R}, z ∈ effCycles → ∀ L : Fin (p + 1) → R,
      (∀ i, L i ∈ semiCone) → 0 ≤ arithDeg (z * ∏ i, L i)) :
    IsArakelovCyclePairing (chowCyclePairing p arithDeg chern complexInt pureArchClosed
        horizProj effCycles semiCone) := by
  refine ⟨fun z σ L ↦ ?_, fun z σ L ↦ ?_, fun c ↦ ?_, fun z c L ↦ ?_, hidem, fun z hz ↦ ?_,
    hheff, hveff, fun hc ↦ ?_, fun hz L hL ↦ hmnn hz L hL⟩
  · simp only [chowCyclePairing, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      MultilinearMap.mkPiAlgebra_apply]
    congr 2; exact Equiv.prod_comp σ L
  · simp only [chowCyclePairing, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      MultilinearMap.mkPiAlgebra_apply]
    congr 2; exact Equiv.prod_comp σ L
  · simp only [chowCyclePairing, AlgHom.toLinearMap_apply, constMetricLinearMap_apply]
    rw [constMetric_def, hA.chern_pureArchClosed]
  · simp only [chowCyclePairing, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Function.comp_apply, AlgHom.toLinearMap_apply, constMetricLinearMap_apply]
    rw [show z * (constMetric pureArchClosed c * ∏ i : Fin p, L i) =
      (z * ∏ i : Fin p, L i) * pureArchClosed (c • (1 : Ω)) by rw [constMetric_def]; ring,
      hA.mul_pureArchClosed, hA.arithDeg_pureArchClosed, mul_smul_comm, mul_one, map_smul,
      smul_eq_mul, map_mul, map_prod]
  · ext L; simp [chowCyclePairing, hvert z hz]
  · simpa [chowCyclePairing, constMetricLinearMap_apply] using htw hc

section ChowRingMorphism

variable {RX ΩX RY ΩY : Type*}
variable [CommRing RX] [Algebra ℝ RX] [CommRing ΩX] [Algebra ℝ ΩX]
variable [CommRing RY] [Algebra ℝ RY] [CommRing ΩY] [Algebra ℝ ΩY]

/-- Canonical `ArakelovCycleMorphism` between two Gillet--Soulé arithmetic Chow ring cycle pairings
induced by a cycle pushforward `push : RX →ₗ[ℝ] RY`, an algebra pullback `pull : RY →ₐ[ℝ] RX`, and
a closed-form algebra pullback `pullForm : ΩY →ₐ[ℝ] ΩX`. -/
@[expose] def chowCycleMorphism (p : ℕ)
    (arithDegX : RX →ₗ[ℝ] ℝ) (chernX : RX →ₐ[ℝ] ΩX) (complexIntX : ΩX →ₗ[ℝ] ℝ)
    (pureArchClosedX : ΩX →ₗ[ℝ] RX) (horizProjX : RX →ₗ[ℝ] RX)
    (effCyclesX semiConeX : PointedCone ℝ RX)
    (arithDegY : RY →ₗ[ℝ] ℝ) (chernY : RY →ₐ[ℝ] ΩY) (complexIntY : ΩY →ₗ[ℝ] ℝ)
    (pureArchClosedY : ΩY →ₗ[ℝ] RY) (horizProjY : RY →ₗ[ℝ] RY)
    (effCyclesY semiConeY : PointedCone ℝ RY)
    (push : RX →ₗ[ℝ] RY) (pull : RY →ₐ[ℝ] RX) (pullForm : ΩY →ₐ[ℝ] ΩX) :
    ArakelovCycleMorphism
      (chowCyclePairing p arithDegX chernX complexIntX pureArchClosedX horizProjX
        effCyclesX semiConeX)
      (chowCyclePairing p arithDegY chernY complexIntY pureArchClosedY horizProjY
        effCyclesY semiConeY) where
  pushforward := push
  pullback := pull.toLinearMap
  pullbackK := pullForm.toLinearMap

/-- **Gillet--Soulé Arithmetic Chow Ring Morphism Verification**: a Chow ring pullback
`pull : RY →ₐ[ℝ] RX` and cycle pushforward `push : RX →ₗ[ℝ] RY` satisfying only the 1-slot ring
projection adjunction `push (x * pull y) = push x * y` and arithmetic degree covariance
`arithDegX x = arithDegY (push x)` (together with Chern-form, purely archimedean, and cone
compatibility) satisfy `IsArakelovCycleMorphism`. -/
theorem isArakelovCycleMorphism_chow (p : ℕ)
    {arithDegX : RX →ₗ[ℝ] ℝ} {chernX : RX →ₐ[ℝ] ΩX} (complexIntX : ΩX →ₗ[ℝ] ℝ)
    {pureArchClosedX : ΩX →ₗ[ℝ] RX} (horizProjX : RX →ₗ[ℝ] RX)
    {effCyclesX semiConeX : PointedCone ℝ RX}
    {arithDegY : RY →ₗ[ℝ] ℝ} {chernY : RY →ₐ[ℝ] ΩY} (complexIntY : ΩY →ₗ[ℝ] ℝ)
    {pureArchClosedY : ΩY →ₗ[ℝ] RY} (horizProjY : RY →ₗ[ℝ] RY)
    {effCyclesY semiConeY : PointedCone ℝ RY}
    {push : RX →ₗ[ℝ] RY} {pull : RY →ₐ[ℝ] RX} {pullForm : ΩY →ₐ[ℝ] ΩX}
    (hproj : ∀ (x : RX) (y : RY), push (x * pull y) = push x * y)
    (hdeg : ∀ x : RX, arithDegX x = arithDegY (push x))
    (hchern : ∀ y : RY, chernX (pull y) = pullForm (chernY y))
    (hpure : ∀ α : ΩY, pull (pureArchClosedY α) = pureArchClosedX (pullForm α))
    (heff : ∀ {z : RX}, z ∈ effCyclesX → push z ∈ effCyclesY)
    (hsemi : ∀ {L : RY}, L ∈ semiConeY → pull L ∈ semiConeX) :
    IsArakelovCycleMorphism (chowCycleMorphism p arithDegX chernX complexIntX pureArchClosedX
      horizProjX effCyclesX semiConeX arithDegY chernY complexIntY pureArchClosedY horizProjY
      effCyclesY semiConeY push pull pullForm) := by
  refine ⟨fun z L ↦ ?_, fun L ↦ hchern L, fun c ↦ ?_, fun hz ↦ heff hz, fun hL ↦ hsemi hL⟩
  · simp only [chowCyclePairing, chowCycleMorphism, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← map_pow, hdeg, hproj]
  · simp only [chowCyclePairing, chowCycleMorphism, AlgHom.toLinearMap_apply,
      constMetricLinearMap_apply, constMetric_def]
    rw [hpure, map_smul, map_one]

/-- **Arithmetic Chow Ring Projection Formula from 1-Slot Ring Adjunction**: on any pair of
`IsArithmeticChowRing`s, a cycle pushforward `push : RX →ₗ[ℝ] RY` and algebra pullbacks
`pull : RY →ₐ[ℝ] RX`, `pullForm : ΩY →ₐ[ℝ] ΩX` satisfying only the 1-slot ring projection
adjunction `push (x * pull y) = push x * y`, arithmetic degree covariance
`arithDegX x = arithDegY (push x)`, and `pull (pureArchClosedY α) = pureArchClosedX (pullForm α)`
unconditionally satisfy:
1. diagonal cycle-height projection $\widehat{\deg}_X(z \cdot (f^* L)^{p+1}) =
   \widehat{\deg}_Y(f_* z \cdot L^{p+1})$,
2. mixed cycle-height projection via `map_prod`:
   $\widehat{\deg}_X(z \cdot \prod_i f^* T_i) = \widehat{\deg}_Y(f_* z \cdot \prod_i T_i)$,
3. finite-morphism degree scaling when $f_* z = d_f \cdot w$, and
4. generic-fiber degree projection $\int_X \mathrm{ch}_X(z)\,\mathrm{ch}_X(f^* L)^p =
   \int_Y \mathrm{ch}_Y(f_* z)\,\mathrm{ch}_Y(L)^p$, derived from `IsArithmeticChowRing`. -/
theorem chowCycleHeight_projection_of_adj {dimX dimY : ℕ}
    {arithDegX : RX →ₗ[ℝ] ℝ} {chernX : RX →ₐ[ℝ] ΩX} {complexIntX : ΩX →ₗ[ℝ] ℝ}
    {pureArchClosedX : ΩX →ₗ[ℝ] RX}
    [hAX : IsArithmeticChowRing dimX arithDegX chernX complexIntX pureArchClosedX]
    {arithDegY : RY →ₗ[ℝ] ℝ} {chernY : RY →ₐ[ℝ] ΩY} {complexIntY : ΩY →ₗ[ℝ] ℝ}
    {pureArchClosedY : ΩY →ₗ[ℝ] RY}
    [hAY : IsArithmeticChowRing dimY arithDegY chernY complexIntY pureArchClosedY]
    (push : RX →ₗ[ℝ] RY) (pull : RY →ₐ[ℝ] RX) (pullForm : ΩY →ₐ[ℝ] ΩX)
    (hproj : ∀ (x : RX) (y : RY), push (x * pull y) = push x * y)
    (hdeg : ∀ x : RX, arithDegX x = arithDegY (push x))
    (hpure : ∀ α : ΩY, pull (pureArchClosedY α) = pureArchClosedX (pullForm α))
    (p : ℕ) (z : RX) (L : RY) :
    arithDegX (z * pull L ^ (p + 1)) = arithDegY (push z * L ^ (p + 1)) ∧
      (∀ T : Fin (p + 1) → RY,
        arithDegX (z * ∏ i, pull (T i)) = arithDegY (push z * ∏ i, T i)) ∧
      (∀ {d_f : ℝ} {w : RY}, push z = d_f • w →
        arithDegX (z * pull L ^ (p + 1)) = d_f * arithDegY (w * L ^ (p + 1))) ∧
      complexIntX (chernX z * chernX (pull L) ^ p) =
        complexIntY (chernY (push z) * chernY L ^ p) := by
  have hadj : ∀ (x : RX) (y : RY), arithDegX (x * pull y) = arithDegY (push x * y) :=
    fun x y ↦ by rw [hdeg, hproj]
  have hself : arithDegX (z * pull L ^ (p + 1)) = arithDegY (push z * L ^ (p + 1)) := by
    rw [← map_pow, hadj]
  have hmixed : ∀ T : Fin (p + 1) → RY,
      arithDegX (z * ∏ i, pull (T i)) = arithDegY (push z * ∏ i, T i) := fun T ↦ by
    rw [← map_prod, hadj]
  have hgen : complexIntX (chernX z * chernX (pull L) ^ p) =
      complexIntY (chernY (push z) * chernY L ^ p) := by
    have hp1 : pull (pureArchClosedY 1) = pureArchClosedX 1 := by rw [hpure, map_one]
    calc
      complexIntX (chernX z * chernX (pull L) ^ p)
          = complexIntX (chernX (z * pull L ^ p) * 1) := by simp
      _ = arithDegX ((z * pull L ^ p) * pureArchClosedX 1) := by
            rw [hAX.mul_pureArchClosed, hAX.arithDeg_pureArchClosed]
      _ = arithDegX (z * pull (L ^ p * pureArchClosedY 1)) := by
            simp only [map_mul, map_pow, hp1, mul_assoc]
      _ = arithDegY (push z * (L ^ p * pureArchClosedY 1)) := hadj z _
      _ = arithDegY ((push z * L ^ p) * pureArchClosedY 1) := by rw [mul_assoc]
      _ = complexIntY (chernY (push z * L ^ p) * 1) := by
            rw [hAY.mul_pureArchClosed, hAY.arithDeg_pureArchClosed]
      _ = complexIntY (chernY (push z) * chernY L ^ p) := by simp
  refine ⟨hself, hmixed, fun hw ↦ ?_, hgen⟩
  rw [hself, hw, smul_mul_assoc, map_smul, smul_eq_mul]

/-- **Full `arakelovCycleHeight_projection_formula` on `chowCyclePairing`**: combining
`isArakelovCycleMorphism_chow` with `arakelovCycleHeight_projection_formula` derives all four
cycle-height projection identities on `chowCyclePairing` from the 1-slot ring projection adjunction
`push (x * pull y) = push x * y` and `arithDegX x = arithDegY (push x)`. -/
theorem chowCycleHeight_projection_formula (p : ℕ)
    {arithDegX : RX →ₗ[ℝ] ℝ} {chernX : RX →ₐ[ℝ] ΩX} {complexIntX : ΩX →ₗ[ℝ] ℝ}
    {pureArchClosedX : ΩX →ₗ[ℝ] RX} {horizProjX : RX →ₗ[ℝ] RX}
    {effCyclesX semiConeX : PointedCone ℝ RX}
    {arithDegY : RY →ₗ[ℝ] ℝ} {chernY : RY →ₐ[ℝ] ΩY} {complexIntY : ΩY →ₗ[ℝ] ℝ}
    {pureArchClosedY : ΩY →ₗ[ℝ] RY} {horizProjY : RY →ₗ[ℝ] RY}
    {effCyclesY semiConeY : PointedCone ℝ RY}
    (hCX : IsArakelovCyclePairing (chowCyclePairing p arithDegX chernX complexIntX
      pureArchClosedX horizProjX effCyclesX semiConeX))
    (hCY : IsArakelovCyclePairing (chowCyclePairing p arithDegY chernY complexIntY
      pureArchClosedY horizProjY effCyclesY semiConeY))
    {push : RX →ₗ[ℝ] RY} {pull : RY →ₐ[ℝ] RX} {pullForm : ΩY →ₐ[ℝ] ΩX}
    (hproj : ∀ (x : RX) (y : RY), push (x * pull y) = push x * y)
    (hdeg : ∀ x : RX, arithDegX x = arithDegY (push x))
    (hchern : ∀ y : RY, chernX (pull y) = pullForm (chernY y))
    (hpure : ∀ α : ΩY, pull (pureArchClosedY α) = pureArchClosedX (pullForm α))
    (heff : ∀ {z : RX}, z ∈ effCyclesX → push z ∈ effCyclesY)
    (hsemi : ∀ {L : RY}, L ∈ semiConeY → pull L ∈ semiConeX)
    (z : RX) (L : RY) :
    let CX := chowCyclePairing p arithDegX chernX complexIntX pureArchClosedX horizProjX
      effCyclesX semiConeX
    let CY := chowCyclePairing p arithDegY chernY complexIntY pureArchClosedY horizProjY
      effCyclesY semiConeY
    IsArakelovCycleMorphism (chowCycleMorphism p arithDegX chernX complexIntX pureArchClosedX
      horizProjX effCyclesX semiConeX arithDegY chernY complexIntY pureArchClosedY horizProjY
      effCyclesY semiConeY push pull pullForm) ∧
      arakelovCycleHeight CX z (pull L) = arakelovCycleHeight CY (push z) L ∧
      (∀ T : Fin (p + 1) → RY,
        arakelovMixedCycleHeight CX z (pull.toLinearMap ∘ T) =
          arakelovMixedCycleHeight CY (push z) T) ∧
      (∀ {d_f : ℝ} {w : RY}, push z = d_f • w →
        arakelovCycleHeight CX z (pull L) = d_f * arakelovCycleHeight CY w L) ∧
      arakelovCycleGenericDeg CX z (pull L) = arakelovCycleGenericDeg CY (push z) L := by
  have hf := isArakelovCycleMorphism_chow p complexIntX horizProjX complexIntY horizProjY
    hproj hdeg hchern hpure heff hsemi
  exact ⟨hf, arakelovCycleHeight_projection_formula hCX hCY hf z L⟩

end ChowRingMorphism

/-- **Concrete Non-Degenerate `IsArithmeticChowRing` Degree-`2` Cover Witness**: realizes the
étale degree-`2` cover `DualNumber ℝ × DualNumber ℝ → DualNumber ℝ` over `Spec ℤ` (`dim = 1`,
`p = 0`), verifying `IsArithmeticChowRing` on both rings, `isArakelovCyclePairing_chow`,
`isArakelovCycleMorphism_chow`, and `chowCycleHeight_projection_formula` with nontrivial
evaluations `push 1 = 2 • 1`, `h_{f^* L}(1) = 6 = 2 * h_L(1)`, and `deg_{f^* L}(1) = 2`. -/
theorem chowCyclePairing_dualNumber_cover_realization :
    ∃ (degX : (DualNumber ℝ × DualNumber ℝ) →ₗ[ℝ] ℝ)
      (chX : (DualNumber ℝ × DualNumber ℝ) →ₐ[ℝ] (ℝ × ℝ))
      (intX : (ℝ × ℝ) →ₗ[ℝ] ℝ) (pureX : (ℝ × ℝ) →ₗ[ℝ] (DualNumber ℝ × DualNumber ℝ))
      (horX : (DualNumber ℝ × DualNumber ℝ) →ₗ[ℝ] (DualNumber ℝ × DualNumber ℝ))
      (coneX : PointedCone ℝ (DualNumber ℝ × DualNumber ℝ))
      (degY : DualNumber ℝ →ₗ[ℝ] ℝ) (chY : DualNumber ℝ →ₐ[ℝ] ℝ)
      (intY : ℝ →ₗ[ℝ] ℝ) (pureY : ℝ →ₗ[ℝ] DualNumber ℝ)
      (horY : DualNumber ℝ →ₗ[ℝ] DualNumber ℝ) (coneY : PointedCone ℝ (DualNumber ℝ))
      (push : (DualNumber ℝ × DualNumber ℝ) →ₗ[ℝ] DualNumber ℝ)
      (pull : DualNumber ℝ →ₐ[ℝ] (DualNumber ℝ × DualNumber ℝ)) (pullF : ℝ →ₐ[ℝ] (ℝ × ℝ)),
      let CX := chowCyclePairing 0 degX chX intX pureX horX coneX coneX
      let CY := chowCyclePairing 0 degY chY intY pureY horY coneY coneY
      let L : DualNumber ℝ := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 3
      IsArithmeticChowRing 1 degX chX intX pureX ∧ IsArithmeticChowRing 1 degY chY intY pureY ∧
      IsArakelovCyclePairing CX ∧ IsArakelovCyclePairing CY ∧
      IsArakelovCycleMorphism (chowCycleMorphism 0 degX chX intX pureX horX coneX coneX degY chY
        intY pureY horY coneY coneY push pull pullF) ∧
      push 1 = (2 : ℝ) • (1 : DualNumber ℝ) ∧ arakelovCycleHeight CX 1 (pull L) = 6 ∧
      arakelovCycleHeight CY 1 L = 3 ∧ arakelovCycleGenericDeg CX 1 (pull L) = 2 := by
  let chY : DualNumber ℝ →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ ℝ
  let pureY : ℝ →ₗ[ℝ] DualNumber ℝ := TrivSqZeroExt.inrHom ℝ ℝ
  let degY : DualNumber ℝ →ₗ[ℝ] ℝ := TrivSqZeroExt.sndHom ℝ ℝ
  let intY : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let horY : DualNumber ℝ →ₗ[ℝ] DualNumber ℝ :=
    (Algebra.ofId ℝ (DualNumber ℝ)).toLinearMap.comp chY.toLinearMap
  have hhor : ∀ x : DualNumber ℝ, horY x = TrivSqZeroExt.inl (TrivSqZeroExt.fst x) :=
    fun x ↦ congrFun (TrivSqZeroExt.algebraMap_eq_inl ℝ ℝ) (TrivSqZeroExt.fst x)
  let coneY : PointedCone ℝ (DualNumber ℝ) :=
    { carrier := {x | 0 ≤ TrivSqZeroExt.fst x ∧ 0 ≤ TrivSqZeroExt.snd x}
      zero_mem' := ⟨le_rfl, le_rfl⟩
      add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
      smul_mem' := fun ⟨_, hc⟩ _ hx ↦ ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩ }
  let chX := AlgHom.prod (chY.comp (AlgHom.fst ℝ _ _)) (chY.comp (AlgHom.snd ℝ _ _))
  let pureX := LinearMap.prodMap pureY pureY
  let degX := degY.comp (LinearMap.fst ℝ _ _) + degY.comp (LinearMap.snd ℝ _ _)
  let intX := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  let horX := LinearMap.prodMap horY horY
  let coneX : PointedCone ℝ (DualNumber ℝ × DualNumber ℝ) :=
    { carrier := {x | x.1 ∈ coneY ∧ x.2 ∈ coneY}
      zero_mem' := ⟨coneY.zero_mem, coneY.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨coneY.add_mem hx.1 hy.1, coneY.add_mem hx.2 hy.2⟩
      smul_mem' := fun ⟨_, hc⟩ _ hx ↦ ⟨coneY.smul_mem hc hx.1, coneY.smul_mem hc hx.2⟩ }
  let push : (DualNumber ℝ × DualNumber ℝ) →ₗ[ℝ] DualNumber ℝ :=
    LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _
  let pull := AlgHom.prod (AlgHom.id ℝ (DualNumber ℝ)) (AlgHom.id ℝ (DualNumber ℝ))
  let pullF := AlgHom.prod (AlgHom.id ℝ ℝ) (AlgHom.id ℝ ℝ)
  have hAY : IsArithmeticChowRing 1 degY chY intY pureY :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ by ext <;> simp [pureY],
      fun _ _ ↦ by ext <;> simp [chY, pureY, mul_comm], fun _ ↦ rfl⟩
  have hAX : IsArithmeticChowRing 1 degX chX intX pureX :=
    ⟨fun _ ↦ by ext <;> rfl, fun _ _ ↦ by ext <;> simp [pureX, pureY],
      fun _ _ ↦ by ext <;> simp [chX, chY, pureX, pureY, mul_comm], fun _ ↦ rfl⟩
  have hmemY : ∀ {z : DualNumber ℝ}, z ∈ coneY → horY z ∈ coneY ∧ z - horY z ∈ coneY :=
    fun hz ↦ ⟨⟨by simpa [hhor] using hz.1, by simp [hhor]⟩,
      ⟨by simp [hhor], by simpa [hhor] using hz.2⟩⟩
  have htwY : ∀ {c : ℝ}, 0 ≤ c → constMetric pureY c ∈ coneY :=
    fun hc ↦ ⟨by simp [constMetric_def, pureY], by simpa [constMetric_def, pureY] using hc⟩
  have hmnnY : ∀ {z L : DualNumber ℝ}, z ∈ coneY → L ∈ coneY → 0 ≤ degY (z * L) :=
    fun hz hL ↦ by
      simp only [degY, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      have ⟨_, _⟩ := hz; have ⟨_, _⟩ := hL; positivity
  have hCY := @isArakelovCyclePairing_chow _ _ _ _ _ _ 1 0 degY chY intY pureY hAY horY coneY coneY
    (fun _ ↦ by ext <;> simp [hhor])
    (fun z hz ↦ by simpa [hhor, chY] using congrArg TrivSqZeroExt.fst hz)
    (fun hz ↦ (hmemY hz).1) (fun hz ↦ (hmemY hz).2) htwY
    (fun hz L hL ↦ by simpa [Fin.prod_univ_succ] using hmnnY hz (hL 0))
  have hCX := @isArakelovCyclePairing_chow _ _ _ _ _ _ 1 0 degX chX intX pureX hAX horX coneX coneX
    (fun _ ↦ by ext <;> simp [horX, hhor])
    (fun z hz ↦ by
      ext
      · simpa [horX, hhor, chX, chY] using congrArg (fun p ↦ TrivSqZeroExt.fst p.1) hz
      · simpa [horX, hhor, chX, chY] using congrArg (fun p ↦ TrivSqZeroExt.fst p.2) hz)
    (fun hz ↦ ⟨(hmemY hz.1).1, (hmemY hz.2).1⟩) (fun hz ↦ ⟨(hmemY hz.1).2, (hmemY hz.2).2⟩)
    (fun hc ↦ ⟨htwY hc, htwY hc⟩)
    (fun hz L hL ↦ by
      simpa [Fin.prod_univ_succ, degX] using
        add_nonneg (hmnnY hz.1 (hL 0).1) (hmnnY hz.2 (hL 0).2))
  have hproj := chowCycleHeight_projection_formula 0 hCX hCY
    (push := push) (pull := pull) (pullForm := pullF)
    (fun _ _ ↦ by simp [push, pull, add_mul]) (fun _ ↦ by simp [degX, degY, push])
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun hz ↦ coneY.add_mem hz.1 hz.2) (fun hL ↦ ⟨hL, hL⟩)
    (1 : DualNumber ℝ × DualNumber ℝ) (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 3)
  have hpush1 : push 1 = (2 : ℝ) • (1 : DualNumber ℝ) := by ext <;> simp [push]; norm_num
  have hY3 : arakelovCycleHeight (chowCyclePairing 0 degY chY intY pureY horY coneY coneY) 1
      (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 3) = 3 := by
    rw [arakelovCycleHeight_chowCyclePairing]; simp [degY]
  have hX6 : arakelovCycleHeight (chowCyclePairing 0 degX chX intX pureX horX coneX coneX) 1
      (pull (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 3)) = 6 := by
    rw [hproj.2.2.2.1 hpush1, hY3]; norm_num
  have hG2 : arakelovCycleGenericDeg (chowCyclePairing 0 degX chX intX pureX horX coneX coneX) 1
      (pull (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 3)) = 2 := by
    rw [hproj.2.2.2.2, arakelovCycleGenericDeg_chowCyclePairing]; simp [intY, chY, hpush1]
  exact ⟨degX, chX, intX, pureX, horX, coneX, degY, chY, intY, pureY, horY, coneY,
    push, pull, pullF, hAX, hAY, hCX, hCY, hproj.1, hpush1, hX6, hY3, hG2⟩

end ArithmeticChowBridge

/-! ### Section 5: Concrete Ground Realizations ($\mathbb{P}^1_{\mathbb{Z}}$,
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$) and Sharpness -/

section ConcreteRealizationsAndSharpness

/-- 1-cycle space $\mathbb{R}[P] \oplus \mathbb{R}[Q] \oplus \mathbb{R}[F_2]$ on
$\mathbb{P}^1_{\mathbb{Z}}$ (`p = 0`), spanned by horizontal points $P = [1:2]$, $Q = [1:3]$
and the vertical fiber $F_2 = \mathbb{P}^1_{\mathbb{F}_2}$. -/
abbrev P1SurfaceCycle : Type := ℝ × ℝ × ℝ

/-- Arithmetic Picard space $\mathbb{R}\overline{\mathcal{O}(1)}_{\mathrm{Weil}} \oplus
\mathbb{R}\overline{\mathcal{O}}(1)$ on $\mathbb{P}^1_{\mathbb{Z}}$. -/
abbrev P1ArithPic : Type := ℝ × ℝ

/-- Concrete `ArakelovCyclePairing 0` on $\mathbb{P}^1_{\mathbb{Z}}$ with horizontal points
$P = [1:2]$ (Weil height $\log 2$), $Q = [1:3]$ (Weil height $\log 3$), and vertical fiber $F_2$
(height $d \log 2$, generic degree $0$). -/
@[expose] noncomputable def p1CyclePairing :
    ArakelovCyclePairing 0 P1SurfaceCycle P1ArithPic ℝ where
  mixedHeight :=
    { toFun := fun z ↦
        { toFun := fun L ↦ z.1 * ((L 0).1 * Real.log 2 + (L 0).2) +
            z.2.1 * ((L 0).1 * Real.log 3 + (L 0).2) + z.2.2 * ((L 0).1 * Real.log 2)
          map_update_add' := fun _ i _ _ ↦ by
            obtain rfl : i = 0 := Fin.ext (by omega); simp; ring
          map_update_smul' := fun _ i _ _ ↦ by
            obtain rfl : i = 0 := Fin.ext (by omega); simp; ring }
      map_add' := fun _ _ ↦ by ext L; simp; ring
      map_smul' := fun _ _ ↦ by ext L; simp; ring }
  genericDegree :=
    { toFun := fun z ↦
        { toFun := fun _ ↦ z.1 + z.2.1
          map_update_add' := fun _ i _ _ ↦ Fin.elim0 i
          map_update_smul' := fun _ i _ _ ↦ Fin.elim0 i }
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  res := { toFun := fun L ↦ L.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  constTwist :=
    { toFun := fun c ↦ (0, c), map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  horizProj :=
    { toFun := fun z ↦ (z.1, z.2.1, 0),
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  effectiveCycles :=
    { carrier := {z : P1SurfaceCycle | 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2}
      zero_mem' := ⟨le_rfl, le_rfl, le_rfl⟩
      add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1,
        add_nonneg hx.2.2 hy.2.2⟩
      smul_mem' := fun ⟨_, hc⟩ _ hx ↦ ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2.1,
        mul_nonneg hc hx.2.2⟩ }
  semipositiveCone :=
    { carrier := {L : P1ArithPic | 0 ≤ L.1 ∧ 0 ≤ L.2}
      zero_mem' := ⟨le_rfl, le_rfl⟩
      add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
      smul_mem' := fun ⟨_, hc⟩ _ hx ↦ ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩ }

/-- `p1CyclePairing` satisfies all `IsArakelovCyclePairing` axioms. -/
theorem isArakelovCyclePairing_p1CyclePairing : IsArakelovCyclePairing p1CyclePairing := by
  refine ⟨fun z σ L ↦ ?_, fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun z c L ↦ ?_, fun _ ↦ rfl,
    fun z hz ↦ ?_, fun hz ↦ ⟨hz.1, hz.2.1, le_rfl⟩,
    fun {z} hz ↦ ⟨by simp [p1CyclePairing], by simp [p1CyclePairing],
      by simp [p1CyclePairing, hz.2.2]⟩, fun hc ↦ ⟨le_rfl, hc⟩, fun {z} hz L hL ↦ ?_⟩
  · have hσ : σ 0 = 0 := Fin.ext (by omega); simp [p1CyclePairing, hσ]
  · change z.1 * (0 * Real.log 2 + c) + z.2.1 * (0 * Real.log 3 + c) + z.2.2 * (0 * Real.log 2) =
      c * (z.1 + z.2.1); ring
  · have h1 : z.1 = 0 := congrArg Prod.fst hz
    have h2 : z.2.1 = 0 := congrArg (fun x : P1SurfaceCycle ↦ x.2.1) hz
    ext; change z.1 + z.2.1 = 0; rw [h1, h2, add_zero]
  · change 0 ≤ z.1 * ((L 0).1 * Real.log 2 + (L 0).2) + z.2.1 * ((L 0).1 * Real.log 3 + (L 0).2) +
      z.2.2 * ((L 0).1 * Real.log 2)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have ⟨_, _, _⟩ := hz; have ⟨_, _⟩ := hL 0; positivity

/-- Target `ArakelovCyclePairing 0` on $\mathbb{P}^1_{\mathbb{Z}}$ for the squaring endomorphism
$[x:y] \mapsto [x^2:y^2]$, recording doubled Weil heights on the image points $[1:4]$, $[1:9]$. -/
@[expose] noncomputable def p1DoubledCyclePairing :
    ArakelovCyclePairing 0 P1SurfaceCycle P1ArithPic ℝ :=
  { p1CyclePairing with
    mixedHeight :=
      { toFun := fun z ↦
          { toFun := fun L ↦ z.1 * ((L 0).1 * (2 * Real.log 2) + (L 0).2) +
              z.2.1 * ((L 0).1 * (2 * Real.log 3) + (L 0).2) + z.2.2 * ((L 0).1 * Real.log 2)
            map_update_add' := fun _ i _ _ ↦ by
              obtain rfl : i = 0 := Fin.ext (by omega); simp; ring
            map_update_smul' := fun _ i _ _ ↦ by
              obtain rfl : i = 0 := Fin.ext (by omega); simp; ring }
        map_add' := fun _ _ ↦ by ext L; simp; ring
        map_smul' := fun _ _ ↦ by ext L; simp; ring } }

/-- Squaring endomorphism `[x:y] ↦ [x^2:y^2]` from `p1CyclePairing` to `p1DoubledCyclePairing`
(`f^*(d, c) = (2d, c)`, `f_*(a_P, a_Q, b_V) = (a_P, a_Q, 2 b_V)`). -/
@[expose] noncomputable def p1SquaringMorphism :
    ArakelovCycleMorphism p1CyclePairing p1DoubledCyclePairing where
  pushforward :=
    { toFun := fun z ↦ (z.1, z.2.1, 2 * z.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  pullback :=
    { toFun := fun L ↦ (2 * L.1, L.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  pullbackK := (2 : ℝ) • LinearMap.id

/-- `p1DoubledCyclePairing` and `p1SquaringMorphism` satisfy `IsArakelovCyclePairing` and
`IsArakelovCycleMorphism`. -/
theorem isArakelovCycleMorphism_p1SquaringMorphism :
    IsArakelovCyclePairing p1DoubledCyclePairing ∧
      IsArakelovCycleMorphism p1SquaringMorphism := by
  have hp := isArakelovCyclePairing_p1CyclePairing
  refine ⟨⟨fun z σ L ↦ ?_, hp.genericDegree_symm, hp.res_constTwist, fun z c L ↦ ?_,
      hp.horizProj_idem, hp.genericDegree_vertical, hp.horiz_mem_effective, hp.vert_mem_effective,
      hp.constTwist_nonneg_mem_semipositive, fun {z} hz L hL ↦ ?_⟩,
    ⟨fun z L ↦ ?_, fun L ↦ by simp [p1SquaringMorphism, p1CyclePairing, p1DoubledCyclePairing],
      fun c ↦ by ext <;> simp [p1SquaringMorphism, p1CyclePairing, p1DoubledCyclePairing],
      fun hz ↦ ⟨hz.1, hz.2.1, by change 0 ≤ 2 * _; linarith [hz.2.2]⟩,
      fun hL ↦ ⟨by change 0 ≤ 2 * _; linarith [hL.1], hL.2⟩⟩⟩
  · have hσ : σ 0 = 0 := Fin.ext (by omega); simp [p1DoubledCyclePairing, hσ]
  · change z.1 * (0 * (2 * Real.log 2) + c) + z.2.1 * (0 * (2 * Real.log 3) + c) +
      z.2.2 * (0 * Real.log 2) = c * (z.1 + z.2.1); ring
  · change 0 ≤ z.1 * ((L 0).1 * (2 * Real.log 2) + (L 0).2) +
      z.2.1 * ((L 0).1 * (2 * Real.log 3) + (L 0).2) + z.2.2 * ((L 0).1 * Real.log 2)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have ⟨_, _, _⟩ := hz; have ⟨_, _⟩ := hL 0; positivity
  · change z.1 * ((2 * L.1) * Real.log 2 + L.2) + z.2.1 * ((2 * L.1) * Real.log 3 + L.2) +
      z.2.2 * ((2 * L.1) * Real.log 2) = z.1 * (L.1 * (2 * Real.log 2) + L.2) +
      z.2.1 * (L.1 * (2 * Real.log 3) + L.2) + (2 * z.2.2) * (L.1 * Real.log 2); ring

/-- 2-cycle space $\mathbb{R}[C_1] \oplus \mathbb{R}[C_2] \oplus \mathbb{R}[F_2]$ (`p = 1`) on
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$, spanned by horizontal
rulings $C_1 = \{\mathrm{pt}\} \times \mathbb{P}^1$, $C_2 = \mathbb{P}^1 \times \{\mathrm{pt}\}$,
and the vertical surface fiber $F_2 = (\mathbb{P}^1 \times \mathbb{P}^1)_{\mathbb{F}_2}$. -/
abbrev P1ProdP1TwoCycle : Type := ℝ × ℝ × ℝ

/-- Concrete `ArakelovCyclePairing 1` on $\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}}
\mathbb{P}^1_{\mathbb{Z}}$ with the Weil/toric metric (`P1ProdP1Pic`, `P1ProdP1GenericPic`). -/
@[expose] noncomputable def p1ProdP1TwoCyclePairing :
    ArakelovCyclePairing 1 P1ProdP1TwoCycle P1ProdP1Pic P1ProdP1GenericPic where
  mixedHeight :=
    let h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨k, hk⟩ ↦ by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
    { toFun := fun z ↦
        { toFun := fun L ↦
            z.1 * ((L 0).2.1 * (L 1).2.2 + (L 1).2.1 * (L 0).2.2) +
              z.2.1 * ((L 0).1 * (L 1).2.2 + (L 1).1 * (L 0).2.2) +
              z.2.2 * Real.log 2 * ((L 0).1 * (L 1).2.1 + (L 1).1 * (L 0).2.1)
          map_update_add' := fun _ i _ _ ↦ by rcases h2 i with rfl | rfl <;> simp <;> ring
          map_update_smul' := fun _ i _ _ ↦ by rcases h2 i with rfl | rfl <;> simp <;> ring }
      map_add' := fun _ _ ↦ by ext L; simp; ring
      map_smul' := fun _ _ ↦ by ext L; simp; ring }
  genericDegree :=
    { toFun := fun z ↦
        { toFun := fun L ↦ z.1 * (L 0).2 + z.2.1 * (L 0).1
          map_update_add' := fun _ i _ _ ↦ by
            obtain rfl : i = 0 := Fin.ext (by omega); simp; ring
          map_update_smul' := fun _ i _ _ ↦ by
            obtain rfl : i = 0 := Fin.ext (by omega); simp; ring }
      map_add' := fun _ _ ↦ by ext L; simp; ring
      map_smul' := fun _ _ ↦ by ext L; simp; ring }
  res := p1ProdP1Weil.res
  constTwist := p1ProdP1Weil.constTwist
  horizProj := p1CyclePairing.horizProj
  effectiveCycles := p1CyclePairing.effectiveCycles
  semipositiveCone := p1CyclePairing.effectiveCycles

/-- Product power endomorphism $(x, y) \mapsto (x^k, y^m)$ on
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$ (`0 ≤ k, 0 ≤ m`):
$f^*(a, b, c) = (k a, m b, c)$ and $f_*(r_1, r_2, s) = (m r_1, k r_2, k m s)$. -/
@[expose] noncomputable def p1ProdP1PowerMorphism (k m : ℝ) :
    ArakelovCycleMorphism p1ProdP1TwoCyclePairing p1ProdP1TwoCyclePairing where
  pushforward :=
    { toFun := fun z ↦ (m * z.1, k * z.2.1, (k * m) * z.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  pullback :=
    { toFun := fun L ↦ (k * L.1, m * L.2.1, L.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  pullbackK :=
    { toFun := fun L ↦ (k * L.1, m * L.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }

/-- `p1ProdP1TwoCyclePairing` and `p1ProdP1PowerMorphism k m` (`0 ≤ k`, `0 ≤ m`) satisfy
`IsArakelovCyclePairing` and `IsArakelovCycleMorphism`. -/
theorem isArakelovCycleMorphism_p1ProdP1PowerMorphism {k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) :
    IsArakelovCyclePairing p1ProdP1TwoCyclePairing ∧
      IsArakelovCycleMorphism (p1ProdP1PowerMorphism k m) := by
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨j, hj⟩ ↦ by
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
  refine ⟨⟨fun z σ L ↦ ?_, fun z σ L ↦ ?_, fun _ ↦ rfl, fun z c L ↦ ?_, fun _ ↦ rfl,
      fun z hz ↦ ?_, fun hz ↦ ⟨hz.1, hz.2.1, le_rfl⟩,
      fun {z} hz ↦ ⟨by simp [p1ProdP1TwoCyclePairing, p1CyclePairing],
        by simp [p1ProdP1TwoCyclePairing, p1CyclePairing],
        by simp [p1ProdP1TwoCyclePairing, p1CyclePairing, hz.2.2]⟩,
      fun hc ↦ ⟨le_rfl, le_rfl, hc⟩, fun {z} hz L hL ↦ ?_⟩,
    ⟨fun z L ↦ ?_, fun L ↦ rfl, fun c ↦ by
        change ((k * 0, m * 0, c) : P1ProdP1Pic) = (0, 0, c); simp,
      fun hz ↦ ⟨mul_nonneg hm hz.1, mul_nonneg hk hz.2.1, mul_nonneg (mul_nonneg hk hm) hz.2.2⟩,
      fun hL ↦ ⟨mul_nonneg hk hL.1, mul_nonneg hm hL.2.1, hL.2.2⟩⟩⟩
  · have h01 : σ 0 ≠ σ 1 := fun h ↦ Fin.zero_ne_one (σ.injective h)
    change z.1 * ((L (σ 0)).2.1 * (L (σ 1)).2.2 + (L (σ 1)).2.1 * (L (σ 0)).2.2) +
      z.2.1 * ((L (σ 0)).1 * (L (σ 1)).2.2 + (L (σ 1)).1 * (L (σ 0)).2.2) +
      z.2.2 * Real.log 2 * ((L (σ 0)).1 * (L (σ 1)).2.1 + (L (σ 1)).1 * (L (σ 0)).2.1) =
      z.1 * ((L 0).2.1 * (L 1).2.2 + (L 1).2.1 * (L 0).2.2) +
      z.2.1 * ((L 0).1 * (L 1).2.2 + (L 1).1 * (L 0).2.2) +
      z.2.2 * Real.log 2 * ((L 0).1 * (L 1).2.1 + (L 1).1 * (L 0).2.1)
    rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rw [h0, h1]
    · rw [h0, h1]; ring
    · exact absurd (h0.trans h1.symm) h01
  · have hσ : σ 0 = 0 := Fin.ext (by omega); simp [p1ProdP1TwoCyclePairing, hσ]
  · change z.1 * (0 * (L 0).2.2 + (L 0).2.1 * c) + z.2.1 * (0 * (L 0).2.2 + (L 0).1 * c) +
      z.2.2 * Real.log 2 * (0 * (L 0).2.1 + (L 0).1 * 0) =
      c * (z.1 * (L 0).2.1 + z.2.1 * (L 0).1); ring
  · have h1 : z.1 = 0 := congrArg Prod.fst hz
    have h2' : z.2.1 = 0 := congrArg (fun x : P1ProdP1TwoCycle ↦ x.2.1) hz
    ext L; change z.1 * (L 0).2 + z.2.1 * (L 0).1 = 0; rw [h1, h2']; ring
  · change 0 ≤ z.1 * ((L 0).2.1 * (L 1).2.2 + (L 1).2.1 * (L 0).2.2) +
      z.2.1 * ((L 0).1 * (L 1).2.2 + (L 1).1 * (L 0).2.2) +
      z.2.2 * Real.log 2 * ((L 0).1 * (L 1).2.1 + (L 1).1 * (L 0).2.1)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have ⟨_, _, _⟩ := hz; have ⟨_, _, _⟩ := hL 0; have ⟨_, _, _⟩ := hL 1; positivity
  · change z.1 * ((m * L.2.1) * L.2.2 + (m * L.2.1) * L.2.2) +
      z.2.1 * ((k * L.1) * L.2.2 + (k * L.1) * L.2.2) +
      z.2.2 * Real.log 2 * ((k * L.1) * (m * L.2.1) + (k * L.1) * (m * L.2.1)) =
      (m * z.1) * (L.2.1 * L.2.2 + L.2.1 * L.2.2) + (k * z.2.1) * (L.1 * L.2.2 + L.1 * L.2.2) +
      (k * m * z.2.2) * Real.log 2 * (L.1 * L.2.1 + L.1 * L.2.1); ring

/-- **Concrete Ground Realizations on $\mathbb{P}^1_{\mathbb{Z}}$ and
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$**:
explicit evaluations of horizontal and vertical cycle heights, nonnegativity, additivity, vertical
twist invariance, diagonal `arakelovCycleHeight_projection_formula` under both `p1SquaringMorphism`
and `p1ProdP1PowerMorphism 2 3`, and polarized mixed-height projection for distinct bundles
`(1, 0, 1) ≠ (0, 2, 1)`. -/
theorem arakelovCycleHeight_ground_realizations :
    (arakelovCycleHeight p1CyclePairing (1, 0, 0) (1, 1) = Real.log 2 + 1 ∧
      arakelovCycleHeight p1CyclePairing (0, 0, 1) (1, 1) = Real.log 2 ∧
      arakelovCycleHeight p1CyclePairing (1, 0, 1) (1, 1) = 2 * Real.log 2 + 1 ∧
      arakelovCycleHeight p1CyclePairing (1, 0, 1) (p1SquaringMorphism.pullback (1, 1)) =
        arakelovCycleHeight p1DoubledCyclePairing
          (p1SquaringMorphism.pushforward (1, 0, 1)) (1, 1)) ∧
    (arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 0, 0) (1, 2, 1) = 4 ∧
      arakelovCycleHeight p1ProdP1TwoCyclePairing (0, 0, 1) (1, 2, 1) = 4 * Real.log 2 ∧
      arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 1, 1)
          ((p1ProdP1PowerMorphism 2 3).pullback (1, 2, 1)) =
        arakelovCycleHeight p1ProdP1TwoCyclePairing
          ((p1ProdP1PowerMorphism 2 3).pushforward (1, 1, 1)) (1, 2, 1) ∧
      arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 1, 1)
          ((p1ProdP1PowerMorphism 2 3).pullback (1, 2, 1)) = 16 + 24 * Real.log 2 ∧
      arakelovMixedCycleHeight p1ProdP1TwoCyclePairing (1, 1, 1)
          ((p1ProdP1PowerMorphism 2 3).pullback ∘ ![(1, 0, 1), (0, 2, 1)]) =
        arakelovMixedCycleHeight p1ProdP1TwoCyclePairing
          ((p1ProdP1PowerMorphism 2 3).pushforward (1, 1, 1)) ![(1, 0, 1), (0, 2, 1)]) := by
  have hp1 := isArakelovCycleMorphism_p1SquaringMorphism
  have hp2 := isArakelovCycleMorphism_p1ProdP1PowerMorphism (k := 2) (m := 3)
    (by norm_num) (by norm_num)
  have hproj2 := arakelovCycleHeight_projection_formula hp2.1 hp2.1 hp2.2 (1, 1, 1) (1, 2, 1)
  refine ⟨⟨?_, ?_, ?_, (arakelovCycleHeight_projection_formula
      isArakelovCyclePairing_p1CyclePairing hp1.1 hp1.2 (1, 0, 1) (1, 1)).1⟩,
    ⟨?_, ?_, hproj2.1, ?_, hproj2.2.1 ![(1, 0, 1), (0, 2, 1)]⟩⟩
  · change 1 * (1 * Real.log 2 + 1) + 0 * (1 * Real.log 3 + 1) + 0 * (1 * Real.log 2) = _; ring
  · change 0 * (1 * Real.log 2 + 1) + 0 * (1 * Real.log 3 + 1) + 1 * (1 * Real.log 2) = _; ring
  · change 1 * (1 * Real.log 2 + 1) + 0 * (1 * Real.log 3 + 1) + 1 * (1 * Real.log 2) = _; ring
  · change 1 * (2 * 1 + 2 * 1) + 0 * (1 * 1 + 1 * 1) + 0 * Real.log 2 * (1 * 2 + 1 * 2) = _; ring
  · change 0 * (2 * 1 + 2 * 1) + 0 * (1 * 1 + 1 * 1) + 1 * Real.log 2 * (1 * 2 + 1 * 2) = _; ring
  · change 1 * ((3 * 2) * 1 + (3 * 2) * 1) + 1 * ((2 * 1) * 1 + (2 * 1) * 1) +
      1 * Real.log 2 * ((2 * 1) * (3 * 2) + (2 * 1) * (3 * 2)) = 16 + 24 * Real.log 2
    ring

/-- **Drop-One Sharpness Checks**:
1. Dropping metric semipositivity: on $\mathbb{P}^1_{\mathbb{Z}}$, `(1, -2)` is not semipositive
   and gives strictly negative height $\log 2 - 2 < 0$ on the effective horizontal point $[1:2]$.
2. Dropping cycle effectiveness: `-([1:2])` has strictly negative height $-(\log 2 + 1) < 0$ for
   the semipositive bundle `(1, 1)`.
3. Vertical twist invariance vs. horizontal twist shift: on the effective vertical fiber $F_2$,
   twisting by $c = 1$ leaves the height unchanged ($h_{(1,1)}(F_2) = h_{(1,0)}(F_2) <
   h_{(1,0)}(F_2) + 1$).
4. Exact degree `p + 1 = 2` scaling on $2$-cycles (`p = 1`): $h_{2 \overline{L}}(C_1) = 4
   h_{\overline{L}}(C_1) \ne 2 h_{\overline{L}}(C_1)$.
5. Dropping permutation symmetry breaks diagonal-to-mixed polarization:
   `MultilinearMap.asymBilinearFinTwo ℝ` and its coordinate swap agree identically on the diagonal
   (`evalDiag`) yet disagree on the off-diagonal pair `(![1, 0], ![0, 1])`. -/
theorem arakelovCycleHeight_drop_one_sharpness :
    (((1, 0, 0) : P1SurfaceCycle) ∈ p1CyclePairing.effectiveCycles ∧
      ((1, -2) : P1ArithPic) ∉ p1CyclePairing.semipositiveCone ∧
      arakelovCycleHeight p1CyclePairing (1, 0, 0) (1, -2) < 0) ∧
    (((-1, 0, 0) : P1SurfaceCycle) ∉ p1CyclePairing.effectiveCycles ∧
      ((1, 1) : P1ArithPic) ∈ p1CyclePairing.semipositiveCone ∧
      arakelovCycleHeight p1CyclePairing (-1, 0, 0) (1, 1) < 0) ∧
    (p1CyclePairing.IsVertical (0, 0, 1) ∧
      arakelovCycleHeight p1CyclePairing (0, 0, 1) (p1CyclePairing.twist (1, 0) 1) =
        arakelovCycleHeight p1CyclePairing (0, 0, 1) (1, 0) ∧
      arakelovCycleHeight p1CyclePairing (0, 0, 1) (p1CyclePairing.twist (1, 0) 1) <
        arakelovCycleHeight p1CyclePairing (0, 0, 1) (1, 0) + 1) ∧
    (arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 0, 0) ((2 : ℝ) • (1, 1, 1)) =
        4 * arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 0, 0) (1, 1, 1) ∧
      arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 0, 0) ((2 : ℝ) • (1, 1, 1)) ≠
        2 * arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 0, 0) (1, 1, 1)) ∧
    ((MultilinearMap.asymBilinearFinTwo ℝ).evalDiag =
        ((MultilinearMap.asymBilinearFinTwo ℝ).domDomCongr (Equiv.swap 0 1)).evalDiag ∧
      MultilinearMap.asymBilinearFinTwo ℝ ![(![1, 0] : Fin 2 → ℝ), ![0, 1]] ≠
        ((MultilinearMap.asymBilinearFinTwo ℝ).domDomCongr (Equiv.swap 0 1))
          ![(![1, 0] : Fin 2 → ℝ), ![0, 1]]) := by
  have hlog2_lt : Real.log 2 < 2 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two (by linarith : (2 : ℝ) < Real.exp 2)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hv_tw := (arakelovCycleHeight_constTwist isArakelovCyclePairing_p1CyclePairing (0, 0, 1)
    (1, 0) 1).2.2 (by ext <;> simp [p1CyclePairing]) |>.2
  refine ⟨⟨⟨zero_le_one, le_rfl, le_rfl⟩, fun h ↦ by linarith [show (0 : ℝ) ≤ -2 from h.2],
      by change 1 * (1 * Real.log 2 + -2) + 0 * _ + 0 * _ < 0; linarith⟩,
    ⟨fun h ↦ by linarith [show (0 : ℝ) ≤ -1 from h.1], ⟨zero_le_one, zero_le_one⟩,
      by change (-1) * (1 * Real.log 2 + 1) + 0 * _ + 0 * _ < 0; linarith⟩,
    ⟨by ext <;> simp [p1CyclePairing], hv_tw, by linarith⟩,
    ⟨by rw [arakelovCycleHeight_smul_bundle]; norm_num, by
      rw [arakelovCycleHeight_smul_bundle]
      have hval : arakelovCycleHeight p1ProdP1TwoCyclePairing (1, 0, 0) (1, 1, 1) = 2 := by
        change 1 * (1 * 1 + 1 * 1) + 0 * (1 * 1 + 1 * 1) +
          0 * Real.log 2 * (1 * 1 + 1 * 1) = 2; ring
      rw [hval]; norm_num⟩,
    ⟨rfl, by simp [MultilinearMap.domDomCongr_apply]⟩⟩

end ConcreteRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
