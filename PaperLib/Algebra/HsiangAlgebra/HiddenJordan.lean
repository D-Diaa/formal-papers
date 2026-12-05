module

public import PaperLib.Algebra.HsiangAlgebra.Basic
public import PaperLib.Algebra.Jordan.EuclideanSpectral.RankTrace

import Mathlib.Tactic.LinearCombination

/-!
# The Hidden Rank-Three Euclidean Jordan Algebra of a Normalized Hsiang Algebra

Construction and structural properties of the hidden Euclidean Jordan algebra attached to a nonzero
idempotent `c` in a normalized radial Hsiang algebra `(A, *, B)` (`θ = 4/3`, `HsiangAlgebra`
namespace):

1. **Hidden multiplication on $A_c(1) \oplus A_c(-1/2)$**:
   - `HsiangAlgebra.mem_hidden_iff_exists` and `HsiangAlgebra.mul_c_of_mem_hidden`: canonical
     decomposition $x = r (2 c) + v$ with $v \in A_c(-1/2)$ and $c \cdot x = 2 B(x, c) c -
     \frac{1}{2} x$.
   - `HsiangAlgebra.hiddenMul_decomp`, `HsiangAlgebra.hiddenMul_mem_hidden`,
     `HsiangAlgebra.hiddenMul_unit_left`, `HsiangAlgebra.hiddenMul_unit_right`,
     `HsiangAlgebra.hiddenUnit_norm_sq`, and `HsiangAlgebra.hiddenMul_bilin_assoc`: closure of
     $A_c(1) \oplus A_c(-1/2)$ under `hiddenMul B c`, two-sided identity $e = 2 c$ with
     $B(e, e) = 3$, and associativity $B(x \ast y, z) = B(x, y \ast z)$.
2. **Degree-3 Hamilton--Cayley equation and Jordan identity**:
   - `HsiangAlgebra.hiddenTrace`, `HsiangAlgebra.hiddenQuadForm`,
     `HsiangAlgebra.hiddenCubicNorm`: the linear trace $T(x) = B(x, e)$, quadratic invariant
     $S(x) = \frac{1}{2}(T(x)^2 - B(x, x))$, and cubic norm
     $N(x) = \frac{1}{6} T(x)^3 - \frac{1}{2} T(x) B(x, x) + \frac{1}{3} B(x \ast x, x)$.
   - `HsiangAlgebra.hiddenMul_cubic_identity`: every $x \in A_c(1) \oplus A_c(-1/2)$ satisfies
     $(x \ast x) \ast x - T(x) (x \ast x) + S(x) x - N(x) e = 0$.
   - `HsiangAlgebra.hiddenMul_jordan_identity`: polarization of the cubic Hamilton--Cayley
     identity combined with metric associativity yields the Jordan law
     $(x \ast y) \ast (x \ast x) = x \ast (y \ast (x \ast x))$.
3. **Bundled `CommJordan.EuclideanJordanAlgebra` structure and rank bound**:
   - `HsiangAlgebra.HiddenJordanAlg`: bundled carrier for $A_c(1) \oplus A_c(-1/2)$ equipped with
     its canonical `CommJordan.EuclideanJordanAlgebra` instance (`unit = 2 • c`, inner product
     restricted from `B`).
   - `HsiangAlgebra.HiddenJordanAlg.finrank_eq`: $\dim_{\mathbb{R}} \mathbb{B}_c = 1 + n_2(c)$.
   - `HsiangAlgebra.HiddenJordanAlg.jordanRank_le_three`: in the finite-dimensional setting,
     `CommJordan.jordanRank (HiddenJordanAlg h hc hcc) ≤ 3`.
4. **Recovery of the Hsiang product and idempotent transfer**:
   - `HsiangAlgebra.hsiang_mul_self_eq_hiddenMul`:
     $x \cdot x = 2 (x \ast x) - 2 B(x, 2c) x + (B(x, 2c)^2 - B(x, x))(2 c)$.
   - `HsiangAlgebra.idempotent_sub_of_jordan_idempotent` and
     `HsiangAlgebra.HiddenJordanAlg.idempotent_sub_of_norm_sq_one`: any Jordan idempotent $p$ of
     unit squared length $B(p, p) = 1$ yields a nonzero Hsiang idempotent $p - c$.

## Main declarations

- `HsiangAlgebra.hiddenMul_mem_hidden`, `HsiangAlgebra.hiddenMul_unit_left`,
  `HsiangAlgebra.hiddenMul_bilin_assoc`
- `HsiangAlgebra.hiddenTrace`, `HsiangAlgebra.hiddenQuadForm`, `HsiangAlgebra.hiddenCubicNorm`
- `HsiangAlgebra.hiddenMul_cubic_identity`, `HsiangAlgebra.hiddenMul_jordan_identity`
- `HsiangAlgebra.HiddenJordanAlg`, `HsiangAlgebra.HiddenJordanAlg.instEuclideanJordanAlgebra`,
  `HsiangAlgebra.HiddenJordanAlg.finrank_eq`, `HsiangAlgebra.HiddenJordanAlg.jordanRank_le_three`
- `HsiangAlgebra.hsiang_mul_self_eq_hiddenMul`,
  `HsiangAlgebra.idempotent_sub_of_jordan_idempotent`

## Source correspondence

- Literature: Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative
  Algebras* (AMS, 2014), Ch. 6.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. Bilinearity, decomposition, unit, and metric associativity of `hiddenMul` -/

section HiddenMulBasic

section Bilinearity

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]

/-- Commutativity of `hiddenMul B c`. -/
theorem hiddenMul_comm (B : LinearMap.BilinForm ℝ A) (c x y : A) :
    hiddenMul B c x y = hiddenMul B c y x := by
  simp only [hiddenMul_def, mul_comm x y]
  abel

/-- Left additivity of `hiddenMul B c`. -/
theorem hiddenMul_add_left (B : LinearMap.BilinForm ℝ A) (c x₁ x₂ y : A) :
    hiddenMul B c (x₁ + x₂) y = hiddenMul B c x₁ y + hiddenMul B c x₂ y := by
  simp only [hiddenMul_def, add_mul, B.add_left, add_smul, smul_add]
  module

/-- Right additivity of `hiddenMul B c`. -/
theorem hiddenMul_add_right (B : LinearMap.BilinForm ℝ A) (c x y₁ y₂ : A) :
    hiddenMul B c x (y₁ + y₂) = hiddenMul B c x y₁ + hiddenMul B c x y₂ := by
  rw [hiddenMul_comm, hiddenMul_add_left, hiddenMul_comm B c y₁ x, hiddenMul_comm B c y₂ x]

/-- Left zero law for `hiddenMul B c`. -/
@[simp, grind =]
theorem hiddenMul_zero_left (B : LinearMap.BilinForm ℝ A) (c y : A) :
    hiddenMul B c 0 y = 0 := by
  simp [hiddenMul_def]

/-- Right zero law for `hiddenMul B c`. -/
@[simp, grind =]
theorem hiddenMul_zero_right (B : LinearMap.BilinForm ℝ A) (c x : A) :
    hiddenMul B c x 0 = 0 := by
  simp [hiddenMul_def]

/-- Left homogeneity of `hiddenMul B c`. -/
theorem hiddenMul_smul_left [IsScalarTower ℝ A A] (B : LinearMap.BilinForm ℝ A)
    (c : A) (r : ℝ) (x y : A) :
    hiddenMul B c (r • x) y = r • hiddenMul B c x y := by
  simp only [hiddenMul_def, smul_mul_assoc, B.smul_left]
  module

/-- Right homogeneity of `hiddenMul B c`. -/
theorem hiddenMul_smul_right [SMulCommClass ℝ A A] (B : LinearMap.BilinForm ℝ A)
    (c : A) (r : ℝ) (x y : A) :
    hiddenMul B c x (r • y) = r • hiddenMul B c x y := by
  simp only [hiddenMul_def, mul_smul_comm, B.smul_left]
  module

end Bilinearity

section NormalizedUnitNorm

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Squared norm of the hidden unit `e = 2 • c` equals `3`. -/
theorem hiddenUnit_norm_sq {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    B ((2 : ℝ) • c) ((2 : ℝ) • c) = 3 := by
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  simp only [B.smul_left, B.smul_right, hBcc]
  ring

end NormalizedUnitNorm

section NormalizedProps

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Canonical decomposition of elements of the hidden Jordan carrier `A_c(1) ⊔ A_c(-1/2)` relative
to the hidden unit `e = 2 • c`: every element writes as `r • (2 • c) + v` with
`v ∈ peirceEigenspace c (-1 / 2)`. -/
theorem mem_hidden_iff_exists {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) (x : A) :
    x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) ↔
      ∃ (r : ℝ) (v : A), v ∈ peirceEigenspace c (-1 / 2) ∧ x = r • ((2 : ℝ) • c) + v := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  constructor
  · intro hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨x₁, hx₁, v, hv, rfl⟩ := hx
    rw [peirceEigenspace_one_eq_span hEx hc hcc, Submodule.mem_span_singleton] at hx₁
    obtain ⟨α, rfl⟩ := hx₁
    refine ⟨α / 2, v, hv, ?_⟩
    module
  · rintro ⟨r, v, hv, rfl⟩
    have hc1 : c ∈ peirceEigenspace c 1 :=
      (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ r (Submodule.smul_mem _ (2 : ℝ) hc1)))
      (Submodule.mem_sup_right hv)

/-- Action of `c` on the hidden Jordan carrier: `c * x = (2 * B x c) • c - (1 / 2) • x`. -/
theorem mul_c_of_mem_hidden {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x : A} (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    c * x = (2 * B x c) • c - (1 / 2 : ℝ) • x := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  obtain ⟨r, v, hv, rfl⟩ := (mem_hidden_iff_exists h hc hcc x).mp hx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBvc : B v c = 0 := peirce_orthog_of_ne hI c (by norm_num) hv hc1
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  simp only [mul_add, mul_smul_comm, hcc, hcv, B.add_left, B.smul_left, hBcc, hBvc]
  module

/-- Explicit formula for `hiddenMul B c` in the decomposition `x = r • (2 • c) + v`,
`y = s • (2 • c) + w` with `v, w ∈ A_c(-1/2)`:
`hiddenMul B c x y = (r * s + 1 / 3 * B v w) • (2 • c) +
  (r • w + s • v + (1 / 2) • (v * w + (2 / 3 * B v w) • c))`. -/
theorem hiddenMul_decomp {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (r s : ℝ) {v w : A}
    (hv : v ∈ peirceEigenspace c (-1 / 2)) (hw : w ∈ peirceEigenspace c (-1 / 2)) :
    hiddenMul B c (r • ((2 : ℝ) • c) + v) (s • ((2 : ℝ) • c) + w) =
      (r * s + 1 / 3 * B v w) • ((2 : ℝ) • c) +
        (r • w + s • v + (1 / 2 : ℝ) • (v * w + (2 / 3 * B v w) • c)) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBvc : B v c = 0 := peirce_orthog_of_ne hI c (by norm_num) hv hc1
  have hBwc : B w c = 0 := peirce_orthog_of_ne hI c (by norm_num) hw hc1
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  have hcw : c * w = (-1 / 2 : ℝ) • w := (mem_peirceEigenspace_iff c (-1 / 2) w).mp hw
  have hBvwc : B (v * w) c = -(1 / 2 : ℝ) * B v w := by
    calc B (v * w) c = B v (w * c) := ((isInvariantMetric_def B).mp hI).2 v w c
      _ = B v (c * w) := by rw [mul_comm w c]
      _ = B v ((-1 / 2 : ℝ) • w) := by rw [hcw]
      _ = (-1 / 2 : ℝ) * B v w := B.smul_right _ _ _
      _ = -(1 / 2 : ℝ) * B v w := by ring
  simp only [hiddenMul_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc,
    mul_comm v c, hcv, hcw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hBcc, hBvc, hBwc, hBvwc]
  module

/-- Closure of the hidden Jordan carrier `A_c(1) ⊔ A_c(-1/2)` under `hiddenMul B c`. -/
theorem hiddenMul_mem_hidden {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x y : A}
    (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2))
    (hy : y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    hiddenMul B c x y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨r, v, hv, rfl⟩ := (mem_hidden_iff_exists h hc hcc x).mp hx
  obtain ⟨s, w, hw, rfl⟩ := (mem_hidden_iff_exists h hc hcc y).mp hy
  rw [hiddenMul_decomp h hc hcc r s hv hw, mem_hidden_iff_exists h hc hcc]
  have hvw : v * w + (2 / 3 * B v w) • c ∈ peirceEigenspace c (-1 / 2) := by
    have h0 := mul_add_mem_peirceNegHalf hEx hc hcc hv hw
    have hcoeff : (1 / 2 : ℝ) * (4 / 3) * B v w = 2 / 3 * B v w := by ring
    rwa [hcoeff] at h0
  exact ⟨r * s + 1 / 3 * B v w, r • w + s • v + (1 / 2 : ℝ) • (v * w + (2 / 3 * B v w) • c),
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ r hw) (Submodule.smul_mem _ s hv))
      (Submodule.smul_mem _ _ hvw),
    rfl⟩

/-- Left identity law: `e = 2 • c` is a left unit for `hiddenMul B c` on
`A_c(1) ⊔ A_c(-1/2)`. -/
theorem hiddenMul_unit_left {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x : A} (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    hiddenMul B c ((2 : ℝ) • c) x = x := by
  obtain ⟨s, w, hw, rfl⟩ := (mem_hidden_iff_exists h hc hcc x).mp hx
  have h0 := hiddenMul_decomp h hc hcc 1 s (Submodule.zero_mem _) hw
  simpa using h0

/-- Right identity law: `e = 2 • c` is a right unit for `hiddenMul B c` on
`A_c(1) ⊔ A_c(-1/2)`. -/
theorem hiddenMul_unit_right {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x : A} (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    hiddenMul B c x ((2 : ℝ) • c) = x := by
  rw [hiddenMul_comm, hiddenMul_unit_left h hc hcc hx]

/-- Associativity (invariance) of the restricted metric `B` with respect to `hiddenMul B c` on
`A_c(1) ⊔ A_c(-1/2)`: `B (hiddenMul B c x y) z = B x (hiddenMul B c y z)`. -/
theorem hiddenMul_bilin_assoc {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x y z : A}
    (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2))
    (hy : y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2))
    (hz : z ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    B (hiddenMul B c x y) z = B x (hiddenMul B c y z) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  obtain ⟨r, v, hv, rfl⟩ := (mem_hidden_iff_exists h hc hcc x).mp hx
  obtain ⟨s, w, hw, rfl⟩ := (mem_hidden_iff_exists h hc hcc y).mp hy
  obtain ⟨t, u, hu, rfl⟩ := (mem_hidden_iff_exists h hc hcc z).mp hz
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBvc : B v c = 0 := peirce_orthog_of_ne hI c (by norm_num) hv hc1
  have hBwc : B w c = 0 := peirce_orthog_of_ne hI c (by norm_num) hw hc1
  have hBcw : B c w = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hw
  have hBcu : B c u = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hu
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hcw : c * w = (-1 / 2 : ℝ) • w := (mem_peirceEigenspace_iff c (-1 / 2) w).mp hw
  have hBvwc : B (v * w) c = -(1 / 2 : ℝ) * B v w := by
    calc B (v * w) c = B v (w * c) := ((isInvariantMetric_def B).mp hI).2 v w c
      _ = B v (c * w) := by rw [mul_comm w c]
      _ = B v ((-1 / 2 : ℝ) • w) := by rw [hcw]
      _ = (-1 / 2 : ℝ) * B v w := B.smul_right _ _ _
      _ = -(1 / 2 : ℝ) * B v w := by ring
  have hBcwu : B c (w * u) = -(1 / 2 : ℝ) * B w u := by
    calc B c (w * u) = B (c * w) u := (((isInvariantMetric_def B).mp hI).2 c w u).symm
      _ = B ((-1 / 2 : ℝ) • w) u := by rw [hcw]
      _ = (-1 / 2 : ℝ) * B w u := B.smul_left _ _ _
      _ = -(1 / 2 : ℝ) * B w u := by ring
  have hAssoc : B (v * w) u = B v (w * u) := ((isInvariantMetric_def B).mp hI).2 v w u
  rw [hiddenMul_decomp h hc hcc r s hv hw, hiddenMul_decomp h hc hcc s t hw hu]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hBcc, hBvc, hBwc, hBcw, hBcu, hBvwc, hBcwu, hAssoc]
  ring

end NormalizedProps

end HiddenMulBasic

/-! ### 2. Degree-3 Hamilton--Cayley equation and the Jordan identity -/

section HamiltonCayleyAndJordan

section Invariants

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]

/-- Linear trace invariant $T(x) = B(x, 2 c)$ of the hidden rank-3 Jordan algebra. -/
noncomputable def hiddenTrace (B : LinearMap.BilinForm ℝ A) (c x : A) : ℝ :=
  B x ((2 : ℝ) • c)

/-- Pointwise evaluation of `HsiangAlgebra.hiddenTrace`. -/
@[simp, grind =]
theorem hiddenTrace_apply (B : LinearMap.BilinForm ℝ A) (c x : A) :
    hiddenTrace B c x = B x ((2 : ℝ) • c) := rfl

/-- Quadratic invariant $S(x) = \frac{1}{2}(T(x)^2 - B(x, x))$ of the hidden rank-3 Jordan
algebra. -/
noncomputable def hiddenQuadForm (B : LinearMap.BilinForm ℝ A) (c x : A) : ℝ :=
  (1 / 2 : ℝ) * ((hiddenTrace B c x) ^ 2 - B x x)

/-- Pointwise evaluation of `HsiangAlgebra.hiddenQuadForm`. -/
@[simp, grind =]
theorem hiddenQuadForm_apply (B : LinearMap.BilinForm ℝ A) (c x : A) :
    hiddenQuadForm B c x = (1 / 2 : ℝ) * ((hiddenTrace B c x) ^ 2 - B x x) := rfl

/-- Cubic norm invariant
$N(x) = \frac{1}{6} T(x)^3 - \frac{1}{2} T(x) B(x, x) + \frac{1}{3} B(x \ast x, x)$ of the
hidden rank-3 Jordan algebra. -/
noncomputable def hiddenCubicNorm (B : LinearMap.BilinForm ℝ A) (c x : A) : ℝ :=
  (1 / 6 : ℝ) * (hiddenTrace B c x) ^ 3 - (1 / 2 : ℝ) * hiddenTrace B c x * B x x +
    (1 / 3 : ℝ) * B (hiddenMul B c x x) x

/-- Pointwise evaluation of `HsiangAlgebra.hiddenCubicNorm`. -/
@[simp, grind =]
theorem hiddenCubicNorm_apply (B : LinearMap.BilinForm ℝ A) (c x : A) :
    hiddenCubicNorm B c x =
      (1 / 6 : ℝ) * (hiddenTrace B c x) ^ 3 - (1 / 2 : ℝ) * hiddenTrace B c x * B x x +
        (1 / 3 : ℝ) * B (hiddenMul B c x x) x := rfl

end Invariants

section CubicAndJordan

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Degree-3 Hamilton--Cayley equation on `A_c(1) ⊔ A_c(-1/2)` for the hidden Jordan product:
`(x ∘ x) ∘ x - T(x) • (x ∘ x) + S(x) • x - N(x) • (2 • c) = 0`. -/
theorem hiddenMul_cubic_identity {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x : A} (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    hiddenMul B c (hiddenMul B c x x) x - hiddenTrace B c x • hiddenMul B c x x +
      hiddenQuadForm B c x • x - hiddenCubicNorm B c x • ((2 : ℝ) • c) = 0 := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  obtain ⟨r, v, hv, rfl⟩ := (mem_hidden_iff_exists h hc hcc x).mp hx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBvc : B v c = 0 := peirce_orthog_of_ne hI c (by norm_num) hv hc1
  have hBcv : B c v = 0 := by rw [hB.symm c v, hBvc]
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  let z : A := v * v + (2 / 3 * B v v) • c
  have hz_mem : z ∈ peirceEigenspace c (-1 / 2) := by
    have h0 := mul_add_mem_peirceNegHalf hEx hc hcc hv hv
    have hcoeff : (1 / 2 : ℝ) * (4 / 3) * B v v = 2 / 3 * B v v := by ring
    simpa only [z, hcoeff] using h0
  have hBzc : B z c = 0 := peirce_orthog_of_ne hI c (by norm_num) hz_mem hc1
  have hzv_eq : z * v + (2 / 3 * B z v) • c = (2 / 3 * B v v) • v := by
    have hcub := (peirceNegHalf_cube_formula hEx hc hcc hv).1
    have hcoeff1 : (1 / 2 : ℝ) * (4 / 3) * B v v = 2 / 3 * B v v := by ring
    have hcoeff2 : (1 / 2 : ℝ) * (4 / 3) * B z v = 2 / 3 * B z v := by ring
    rw [hcoeff1] at hcub
    change z * v = -((1 / 2 : ℝ) * (4 / 3) * B z v) • c + (2 / 3 * B v v) • v at hcub
    rw [hcoeff2] at hcub
    rw [hcub]
    module
  have hsq : hiddenMul B c (r • ((2 : ℝ) • c) + v) (r • ((2 : ℝ) • c) + v) =
      (r ^ 2 + 1 / 3 * B v v) • ((2 : ℝ) • c) + ((2 * r) • v + (1 / 2 : ℝ) • z) := by
    rw [hiddenMul_decomp h hc hcc r r hv hv]
    change (r * r + 1 / 3 * B v v) • ((2 : ℝ) • c) + (r • v + r • v + (1 / 2 : ℝ) • z) = _
    module
  have hv'_mem : (2 * r) • v + (1 / 2 : ℝ) • z ∈ peirceEigenspace c (-1 / 2) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hz_mem)
  have hcub_mul :
      hiddenMul B c (hiddenMul B c (r • ((2 : ℝ) • c) + v) (r • ((2 : ℝ) • c) + v))
        (r • ((2 : ℝ) • c) + v) =
      (r ^ 3 + r * B v v + 1 / 6 * B z v) • ((2 : ℝ) • c) +
        ((3 * r ^ 2 + 1 / 2 * B v v) • v + (3 / 2 * r) • z) := by
    rw [hsq, hiddenMul_decomp h hc hcc (r ^ 2 + 1 / 3 * B v v) r hv'_mem hv]
    have hstar : ((2 * r) • v + (1 / 2 : ℝ) • z) * v +
        (2 / 3 * B ((2 * r) • v + (1 / 2 : ℝ) • z) v) • c =
        (2 * r) • z + (1 / 3 * B v v) • v := by
      have h1 : ((2 * r) • v + (1 / 2 : ℝ) • z) * v +
          (2 / 3 * B ((2 * r) • v + (1 / 2 : ℝ) • z) v) • c =
          (2 * r) • (v * v + (2 / 3 * B v v) • c) +
            (1 / 2 : ℝ) • (z * v + (2 / 3 * B z v) • c) := by
        simp only [add_mul, smul_mul_assoc, B.add_left, B.smul_left]
        module
      rw [h1, hzv_eq]
      dsimp only [z]
      module
    rw [hstar]
    simp only [B.add_left, B.smul_left]
    module
  have hT : hiddenTrace B c (r • ((2 : ℝ) • c) + v) = 3 * r := by
    simp only [hiddenTrace_apply, B.add_left, B.smul_left, B.smul_right, hBcc, hBvc]
    ring
  have hBxx : B (r • ((2 : ℝ) • c) + v) (r • ((2 : ℝ) • c) + v) = 3 * r ^ 2 + B v v := by
    simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hBcc, hBvc, hBcv]
    ring
  have hS : hiddenQuadForm B c (r • ((2 : ℝ) • c) + v) = 3 * r ^ 2 - 1 / 2 * B v v := by
    rw [hiddenQuadForm_apply, hT, hBxx]
    ring
  have hBsqx :
      B (hiddenMul B c (r • ((2 : ℝ) • c) + v) (r • ((2 : ℝ) • c) + v))
        (r • ((2 : ℝ) • c) + v) =
      3 * r ^ 3 + 3 * r * B v v + 1 / 2 * B z v := by
    rw [hsq]
    simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hBcc, hBvc, hBcv, hBzc]
    ring
  have hN : hiddenCubicNorm B c (r • ((2 : ℝ) • c) + v) =
      r ^ 3 - 1 / 2 * r * B v v + 1 / 6 * B z v := by
    rw [hiddenCubicNorm_apply, hT, hBxx, hBsqx]
    ring
  rw [hcub_mul, hsq, hT, hS, hN]
  module

/-- Linear coefficient extraction for a degree-3 vector polynomial vanishing identically on `ℝ`. -/
private lemma linear_coeff_eq_zero_of_poly3_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₁ v₂ v₃ : V} (h : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ = 0) :
    v₁ = 0 := by
  have h1 : (1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ = 0 := by simpa using h 1
  have hm1 : (-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ = 0 := by
    have := h (-1); norm_num at this ⊢; simpa [neg_one_smul] using this
  have h2 : (2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ = 0 := by
    have := h 2; norm_num at this; exact this
  have hv₂ : v₂ = 0 := by
    have h2v₂ : (2 : ℝ) • v₂ = 0 := by
      calc (2 : ℝ) • v₂
          = ((1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃) +
            ((-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃) := by module
        _ = 0 + 0 := by rw [h1, hm1]
        _ = 0 := add_zero 0
    exact (smul_eq_zero.mp h2v₂).resolve_left (by norm_num)
  rw [hv₂, smul_zero, add_zero] at h1 h2
  have h6v₁ : (6 : ℝ) • v₁ = 0 := by
    calc (6 : ℝ) • v₁
        = (8 : ℝ) • ((1 : ℝ) • v₁ + (1 : ℝ) • v₃) - ((2 : ℝ) • v₁ + (8 : ℝ) • v₃) := by module
      _ = (8 : ℝ) • 0 - 0 := by rw [h1, h2]
      _ = 0 := by simp
  exact (smul_eq_zero.mp h6v₁).resolve_left (by norm_num)

/-- Jordan identity on `A_c(1) ⊔ A_c(-1/2)` for `hiddenMul B c`:
`(x ∘ y) ∘ (x ∘ x) = x ∘ (y ∘ (x ∘ x))`. Proved by polarizing the degree-3 Hamilton--Cayley
equation and observing that its rank-3 remainder commutes with left multiplication by `x`. -/
theorem hiddenMul_jordan_identity {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x y : A}
    (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2))
    (hy : y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    hiddenMul B c (hiddenMul B c x y) (hiddenMul B c x x) =
      hiddenMul B c x (hiddenMul B c y (hiddenMul B c x x)) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  let e : A := (2 : ℝ) • c
  have he_mem : e ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) :=
    (mem_hidden_iff_exists h hc hcc e).mpr ⟨1, 0, Submodule.zero_mem _, by simp [e]⟩
  let x2 : A := hiddenMul B c x x
  have hx2_mem : x2 ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) :=
    hiddenMul_mem_hidden h hc hcc hx hx
  let Tx : ℝ := hiddenTrace B c x
  let Sx : ℝ := hiddenQuadForm B c x
  let Nx : ℝ := hiddenCubicNorm B c x
  have hHCx : hiddenMul B c x2 x = Tx • x2 - Sx • x + Nx • e := by
    have h0 := hiddenMul_cubic_identity h hc hcc hx
    change hiddenMul B c x2 x - Tx • x2 + Sx • x - Nx • e = 0 at h0
    linear_combination (norm := module) h0
  let R : A → A := fun w ↦
    B w e • (x2 - Tx • x + Sx • e) + B x w • (x - Tx • e) + B x2 w • e
  -- Step 1: linearize the degree-3 Hamilton-Cayley identity along `x + t • w`.
  have hlin : ∀ w : A, w ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) →
      hiddenMul B c x2 w + (2 : ℝ) • hiddenMul B c x (hiddenMul B c x w) -
        (2 * Tx) • hiddenMul B c x w + Sx • w = R w := by
    intro w hw
    have hBxw_eq : B (hiddenMul B c x w) x = B x2 w := by
      calc B (hiddenMul B c x w) x = B (hiddenMul B c w x) x := by rw [hiddenMul_comm]
        _ = B w (hiddenMul B c x x) := hiddenMul_bilin_assoc h hc hcc hw hx hx
        _ = B x2 w := hB.symm w x2
    let xw := hiddenMul B c x w
    let w2 := hiddenMul B c w w
    let Tw := hiddenTrace B c w
    let d1 := hiddenMul B c x2 w + (2 : ℝ) • hiddenMul B c x xw
    let d2 := hiddenMul B c w2 x + (2 : ℝ) • hiddenMul B c xw w
    let d3 := hiddenMul B c w2 w
    let dS1 := Tx * Tw - B x w
    let dS2 := (1 / 2 : ℝ) * (Tw ^ 2 - B w w)
    let dN1 := Sx * Tw - Tx * B x w + B x2 w
    let dN2 := (1 / 2 : ℝ) * Tx * Tw ^ 2 - (1 / 2 : ℝ) * Tx * B w w -
      Tw * B x w + (1 / 3 : ℝ) * (B w2 x + 2 * B xw w)
    let dN3 := (1 / 6 : ℝ) * Tw ^ 3 - (1 / 2 : ℝ) * Tw * B w w + (1 / 3 : ℝ) * B w2 w
    let v₁ : A := d1 - Tw • x2 - (2 * Tx) • xw + dS1 • x + Sx • w - dN1 • e
    let v₂ : A := d2 - Tx • w2 - (2 * Tw) • xw + dS2 • x + dS1 • w - dN2 • e
    let v₃ : A := d3 - Tw • w2 + dS2 • w - dN3 • e
    have hpoly : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ = 0 := by
      intro t
      have hxw_mem : x + t • w ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) :=
        Submodule.add_mem _ hx (Submodule.smul_mem _ t hw)
      have hct := hiddenMul_cubic_identity h hc hcc hxw_mem
      have hsqt : hiddenMul B c (x + t • w) (x + t • w) =
          x2 + (2 * t) • xw + (t ^ 2) • w2 := by
        simp only [hiddenMul_add_left, hiddenMul_add_right, hiddenMul_smul_left,
          hiddenMul_smul_right, hiddenMul_comm B c w x]
        dsimp only [x2, xw, w2]
        module
      have hcubt : hiddenMul B c (hiddenMul B c (x + t • w) (x + t • w)) (x + t • w) =
          hiddenMul B c x2 x + t • d1 + (t ^ 2) • d2 + (t ^ 3) • d3 := by
        rw [hsqt]
        simp only [hiddenMul_add_left, hiddenMul_add_right, hiddenMul_smul_left,
          hiddenMul_smul_right, hiddenMul_comm B c xw x]
        dsimp only [d1, d2, d3]
        module
      have hTt : hiddenTrace B c (x + t • w) = Tx + t * Tw := by
        simp only [hiddenTrace_apply, B.add_left, B.smul_left, Tx, Tw]
      have hBt : B (x + t • w) (x + t • w) = B x x + 2 * t * B x w + t ^ 2 * B w w := by
        simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hB.symm w x]
        ring
      have hSt : hiddenQuadForm B c (x + t • w) = Sx + t * dS1 + t ^ 2 * dS2 := by
        rw [hiddenQuadForm_apply, hTt, hBt]
        dsimp only [Sx, dS1, dS2, hiddenQuadForm_apply, Tx]
        ring
      have hBsqt : B (hiddenMul B c (x + t • w) (x + t • w)) (x + t • w) =
          B x2 x + t * (3 * B x2 w) + t ^ 2 * (B w2 x + 2 * B xw w) + t ^ 3 * B w2 w := by
        rw [hsqt]
        simp only [B.add_left, B.add_right, B.smul_left, B.smul_right]
        dsimp only [x2, xw, w2]
        rw [hBxw_eq]
        dsimp only [x2]
        ring
      have hNt : hiddenCubicNorm B c (x + t • w) =
          Nx + t * dN1 + t ^ 2 * dN2 + t ^ 3 * dN3 := by
        rw [hiddenCubicNorm_apply, hTt, hBt, hBsqt]
        dsimp only [Nx, Sx, dN1, dN2, dN3, hiddenCubicNorm_apply, hiddenQuadForm_apply, Tx, x2]
        ring
      rw [hcubt, hsqt, hTt, hSt, hNt, hHCx] at hct
      dsimp only [v₁, v₂, v₃, e] at hct ⊢
      linear_combination (norm := module) hct
    have hv₁ := linear_coeff_eq_zero_of_poly3_eq_zero hpoly
    dsimp only [v₁, d1, dS1, dN1, xw, Tw, hiddenTrace_apply, R, e] at hv₁ ⊢
    linear_combination (norm := module) hv₁
  -- Step 2: `R` commutes with left multiplication by `x`.
  have hR_comm : hiddenMul B c x (R y) = R (hiddenMul B c x y) := by
    have hxe : hiddenMul B c x e = x := hiddenMul_unit_right h hc hcc hx
    have hx_lhs : hiddenMul B c x (R y) =
        B y e • (Nx • e) + B x y • (x2 - Tx • x) + B x2 y • x := by
      dsimp only [R]
      simp only [sub_eq_add_neg, ← neg_smul, hiddenMul_add_right, hiddenMul_smul_right,
        hiddenMul_comm B c x x2, hxe, hHCx]
      change B y e • (Tx • x2 + (-Sx) • x + Nx • e + (-Tx) • x2 + Sx • x) +
          B x y • (x2 + (-Tx) • x) + B x2 y • x = _
      module
    have hBy_e : B (hiddenMul B c x y) e = B x y := by
      rw [hiddenMul_bilin_assoc h hc hcc hx hy he_mem, hiddenMul_unit_right h hc hcc hy]
    have hBx_xy : B x (hiddenMul B c x y) = B x2 y := by
      rw [← hiddenMul_bilin_assoc h hc hcc hx hx hy]
    have hBx2_xy : B x2 (hiddenMul B c x y) = Tx * B x2 y - Sx * B x y + Nx * B y e := by
      rw [← hiddenMul_bilin_assoc h hc hcc hx2_mem hx hy, hHCx]
      simp only [B.add_left, B.sub_left, B.smul_left, hB.symm e y]
    rw [hx_lhs]
    dsimp only [R]
    rw [hBy_e, hBx_xy, hBx2_xy]
    module
  -- Step 3: apply `x ∘ ·` to `hlin y` and subtract `hlin (x ∘ y)`.
  have hxy_mem : hiddenMul B c x y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) :=
    hiddenMul_mem_hidden h hc hcc hx hy
  have h1 := congrArg (hiddenMul B c x) (hlin y hy)
  have h2 := hlin (hiddenMul B c x y) hxy_mem
  have h1' : hiddenMul B c x (hiddenMul B c x2 y) +
      (2 : ℝ) • hiddenMul B c x (hiddenMul B c x (hiddenMul B c x y)) -
      (2 * Tx) • hiddenMul B c x (hiddenMul B c x y) + Sx • hiddenMul B c x y =
      hiddenMul B c x (R y) := by
    simpa only [sub_eq_add_neg, ← neg_smul, hiddenMul_add_right, hiddenMul_smul_right] using h1
  have hcomm : hiddenMul B c x (hiddenMul B c x2 y) =
      hiddenMul B c x2 (hiddenMul B c x y) := by
    linear_combination (norm := module) h1' - h2 + hR_comm
  calc hiddenMul B c (hiddenMul B c x y) (hiddenMul B c x x)
      = hiddenMul B c x2 (hiddenMul B c x y) := hiddenMul_comm B c _ x2
    _ = hiddenMul B c x (hiddenMul B c x2 y) := hcomm.symm
    _ = hiddenMul B c x (hiddenMul B c y (hiddenMul B c x x)) := by
        rw [hiddenMul_comm B c x2 y]

end CubicAndJordan

end HamiltonCayleyAndJordan

/-! ### 3. Bundled `HiddenJordanAlg` Euclidean Jordan algebra and rank bound `≤ 3` -/

/-- The hidden rank-3 Euclidean Jordan algebra $\mathbb{B}_c = A_c(1) \oplus A_c(-1/2)$ attached to
a nonzero idempotent `c` of a normalized radial Hsiang algebra `(A, *, B)`, carrying `hiddenMul B c`
as multiplication, `2 • c` as identity, and the restricted bilinear form `B` as inner product. -/
@[ext]
structure HiddenJordanAlg {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
    [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c) where
  /-- Underlying vector in `A`. -/
  val : A
  /-- Membership witness in `peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)`. -/
  mem : val ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)

namespace HiddenJordanAlg

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]
  {B : LinearMap.BilinForm ℝ A} {h : IsNormalizedRadialHsiang B}
  {c : A} {hc : c ≠ 0} {hcc : c * c = c}

/-- Canonical equivalence between `HiddenJordanAlg h hc hcc` and `HiddenJordan c`. -/
def toHiddenJordanEquiv : HiddenJordanAlg h hc hcc ≃ HiddenJordan c where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.val, x.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Zero element of `HiddenJordanAlg h hc hcc`. -/
instance instZero : Zero (HiddenJordanAlg h hc hcc) := ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Multiplicative identity `2 • c` of `HiddenJordanAlg h hc hcc`. -/
instance instOne : One (HiddenJordanAlg h hc hcc) :=
  ⟨⟨(2 : ℝ) • c, Submodule.mem_sup_left
    (Submodule.smul_mem _ (2 : ℝ) ((mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)))⟩⟩

/-- Addition on `HiddenJordanAlg h hc hcc` inherited from `A`. -/
instance instAdd : Add (HiddenJordanAlg h hc hcc) :=
  ⟨fun x y ↦ ⟨x.val + y.val, Submodule.add_mem _ x.mem y.mem⟩⟩

/-- Negation on `HiddenJordanAlg h hc hcc` inherited from `A`. -/
instance instNeg : Neg (HiddenJordanAlg h hc hcc) :=
  ⟨fun x ↦ ⟨-x.val, Submodule.neg_mem _ x.mem⟩⟩

/-- Subtraction on `HiddenJordanAlg h hc hcc` inherited from `A`. -/
instance instSub : Sub (HiddenJordanAlg h hc hcc) :=
  ⟨fun x y ↦ ⟨x.val - y.val, Submodule.sub_mem _ x.mem y.mem⟩⟩

/-- Jordan multiplication `hiddenMul B c` on `HiddenJordanAlg h hc hcc`. -/
noncomputable instance instMul : Mul (HiddenJordanAlg h hc hcc) :=
  ⟨fun x y ↦ ⟨hiddenMul B c x.val y.val, hiddenMul_mem_hidden h hc hcc x.mem y.mem⟩⟩

/-- Natural scalar multiplication on `HiddenJordanAlg h hc hcc`. -/
instance instSMulNat : SMul ℕ (HiddenJordanAlg h hc hcc) :=
  ⟨fun n x ↦ ⟨n • x.val, Submodule.smul_of_tower_mem _ n x.mem⟩⟩

/-- Integer scalar multiplication on `HiddenJordanAlg h hc hcc`. -/
instance instSMulInt : SMul ℤ (HiddenJordanAlg h hc hcc) :=
  ⟨fun n x ↦ ⟨n • x.val, Submodule.smul_of_tower_mem _ n x.mem⟩⟩

/-- Real scalar multiplication on `HiddenJordanAlg h hc hcc`. -/
instance instSMulReal : SMul ℝ (HiddenJordanAlg h hc hcc) :=
  ⟨fun r x ↦ ⟨r • x.val, Submodule.smul_mem _ r x.mem⟩⟩

/-- Norm on `HiddenJordanAlg h hc hcc` induced by `B`. -/
noncomputable instance instNorm : Norm (HiddenJordanAlg h hc hcc) :=
  let hB : IsEuclideanMetric B :=
    (isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)).1
  ⟨fun x ↦ (@InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore).norm x.val⟩

/-- Distance on `HiddenJordanAlg h hc hcc` induced by `B`. -/
noncomputable instance instDist : Dist (HiddenJordanAlg h hc hcc) :=
  let hB : IsEuclideanMetric B :=
    (isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)).1
  ⟨fun x y ↦ (@InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore).dist x.val y.val⟩

/-- Inner product on `HiddenJordanAlg h hc hcc` restricted from `B`. -/
instance instInner : Inner ℝ (HiddenJordanAlg h hc hcc) :=
  ⟨fun x y ↦ B x.val y.val⟩

@[simp, grind =] theorem zero_val : (0 : HiddenJordanAlg h hc hcc).val = 0 := rfl

@[simp, grind =] theorem one_val : (1 : HiddenJordanAlg h hc hcc).val = (2 : ℝ) • c := rfl

@[simp, grind =] theorem add_val (x y : HiddenJordanAlg h hc hcc) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val (x : HiddenJordanAlg h hc hcc) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val (x y : HiddenJordanAlg h hc hcc) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem mul_val (x y : HiddenJordanAlg h hc hcc) :
    (x * y).val = hiddenMul B c x.val y.val := rfl

@[simp, grind =] theorem smul_val (r : ℝ) (x : HiddenJordanAlg h hc hcc) :
    (r • x).val = r • x.val := rfl

@[simp, grind =] theorem inner_eq (x y : HiddenJordanAlg h hc hcc) :
    ⟪x, y⟫_ℝ = B x.val y.val := rfl

/-- `HiddenJordanAlg h hc hcc` is a Euclidean Jordan algebra with identity `2 • c` and inner
product restricted from `B`. -/
noncomputable instance instEuclideanJordanAlgebra :
    CommJordan.EuclideanJordanAlgebra (HiddenJordanAlg h hc hcc) :=
  let hB : IsEuclideanMetric B :=
    (isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)).1
  let _ : NormedAddCommGroup A :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore
  let _ : InnerProductSpace ℝ A := @InnerProductSpace.ofCore ℝ A _ _ _ hB.toCore.toCore
  let h1mem : (2 : ℝ) • c ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) :=
    (1 : HiddenJordanAlg h hc hcc).mem
  { add_assoc _ _ _ := HiddenJordanAlg.ext (_root_.add_assoc _ _ _)
    zero_add _ := HiddenJordanAlg.ext (_root_.zero_add _)
    add_zero _ := HiddenJordanAlg.ext (_root_.add_zero _)
    nsmul := (· • ·)
    nsmul_zero _ := HiddenJordanAlg.ext (_root_.zero_nsmul _)
    nsmul_succ _ _ := HiddenJordanAlg.ext (_root_.succ_nsmul _ _)
    zsmul := (· • ·)
    zsmul_zero' _ := HiddenJordanAlg.ext (_root_.zero_zsmul _)
    zsmul_succ' n x := HiddenJordanAlg.ext (by
      change ((n.succ : ℤ) • x.val) = (n : ℤ) • x.val + x.val
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    zsmul_neg' n x := HiddenJordanAlg.ext (by
      change (Int.negSucc n • x.val) = -(((n + 1 : ℕ) : ℤ) • x.val)
      rw [negSucc_zsmul, natCast_zsmul])
    neg_add_cancel _ := HiddenJordanAlg.ext (_root_.neg_add_cancel _)
    sub_eq_add_neg _ _ := HiddenJordanAlg.ext (_root_.sub_eq_add_neg _ _)
    add_comm _ _ := HiddenJordanAlg.ext (_root_.add_comm _ _)
    left_distrib x y z := HiddenJordanAlg.ext (hiddenMul_add_right B c x.val y.val z.val)
    right_distrib x y z := HiddenJordanAlg.ext (hiddenMul_add_left B c x.val y.val z.val)
    zero_mul x := HiddenJordanAlg.ext (hiddenMul_zero_left B c x.val)
    mul_zero x := HiddenJordanAlg.ext (hiddenMul_zero_right B c x.val)
    one_mul x := HiddenJordanAlg.ext (hiddenMul_unit_left h hc hcc x.mem)
    mul_one x := HiddenJordanAlg.ext (hiddenMul_unit_right h hc hcc x.mem)
    mul_comm x y := HiddenJordanAlg.ext (hiddenMul_comm B c x.val y.val)
    natCast n := ⟨n • ((2 : ℝ) • c), Submodule.smul_of_tower_mem _ n h1mem⟩
    natCast_zero := HiddenJordanAlg.ext (_root_.zero_nsmul _)
    natCast_succ n := HiddenJordanAlg.ext (_root_.succ_nsmul _ n)
    intCast n := ⟨n • ((2 : ℝ) • c), Submodule.smul_of_tower_mem _ n h1mem⟩
    intCast_ofNat n := HiddenJordanAlg.ext (natCast_zsmul _ n)
    intCast_negSucc n := HiddenJordanAlg.ext (by
      change (Int.negSucc n) • ((2 : ℝ) • c) = -((n + 1) • ((2 : ℝ) • c))
      rw [negSucc_zsmul])
    dist_self x := dist_self x.val
    dist_comm x y := dist_comm x.val y.val
    dist_triangle x y z := dist_triangle x.val y.val z.val
    eq_of_dist_eq_zero h0 := HiddenJordanAlg.ext (eq_of_dist_eq_zero h0)
    dist_eq x y := NormedAddCommGroup.dist_eq x.val y.val
    one_smul _ := HiddenJordanAlg.ext (_root_.one_smul _ _)
    mul_smul r s x := HiddenJordanAlg.ext (mul_smul r s x.val)
    smul_zero _ := HiddenJordanAlg.ext (_root_.smul_zero _)
    smul_add _ _ _ := HiddenJordanAlg.ext (_root_.smul_add _ _ _)
    add_smul _ _ _ := HiddenJordanAlg.ext (_root_.add_smul _ _ _)
    zero_smul _ := HiddenJordanAlg.ext (_root_.zero_smul _ _)
    norm_smul_le r x := norm_smul_le r x.val
    norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.val
    conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.val y.val
    add_left x y z := InnerProductSpace.add_left x.val y.val z.val
    smul_left x y r := InnerProductSpace.smul_left x.val y.val r
    smul_comm r x y := HiddenJordanAlg.ext (hiddenMul_smul_right B c r x.val y.val).symm
    smul_assoc r x y := HiddenJordanAlg.ext (hiddenMul_smul_left B c r x.val y.val)
    lmul_comm_rmul_rmul x y :=
      HiddenJordanAlg.ext (hiddenMul_jordan_identity h hc hcc x.mem y.mem)
    inner_mul_left x y z := hiddenMul_bilin_assoc h hc hcc x.mem y.mem z.mem }

/-- Squared norm identity `‖x‖ ^ 2 = B x.val x.val` in `HiddenJordanAlg h hc hcc`. -/
@[simp, grind =]
theorem norm_sq_eq (x : HiddenJordanAlg h hc hcc) : ‖x‖ ^ 2 = B x.val x.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

/-- The squared norm of the identity element `1` in `HiddenJordanAlg h hc hcc` equals `3`. -/
theorem inner_one_one : ⟪(1 : HiddenJordanAlg h hc hcc), 1⟫_ℝ = 3 :=
  hiddenUnit_norm_sq h hc hcc

/-- `HiddenJordanAlg h hc hcc` is nontrivial (since `1 = 2 • c ≠ 0`). -/
instance instNontrivial : Nontrivial (HiddenJordanAlg h hc hcc) :=
  ⟨⟨1, 0, fun h0 ↦ by
    have hval : (2 : ℝ) • c = 0 := congrArg HiddenJordanAlg.val h0
    exact hc ((smul_eq_zero.mp hval).resolve_left (by norm_num))⟩⟩

/-- Canonical linear equivalence `HiddenJordanAlg h hc hcc ≃ₗ[ℝ] ↥(A_c(1) ⊔ A_c(-1/2))`. -/
def toSubmoduleLinearEquiv :
    HiddenJordanAlg h hc hcc ≃ₗ[ℝ] ↥(peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `HiddenJordanAlg h hc hcc` is finite-dimensional whenever `A` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional ℝ A] :
    FiniteDimensional ℝ (HiddenJordanAlg h hc hcc) :=
  (toSubmoduleLinearEquiv (h := h) (hc := hc) (hcc := hcc)).symm.finiteDimensional

/-- Dimension formula `finrank ℝ (HiddenJordanAlg h hc hcc) = 1 + peirceDimNegHalf c`. -/
theorem finrank_eq [FiniteDimensional ℝ A] :
    Module.finrank ℝ (HiddenJordanAlg h hc hcc) = 1 + peirceDimNegHalf c := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hdisj : Disjoint (peirceEigenspace c 1) (peirceEigenspace c (-1 / 2)) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hxmh
    have h0 : B x x = 0 := peirce_orthog_of_ne hI c (by norm_num) hx1 hxmh
    exact (hB.self_eq_zero_iff x).mp h0
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (peirceEigenspace c 1) (peirceEigenspace c (-1 / 2))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  rw [toSubmoduleLinearEquiv.finrank_eq, hsup, finrank_peirceEigenspace_one hEx hc hcc]
  rfl

/-- Degree-3 Hamilton--Cayley equation directly inside `HiddenJordanAlg h hc hcc`. -/
theorem cubic_identity (x : HiddenJordanAlg h hc hcc) :
    (x * x) * x - hiddenTrace B c x.val • (x * x) +
      hiddenQuadForm B c x.val • x - hiddenCubicNorm B c x.val • (1 : HiddenJordanAlg h hc hcc) =
      0 :=
  HiddenJordanAlg.ext (hiddenMul_cubic_identity h hc hcc x.mem)

/-- Every finite-dimensional hidden Euclidean Jordan algebra has Jordan rank at most `3`. -/
theorem jordanRank_le_three [FiniteDimensional ℝ A] :
    CommJordan.jordanRank (HiddenJordanAlg h hc hcc) ≤ 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨F⟩ := CommJordan.exists_jordanFrame_rank (J := HiddenJordanAlg h hc hcc)
  set r := CommJordan.jordanRank (HiddenJordanAlg h hc hcc)
  let α : Fin r → ℝ := fun i ↦ (i.val : ℝ)
  let x : HiddenJordanAlg h hc hcc := ∑ i : Fin r, α i • F.idem i
  have hmul_sum : ∀ (u v : Fin r → ℝ),
      (∑ i : Fin r, u i • F.idem i) * (∑ i : Fin r, v i • F.idem i) =
        ∑ i : Fin r, (u i * v i) • F.idem i := by
    intro u v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
    · intro j _ hji
      rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hx2 : x * x = ∑ i : Fin r, (α i ^ 2) • F.idem i := by
    change (∑ i : Fin r, α i • F.idem i) * (∑ i : Fin r, α i • F.idem i) = _
    rw [hmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [sq]
  have hx3 : (x * x) * x = ∑ i : Fin r, (α i ^ 3) • F.idem i := by
    rw [hx2]
    change (∑ i : Fin r, (α i ^ 2) • F.idem i) * (∑ i : Fin r, α i • F.idem i) = _
    rw [hmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [show α i ^ 2 * α i = α i ^ 3 by ring]
  have h1 : (1 : HiddenJordanAlg h hc hcc) = ∑ i : Fin r, (1 : ℝ) • F.idem i := by
    rw [← F.sum_eq_one]
    exact Finset.sum_congr rfl fun i _ ↦ (one_smul ℝ _).symm
  let T : ℝ := hiddenTrace B c x.val
  let S : ℝ := hiddenQuadForm B c x.val
  let N : ℝ := hiddenCubicNorm B c x.val
  have hcomb : ∑ i : Fin r, (α i ^ 3 - T * α i ^ 2 + S * α i - N) • F.idem i = 0 := by
    have hhc := cubic_identity x
    change (x * x) * x - T • (x * x) + S • x - N • (1 : HiddenJordanAlg h hc hcc) = 0 at hhc
    rw [hx3, hx2, h1] at hhc
    change (∑ i : Fin r, (α i ^ 3) • F.idem i) - T • (∑ i : Fin r, (α i ^ 2) • F.idem i) +
      S • (∑ i : Fin r, α i • F.idem i) - N • (∑ i : Fin r, (1 : ℝ) • F.idem i) = 0 at hhc
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hhc
    rw [← hhc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sub_smul, add_smul, mul_smul, one_smul]
  have hcoeff : ∀ i : Fin r, α i ^ 3 - T * α i ^ 2 + S * α i - N = 0 :=
    fun i ↦ Fintype.linearIndependent_iff.mp F.linearIndependent_idem _ hcomb i
  have h0 := hcoeff ⟨0, by omega⟩
  have h1' := hcoeff ⟨1, by omega⟩
  have h2' := hcoeff ⟨2, by omega⟩
  have h3' := hcoeff ⟨3, by omega⟩
  dsimp only [α] at h0 h1' h2' h3'
  norm_num at h0 h1' h2' h3'
  linarith

end HiddenJordanAlg

/-! ### 4. Recovery of the Hsiang product and idempotent transfer -/

section BridgeAndIdempotent

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Bridge identity recovering the Hsiang square `x * x` from the hidden Jordan square
`hiddenMul B c x x` for every `x ∈ A_c(1) ⊔ A_c(-1/2)`:
`x * x = 2 • hiddenMul B c x x - (2 * B x (2 • c)) • x + ((B x (2 • c)) ^ 2 - B x x) • (2 • c)`.
-/
theorem hsiang_mul_self_eq_hiddenMul {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x : A} (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    x * x = (2 : ℝ) • hiddenMul B c x x - (2 * B x ((2 : ℝ) • c)) • x +
      ((B x ((2 : ℝ) • c)) ^ 2 - B x x) • ((2 : ℝ) • c) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  obtain ⟨r, v, hv, rfl⟩ := (mem_hidden_iff_exists h hc hcc x).mp hx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBvc : B v c = 0 := peirce_orthog_of_ne hI c (by norm_num) hv hc1
  have hBcv : B c v = 0 := by rw [hB.symm c v, hBvc]
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  rw [hiddenMul_decomp h hc hcc r r hv hv]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm v c, hcv,
    B.add_left, B.add_right, B.smul_left, B.smul_right, hBcc, hBvc, hBcv]
  module

/-- Constructing a nonzero Hsiang idempotent from a unit-length idempotent of the hidden Jordan
algebra: if `p ∈ A_c(1) ⊔ A_c(-1/2)` satisfies `hiddenMul B c p p = p` and `B p p = 1`, then
`p - c ≠ 0` and `(p - c) * (p - c) = p - c`. -/
theorem idempotent_sub_of_jordan_idempotent {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {p : A} (hp : p ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2))
    (hp2 : hiddenMul B c p p = p) (hp_norm : B p p = 1) :
    p - c ≠ 0 ∧ (p - c) * (p - c) = p - c := by
  have he_mem : (2 : ℝ) • c ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) :=
    (mem_hidden_iff_exists h hc hcc _).mpr ⟨1, 0, Submodule.zero_mem _, by simp⟩
  have hBpe : B p ((2 : ℝ) • c) = 1 := by
    calc B p ((2 : ℝ) • c)
        = B (hiddenMul B c p p) ((2 : ℝ) • c) := by rw [hp2]
      _ = B p (hiddenMul B c p ((2 : ℝ) • c)) := hiddenMul_bilin_assoc h hc hcc hp hp he_mem
      _ = B p p := by rw [hiddenMul_unit_right h hc hcc hp]
      _ = 1 := hp_norm
  have hBpc : B p c = 1 / 2 := by
    rw [B.smul_right] at hBpe
    linarith
  have hpp : p * p = 0 := by
    have hbr := hsiang_mul_self_eq_hiddenMul h hc hcc hp
    rw [hp2, hBpe, hp_norm] at hbr
    rw [hbr]
    module
  have hcp : c * p = c - (1 / 2 : ℝ) • p := by
    have h0 := mul_c_of_mem_hidden h hc hcc hp
    rw [hBpc] at h0
    rw [h0]
    module
  refine ⟨?_, ?_⟩
  · intro h0
    have hpc : p = c := sub_eq_zero.mp h0
    rw [hpc, h.idempotent_norm hc hcc] at hp_norm
    norm_num at hp_norm
  · simp only [sub_mul, mul_sub, hpp, hcc, mul_comm p c, hcp]
    module

/-- Bundled version of `idempotent_sub_of_jordan_idempotent` for an element
`p : HiddenJordanAlg h hc hcc`: if `IsIdempotentElem p` and `B p.val p.val = 1`, then `p.val - c`
is a nonzero idempotent of `A`. -/
theorem HiddenJordanAlg.idempotent_sub_of_norm_sq_one {B : LinearMap.BilinForm ℝ A}
    {h : IsNormalizedRadialHsiang B} {c : A} {hc : c ≠ 0} {hcc : c * c = c}
    {p : HiddenJordanAlg h hc hcc} (hp : IsIdempotentElem p) (hp_norm : B p.val p.val = 1) :
    p.val - c ≠ 0 ∧ (p.val - c) * (p.val - c) = p.val - c :=
  idempotent_sub_of_jordan_idempotent h hc hcc p.mem (congrArg HiddenJordanAlg.val hp.eq) hp_norm

end BridgeAndIdempotent

end HsiangAlgebra
