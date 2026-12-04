module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Petersson Heights on Modular Curves and Kühn's Arithmetic Self-Intersection

On a compactified modular curve $X_\Gamma = \overline{\Gamma \backslash \mathfrak{H}}$ of index
$d_\Gamma = [\mathrm{PSL}_2(\mathbb{Z}) : \overline{\Gamma}] \ge 1$, the weight-$k$ modular bundle
$\mathcal{L}_k$ carries the Petersson metric $\lVert f(\tau) \rVert_{\mathrm{Pet}, k}^2 =
|f(\tau)|^2 (4\pi y)^k$, whose curvature $\frac{k}{4\pi} \frac{dx \wedge dy}{y^2}$ exhibits
Poincaré–Petersson singularity $\frac{k}{4\pi} \frac{d\rho \wedge d\theta}{\rho(\log(1/\rho))^2}$
in the pre-log-log arithmetic Chow framework of Kühn and Burgos Gil–Kramer–Kühn.

## Main declarations

- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.ModularCurveSurface`
- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.IsToroidalSurfaceChowRing`
- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.PeterssonModularSheaf`
- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.KuhnModularSelfIntersection`
- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.CuspHeightPairing`
- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.PointedStableCurveHeight`
- `AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight.no_smooth_petersson_curvature`

## Source correspondence

- U. Kühn, *Ann. of Math.* (2) **153** (2001), no. 2, 429–480.
- J. I. Burgos Gil, J. Kramer, and U. Kühn, *J. Inst. Math. Jussieu* **6** (2007), no. 1, 1–172.
- G. Freixas i Montplet, *Ann. Sci. Éc. Norm. Supér.* (4) **42** (2009), no. 2, 335–369.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight

open Filter Topology
open scoped BigOperators

universe u v

/-! ### 1. Modular Curve Arithmetic Surfaces and Automorphic Bundle Degrees -/

/-- Geometric, cusp, and orbifold invariants of a compactified modular curve arithmetic surface
$\mathcal{X}_\Gamma$ of projective index $d_\Gamma \ge 1$, governed by the Riemann–Hurwitz modular
genus identity $12 g + 6 c_\infty + 3 e_2 + 4 e_3 = d_\Gamma + 12$. -/
structure ModularCurveSurface where
  /-- Projective subgroup index $d_\Gamma = [\mathrm{PSL}_2(\mathbb{Z}) : \overline{\Gamma}]$. -/
  levelIndex : ℕ
  /-- Number of $\Gamma$-inequivalent cusps $c_\infty = |\mathrm{Cusps}(\Gamma)|$. -/
  numCusps : ℕ
  /-- Number of elliptic points $e_2$ of stabilizer order $2$ in $\overline{\Gamma}$. -/
  ellipticOrderTwo : ℕ
  /-- Number of elliptic points $e_3$ of stabilizer order $3$ in $\overline{\Gamma}$. -/
  ellipticOrderThree : ℕ
  /-- Topological genus $g$ of the compactified Riemann surface $X_\Gamma(\mathbb{C})$. -/
  genus : ℕ
  /-- Every finite-index subgroup has projective index at least $1$. -/
  hIndex : 1 ≤ levelIndex
  /-- Every compactified modular curve has at least one cusp. -/
  hCusps : 1 ≤ numCusps
  /-- Cleared-denominator Riemann–Hurwitz formula for the branched cover $X_\Gamma \to X(1)$. -/
  riemann_hurwitz :
    12 * genus + 6 * numCusps + 3 * ellipticOrderTwo + 4 * ellipticOrderThree = levelIndex + 12

/-- Canonical level-$1$ modular curve surface $\mathcal{X}(1)$ for $\mathrm{SL}_2(\mathbb{Z})$. -/
def modularSurfaceSL2Z : ModularCurveSurface := ⟨1, 1, 1, 1, 0, le_rfl, le_rfl, rfl⟩

/-- Inhabited instance for `ModularCurveSurface` witnessed by $\mathcal{X}(1)$. -/
instance instInhabitedModularCurveSurface : Inhabited ModularCurveSurface := ⟨modularSurfaceSL2Z⟩

/-- Predicate that $\overline{\Gamma}$ acts without elliptic fixed points ($e_2 = e_3 = 0$). -/
def ModularCurveSurface.IsTorsionFree (S : ModularCurveSurface) : Prop :=
  S.ellipticOrderTwo = 0 ∧ S.ellipticOrderThree = 0

/-- Rational geometric degree $\deg_{\mathbb{Q}}(\mathcal{L}_k) = \frac{k d_\Gamma}{12}$ of the
weight-$k$ automorphic $\mathbb{Q}$-line bundle $\mathcal{L}_k$ on $X_\Gamma$. -/
def ModularCurveSurface.modularBundleDegree (S : ModularCurveSurface) (k : ℤ) : ℚ :=
  (k * (S.levelIndex : ℤ) : ℚ) / 12

/-- Logarithmic canonical degree $2g - 2 + c_\infty$ of $\omega_{X_\Gamma}(D_{\mathrm{cusps}})$. -/
def ModularCurveSurface.logCanonicalEulerChar (S : ModularCurveSurface) : ℤ :=
  2 * (S.genus : ℤ) - 2 + (S.numCusps : ℤ)

/-- Hyperbolic Poincaré area $d_\Gamma \pi / 3$ of $X_\Gamma^\circ(\mathbb{C})$. -/
noncomputable def ModularCurveSurface.hyperbolicArea (S : ModularCurveSurface) : ℝ :=
  (S.levelIndex : ℝ) * (Real.pi / 3)

/-- Total integral $\int_{X_\Gamma^\circ} c_1(\overline{\mathcal{L}}_k) =
\frac{k}{4\pi} \mathrm{vol}_{\mathrm{hyp}}(X_\Gamma^\circ)$ of the Petersson Chern form. -/
noncomputable def ModularCurveSurface.peterssonCurvatureIntegral
    (S : ModularCurveSurface) (k : ℤ) : ℝ :=
  ((k : ℝ) / (4 * Real.pi)) * S.hyperbolicArea

@[scoped simp]
lemma ModularCurveSurface.modularBundleDegree_zero (S : ModularCurveSurface) :
    S.modularBundleDegree 0 = 0 := by simp [ModularCurveSurface.modularBundleDegree]

@[scoped simp]
lemma ModularCurveSurface.modularBundleDegree_twelve (S : ModularCurveSurface) :
    S.modularBundleDegree 12 = (S.levelIndex : ℚ) := by
  unfold ModularCurveSurface.modularBundleDegree
  push_cast
  ring

/-- Weight additivity of $\deg_{\mathbb{Q}}(\mathcal{L}_k)$. -/
theorem ModularCurveSurface.modularBundleDegree_add (S : ModularCurveSurface) (k₁ k₂ : ℤ) :
    S.modularBundleDegree (k₁ + k₂) = S.modularBundleDegree k₁ + S.modularBundleDegree k₂ := by
  unfold ModularCurveSurface.modularBundleDegree
  push_cast
  ring

/-- Weight negation identity $\deg_{\mathbb{Q}}(\mathcal{L}_{-k}) =
-\deg_{\mathbb{Q}}(\mathcal{L}_k)$. -/
theorem ModularCurveSurface.modularBundleDegree_neg (S : ModularCurveSurface) (k : ℤ) :
    S.modularBundleDegree (-k) = -S.modularBundleDegree k := by
  unfold ModularCurveSurface.modularBundleDegree
  push_cast
  ring

/-- Scaling $\deg_{\mathbb{Q}}(\mathcal{L}_{m k}) = m\deg_{\mathbb{Q}}(\mathcal{L}_k)$. -/
theorem ModularCurveSurface.modularBundleDegree_mul (S : ModularCurveSurface) (m k : ℤ) :
    S.modularBundleDegree (m * k) = (m : ℚ) * S.modularBundleDegree k := by
  unfold ModularCurveSurface.modularBundleDegree
  push_cast
  ring

/-- Strict positivity of $\deg_{\mathbb{Q}}(\mathcal{L}_k)$ for $k \ge 1$. -/
theorem ModularCurveSurface.modularBundleDegree_pos (S : ModularCurveSurface) {k : ℤ}
    (hk : 0 < k) : 0 < S.modularBundleDegree k := by
  unfold ModularCurveSurface.modularBundleDegree
  have hd : (0 : ℤ) < (S.levelIndex : ℤ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hIndex
  have hmul : (0 : ℚ) < (k * (S.levelIndex : ℤ) : ℚ) := by exact_mod_cast mul_pos hk hd
  linarith

/-- Strict positivity of the hyperbolic Poincaré area $d_\Gamma \pi / 3 > 0$. -/
theorem ModularCurveSurface.hyperbolicArea_pos (S : ModularCurveSurface) :
    0 < S.hyperbolicArea := by
  have hd : (0 : ℝ) < (S.levelIndex : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one S.hIndex
  exact mul_pos hd (div_pos Real.pi_pos (by norm_num))

/-- Gauss–Bonnet and Burgos–Kramer–Kühn pre-log-log Chern degree theorem:
$\int_{X_\Gamma^\circ} c_1(\overline{\mathcal{L}}_k) = \deg_{\mathbb{Q}}(\mathcal{L}_k)$. -/
theorem peterssonCurvatureIntegral_eq_modularBundleDegree (S : ModularCurveSurface) (k : ℤ) :
    S.peterssonCurvatureIntegral k = (S.modularBundleDegree k : ℝ) := by
  unfold ModularCurveSurface.peterssonCurvatureIntegral ModularCurveSurface.hyperbolicArea
    ModularCurveSurface.modularBundleDegree
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- Orbifold Kodaira–Spencer degree formula: $\deg_{\mathbb{Q}}(\mathcal{L}_2) =
(2g - 2 + c_\infty) + \frac{e_2}{2} + \frac{2 e_3}{3}$. -/
theorem ModularCurveSurface.modularBundleDegree_two_eq_logCanonical_add_elliptic
    (S : ModularCurveSurface) :
    S.modularBundleDegree 2 =
      (S.logCanonicalEulerChar : ℚ) + (S.ellipticOrderTwo : ℚ) / 2 +
        2 * (S.ellipticOrderThree : ℚ) / 3 := by
  unfold ModularCurveSurface.modularBundleDegree ModularCurveSurface.logCanonicalEulerChar
  have hrh : (12 * S.genus + 6 * S.numCusps + 3 * S.ellipticOrderTwo +
      4 * S.ellipticOrderThree : ℚ) = (S.levelIndex + 12 : ℚ) := by
    exact_mod_cast S.riemann_hurwitz
  push_cast at hrh ⊢
  linarith

/-- Torsion-free Kodaira–Spencer degree identity and hyperbolicity: when $e_2 = e_3 = 0$,
$\deg_{\mathbb{Q}}(\mathcal{L}_2) = 2g - 2 + c_\infty$, $6 \mid d_\Gamma$, and
$2g - 2 + c_\infty \ge 1$. -/
theorem ModularCurveSurface.kodairaSpencer_of_isTorsionFree (S : ModularCurveSurface)
    (htf : S.IsTorsionFree) :
    S.modularBundleDegree 2 = (S.logCanonicalEulerChar : ℚ) ∧
      6 ∣ S.levelIndex ∧ 1 ≤ S.logCanonicalEulerChar := by
  rcases htf with ⟨he2, he3⟩
  have hdeg := S.modularBundleDegree_two_eq_logCanonical_add_elliptic
  rw [he2, he3] at hdeg
  have hdeg_clean : S.modularBundleDegree 2 = (S.logCanonicalEulerChar : ℚ) := by
    push_cast at hdeg
    linarith
  have hrh := S.riemann_hurwitz
  rw [he2, he3] at hrh
  have hi : 1 ≤ S.levelIndex := S.hIndex
  have hc : 1 ≤ S.numCusps := S.hCusps
  refine ⟨hdeg_clean, ⟨2 * S.genus + S.numCusps - 2, by omega⟩, ?_⟩
  unfold ModularCurveSurface.logCanonicalEulerChar
  omega

/-! ### 2. Toroidal Pre-Log-Log Arithmetic Surface Intersection Rings -/

/-- Axiomatic structure of a Burgos–Kramer–Kühn pre-log-log arithmetic Chow ring $A$ on an
arithmetic surface: a commutative $\mathbb{R}$-algebra with top arithmetic degree $\widehat{\deg}$,
generic-fiber degree $\deg_{\mathbb{Q}}$, and constant archimedean shift $c \mapsto (0, c)$. -/
class IsToroidalSurfaceChowRing (A : Type u) [CommRing A] [Algebra ℝ A] where
  /-- Top arithmetic intersection degree $\widehat{\deg} : A \to_{\mathbb{R}} \mathbb{R}$. -/
  arithDeg : A →ₗ[ℝ] ℝ
  /-- Generic-fiber geometric degree $\deg_{\mathbb{Q}} : A \to_{\mathbb{R}} \mathbb{R}$. -/
  genericDegree : A →ₗ[ℝ] ℝ
  /-- Purely archimedean constant-metric shift embedding $c \mapsto (0, c) \in A$. -/
  constArchShift : ℝ →ₗ[ℝ] A
  /-- Constant archimedean shifts have trivial generic-fiber degree. -/
  genericDegree_constArchShift : ∀ c : ℝ, genericDegree (constArchShift c) = 0
  /-- Product of two purely archimedean constant-metric classes vanishes in $A$. -/
  constArchShift_mul_constArchShift :
    ∀ c₁ c₂ : ℝ, constArchShift c₁ * constArchShift c₂ = 0
  /-- Projection formula $\widehat{\deg}(x \cdot (0, c)) = c \cdot \deg_{\mathbb{Q}}(x)$. -/
  arithDeg_mul_constArchShift :
    ∀ (x : A) (c : ℝ), arithDeg (x * constArchShift c) = c * genericDegree x

section ToroidalSurfaceChowAPI

variable {A : Type u} [CommRing A] [Algebra ℝ A] [IsToroidalSurfaceChowRing A]

/-- Symmetric bilinear BKK arithmetic intersection pairing
$\langle x, y \rangle_{\mathrm{BKK}} := \widehat{\deg}(x \cdot y)$ on $A$. -/
def arithPairing (x y : A) : ℝ := IsToroidalSurfaceChowRing.arithDeg (x * y)

/-- Toroidal arithmetic self-intersection number $\widehat{\deg}(x^2)$ on $A$. -/
def arithSelfIntersection (x : A) : ℝ := IsToroidalSurfaceChowRing.arithDeg (x ^ 2)

/-- Numerical equivalence $x \equiv_{\mathrm{num}} y$: $\widehat{\deg}(z(x - y)) = 0$ for $z$. -/
def IsToroidalNumEquiv (x y : A) : Prop :=
  ∀ z : A, IsToroidalSurfaceChowRing.arithDeg (z * (x - y)) = 0

@[scoped simp]
lemma genericDegree_constArchShift_simp (c : ℝ) :
    IsToroidalSurfaceChowRing.genericDegree (IsToroidalSurfaceChowRing.constArchShift c : A) = 0 :=
  IsToroidalSurfaceChowRing.genericDegree_constArchShift c

@[scoped simp]
lemma constArchShift_mul_constArchShift_simp (c₁ c₂ : ℝ) :
    (IsToroidalSurfaceChowRing.constArchShift c₁ : A) *
      IsToroidalSurfaceChowRing.constArchShift c₂ = 0 :=
  IsToroidalSurfaceChowRing.constArchShift_mul_constArchShift c₁ c₂

@[scoped simp]
lemma constArchShift_sq_eq_zero (c : ℝ) :
    (IsToroidalSurfaceChowRing.constArchShift c : A) ^ 2 = 0 := by
  rw [sq, IsToroidalSurfaceChowRing.constArchShift_mul_constArchShift]

@[scoped simp]
lemma arithSelfIntersection_constArchShift (c : ℝ) :
    arithSelfIntersection (IsToroidalSurfaceChowRing.constArchShift c : A) = 0 := by
  rw [arithSelfIntersection, constArchShift_sq_eq_zero, map_zero]

/-- Symmetry $\langle x, y \rangle_{\mathrm{BKK}} = \langle y, x \rangle_{\mathrm{BKK}}$. -/
theorem arithPairing_comm (x y : A) : arithPairing x y = arithPairing y x := by
  rw [arithPairing, arithPairing, mul_comm]

/-- Agreement between `arithSelfIntersection` and the diagonal of `arithPairing`. -/
theorem arithSelfIntersection_eq_pairing (x : A) :
    arithSelfIntersection x = arithPairing x x := by rw [arithSelfIntersection, arithPairing, sq]

/-- Left additivity of `arithPairing`. -/
theorem arithPairing_add_left (x₁ x₂ y : A) :
    arithPairing (x₁ + x₂) y = arithPairing x₁ y + arithPairing x₂ y := by
  rw [arithPairing, arithPairing, arithPairing, add_mul, map_add]

/-- Right additivity of `arithPairing`. -/
theorem arithPairing_add_right (x y₁ y₂ : A) :
    arithPairing x (y₁ + y₂) = arithPairing x y₁ + arithPairing x y₂ := by
  rw [arithPairing, arithPairing, arithPairing, mul_add, map_add]

/-- Left subtraction linearity of `arithPairing`. -/
theorem arithPairing_sub_left (x₁ x₂ y : A) :
    arithPairing (x₁ - x₂) y = arithPairing x₁ y - arithPairing x₂ y := by
  rw [arithPairing, arithPairing, arithPairing, sub_mul, map_sub]

/-- Right subtraction linearity of `arithPairing`. -/
theorem arithPairing_sub_right (x y₁ y₂ : A) :
    arithPairing x (y₁ - y₂) = arithPairing x y₁ - arithPairing x y₂ := by
  rw [arithPairing, arithPairing, arithPairing, mul_sub, map_sub]

/-- Left $\mathbb{R}$-homogeneity of `arithPairing`. -/
theorem arithPairing_smul_left (r : ℝ) (x y : A) :
    arithPairing (r • x) y = r * arithPairing x y := by
  rw [arithPairing, arithPairing, smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]

/-- Right $\mathbb{R}$-homogeneity of `arithPairing`. -/
theorem arithPairing_smul_right (r : ℝ) (x y : A) :
    arithPairing x (r • y) = r * arithPairing x y := by
  rw [arithPairing, arithPairing, mul_smul_comm, LinearMap.map_smul, smul_eq_mul]

/-- Quadratic homogeneity $\widehat{\deg}((r \bullet x)^2) = r^2 \widehat{\deg}(x^2)$. -/
theorem arithSelfIntersection_smul (r : ℝ) (x : A) :
    arithSelfIntersection (r • x) = r ^ 2 * arithSelfIntersection x := by
  rw [arithSelfIntersection_eq_pairing, arithPairing_smul_left, arithPairing_smul_right,
    ← arithSelfIntersection_eq_pairing]
  ring

/-- Polarization expansion of $\widehat{\deg}((x + y)^2)$. -/
theorem arithSelfIntersection_add (x y : A) :
    arithSelfIntersection (x + y) =
      arithSelfIntersection x + 2 * arithPairing x y + arithSelfIntersection y := by
  unfold arithSelfIntersection arithPairing
  have hsq : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [hsq, map_add, map_add, map_add]
  ring

/-- Difference self-intersection expansion of $\widehat{\deg}((x - y)^2)$. -/
theorem arithSelfIntersection_sub (x y : A) :
    arithSelfIntersection (x - y) =
      arithSelfIntersection x - 2 * arithPairing x y + arithSelfIntersection y := by
  unfold arithSelfIntersection arithPairing
  have hsq : (x - y) ^ 2 = x ^ 2 - (x * y + x * y) + y ^ 2 := by ring
  rw [hsq, map_add, map_sub, map_add]
  ring

/-- Bilinear constant-metric shift identity on an arithmetic surface. -/
theorem arithPairing_add_constArchShift (x y : A) (c₁ c₂ : ℝ) :
    arithPairing (x + IsToroidalSurfaceChowRing.constArchShift c₁)
        (y + IsToroidalSurfaceChowRing.constArchShift c₂) =
      arithPairing x y + c₂ * IsToroidalSurfaceChowRing.genericDegree x +
        c₁ * IsToroidalSurfaceChowRing.genericDegree y := by
  unfold arithPairing
  have hexp : (x + IsToroidalSurfaceChowRing.constArchShift c₁) *
      (y + IsToroidalSurfaceChowRing.constArchShift c₂) =
      x * y + x * IsToroidalSurfaceChowRing.constArchShift c₂ +
        y * IsToroidalSurfaceChowRing.constArchShift c₁ +
        IsToroidalSurfaceChowRing.constArchShift c₁ *
          IsToroidalSurfaceChowRing.constArchShift c₂ := by ring
  rw [hexp, IsToroidalSurfaceChowRing.constArchShift_mul_constArchShift, add_zero,
    map_add, map_add, IsToroidalSurfaceChowRing.arithDeg_mul_constArchShift,
    IsToroidalSurfaceChowRing.arithDeg_mul_constArchShift]

/-- Quadratic constant-metric shift $\widehat{\deg}((x + (0, c))^2) =
\widehat{\deg}(x^2) + 2 c \deg_{\mathbb{Q}}(x)$. -/
theorem arithSelfIntersection_add_constArchShift (x : A) (c : ℝ) :
    arithSelfIntersection (x + IsToroidalSurfaceChowRing.constArchShift c) =
      arithSelfIntersection x + 2 * c * IsToroidalSurfaceChowRing.genericDegree x := by
  rw [arithSelfIntersection_eq_pairing, arithPairing_add_constArchShift,
    ← arithSelfIntersection_eq_pairing]
  ring

/-- Reflexivity of toroidal numerical equivalence. -/
theorem isToroidalNumEquiv_refl (x : A) : IsToroidalNumEquiv x x := fun _ ↦ by
  rw [sub_self, mul_zero, map_zero]

/-- Symmetry of toroidal numerical equivalence. -/
theorem isToroidalNumEquiv_symm {x y : A} (h : IsToroidalNumEquiv x y) :
    IsToroidalNumEquiv y x := fun z ↦ by
  have heq : -z * (x - y) = z * (y - x) := by ring
  simpa [heq] using h (-z)

/-- Transitivity of toroidal numerical equivalence. -/
theorem isToroidalNumEquiv_trans {x y w : A}
    (hxy : IsToroidalNumEquiv x y) (hyw : IsToroidalNumEquiv y w) :
    IsToroidalNumEquiv x w := fun z ↦ by
  have hdecomp : z * (x - w) = z * (x - y) + z * (y - w) := by ring
  rw [hdecomp, map_add, hxy z, hyw z, add_zero]

/-- Invariance of arithmetic self-intersections under toroidal numerical equivalence. -/
theorem arithSelfIntersection_eq_of_isToroidalNumEquiv {x y : A} (h : IsToroidalNumEquiv x y) :
    arithSelfIntersection x = arithSelfIntersection y := by
  unfold arithSelfIntersection
  have hdiff : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
  have hz : IsToroidalSurfaceChowRing.arithDeg (x ^ 2 - y ^ 2) = 0 := hdiff ▸ h (x + y)
  rw [map_sub] at hz
  linarith

end ToroidalSurfaceChowAPI

/-- Five-component graded commutative $\mathbb{R}$-algebra modeling the numerical arithmetic surface
Chow algebra with horizontal degree $X$, archimedean shift $Y$, and fibral class $F$. -/
@[ext]
structure ToroidalSurfaceChowElem where
  /-- Codimension-$0$ scalar component. -/
  codimZero : ℝ
  /-- Codimension-$1$ generic-fiber geometric degree coefficient along $X$. -/
  genDeg : ℝ
  /-- Codimension-$1$ archimedean height shift coefficient along $Y$. -/
  archShift : ℝ
  /-- Codimension-$1$ vertical fibral component along $F$ ($F^2 = -Z$). -/
  fibral : ℝ
  /-- Codimension-$2$ top arithmetic degree coefficient along $Z = X Y$. -/
  topDeg : ℝ

/-- Coordinate projection of `ToroidalSurfaceChowElem` into $\mathbb{R}^5$. -/
def ToroidalSurfaceChowElem.toProd (a : ToroidalSurfaceChowElem) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (a.codimZero, a.genDeg, a.archShift, a.fibral, a.topDeg)

/-- Injectivity of `ToroidalSurfaceChowElem.toProd`. -/
theorem ToroidalSurfaceChowElem.toProd_injective :
    Function.Injective ToroidalSurfaceChowElem.toProd := fun a b h ↦ by
  injection h with h0 hr1
  injection hr1 with h1 hr2
  injection hr2 with h2 hr3
  injection hr3 with h3 h4
  exact ToroidalSurfaceChowElem.ext h0 h1 h2 h3 h4

/-- Conjunction-form extensionality helper on `ToroidalSurfaceChowElem`. -/
theorem ToroidalSurfaceChowElem.ring_eq (a b : ToroidalSurfaceChowElem)
    (h : a.codimZero = b.codimZero ∧ a.genDeg = b.genDeg ∧ a.archShift = b.archShift ∧
      a.fibral = b.fibral ∧ a.topDeg = b.topDeg) : a = b :=
  ToroidalSurfaceChowElem.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Zero element of `ToroidalSurfaceChowElem`. -/
instance instZeroToroidalSurfaceChowElem : Zero ToroidalSurfaceChowElem := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Multiplicative identity of `ToroidalSurfaceChowElem`. -/
instance instOneToroidalSurfaceChowElem : One ToroidalSurfaceChowElem := ⟨⟨1, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `ToroidalSurfaceChowElem`. -/
instance instAddToroidalSurfaceChowElem : Add ToroidalSurfaceChowElem :=
  ⟨fun a b ↦ ⟨a.codimZero + b.codimZero, a.genDeg + b.genDeg, a.archShift + b.archShift,
    a.fibral + b.fibral, a.topDeg + b.topDeg⟩⟩
/-- Componentwise negation on `ToroidalSurfaceChowElem`. -/
instance instNegToroidalSurfaceChowElem : Neg ToroidalSurfaceChowElem :=
  ⟨fun a ↦ ⟨-a.codimZero, -a.genDeg, -a.archShift, -a.fibral, -a.topDeg⟩⟩
/-- Componentwise subtraction on `ToroidalSurfaceChowElem`. -/
instance instSubToroidalSurfaceChowElem : Sub ToroidalSurfaceChowElem :=
  ⟨fun a b ↦ ⟨a.codimZero - b.codimZero, a.genDeg - b.genDeg, a.archShift - b.archShift,
    a.fibral - b.fibral, a.topDeg - b.topDeg⟩⟩
/-- Graded surface intersection multiplication on `ToroidalSurfaceChowElem`. -/
instance instMulToroidalSurfaceChowElem : Mul ToroidalSurfaceChowElem :=
  ⟨fun a b ↦ ⟨a.codimZero * b.codimZero, a.codimZero * b.genDeg + a.genDeg * b.codimZero,
    a.codimZero * b.archShift + a.archShift * b.codimZero,
    a.codimZero * b.fibral + a.fibral * b.codimZero,
    a.codimZero * b.topDeg + a.topDeg * b.codimZero +
      a.genDeg * b.archShift + a.archShift * b.genDeg - a.fibral * b.fibral⟩⟩
/-- Real scalar multiplication on `ToroidalSurfaceChowElem`. -/
instance instSMulRealToroidalSurfaceChowElem : SMul ℝ ToroidalSurfaceChowElem :=
  ⟨fun r a ↦ ⟨r * a.codimZero, r * a.genDeg, r * a.archShift, r * a.fibral, r * a.topDeg⟩⟩
/-- Natural-number scalar multiplication on `ToroidalSurfaceChowElem`. -/
instance instSMulNatToroidalSurfaceChowElem : SMul ℕ ToroidalSurfaceChowElem :=
  ⟨fun n a ↦ ⟨n • a.codimZero, n • a.genDeg, n • a.archShift, n • a.fibral, n • a.topDeg⟩⟩
/-- Integer scalar multiplication on `ToroidalSurfaceChowElem`. -/
instance instSMulIntToroidalSurfaceChowElem : SMul ℤ ToroidalSurfaceChowElem :=
  ⟨fun n a ↦ ⟨n • a.codimZero, n • a.genDeg, n • a.archShift, n • a.fibral, n • a.topDeg⟩⟩

@[local simp] private lemma ce_z : (0 : ToroidalSurfaceChowElem) = ⟨0, 0, 0, 0, 0⟩ := rfl
@[local simp] private lemma ce_o : (1 : ToroidalSurfaceChowElem) = ⟨1, 0, 0, 0, 0⟩ := rfl
@[local simp] private lemma ce_ad (a b : ToroidalSurfaceChowElem) : a + b =
    ⟨a.codimZero + b.codimZero, a.genDeg + b.genDeg, a.archShift + b.archShift,
     a.fibral + b.fibral, a.topDeg + b.topDeg⟩ := rfl
@[local simp] private lemma ce_sb (a b : ToroidalSurfaceChowElem) : a - b =
    ⟨a.codimZero - b.codimZero, a.genDeg - b.genDeg, a.archShift - b.archShift,
     a.fibral - b.fibral, a.topDeg - b.topDeg⟩ := rfl
@[local simp] private lemma ce_sm (r : ℝ) (a : ToroidalSurfaceChowElem) : r • a =
    ⟨r * a.codimZero, r * a.genDeg, r * a.archShift, r * a.fibral, r * a.topDeg⟩ := rfl
@[local simp] private lemma ce_mu (a b : ToroidalSurfaceChowElem) : a * b =
    ⟨a.codimZero * b.codimZero, a.codimZero * b.genDeg + a.genDeg * b.codimZero,
     a.codimZero * b.archShift + a.archShift * b.codimZero,
     a.codimZero * b.fibral + a.fibral * b.codimZero,
     a.codimZero * b.topDeg + a.topDeg * b.codimZero +
       a.genDeg * b.archShift + a.archShift * b.genDeg - a.fibral * b.fibral⟩ := rfl

/-- Commutative ring structure on `ToroidalSurfaceChowElem`. -/
instance instCommRingToroidalSurfaceChowElem : CommRing ToroidalSurfaceChowElem :=
  { ToroidalSurfaceChowElem.toProd_injective.addCommGroup ToroidalSurfaceChowElem.toProd rfl
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    mul := (· * ·)
    one := 1
    zero_mul := fun _ ↦ by simp [ce_z, ce_mu]
    mul_zero := fun _ ↦ by simp [ce_z, ce_mu]
    one_mul := fun _ ↦ by simp [ce_o, ce_mu]
    mul_one := fun _ ↦ by simp [ce_o, ce_mu]
    left_distrib := fun a b c ↦ ToroidalSurfaceChowElem.ring_eq _ _
      ⟨by simp [ce_mu, ce_ad, mul_add], ⟨by dsimp only [ce_mu, ce_ad]
                                            ring,
       ⟨by dsimp only [ce_mu, ce_ad]
           ring, ⟨by dsimp only [ce_mu, ce_ad]
                     ring, by dsimp only [ce_mu, ce_ad]
                              ring⟩⟩⟩⟩
    right_distrib := fun a b c ↦ ToroidalSurfaceChowElem.ring_eq _ _
      ⟨by simp [ce_mu, ce_ad, add_mul], ⟨by dsimp only [ce_mu, ce_ad]
                                            ring,
       ⟨by dsimp only [ce_mu, ce_ad]
           ring, ⟨by dsimp only [ce_mu, ce_ad]
                     ring, by dsimp only [ce_mu, ce_ad]
                              ring⟩⟩⟩⟩
    mul_assoc := fun a b c ↦ ToroidalSurfaceChowElem.ring_eq _ _
      ⟨by simp [ce_mu, mul_assoc], ⟨by dsimp only [ce_mu]
                                       ring,
       ⟨by dsimp only [ce_mu]
           ring, ⟨by dsimp only [ce_mu]
                     ring, by dsimp only [ce_mu]
                              ring⟩⟩⟩⟩
    mul_comm := fun a b ↦ ToroidalSurfaceChowElem.ring_eq _ _
      ⟨by simp [ce_mu, mul_comm], ⟨by dsimp only [ce_mu]
                                      ring,
       ⟨by dsimp only [ce_mu]
           ring, ⟨by dsimp only [ce_mu]
                     ring, by dsimp only [ce_mu]
                              ring⟩⟩⟩⟩ }

/-- Scalar ring homomorphism $\mathbb{R} \to \mathrm{ToroidalSurfaceChowElem}$. -/
def toroidalScalarHom : ℝ →+* ToroidalSurfaceChowElem where
  toFun r := ⟨r, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by simp [ce_mu]
  map_zero' := rfl
  map_add' _ _ := by simp [ce_ad]

/-- Commutative $\mathbb{R}$-algebra structure on `ToroidalSurfaceChowElem`. -/
instance instAlgebraRealToroidalSurfaceChowElem : Algebra ℝ ToroidalSurfaceChowElem where
  algebraMap := toroidalScalarHom
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by simp [toroidalScalarHom, ce_sm, ce_mu]

/-- Canonical `IsToroidalSurfaceChowRing` structure on `ToroidalSurfaceChowElem`. -/
instance instIsToroidalSurfaceChowRingElem :
    IsToroidalSurfaceChowRing ToroidalSurfaceChowElem where
  arithDeg := ⟨⟨fun a ↦ a.topDeg, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  genericDegree := ⟨⟨fun a ↦ a.genDeg, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  constArchShift := ⟨⟨fun c ↦ ⟨0, 0, c, 0, 0⟩, fun _ _ ↦ by simp [ce_ad]⟩,
    fun _ _ ↦ by simp [ce_sm]⟩
  genericDegree_constArchShift _ := rfl
  constArchShift_mul_constArchShift _ _ := by simp [ce_mu, ce_z]
  arithDeg_mul_constArchShift a c := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ce_mu]
    ring

/-! ### 3. Petersson Modular Bundles, Weight Scaling, and Kühn's Self-Intersection -/

/-- Family of Petersson-metrized modular line bundles on $\mathcal{X}_\Gamma$ valued in $A$,
generated by $\widehat{c}_1(\overline{\mathcal{L}}_{12})$ of generic-fiber degree $d_\Gamma$. -/
structure PeterssonModularSheaf (A : Type u) [CommRing A] [Algebra ℝ A]
    [IsToroidalSurfaceChowRing A] where
  /-- Underlying modular curve arithmetic surface $\mathcal{X}_\Gamma$. -/
  surface : ModularCurveSurface
  /-- Weight-$12$ pre-log-log Chern class $\widehat{c}_1(\overline{\mathcal{L}}_{12}) \in A$. -/
  classTwelve : A
  /-- Geometric degree $\deg_{\mathbb{Q}}(\mathcal{L}_{12}) = d_\Gamma$ on the generic fiber. -/
  deg_classTwelve :
    IsToroidalSurfaceChowRing.genericDegree classTwelve = (surface.levelIndex : ℝ)

section PeterssonBundleTheory

variable {A : Type u} [CommRing A] [Algebra ℝ A] [IsToroidalSurfaceChowRing A]

/-- Pre-log-log Chern class $\widehat{c}_1(\overline{\mathcal{L}}_k) :=
\frac{k}{12} \widehat{c}_1(\overline{\mathcal{L}}_{12}) \in A$. -/
noncomputable def PeterssonModularSheaf.weightClass
    (B : PeterssonModularSheaf A) (k : ℤ) : A := ((k : ℝ) / 12) • B.classTwelve

/-- Class $\widehat{c}_1(\overline{\mathcal{L}}_k(\eta)) = \widehat{c}_1(\overline{\mathcal{L}}_k)
+ (0, k \eta)$ for $\lVert \cdot \rVert_{\mathrm{Pet}, \eta} = e^{-\eta k} \lVert \cdot \rVert$. -/
noncomputable def PeterssonModularSheaf.rescaledNormWeightClass
    (B : PeterssonModularSheaf A) (k : ℤ) (eta : ℝ) : A :=
  B.weightClass k + IsToroidalSurfaceChowRing.constArchShift ((k : ℝ) * eta)

/-- Class $\widehat{c}_1(\overline{\mathcal{L}}_k[\lambda]) =
\widehat{c}_1(\overline{\mathcal{L}}_k) + (0, \frac{k \lambda}{2})$ for
$\lVert \cdot \rVert_{\mathrm{Pet}, [\lambda]}^2 = e^{-\lambda k} \lVert \cdot \rVert^2$. -/
noncomputable def PeterssonModularSheaf.rescaledSqNormWeightClass
    (B : PeterssonModularSheaf A) (k : ℤ) (lam : ℝ) : A :=
  B.weightClass k + IsToroidalSurfaceChowRing.constArchShift ((k : ℝ) * lam / 2)

@[scoped simp]
lemma PeterssonModularSheaf.weightClass_zero (B : PeterssonModularSheaf A) :
    B.weightClass 0 = 0 := by simp [PeterssonModularSheaf.weightClass]

@[scoped simp]
lemma PeterssonModularSheaf.weightClass_twelve (B : PeterssonModularSheaf A) :
    B.weightClass 12 = B.classTwelve := by
  unfold PeterssonModularSheaf.weightClass
  norm_num

/-- Weight additivity $\widehat{c}_1(\overline{\mathcal{L}}_{k_1 + k_2}) =
\widehat{c}_1(\overline{\mathcal{L}}_{k_1}) + \widehat{c}_1(\overline{\mathcal{L}}_{k_2})$. -/
theorem PeterssonModularSheaf.weightClass_add (B : PeterssonModularSheaf A) (k₁ k₂ : ℤ) :
    B.weightClass (k₁ + k₂) = B.weightClass k₁ + B.weightClass k₂ := by
  unfold PeterssonModularSheaf.weightClass
  have hdiv : ((k₁ + k₂ : ℤ) : ℝ) / 12 = (k₁ : ℝ) / 12 + (k₂ : ℝ) / 12 := by
    push_cast
    ring
  rw [hdiv, add_smul]

/-- Generic-fiber degree $\deg_{\mathbb{Q}}(\widehat{c}_1(\overline{\mathcal{L}}_k)) =
\frac{k d_\Gamma}{12}$. -/
theorem PeterssonModularSheaf.genericDegree_weightClass
    (B : PeterssonModularSheaf A) (k : ℤ) :
    IsToroidalSurfaceChowRing.genericDegree (B.weightClass k) =
      (B.surface.modularBundleDegree k : ℝ) := by
  unfold PeterssonModularSheaf.weightClass ModularCurveSurface.modularBundleDegree
  rw [LinearMap.map_smul, smul_eq_mul, B.deg_classTwelve]
  push_cast
  ring

/-- Ring-level quadratic weight scaling $\widehat{c}_1(\overline{\mathcal{L}}_k)^2 =
\bigl(\frac{k}{12}\bigr)^2 \widehat{c}_1(\overline{\mathcal{L}}_{12})^2$. -/
theorem PeterssonModularSheaf.weightClass_sq_eq (B : PeterssonModularSheaf A) (k : ℤ) :
    (B.weightClass k) ^ 2 = (((k : ℝ) / 12) ^ 2) • (B.classTwelve ^ 2) := by
  unfold PeterssonModularSheaf.weightClass
  rw [sq, smul_mul_smul_comm, ← sq, ← sq]

/-- Kühn–Burgos–Kramer–Kühn quadratic weight-scaling identity for arithmetic self-intersections. -/
theorem PeterssonModularSheaf.selfIntersection_weightClass
    (B : PeterssonModularSheaf A) (k : ℤ) :
    arithSelfIntersection (B.weightClass k) =
      ((k : ℝ) / 12) ^ 2 * arithSelfIntersection B.classTwelve :=
  arithSelfIntersection_smul ((k : ℝ) / 12) B.classTwelve

/-- Mixed-weight arithmetic intersection pairing $\frac{k_1 k_2}{144}
\widehat{\deg}(\widehat{c}_1(\overline{\mathcal{L}}_{12})^2)$. -/
theorem PeterssonModularSheaf.pairing_weightClass (B : PeterssonModularSheaf A) (k₁ k₂ : ℤ) :
    arithPairing (B.weightClass k₁) (B.weightClass k₂) =
      ((k₁ : ℝ) * (k₂ : ℝ) / 144) * arithSelfIntersection B.classTwelve := by
  unfold PeterssonModularSheaf.weightClass
  rw [arithPairing_smul_left, arithPairing_smul_right, ← arithSelfIntersection_eq_pairing]
  ring

/-- Exact BKK shift law under norm rescaling $\lVert \cdot \rVert_{\mathrm{Pet}, \eta} =
e^{-\eta k} \lVert \cdot \rVert_{\mathrm{Pet}}$. -/
theorem PeterssonModularSheaf.selfIntersection_rescaledNormWeightClass
    (B : PeterssonModularSheaf A) (k : ℤ) (eta : ℝ) :
    arithSelfIntersection (B.rescaledNormWeightClass k eta) =
      ((k : ℝ) / 12) ^ 2 * arithSelfIntersection B.classTwelve +
        (k : ℝ) ^ 2 * (B.surface.levelIndex : ℝ) / 6 * eta := by
  unfold PeterssonModularSheaf.rescaledNormWeightClass
  rw [arithSelfIntersection_add_constArchShift, B.selfIntersection_weightClass,
    B.genericDegree_weightClass]
  unfold ModularCurveSurface.modularBundleDegree
  push_cast
  ring

/-- Exact BKK shift under squared-norm rescaling $\lVert \cdot \rVert_{\mathrm{Pet}, [\lambda]}^2
= e^{-\lambda k} \lVert \cdot \rVert_{\mathrm{Pet}}^2$. -/
theorem PeterssonModularSheaf.selfIntersection_rescaledSqNormWeightClass
    (B : PeterssonModularSheaf A) (k : ℤ) (lam : ℝ) :
    arithSelfIntersection (B.rescaledSqNormWeightClass k lam) =
      ((k : ℝ) / 12) ^ 2 * arithSelfIntersection B.classTwelve +
        (k : ℝ) ^ 2 * (B.surface.levelIndex : ℝ) / 12 * lam := by
  unfold PeterssonModularSheaf.rescaledSqNormWeightClass
  rw [arithSelfIntersection_add_constArchShift, B.selfIntersection_weightClass,
    B.genericDegree_weightClass]
  unfold ModularCurveSurface.modularBundleDegree
  push_cast
  ring

/-- Compatibility $\overline{\mathcal{L}}_k[\lambda] = \overline{\mathcal{L}}_k(\lambda / 2)$. -/
theorem PeterssonModularSheaf.rescaledSqNormWeightClass_eq_rescaledNorm
    (B : PeterssonModularSheaf A) (k : ℤ) (lam : ℝ) :
    B.rescaledSqNormWeightClass k lam = B.rescaledNormWeightClass k (lam / 2) := by
  unfold PeterssonModularSheaf.rescaledSqNormWeightClass
    PeterssonModularSheaf.rescaledNormWeightClass
  have hmul : (k : ℝ) * lam / 2 = (k : ℝ) * (lam / 2) := by ring
  rw [hmul]

/-- Explicit shift $+\frac{k^2 d_\Gamma}{12} \log(4\pi)$ between $(4\pi y)^k$ and $y^k$. -/
theorem PeterssonModularSheaf.selfIntersection_unnormalized_vs_petersson
    (B : PeterssonModularSheaf A) (k : ℤ) :
    arithSelfIntersection (B.rescaledSqNormWeightClass k (Real.log (4 * Real.pi))) -
        arithSelfIntersection (B.weightClass k) =
      (k : ℝ) ^ 2 * (B.surface.levelIndex : ℝ) / 12 * Real.log (4 * Real.pi) := by
  rw [B.selfIntersection_rescaledSqNormWeightClass, B.selfIntersection_weightClass]
  ring

end PeterssonBundleTheory

/-- Spectral Kronecker–Rohrlich–Kühn invariant governing the arithmetic Bézout decomposition of
$\widehat{c}_1(\overline{\mathcal{L}}_{12})^2$ on $\mathcal{X}(1)$ via Ramanujan's $\Delta$. -/
structure KuhnModularSelfIntersection where
  /-- Value $z_{-1} = \frac{\zeta'(-1)}{\zeta(-1)}$ entering Kronecker's first limit formula. -/
  zetaLogDerivMinusOne : ℝ

/-- Regularized cusp height $h_{\overline{\mathcal{L}}_{12}}([\infty]) = 6 - 6\log(4\pi)$. -/
noncomputable def KuhnModularSelfIntersection.cuspHeightInfinity : ℝ :=
  6 - 6 * Real.log (4 * Real.pi)

/-- Regularized Kronecker–Rohrlich integral $12 z_{-1} + 12 - 6\log(4\pi)$. -/
noncomputable def KuhnModularSelfIntersection.kroneckerRohrlichIntegral
    (K : KuhnModularSelfIntersection) : ℝ :=
  12 * K.zetaLogDerivMinusOne + 12 - 6 * Real.log (4 * Real.pi)

/-- Arithmetic Bézout self-intersection $h_{\overline{\mathcal{L}}_{12}}([\infty]) -
I_{\mathrm{reg}}(\Delta)$ on $\mathcal{X}(1)$. -/
noncomputable def KuhnModularSelfIntersection.levelOneSelfIntersectionTwelve
    (K : KuhnModularSelfIntersection) : ℝ :=
  KuhnModularSelfIntersection.cuspHeightInfinity - K.kroneckerRohrlichIntegral

/-- Pullback self-intersection $d_\Gamma (k/12)^2
\widehat{\deg}_{\mathcal{X}(1)}(\widehat{c}_1(\overline{\mathcal{L}}_{12})^2)$ on
$\mathcal{X}_\Gamma$. -/
noncomputable def KuhnModularSelfIntersection.modularSelfIntersection
    (K : KuhnModularSelfIntersection) (S : ModularCurveSurface) (k : ℤ) : ℝ :=
  (S.levelIndex : ℝ) * ((k : ℝ) / 12) ^ 2 * K.levelOneSelfIntersectionTwelve

/-- Faltings Hodge self-intersection $\widehat{\deg}_{\overline{\mathcal{M}}_{1,1}}
(\widehat{c}_1(\overline{\omega}_{\mathrm{Fal}})^2)$ on $\overline{\mathcal{M}}_{1,1}$. -/
noncomputable def KuhnModularSelfIntersection.stackFaltingsHodgeSelfIntersection
    (K : KuhnModularSelfIntersection) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 12 : ℝ) ^ 2 * K.levelOneSelfIntersectionTwelve +
    (1 : ℝ) ^ 2 / 12 * Real.log (2 * Real.pi))

/-- Kühn's level-$1$ formula: $-6\log(4\pi)$ cancels, giving $-12 z_{-1} - 6$. -/
theorem KuhnModularSelfIntersection.levelOneSelfIntersectionTwelve_eq
    (K : KuhnModularSelfIntersection) :
    K.levelOneSelfIntersectionTwelve = -12 * K.zetaLogDerivMinusOne - 6 := by
  unfold KuhnModularSelfIntersection.levelOneSelfIntersectionTwelve
    KuhnModularSelfIntersection.cuspHeightInfinity
    KuhnModularSelfIntersection.kroneckerRohrlichIntegral
  ring

/-- Arbitrary-weight and arbitrary-level Kühn self-intersection formula:
$-\frac{d_\Gamma k^2}{12}\bigl(\frac{\zeta'(-1)}{\zeta(-1)} + \frac{1}{2}\bigr)$. -/
theorem KuhnModularSelfIntersection.modularSelfIntersection_eq
    (K : KuhnModularSelfIntersection) (S : ModularCurveSurface) (k : ℤ) :
    K.modularSelfIntersection S k =
      -(S.levelIndex : ℝ) * (k : ℝ) ^ 2 / 12 * (K.zetaLogDerivMinusOne + 1 / 2) := by
  unfold KuhnModularSelfIntersection.modularSelfIntersection
  rw [K.levelOneSelfIntersectionTwelve_eq]
  ring

/-- Bost–Faltings self-intersection formula on $\overline{\mathcal{M}}_{1,1}$:
$-\frac{1}{24}\bigl(\frac{\zeta'(-1)}{\zeta(-1)} + \frac{1}{2} - \log(2\pi)\bigr)$. -/
theorem KuhnModularSelfIntersection.stackFaltingsHodgeSelfIntersection_eq
    (K : KuhnModularSelfIntersection) :
    K.stackFaltingsHodgeSelfIntersection =
      -(1 / 24 : ℝ) * (K.zetaLogDerivMinusOne + 1 / 2 - Real.log (2 * Real.pi)) := by
  unfold KuhnModularSelfIntersection.stackFaltingsHodgeSelfIntersection
  rw [K.levelOneSelfIntersectionTwelve_eq]
  ring

/-- Product-formula invariance of the modular arithmetic Bézout decomposition under scaling
$\Delta \mapsto e^u \Delta$ ($u = \log c \in \mathbb{R}$). -/
theorem bezout_scalar_rescaling_invariance (S : ModularCurveSurface)
    (cuspTerm archIntegral u : ℝ) :
    (cuspTerm + (S.levelIndex : ℝ) * u) -
        (archIntegral + u * S.peterssonCurvatureIntegral 12) =
      cuspTerm - archIntegral := by
  rw [peterssonCurvatureIntegral_eq_modularBundleDegree, S.modularBundleDegree_twelve]
  push_cast
  ring

/-- Canonical concrete realization of `PeterssonModularSheaf` in `ToroidalSurfaceChowElem`. -/
noncomputable def KuhnModularSelfIntersection.canonicalBundle
    (K : KuhnModularSelfIntersection) (S : ModularCurveSurface) :
    PeterssonModularSheaf ToroidalSurfaceChowElem where
  surface := S
  classTwelve := ⟨0, (S.levelIndex : ℝ), K.levelOneSelfIntersectionTwelve / 2, 0, 0⟩
  deg_classTwelve := rfl

/-- Verification that `K.canonicalBundle S` reproduces `K.modularSelfIntersection S k`. -/
theorem KuhnModularSelfIntersection.selfIntersection_canonicalBundle
    (K : KuhnModularSelfIntersection) (S : ModularCurveSurface) (k : ℤ) :
    arithSelfIntersection ((K.canonicalBundle S).weightClass k) =
      K.modularSelfIntersection S k := by
  rw [(K.canonicalBundle S).selfIntersection_weightClass]
  unfold KuhnModularSelfIntersection.modularSelfIntersection
  have h12 : arithSelfIntersection (K.canonicalBundle S).classTwelve =
      (S.levelIndex : ℝ) * K.levelOneSelfIntersectionTwelve := by
    unfold arithSelfIntersection KuhnModularSelfIntersection.canonicalBundle
    rw [sq]
    simp only [IsToroidalSurfaceChowRing.arithDeg, LinearMap.coe_mk, AddHom.coe_mk, ce_mu]
    ring
  rw [h12]
  ring

/-! ### 4. Cusp Green Pairing and Manin–Drinfeld Torsion Orthogonality -/

/-- Burgos–Kramer–Kühn cusp Green height pairing on a cusp set `C` valued in `A`, with horizontal
cusp classes $\widehat{D}_P$ of generic degree $1$, Zariski negative-semidefinite vertical fibral
adjustments $W_{P,Q}$ of generic degree $0$, and the Manin–Drinfeld modular-unit torsion relation
$m(\widehat{D}_P - \widehat{D}_Q + W_{P,Q}) \equiv_{\mathrm{num}} (0, c)$. -/
structure CuspHeightPairing (A : Type u) (C : Type v) [CommRing A] [Algebra ℝ A]
    [IsToroidalSurfaceChowRing A] where
  /-- Toroidal divisor class $\widehat{D}_P \in A$ of each cusp section $P \in C$. -/
  cuspClass : C → A
  /-- Each horizontal cusp section has generic-fiber degree $1$. -/
  deg_cuspClass : ∀ P : C, IsToroidalSurfaceChowRing.genericDegree (cuspClass P) = 1
  /-- Rational vertical fibral divisor class $W_{P,Q} \in A$. -/
  verticalAdjustment : C → C → A
  /-- Vertical fibral classes have generic-fiber degree $0$. -/
  deg_verticalAdjustment :
    ∀ P Q : C, IsToroidalSurfaceChowRing.genericDegree (verticalAdjustment P Q) = 0
  /-- Zariski negative semidefiniteness $\widehat{\deg}(W_{P,Q}^2) \le 0$. -/
  vertical_self_nonpos :
    ∀ P Q : C, arithSelfIntersection (verticalAdjustment P Q) ≤ 0
  /-- Manin–Drinfeld modular-unit torsion relation in $A$. -/
  manin_drinfeld_torsion :
    ∀ P Q : C, ∃ (m : ℕ) (c : ℝ), 1 ≤ m ∧
      IsToroidalNumEquiv ((m : ℝ) • (cuspClass P - cuspClass Q + verticalAdjustment P Q))
        (IsToroidalSurfaceChowRing.constArchShift c)

section CuspPairingTheory

variable {A : Type u} {C : Type v} [CommRing A] [Algebra ℝ A] [IsToroidalSurfaceChowRing A]

/-- Vertically adjusted cusp difference $\Phi_{P,Q} := \widehat{D}_P - \widehat{D}_Q + W_{P,Q}$. -/
def CuspHeightPairing.adjustedCuspDiff (H : CuspHeightPairing A C) (P Q : C) : A :=
  H.cuspClass P - H.cuspClass Q + H.verticalAdjustment P Q

/-- Raw BKK cusp pairing entry $\langle \widehat{D}_P, \widehat{D}_Q \rangle_{\mathrm{BKK}}$. -/
def CuspHeightPairing.bkkEntry (H : CuspHeightPairing A C) (P Q : C) : ℝ :=
  arithPairing (H.cuspClass P) (H.cuspClass Q)

/-- Néron–Tate cusp height $\widehat{h}_{\mathrm{NT}}(D_P - D_Q) := -\frac{1}{2}
\widehat{\deg}(\Phi_{P,Q}^2)$. -/
noncomputable def CuspHeightPairing.neronTateCuspHeight
    (H : CuspHeightPairing A C) (P Q : C) : ℝ :=
  -(1 / 2 : ℝ) * arithSelfIntersection (H.adjustedCuspDiff P Q)

@[scoped simp]
lemma CuspHeightPairing.genericDegree_cuspDiff (H : CuspHeightPairing A C) (P Q : C) :
    IsToroidalSurfaceChowRing.genericDegree (H.cuspClass P - H.cuspClass Q) = 0 := by
  rw [map_sub, H.deg_cuspClass P, H.deg_cuspClass Q, sub_self]

@[scoped simp]
lemma CuspHeightPairing.genericDegree_adjustedCuspDiff (H : CuspHeightPairing A C) (P Q : C) :
    IsToroidalSurfaceChowRing.genericDegree (H.adjustedCuspDiff P Q) = 0 := by
  unfold CuspHeightPairing.adjustedCuspDiff
  rw [map_add, H.genericDegree_cuspDiff, H.deg_verticalAdjustment, add_zero]

/-- Manin–Drinfeld degree-zero orthogonality $\langle Z, \Phi_{P,Q} \rangle_{\mathrm{BKK}} = 0$
whenever $\deg_{\mathbb{Q}}(Z) = 0$. -/
theorem CuspHeightPairing.arithPairing_adjustedCuspDiff_eq_zero_of_deg_zero
    (H : CuspHeightPairing A C) (P Q : C) {Z : A}
    (hZ : IsToroidalSurfaceChowRing.genericDegree Z = 0) :
    arithPairing Z (H.adjustedCuspDiff P Q) = 0 := by
  rcases H.manin_drinfeld_torsion P Q with ⟨m, c, hm, hnum⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hz := hnum Z
  rw [mul_sub, mul_smul_comm, map_sub, LinearMap.map_smul, smul_eq_mul,
    IsToroidalSurfaceChowRing.arithDeg_mul_constArchShift, hZ, mul_zero, sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hm_pos)

/-- Orthogonality between $\Phi_{P,Q}$ and all vertical adjustments $W_{P', Q'}$. -/
theorem CuspHeightPairing.arithPairing_adjustedCuspDiff_vertical_eq_zero
    (H : CuspHeightPairing A C) (P Q P' Q' : C) :
    arithPairing (H.adjustedCuspDiff P Q) (H.verticalAdjustment P' Q') = 0 := by
  rw [arithPairing_comm]
  exact H.arithPairing_adjustedCuspDiff_eq_zero_of_deg_zero P Q (H.deg_verticalAdjustment P' Q')

/-- Self-intersection $\widehat{\deg}(\Phi_{P,Q}^2) = 0$ on the arithmetic surface. -/
theorem CuspHeightPairing.selfIntersection_adjustedCuspDiff_eq_zero
    (H : CuspHeightPairing A C) (P Q : C) : arithSelfIntersection (H.adjustedCuspDiff P Q) = 0 := by
  rw [arithSelfIntersection_eq_pairing]
  exact H.arithPairing_adjustedCuspDiff_eq_zero_of_deg_zero P Q
    (H.genericDegree_adjustedCuspDiff P Q)

/-- Vanishing of the Néron–Tate cusp height $\widehat{h}_{\mathrm{NT}}(D_P - D_Q) = 0$. -/
theorem CuspHeightPairing.neronTateCuspHeight_eq_zero (H : CuspHeightPairing A C) (P Q : C) :
    H.neronTateCuspHeight P Q = 0 := by
  unfold CuspHeightPairing.neronTateCuspHeight
  rw [H.selfIntersection_adjustedCuspDiff_eq_zero, mul_zero]

/-- Hriljac–BKK cusp difference pairing formula $\langle \widehat{D}_P - \widehat{D}_Q,
\widehat{D}_{P'} - \widehat{D}_{Q'} \rangle_{\mathrm{BKK}} = \langle W_{P,Q}, W_{P',Q'} \rangle$. -/
theorem CuspHeightPairing.cuspDiff_pairing_eq_vertical
    (H : CuspHeightPairing A C) (P Q P' Q' : C) :
    arithPairing (H.cuspClass P - H.cuspClass Q) (H.cuspClass P' - H.cuspClass Q') =
      arithPairing (H.verticalAdjustment P Q) (H.verticalAdjustment P' Q') := by
  have h1 : H.cuspClass P - H.cuspClass Q = H.adjustedCuspDiff P Q - H.verticalAdjustment P Q := by
    unfold CuspHeightPairing.adjustedCuspDiff
    abel
  have h2 : H.cuspClass P' - H.cuspClass Q' =
      H.adjustedCuspDiff P' Q' - H.verticalAdjustment P' Q' := by
    unfold CuspHeightPairing.adjustedCuspDiff
    abel
  rw [h1, h2, arithPairing_sub_left, arithPairing_sub_right, arithPairing_sub_right]
  have ha1 : arithPairing (H.adjustedCuspDiff P Q) (H.adjustedCuspDiff P' Q') = 0 := by
    rw [arithPairing_comm]
    exact H.arithPairing_adjustedCuspDiff_eq_zero_of_deg_zero P Q
      (H.genericDegree_adjustedCuspDiff P' Q')
  rw [ha1, H.arithPairing_adjustedCuspDiff_vertical_eq_zero P Q P' Q',
    H.arithPairing_adjustedCuspDiff_eq_zero_of_deg_zero P' Q' (H.deg_verticalAdjustment P Q)]
  ring

/-- Non-positivity $\widehat{\deg}((\widehat{D}_P - \widehat{D}_Q)^2) =
\widehat{\deg}(W_{P,Q}^2) \le 0$ and cusp off-diagonal inequality. -/
theorem CuspHeightPairing.cuspDiff_selfIntersection_nonpos (H : CuspHeightPairing A C) (P Q : C) :
    arithSelfIntersection (H.cuspClass P - H.cuspClass Q) =
        arithSelfIntersection (H.verticalAdjustment P Q) ∧
      arithSelfIntersection (H.cuspClass P - H.cuspClass Q) ≤ 0 ∧
      H.bkkEntry P P + H.bkkEntry Q Q ≤ 2 * H.bkkEntry P Q := by
  have heq : arithSelfIntersection (H.cuspClass P - H.cuspClass Q) =
      arithSelfIntersection (H.verticalAdjustment P Q) := by
    rw [arithSelfIntersection_eq_pairing, arithSelfIntersection_eq_pairing]
    exact H.cuspDiff_pairing_eq_vertical P Q P Q
  have hexp := arithSelfIntersection_sub (H.cuspClass P) (H.cuspClass Q)
  rw [arithSelfIntersection_eq_pairing (H.cuspClass P),
    arithSelfIntersection_eq_pairing (H.cuspClass Q)] at hexp
  have hle := heq.trans_le (H.vertical_self_nonpos P Q)
  unfold CuspHeightPairing.bkkEntry
  exact ⟨heq, hle, by linarith⟩

/-- Uniform archimedean shift of all cusp Green functions by $(0, c)$ shifts entries by $+2c$. -/
theorem CuspHeightPairing.bkkEntry_uniform_shift (H : CuspHeightPairing A C) (P Q : C) (c : ℝ) :
    arithPairing (H.cuspClass P + IsToroidalSurfaceChowRing.constArchShift c)
        (H.cuspClass Q + IsToroidalSurfaceChowRing.constArchShift c) =
      H.bkkEntry P Q + 2 * c := by
  rw [arithPairing_add_constArchShift, H.deg_cuspClass P, H.deg_cuspClass Q]
  unfold CuspHeightPairing.bkkEntry
  ring

end CuspPairingTheory

/-- Concrete two-cusp height pairing on `Bool` (modeling $\{0, \infty\}$ on $\mathcal{X}_0(p)$)
inside `ToroidalSurfaceChowElem` with fibral norm parameter $w \in \mathbb{R}$. -/
def twoCuspModelPairing (w : ℝ) : CuspHeightPairing ToroidalSurfaceChowElem Bool where
  cuspClass b := if b then ⟨0, 1, 0, -w, 0⟩ else ⟨0, 1, 0, 0, 0⟩
  deg_cuspClass b := Bool.rec rfl rfl b
  verticalAdjustment b₁ b₂ :=
    if b₁ = b₂ then 0 else if b₁ then ⟨0, 0, 0, w, 0⟩ else ⟨0, 0, 0, -w, 0⟩
  deg_verticalAdjustment b₁ b₂ := Bool.rec (Bool.rec rfl rfl b₂) (Bool.rec rfl rfl b₂) b₁
  vertical_self_nonpos b₁ b₂ := by
    cases b₁
    · cases b₂
      · rw [ite_eq_left rfl, arithSelfIntersection, zero_pow two_ne_zero, map_zero]
      · unfold arithSelfIntersection
        rw [sq]
        change 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 - (-w) * (-w) ≤ 0
        nlinarith [sq_nonneg w]
    · cases b₂
      · unfold arithSelfIntersection
        rw [sq]
        change 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 - w * w ≤ 0
        nlinarith [sq_nonneg w]
      · rw [ite_eq_left rfl, arithSelfIntersection, zero_pow two_ne_zero, map_zero]
  manin_drinfeld_torsion b₁ b₂ := by
    refine ⟨1, 0, le_rfl, fun z ↦ ?_⟩
    rw [Nat.cast_one, one_smul, map_zero, sub_zero]
    have hzero : ((if b₁ then (⟨0, 1, 0, -w, 0⟩ : ToroidalSurfaceChowElem) else ⟨0, 1, 0, 0, 0⟩) -
        (if b₂ then ⟨0, 1, 0, -w, 0⟩ else ⟨0, 1, 0, 0, 0⟩) +
        (if b₁ = b₂ then 0 else if b₁ then ⟨0, 0, 0, w, 0⟩ else ⟨0, 0, 0, -w, 0⟩)) = 0 := by
      cases b₁
      · refine Bool.rec (by simp) (by simp [ce_sb, ce_ad, ce_z]) b₂
      · refine Bool.rec (by simp [ce_sb, ce_ad, ce_z]) (by simp) b₂
    rw [hzero, mul_zero, map_zero]

/-- Explicit evaluation $\widehat{\deg}((\widehat{D}_\infty - \widehat{D}_0)^2) = -w^2$. -/
theorem twoCuspModelPairing_diff_selfIntersection (w : ℝ) :
    arithSelfIntersection
        ((twoCuspModelPairing w).cuspClass true - (twoCuspModelPairing w).cuspClass false) =
      -(w ^ 2) := by
  rw [((twoCuspModelPairing w).cuspDiff_selfIntersection_nonpos true false).1]
  unfold twoCuspModelPairing arithSelfIntersection
  simp only [sq, ite_true, reduceCtorEq, ite_false, IsToroidalSurfaceChowRing.arithDeg,
    LinearMap.coe_mk, AddHom.coe_mk, ce_mu]
  ring

/-! ### 5. Freixas i Montplet's Pointed Arithmetic Riemann–Roch Cusp Contribution -/

/-- Toroidal arithmetic height structure of an $n$-pointed hyperbolic curve $(\mathcal{X} \to S,
\sigma_1, \dots, \sigma_n)$ of genus $g$ ($2g - 2 + n \ge 1$) in the sense of Freixas i Montplet. -/
structure PointedStableCurveHeight (A : Type u) [CommRing A] [Algebra ℝ A]
    [IsToroidalSurfaceChowRing A] where
  /-- Genus $g$ of the smooth proper generic fiber $X$. -/
  genus : ℕ
  /-- Number $n$ of horizontal marked cusp/puncture sections. -/
  numPunctures : ℕ
  /-- Hyperbolicity condition $2g - 2 + n \ge 1$ on $X \setminus D$. -/
  hHyperbolic : 1 ≤ 2 * (genus : ℤ) - 2 + (numPunctures : ℤ)
  /-- Arithmetic Chern class $\widehat{c}_1(\overline{\omega}_{\mathcal{X}/S}) \in A$. -/
  dualizingClass : A
  /-- Family of $n$ horizontal puncture divisor classes $\widehat{D}_i \in A$. -/
  punctureClass : Fin numPunctures → A

section PointedRiemannRoch

variable {A : Type u} [CommRing A] [Algebra ℝ A] [IsToroidalSurfaceChowRing A]

/-- Total horizontal puncture divisor class $\widehat{D} := \sum_{i=1}^n \widehat{D}_i \in A$. -/
def PointedStableCurveHeight.totalPunctureClass (P : PointedStableCurveHeight A) : A :=
  ∑ i : Fin P.numPunctures, P.punctureClass i

/-- Logarithmic dualizing class $\widehat{c}_1(\overline{\omega}_{\mathcal{X}/S}(\mathcal{D})) :=
\widehat{c}_1(\overline{\omega}_{\mathcal{X}/S}) + \sum_{i=1}^n \widehat{D}_i \in A$. -/
def PointedStableCurveHeight.logDualizingClass (P : PointedStableCurveHeight A) : A :=
  P.dualizingClass + P.totalPunctureClass

/-- Hyperbolic Euler characteristic magnitude $\chi_{\mathrm{hyp}} = 2g - 2 + n \ge 1$. -/
def PointedStableCurveHeight.hyperbolicEulerMag (P : PointedStableCurveHeight A) : ℤ :=
  2 * (P.genus : ℤ) - 2 + (P.numPunctures : ℤ)

/-- Universal Gillet–Soulé–Bismut–Bost archimedean constant $2 \frac{\zeta'(-1)}{\zeta(-1)} + 1$. -/
def KuhnModularSelfIntersection.gilletSouleConstant (K : KuhnModularSelfIntersection) : ℝ :=
  2 * K.zetaLogDerivMinusOne + 1

/-- Scaled determinant-of-cohomology expression $12\,\widehat{\deg}\det R\pi_*
\overline{\omega}_{\mathcal{X}/S}(\mathcal{D})_{\mathrm{TZ}}$ in pointed arithmetic Riemann–Roch. -/
noncomputable def PointedStableCurveHeight.freixasDeterminantTwelve
    (P : PointedStableCurveHeight A) (K : KuhnModularSelfIntersection)
    (faltingsDelta cuspAnomaly : ℝ) : ℝ :=
  arithSelfIntersection P.logDualizingClass + faltingsDelta +
    (P.hyperbolicEulerMag : ℝ) * K.gilletSouleConstant + (P.numPunctures : ℝ) * cuspAnomaly

private lemma sum_mul_sum_eq_diag_of_offDiag_zero {n : ℕ} (f : Fin n → A)
    (hdisj : ∀ i j : Fin n, i ≠ j → arithPairing (f i) (f j) = 0) :
    arithSelfIntersection (∑ i : Fin n, f i) = ∑ i : Fin n, arithSelfIntersection (f i) := by
  unfold arithSelfIntersection
  rw [sq, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  have hsingle : ∑ j : Fin n, IsToroidalSurfaceChowRing.arithDeg (f i * f j) =
      IsToroidalSurfaceChowRing.arithDeg (f i * f i) :=
    Finset.sum_eq_single i (fun j _ hji ↦ hdisj i j hji.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hsingle, ← sq]

/-- Disjoint-puncture expansion of $\widehat{\deg}(\widehat{c}_1(\overline{\omega}(\mathcal{D}))^2)$
when $\langle \widehat{D}_i, \widehat{D}_j \rangle_{\mathrm{BKK}} = 0$ for $i \ne j$. -/
theorem PointedStableCurveHeight.selfIntersection_logDualizingClass_of_disjoint
    (P : PointedStableCurveHeight A)
    (hdisj : ∀ i j : Fin P.numPunctures, i ≠ j →
      arithPairing (P.punctureClass i) (P.punctureClass j) = 0) :
    arithSelfIntersection P.logDualizingClass = arithSelfIntersection P.dualizingClass +
      ∑ i : Fin P.numPunctures, (2 * arithPairing P.dualizingClass (P.punctureClass i) +
        arithSelfIntersection (P.punctureClass i)) := by
  unfold PointedStableCurveHeight.logDualizingClass PointedStableCurveHeight.totalPunctureClass
  rw [arithSelfIntersection_add, sum_mul_sum_eq_diag_of_offDiag_zero P.punctureClass hdisj]
  have hpair : arithPairing P.dualizingClass (∑ i : Fin P.numPunctures, P.punctureClass i) =
      ∑ i : Fin P.numPunctures, arithPairing P.dualizingClass (P.punctureClass i) := by
    unfold arithPairing
    rw [Finset.mul_sum, map_sum]
  rw [hpair, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]

/-- Pointed arithmetic adjunction formula in terms of the arithmetic cotangent classes $\psi_i$. -/
theorem PointedStableCurveHeight.selfIntersection_logDualizingClass_of_adjunction
    (P : PointedStableCurveHeight A) (ψ : Fin P.numPunctures → ℝ)
    (hdisj : ∀ i j : Fin P.numPunctures, i ≠ j →
      arithPairing (P.punctureClass i) (P.punctureClass j) = 0)
    (hadj : ∀ i : Fin P.numPunctures,
      arithPairing (P.dualizingClass + P.punctureClass i) (P.punctureClass i) = -ψ i) :
    arithSelfIntersection P.logDualizingClass = arithSelfIntersection P.dualizingClass -
      ∑ i : Fin P.numPunctures, (2 * ψ i + arithSelfIntersection (P.punctureClass i)) := by
  rw [P.selfIntersection_logDualizingClass_of_disjoint hdisj, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (arithSelfIntersection P.dualizingClass + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hi := hadj i
  rw [arithPairing_add_left, ← arithSelfIntersection_eq_pairing] at hi
  linarith

/-- Decomposition of pointed arithmetic Riemann–Roch into compact plus linear cusp terms. -/
theorem PointedStableCurveHeight.freixasDeterminantTwelve_cusp_split
    (P : PointedStableCurveHeight A) (K : KuhnModularSelfIntersection)
    (faltingsDelta cuspAnomaly : ℝ) :
    P.freixasDeterminantTwelve K faltingsDelta cuspAnomaly =
      arithSelfIntersection P.logDualizingClass + faltingsDelta +
        (2 * (P.genus : ℝ) - 2) * K.gilletSouleConstant +
        (P.numPunctures : ℝ) * (K.gilletSouleConstant + cuspAnomaly) := by
  unfold PointedStableCurveHeight.freixasDeterminantTwelve
    PointedStableCurveHeight.hyperbolicEulerMag
  push_cast
  ring

/-- Exact cancellation between Kühn's weight-$2$ Petersson self-intersection and the Gillet–Soulé
topological term on torsion-free modular curves, plus the $2(2g - 2 + c_\infty)\log 2$ shift. -/
theorem freixas_kuhn_modularCurve_cancellation
    (K : KuhnModularSelfIntersection) (S : ModularCurveSurface) (htf : S.IsTorsionFree) :
    K.modularSelfIntersection S 2 + (S.logCanonicalEulerChar : ℝ) * K.gilletSouleConstant = 0 ∧
      arithSelfIntersection ((K.canonicalBundle S).rescaledSqNormWeightClass 2 (Real.log 2)) +
        (S.logCanonicalEulerChar : ℝ) * K.gilletSouleConstant =
        2 * (S.logCanonicalEulerChar : ℝ) * Real.log 2 := by
  have hks_real : ((S.modularBundleDegree 2 : ℚ) : ℝ) = (S.logCanonicalEulerChar : ℝ) := by
    exact_mod_cast (S.kodairaSpencer_of_isTorsionFree htf).1
  unfold ModularCurveSurface.modularBundleDegree at hks_real
  push_cast at hks_real
  have hidx : (S.levelIndex : ℝ) = 6 * (S.logCanonicalEulerChar : ℝ) := by linarith
  have h1 : K.modularSelfIntersection S 2 +
      (S.logCanonicalEulerChar : ℝ) * K.gilletSouleConstant = 0 := by
    rw [K.modularSelfIntersection_eq]
    unfold KuhnModularSelfIntersection.gilletSouleConstant
    push_cast
    rw [hidx]
    ring
  refine ⟨h1, ?_⟩
  rw [(K.canonicalBundle S).selfIntersection_rescaledSqNormWeightClass,
    ← (K.canonicalBundle S).selfIntersection_weightClass, K.selfIntersection_canonicalBundle]
  have hsurf : (K.canonicalBundle S).surface = S := rfl
  rw [hsurf]
  push_cast
  have hshift : (2 : ℝ) ^ 2 * (S.levelIndex : ℝ) / 12 * Real.log 2 =
      2 * (S.logCanonicalEulerChar : ℝ) * Real.log 2 := by
    rw [hidx]
    ring
  linarith

end PointedRiemannRoch

/-! ### 6. Concrete Modular Curve Specializations ($N = 1, 2, 3, 5$) and Smooth Obstruction -/

/-- Compactified modular curve $\mathcal{X}_0(2)$ ($d = 3, c_\infty = 2, e_2 = 1, g = 0$). -/
def modularSurfaceGamma0Two : ModularCurveSurface := ⟨3, 2, 1, 0, 0, by omega, by omega, rfl⟩
/-- Compactified modular curve $\mathcal{X}_0(3)$ ($d = 4, c_\infty = 2, e_3 = 1, g = 0$). -/
def modularSurfaceGamma0Three : ModularCurveSurface := ⟨4, 2, 0, 1, 0, by omega, by omega, rfl⟩
/-- Principal level-$2$ modular curve $\mathcal{X}(2)$ ($d = 6, c_\infty = 3, g = 0$). -/
def modularSurfaceGammaTwo : ModularCurveSurface := ⟨6, 3, 0, 0, 0, by omega, by omega, rfl⟩
/-- Compactified modular curve $\mathcal{X}_0(5)$ ($d = 6, c_\infty = 2, e_2 = 2, g = 0$). -/
def modularSurfaceGamma0Five : ModularCurveSurface := ⟨6, 2, 2, 0, 0, by omega, by omega, rfl⟩
/-- Torsion-free modular curve $\mathcal{X}_1(5)$ ($d = 12, c_\infty = 4, g = 0$). -/
def modularSurfaceGamma1Five : ModularCurveSurface := ⟨12, 4, 0, 0, 0, by omega, by omega, rfl⟩
/-- Principal level-$5$ modular curve $\mathcal{X}(5)$ ($d = 60, c_\infty = 12, g = 0$). -/
def modularSurfaceGammaFive : ModularCurveSurface := ⟨60, 12, 0, 0, 0, by omega, by omega, rfl⟩

/-- Exact rational bundle degrees $\deg_{\mathbb{Q}}(\mathcal{L}_k)$ across $k \in \{2, 4, 6, 12\}$
and levels $N \in \{1, 2, 3, 5\}$. -/
theorem concrete_modularBundleDegree_specializations :
    (modularSurfaceSL2Z.modularBundleDegree 2 = 1 / 6 ∧
      modularSurfaceSL2Z.modularBundleDegree 4 = 1 / 3 ∧
      modularSurfaceSL2Z.modularBundleDegree 6 = 1 / 2 ∧
      modularSurfaceSL2Z.modularBundleDegree 12 = 1) ∧
    (modularSurfaceGamma0Two.modularBundleDegree 2 = 1 / 2 ∧
      modularSurfaceGamma0Two.modularBundleDegree 4 = 1 ∧
      modularSurfaceGamma0Two.modularBundleDegree 6 = 3 / 2 ∧
      modularSurfaceGamma0Two.modularBundleDegree 12 = 3) ∧
    (modularSurfaceGamma0Three.modularBundleDegree 2 = 2 / 3 ∧
      modularSurfaceGamma0Three.modularBundleDegree 4 = 4 / 3 ∧
      modularSurfaceGamma0Three.modularBundleDegree 6 = 2 ∧
      modularSurfaceGamma0Three.modularBundleDegree 12 = 4) ∧
    (modularSurfaceGammaTwo.modularBundleDegree 2 = 1 ∧
      modularSurfaceGammaTwo.modularBundleDegree 4 = 2 ∧
      modularSurfaceGammaTwo.modularBundleDegree 6 = 3 ∧
      modularSurfaceGammaTwo.modularBundleDegree 12 = 6) ∧
    (modularSurfaceGamma0Five.modularBundleDegree 12 = 6 ∧
      modularSurfaceGamma1Five.modularBundleDegree 2 = 2 ∧
      modularSurfaceGamma1Five.modularBundleDegree 12 = 12 ∧
      modularSurfaceGammaFive.modularBundleDegree 2 = 10) := by
  unfold ModularCurveSurface.modularBundleDegree modularSurfaceSL2Z modularSurfaceGamma0Two
    modularSurfaceGamma0Three modularSurfaceGammaTwo modularSurfaceGamma0Five
    modularSurfaceGamma1Five modularSurfaceGammaFive
  norm_num

/-- Torsion-free witness verification for $\Gamma(2)$, $\Gamma_1(5)$, and $\Gamma(5)$. -/
theorem concrete_torsionFree_modular_surfaces :
    modularSurfaceGammaTwo.IsTorsionFree ∧ modularSurfaceGamma1Five.IsTorsionFree ∧
      modularSurfaceGammaFive.IsTorsionFree ∧ modularSurfaceGammaTwo.logCanonicalEulerChar = 1 ∧
      modularSurfaceGamma1Five.logCanonicalEulerChar = 2 ∧
      modularSurfaceGammaFive.logCanonicalEulerChar = 10 :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Exact quadratic arithmetic self-intersection scaling ratios across $k \in \{2, 4, 6, 12\}$ and
levels $N \in \{1, 2, 3, 5\}$. -/
theorem concrete_selfIntersection_ratios (K : KuhnModularSelfIntersection) :
    K.modularSelfIntersection modularSurfaceSL2Z 2 =
        (1 / 36 : ℝ) * K.levelOneSelfIntersectionTwelve ∧
      K.modularSelfIntersection modularSurfaceSL2Z 4 =
        (1 / 9 : ℝ) * K.levelOneSelfIntersectionTwelve ∧
      K.modularSelfIntersection modularSurfaceSL2Z 6 =
        (1 / 4 : ℝ) * K.levelOneSelfIntersectionTwelve ∧
      K.modularSelfIntersection modularSurfaceGamma0Two 2 =
        (1 / 12 : ℝ) * K.levelOneSelfIntersectionTwelve ∧
      K.modularSelfIntersection modularSurfaceGamma0Three 2 =
        (1 / 9 : ℝ) * K.levelOneSelfIntersectionTwelve ∧
      K.modularSelfIntersection modularSurfaceGammaTwo 2 =
        (1 / 6 : ℝ) * K.levelOneSelfIntersectionTwelve ∧
      K.modularSelfIntersection modularSurfaceGamma1Five 2 =
        (1 / 3 : ℝ) * K.levelOneSelfIntersectionTwelve := by
  unfold KuhnModularSelfIntersection.modularSelfIntersection modularSurfaceSL2Z
    modularSurfaceGamma0Two modularSurfaceGamma0Three modularSurfaceGammaTwo
    modularSurfaceGamma1Five
  push_cast
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Radial Poincaré–Petersson curvature density $\rho \mapsto \frac{k}{2 \rho (\log(1/\rho))^2}$
in a local cusp uniformizer $q = \rho e^{i\theta}$ ($0 < \rho < 1$). -/
noncomputable def peterssonRadialDensity (k : ℤ) (ρ : ℝ) : ℝ :=
  (k : ℝ) / (2 * ρ * (Real.log (1 / ρ)) ^ 2)

/-- Cusp horoball Petersson curvature integral $\frac{k w_\infty}{2 \log(1/r)}$ for a cusp of width
$w_\infty \in \mathbb{N}$ at $|q_1| = e^{-2\pi y} \le r < 1$. -/
noncomputable def peterssonHoroballCuspIntegral (k : ℤ) (w_inf : ℕ) (r : ℝ) : ℝ :=
  (k : ℝ) * (w_inf : ℝ) / (2 * Real.log (1 / r))

private lemma hasDerivAt_inv_log_inv {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (fun x : ℝ ↦ 1 / Real.log (1 / x))
      (1 / (ρ * (Real.log (1 / ρ)) ^ 2)) ρ := by
  have hne : ρ ≠ 0 := ne_of_gt h0
  have hlog_ne : Real.log (1 / ρ) ≠ 0 := ne_of_gt (Real.log_pos (one_lt_one_div h0 h1))
  have hd_neg_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-(ρ⁻¹)) ρ := by
    refine (Real.hasDerivAt_log hne).fun_neg.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hne] with x _
    rw [one_div, Real.log_inv]
  refine ((hd_neg_log.fun_inv hlog_ne).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with x
    exact one_div (Real.log (1 / x))
  · field_simp [hne, hlog_ne]

/-- Exact Fundamental Theorem of Calculus evaluation of the Poincaré–Petersson curvature integral
over any compact cusp annulus $\varepsilon \le |q| \le r < 1$. -/
theorem integral_peterssonRadialDensity_annulus (k : ℤ) {ε r : ℝ}
    (hε : 0 < ε) (hεr : ε ≤ r) (hr : r < 1) :
    (∫ ρ in ε..r, peterssonRadialDensity k ρ) =
      (k : ℝ) / (2 * Real.log (1 / r)) - (k : ℝ) / (2 * Real.log (1 / ε)) := by
  have hderiv : ∀ x ∈ Set.uIcc ε r,
      HasDerivAt (fun t : ℝ ↦ ((k : ℝ) / 2) * (1 / Real.log (1 / t)))
        (peterssonRadialDensity k x) x := by
    intro x hx
    rw [Set.uIcc_of_le hεr] at hx
    have hd := (hasDerivAt_inv_log_inv (lt_of_lt_of_le hε hx.1)
      (lt_of_le_of_lt hx.2 hr)).const_mul ((k : ℝ) / 2)
    refine hd.congr_deriv ?_
    unfold peterssonRadialDensity
    ring
  have hcont : ContinuousOn (peterssonRadialDensity k) (Set.uIcc ε r) := by
    rw [Set.uIcc_of_le hεr]
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hr
    have hlog_ne : Real.log (1 / x) ≠ 0 := ne_of_gt (Real.log_pos (one_lt_one_div hx0 hx1))
    have hden_ne : 2 * x * (Real.log (1 / x)) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hx0)) (pow_ne_zero 2 hlog_ne)
    have hc_inv : ContinuousAt (fun t : ℝ ↦ 1 / t) x :=
      continuousAt_const.div continuousAt_id (ne_of_gt hx0)
    have hc_log : ContinuousAt (fun t : ℝ ↦ Real.log (1 / t)) x :=
      (Real.continuousAt_log (ne_of_gt (one_div_pos.mpr hx0))).comp hc_inv
    exact (continuousAt_const.div ((continuousAt_const.mul continuousAt_id).mul (hc_log.pow 2))
      hden_ne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- Improper cusp-disc limit $\lim_{\varepsilon \to 0^+} \int_\varepsilon^r \varrho_k(\rho) \, d\rho
= \frac{k}{2 \log(1/r)}$ for $0 < r < 1$. -/
theorem tendsto_integral_peterssonRadialDensity_nhdsWithin_zero (k : ℤ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun ε : ℝ ↦ ∫ ρ in ε..r, peterssonRadialDensity k ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (peterssonHoroballCuspIntegral k 1 r)) := by
  have h_inv : Tendsto (fun ε : ℝ ↦ 1 / ε) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h_den : Tendsto (fun ε : ℝ ↦ 2 * Real.log (1 / ε)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Real.tendsto_log_atTop.comp h_inv).const_mul_atTop zero_lt_two
  have h_inv_log_zero : Tendsto (fun ε : ℝ ↦ (k : ℝ) / (2 * Real.log (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [div_eq_mul_inv, mul_comm] using (tendsto_inv_atTop_zero.comp h_den).const_mul (k : ℝ)
  have h_diff : Tendsto
      (fun ε : ℝ ↦ (k : ℝ) / (2 * Real.log (1 / r)) - (k : ℝ) / (2 * Real.log (1 / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (peterssonHoroballCuspIntegral k 1 r)) := by
    unfold peterssonHoroballCuspIntegral
    simpa [sub_zero, mul_one] using tendsto_const_nhds.sub h_inv_log_zero
  refine h_diff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
  exact (integral_peterssonRadialDensity_annulus k hε.1 (le_of_lt hε.2) hr1).symm

/-- Smooth Gillet–Soulé cusp-annulus $O(r^2)$ upper bound for $|\beta(\rho)| \le M$. -/
theorem abs_integral_smoothCurvature_le_mul_sq {β : ℝ → ℝ} {ε r M : ℝ}
    (h0 : 0 ≤ ε) (hεr : ε ≤ r) (hM : 0 ≤ M) (hcont : ContinuousOn β (Set.Icc ε r))
    (hbdd : ∀ x ∈ Set.Icc ε r, |β x| ≤ M) : |∫ ρ in ε..r, 2 * ρ * β ρ| ≤ M * r ^ 2 := by
  have hf_int : IntervalIntegrable (fun ρ : ℝ ↦ 2 * ρ * β ρ) MeasureTheory.volume ε r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hεr]
    exact (continuousOn_const.mul continuousOn_id).mul hcont
  have hg_int : IntervalIntegrable (fun ρ : ℝ ↦ 2 * M * ρ) MeasureTheory.volume ε r :=
    ((continuous_const.mul continuous_id).continuousOn).intervalIntegrable
  have h_eval : (∫ ρ in ε..r, 2 * M * ρ) = M * r ^ 2 - M * ε ^ 2 := by
    have hd : ∀ x ∈ Set.uIcc ε r, HasDerivAt (fun t : ℝ ↦ M * t ^ 2) (2 * M * x) x := fun x _ ↦
      ((hasDerivAt_pow 2 x).const_mul M).congr_deriv (by ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg_int
  have hε2 : 0 ≤ M * ε ^ 2 := by positivity
  have h_upper : (∫ ρ in ε..r, 2 * ρ * β ρ) ≤ M * r ^ 2 := by
    refine le_trans (intervalIntegral.integral_mono_on hεr hf_int hg_int fun x hx ↦ ?_)
      (h_eval.trans_le (by linarith))
    have hx0 : 0 ≤ x := le_trans h0 hx.1
    have hbx : β x ≤ M := (abs_le.mp (hbdd x hx)).2
    nlinarith
  have h_lower : -(M * r ^ 2) ≤ ∫ ρ in ε..r, 2 * ρ * β ρ := by
    have hm : (∫ ρ in ε..r, -(2 * M * ρ)) ≤ ∫ ρ in ε..r, 2 * ρ * β ρ := by
      refine intervalIntegral.integral_mono_on hεr hg_int.neg hf_int fun x hx ↦ ?_
      have hx0 : 0 ≤ x := le_trans h0 hx.1
      have hbx : -M ≤ β x := (abs_le.mp (hbdd x hx)).1
      nlinarith
    have hneg : (∫ ρ in ε..r, -(2 * M * ρ)) = -(M * r ^ 2 - M * ε ^ 2) := by
      rw [intervalIntegral.integral_neg, h_eval]
    exact le_trans (by linarith) hm
  exact abs_le.mpr ⟨h_lower, h_upper⟩

/-- Asymptotic cusp comparison limit $\lim_{r \to 0^+} r^2 \log(1/r) = 0$. -/
theorem tendsto_sq_mul_log_inv_nhdsWithin_zero :
    Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_sub : Tendsto (fun t : ℝ ↦ (t / 2) ^ 1 * Real.exp (-t)) atTop (nhds 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (1 / 2)
    simpa [mul_zero, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
  have h_inv : Tendsto (fun r : ℝ ↦ 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h_log_atTop : Tendsto (fun r : ℝ ↦ 2 * Real.log (1 / r))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Real.tendsto_log_atTop.comp h_inv).const_mul_atTop zero_lt_two
  refine (h_sub.comp h_log_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_def]
  have hlog : -(2 * Real.log (1 / r)) = Real.log (r ^ 2) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  have hexp : Real.exp (-(2 * Real.log (1 / r))) = r ^ 2 := by
    rw [hlog, Real.exp_log (pow_pos hr 2)]
  calc
    (2 * Real.log (1 / r) / 2) ^ 1 * Real.exp (-(2 * Real.log (1 / r)))
      = Real.log (1 / r) * r ^ 2 := by rw [pow_one, mul_div_cancel_left₀ _ two_ne_zero, hexp]
    _ = r ^ 2 * Real.log (1 / r) := mul_comm _ _

/-- Quantitative small-radius dominance $M r^2 < \frac{\kappa}{\log(1/r)}$ near the cusp. -/
theorem exists_radius_smooth_lt_petersson {κ M r₀ : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M) (hr₀ : 0 < r₀) :
    ∃ r : ℝ, 0 < r ∧ r < min r₀ (1 / 2) ∧ M * r ^ 2 < κ / Real.log (1 / r) := by
  have hM1 : 0 < M + 1 := by linarith [hM]
  have h_lim : Tendsto (fun r : ℝ ↦ (M + 1) * (r ^ 2 * Real.log (1 / r)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_zero] using tendsto_sq_mul_log_inv_nhdsWithin_zero.const_mul (M + 1)
  have h_ev1 := h_lim.eventually (gt_mem_nhds hκ)
  have h_ev2 := Ioo_mem_nhdsGT (lt_min hr₀ (by norm_num : (0 : ℝ) < 1 / 2))
  rcases (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem (h_ev1.and h_ev2) with ⟨r, hr_lt, hr0, hr_m⟩
  have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_m (min_le_right _ _)
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr0 (by linarith))
  refine ⟨r, hr0, hr_m, (lt_div_iff₀ hlog_pos).mpr ?_⟩
  have hpos : 0 ≤ r ^ 2 * Real.log (1 / r) := mul_nonneg (sq_nonneg r) (le_of_lt hlog_pos)
  exact lt_of_le_of_lt (by nlinarith [hM1, hpos]) hr_lt

/-- Unconditional Gillet–Soulé smooth-metric obstruction: for $k \ne 0$ and $r_0 > 0$, no
continuous $\beta$ on $[0, r_0]$ matches the Poincaré–Petersson curvature integral on sub-annuli. -/
theorem no_smooth_petersson_curvature {k : ℤ} (hk : k ≠ 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ ∃ β : ℝ → ℝ, ContinuousOn β (Set.Icc 0 r₀) ∧
      ∀ ε r : ℝ, 0 < ε → ε ≤ r → r ≤ min r₀ (1 / 2) →
        (∫ ρ in ε..r, 2 * ρ * β ρ) = ∫ ρ in ε..r, peterssonRadialDensity k ρ := by
  rintro ⟨β, hcont, heq⟩
  set R₁ : ℝ := min r₀ (1 / 2)
  have hR₁_pos : 0 < R₁ := lt_min hr₀ (by norm_num)
  have hcont_R₁ : ContinuousOn β (Set.Icc 0 R₁) :=
    hcont.mono (Set.Icc_subset_Icc_right (min_le_left _ _))
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_R₁ with ⟨B, hB⟩
  set M : ℝ := max B 0
  have hbdd : ∀ x ∈ Set.Icc 0 R₁, |β x| ≤ M := fun x hx ↦ by
    have hBx : |β x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
    exact le_trans hBx (le_max_left B 0)
  have hk_pos : (0 : ℝ) < |(k : ℝ)| / 4 :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) (by norm_num)
  rcases exists_radius_smooth_lt_petersson hk_pos (le_max_right B 0) hR₁_pos
      with ⟨r, hr0, hr_lt, hr_viol⟩
  have hr_le_R₁ : r ≤ R₁ := le_trans (le_of_lt hr_lt) (min_le_left R₁ (1 / 2))
  have hr_lt_one : r < 1 := lt_of_lt_of_le hr_lt (le_trans (min_le_right R₁ (1 / 2)) (by norm_num))
  have hε_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hε_le_r : r ^ 2 ≤ r := by nlinarith
  have h_sm_le := abs_integral_smoothCurvature_le_mul_sq (le_of_lt hε_pos) hε_le_r
    (le_max_right B 0) (hcont_R₁.mono (Set.Icc_subset_Icc (le_of_lt hε_pos) hr_le_R₁))
    (fun x hx ↦ hbdd x ⟨le_trans (le_of_lt hε_pos) hx.1, le_trans hx.2 hr_le_R₁⟩)
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr0 hr_lt_one)
  have hlog_sq : Real.log (1 / r ^ 2) = 2 * Real.log (1 / r) := by
    have h1 : (1 : ℝ) / r ^ 2 = (1 / r) ^ 2 := by ring
    rw [h1, Real.log_pow]
    ring
  have h_pet_simp : (∫ ρ in r ^ 2..r, peterssonRadialDensity k ρ) =
      (k : ℝ) / (4 * Real.log (1 / r)) := by
    rw [integral_peterssonRadialDensity_annulus k hε_pos hε_le_r hr_lt_one, hlog_sq]
    field_simp [ne_of_gt hlog_pos]
    ring
  have h_abs_pet : |∫ ρ in r ^ 2..r, peterssonRadialDensity k ρ| =
      (|(k : ℝ)| / 4) / Real.log (1 / r) := by
    rw [h_pet_simp, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_pos hlog_pos]
    ring
  rw [heq (r ^ 2) r hε_pos hε_le_r hr_le_R₁, h_abs_pet] at h_sm_le
  linarith

/-- Ground torsion-free witness for $\mathcal{X}(2)$. -/
theorem isTorsionFree_gammaTwo : modularSurfaceGammaTwo.IsTorsionFree := ⟨rfl, rfl⟩
/-- Ground torsion-free witness for $\mathcal{X}_1(5)$. -/
theorem isTorsionFree_gamma1Five : modularSurfaceGamma1Five.IsTorsionFree := ⟨rfl, rfl⟩
/-- Ground Kronecker–Rohrlich–Kühn spectral witness at $z_{-1} = 0$. -/
def kuhnZeroZetaWitness : KuhnModularSelfIntersection := ⟨0⟩
/-- Ground Kronecker–Rohrlich–Kühn spectral witness at $z_{-1} = 1$. -/
def kuhnUnitZetaWitness : KuhnModularSelfIntersection := ⟨1⟩
/-- Ground Petersson modular sheaf family on $\mathcal{X}(1)$. -/
noncomputable def levelOnePeterssonSheaf : PeterssonModularSheaf ToroidalSurfaceChowElem :=
  kuhnZeroZetaWitness.canonicalBundle modularSurfaceSL2Z
/-- Ground Petersson modular sheaf family on $\mathcal{X}(2)$. -/
noncomputable def gammaTwoPeterssonSheaf : PeterssonModularSheaf ToroidalSurfaceChowElem :=
  kuhnUnitZetaWitness.canonicalBundle modularSurfaceGammaTwo
/-- Ground two-cusp height pairing at fibral weight $w = 1$. -/
def unitTwoCuspPairing : CuspHeightPairing ToroidalSurfaceChowElem Bool := twoCuspModelPairing 1
/-- Ground two-cusp height pairing at fibral weight $w = 2$. -/
def doubleTwoCuspPairing : CuspHeightPairing ToroidalSurfaceChowElem Bool := twoCuspModelPairing 2
/-- Ground toroidal numerical equivalence for `unitTwoCuspPairing`. -/
theorem isToroidalNumEquiv_unitCuspAdjusted :
    IsToroidalNumEquiv (unitTwoCuspPairing.adjustedCuspDiff true false) 0 := fun z ↦ by
  have hz : unitTwoCuspPairing.adjustedCuspDiff true false = 0 := by
    simp [unitTwoCuspPairing, twoCuspModelPairing, CuspHeightPairing.adjustedCuspDiff,
      ce_sb, ce_ad, ce_z]
  rw [hz, sub_zero, mul_zero, map_zero]
/-- Second ground toroidal numerical equivalence for `doubleTwoCuspPairing`. -/
theorem isToroidalNumEquiv_doubleCuspAdjusted :
    IsToroidalNumEquiv (doubleTwoCuspPairing.adjustedCuspDiff true false) 0 := fun z ↦ by
  have hz : doubleTwoCuspPairing.adjustedCuspDiff true false = 0 := by
    simp [doubleTwoCuspPairing, twoCuspModelPairing, CuspHeightPairing.adjustedCuspDiff,
      ce_sb, ce_ad, ce_z]
  rw [hz, sub_zero, mul_zero, map_zero]
/-- Ground pointed hyperbolic curve height for `ℙ¹ \ {0, 1, ∞}` (`g = 0, n = 3`). -/
def thricePuncturedLineHeight : PointedStableCurveHeight ToroidalSurfaceChowElem :=
  ⟨0, 3, by norm_num, ⟨0, -2, 0, 0, 0⟩, fun _ ↦ ⟨0, 1, 0, 0, 0⟩⟩
/-- Ground pointed hyperbolic curve height for a once-punctured elliptic curve ($g = 1, n = 1$). -/
def oncePuncturedTorusHeight : PointedStableCurveHeight ToroidalSurfaceChowElem :=
  ⟨1, 1, by norm_num, 0, fun _ ↦ ⟨0, 1, 0, 0, 0⟩⟩

end AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight

end
