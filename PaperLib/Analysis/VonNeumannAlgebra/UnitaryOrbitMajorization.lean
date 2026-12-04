module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.NormalState
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Unitary Orbit Convex Hulls and Tracial Majorization in von Neumann Algebras

This module develops unitary orbits, shifted positive-part spectral truncations, and tracial
majorization on concrete von Neumann algebras, proves commutative and scalar base cases together
with hypothesis-sharpness counterexamples on the diagonal algebra on $\mathbb{C}^2$ under standard
Lean axioms, and states the two published theorems of F. Hiai and Y. Nakamura (*Trans. Amer. Math.
Soc.* **323** (1991), 1–38, Theorems 2.1 and 6.4) characterizing the ultraweak and operator-norm
closed convex hulls of unitary orbits of self-adjoint operators together with their corollaries.

## Main declarations

* **Unitary orbits** (`namespace PaperLib.VonNeumannAlgebra`):
  `PaperLib.VonNeumannAlgebra.unitaryOrbit`, `PaperLib.VonNeumannAlgebra.mem_unitaryOrbit_iff`,
  `PaperLib.VonNeumannAlgebra.self_mem_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.nonempty_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.norm_eq_of_mem_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.isBounded_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.isBounded_convexHull_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.isSelfAdjoint_of_mem_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.unitaryOrbit_of_comm`,
  `PaperLib.VonNeumannAlgebra.unitaryOrbit_algebraMap`.
* **Shifted positive parts and tracial majorization** (`namespace PaperLib.VonNeumannAlgebra`):
  `PaperLib.VonNeumannAlgebra.shiftedPosPart`,
  `PaperLib.VonNeumannAlgebra.shiftedPosPart_nonneg`,
  `PaperLib.VonNeumannAlgebra.isSelfAdjoint_shiftedPosPart`,
  `PaperLib.VonNeumannAlgebra.shiftedPosPart_algebraMap`,
  `PaperLib.VonNeumannAlgebra.shiftedPosPart_conj_unitary`,
  `PaperLib.VonNeumannAlgebra.IsTraciallyMajorizedBy`,
  `PaperLib.VonNeumannAlgebra.isTraciallyMajorizedBy_iff`,
  `PaperLib.VonNeumannAlgebra.IsTraciallyMajorizedBy.refl`,
  `PaperLib.VonNeumannAlgebra.IsTraciallyMajorizedBy.trans`,
  `PaperLib.VonNeumannAlgebra.isTraciallyMajorizedBy_iff_complexOrder`,
  `PaperLib.VonNeumannAlgebra.isTraciallyMajorizedBy_of_mem_unitaryOrbit`,
  `PaperLib.VonNeumannAlgebra.isTraciallyMajorizedBy_algebraMap_re_map`.
* **Base cases and sharpness counterexamples under standard Lean axioms**:
  `PaperLib.VonNeumannAlgebra.ultraweakClosure_singleton`,
  `PaperLib.VonNeumannAlgebra.ultraweakClosure_convexHull_unitaryOrbit_eq_closure_of_comm`,
  `PaperLib.VonNeumannAlgebra.isTraciallyMajorizedBy_algebraMap_iff`,
  `PaperLib.VonNeumannAlgebra.mem_ultraweakClosure_convexHull_unitaryOrbit_algebraMap_iff`,
  `PaperLib.VonNeumannAlgebra.exists_not_isFactor_isTraciallyMajorizedBy_not_mem_ultraweakClosure`,
  `PaperLib.VonNeumannAlgebra.exists_not_isFaithful_isTraciallyMajorizedBy_algebraMap_ne`.
* **Hiai–Nakamura (1991) megatheorems and corollaries**:
  `PaperLib.VonNeumannAlgebra.hiaiNakamura_tracial_majorization_iff`,
  `PaperLib.VonNeumannAlgebra.hiaiNakamura_ultraweakClosure_convexHull_unitaryOrbit_eq_closure`,
  `PaperLib.VonNeumannAlgebra.mem_ultraweakClosure_convexHull_unitaryOrbit_iff_mem_closure`,
  `PaperLib.VonNeumannAlgebra.mem_closure_convexHull_unitaryOrbit_iff_isTraciallyMajorizedBy`,
  `PaperLib.VonNeumannAlgebra.algebraMap_re_map_mem_closure_convexHull_unitaryOrbit`.
-/

public section

open scoped ComplexOrder InnerProductSpace

universe u

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

section UnitaryOrbitAndMajorization

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Unitary Orbits on Concrete von Neumann Algebras -/

/-- The **unitary orbit** $\{u y u^* : u \in \mathcal{U}(M)\}$ of an operator $y \in M$ under the
unitary group of a concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$. -/
def unitaryOrbit (M : VonNeumannAlgebra H) (y : M) : Set M :=
  {z : M | ∃ u : unitary M, z = (u : M) * y * star (u : M)}

/-- Definitional unfolding of `PaperLib.VonNeumannAlgebra.unitaryOrbit`. -/
theorem unitaryOrbit_def (M : VonNeumannAlgebra H) (y : M) :
    unitaryOrbit M y = {z : M | ∃ u : unitary M, z = (u : M) * y * star (u : M)} := by rfl

/-- Membership in `unitaryOrbit M y` holds iff the operator has the form `u * y * star u` for some
unitary `u : unitary M`. -/
@[grind =]
theorem mem_unitaryOrbit_iff {M : VonNeumannAlgebra H} {y z : M} :
    z ∈ unitaryOrbit M y ↔ ∃ u : unitary M, z = (u : M) * y * star (u : M) := by rfl

/-- Every unitary conjugate `(u : M) * y * star (u : M)` belongs to `unitaryOrbit M y`. -/
theorem mul_mem_unitaryOrbit (M : VonNeumannAlgebra H) (y : M) (u : unitary M) :
    (u : M) * y * star (u : M) ∈ unitaryOrbit M y :=
  ⟨u, rfl⟩

/-- Every element `y : M` belongs to its own unitary orbit `unitaryOrbit M y`. -/
theorem self_mem_unitaryOrbit (M : VonNeumannAlgebra H) (y : M) :
    y ∈ unitaryOrbit M y :=
  ⟨1, by simp⟩

/-- The unitary orbit `unitaryOrbit M y` is always nonempty. -/
theorem nonempty_unitaryOrbit (M : VonNeumannAlgebra H) (y : M) :
    (unitaryOrbit M y).Nonempty :=
  ⟨y, self_mem_unitaryOrbit M y⟩

/-- Every element of `unitaryOrbit M y` has the same operator norm as `y`. -/
theorem norm_eq_of_mem_unitaryOrbit {M : VonNeumannAlgebra H} {y z : M}
    (hz : z ∈ unitaryOrbit M y) : ‖z‖ = ‖y‖ := by
  rcases hz with ⟨u, rfl⟩
  have hu_star : star (u : M) = ((star u : unitary M) : M) := rfl
  rw [hu_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- The unitary orbit `unitaryOrbit M y` is bounded in operator norm. -/
theorem isBounded_unitaryOrbit (M : VonNeumannAlgebra H) (y : M) :
    Bornology.IsBounded (unitaryOrbit M y) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖y‖, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_eq_of_mem_unitaryOrbit hz]

/-- The real convex hull of `unitaryOrbit M y` is bounded in operator norm. -/
theorem isBounded_convexHull_unitaryOrbit (M : VonNeumannAlgebra H) (y : M) :
    Bornology.IsBounded (convexHull ℝ (unitaryOrbit M y)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨‖y‖, convexHull_min (fun z hz ↦ ?_) (convex_closedBall 0 ‖y‖)⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_eq_of_mem_unitaryOrbit hz]

/-- Unitary conjugation preserves self-adjointness along `unitaryOrbit M y`. -/
theorem isSelfAdjoint_of_mem_unitaryOrbit {M : VonNeumannAlgebra H} {y z : M}
    (hy : IsSelfAdjoint y) (hz : z ∈ unitaryOrbit M y) : IsSelfAdjoint z := by
  rcases hz with ⟨u, rfl⟩
  rw [isSelfAdjoint_iff] at hy ⊢
  simp [mul_assoc, hy]

/-- In a commutative von Neumann algebra `M`, every unitary orbit reduces to the singleton `{y}`. -/
theorem unitaryOrbit_of_comm {M : VonNeumannAlgebra H}
    (hcomm : ∀ a b : M, a * b = b * a) (y : M) :
    unitaryOrbit M y = {y} := by
  ext z
  rw [mem_unitaryOrbit_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ self_mem_unitaryOrbit M y⟩
  rintro ⟨u, rfl⟩
  have hu₂ : (u : M) * star (u : M) = 1 := Unitary.coe_mul_star_self u
  rw [hcomm (u : M) y, mul_assoc, hu₂, mul_one]

/-- The unitary orbit of any real scalar multiple `algebraMap ℝ M r` is the singleton
`{algebraMap ℝ M r}`. -/
theorem unitaryOrbit_algebraMap (M : VonNeumannAlgebra H) (r : ℝ) :
    unitaryOrbit M (algebraMap ℝ M r) = {algebraMap ℝ M r} := by
  ext z
  rw [mem_unitaryOrbit_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ self_mem_unitaryOrbit M _⟩
  rintro ⟨u, rfl⟩
  have hu₂ : (u : M) * star (u : M) = 1 := Unitary.coe_mul_star_self u
  rw [← Algebra.commutes r (u : M), mul_assoc, hu₂, mul_one]

/-- The unitary orbit of `0` is `{0}`. -/
@[simp]
theorem unitaryOrbit_zero (M : VonNeumannAlgebra H) :
    unitaryOrbit M 0 = {0} := by
  simpa using unitaryOrbit_algebraMap M 0

/-- The unitary orbit of `1` is `{1}`. -/
@[simp]
theorem unitaryOrbit_one (M : VonNeumannAlgebra H) :
    unitaryOrbit M 1 = {1} := by
  simpa using unitaryOrbit_algebraMap M 1

/-! ### Section 2: Shifted Positive Parts and Tracial Majorization -/

/-- The **shifted positive part** $(x - r \cdot 1)_+ = f_r(x)$ of an operator $x \in M$ at
threshold $r \in \mathbb{R}$, defined via the real continuous functional calculus using the
continuous angle function $f_r(t) = \max(t - r, 0)$. -/
noncomputable def shiftedPosPart (M : VonNeumannAlgebra H) (x : M) (r : ℝ) : M :=
  cfc (fun t : ℝ ↦ max (t - r) 0) x

/-- Definitional unfolding of `PaperLib.VonNeumannAlgebra.shiftedPosPart`. -/
theorem shiftedPosPart_def (M : VonNeumannAlgebra H) (x : M) (r : ℝ) :
    shiftedPosPart M x r = cfc (fun t : ℝ ↦ max (t - r) 0) x := by rfl

/-- For every operator `x : M` and threshold `r : ℝ`, the shifted positive part
`shiftedPosPart M x r` is nonnegative in the $C^*$-algebraic order on `M`. -/
theorem shiftedPosPart_nonneg (M : VonNeumannAlgebra H) (x : M) (r : ℝ) :
    0 ≤ shiftedPosPart M x r := by
  rw [shiftedPosPart_def]
  exact cfc_nonneg fun t _ ↦ le_max_right (t - r) 0

/-- For every operator `x : M` and threshold `r : ℝ`, `shiftedPosPart M x r` is self-adjoint. -/
theorem isSelfAdjoint_shiftedPosPart (M : VonNeumannAlgebra H) (x : M) (r : ℝ) :
    IsSelfAdjoint (shiftedPosPart M x r) :=
  IsSelfAdjoint.of_nonneg (shiftedPosPart_nonneg M x r)

/-- Evaluation of `shiftedPosPart M` on a real scalar operator `algebraMap ℝ M c`. -/
theorem shiftedPosPart_algebraMap (M : VonNeumannAlgebra H) (c r : ℝ) :
    shiftedPosPart M (algebraMap ℝ M c) r = algebraMap ℝ M (max (c - r) 0) := by
  rw [shiftedPosPart_def, cfc_algebraMap]

/-- At threshold `r = c`, the shifted positive part of `algebraMap ℝ M c` vanishes. -/
@[simp]
theorem shiftedPosPart_algebraMap_self (M : VonNeumannAlgebra H) (c : ℝ) :
    shiftedPosPart M (algebraMap ℝ M c) c = 0 := by
  rw [shiftedPosPart_algebraMap, sub_self, max_self, map_zero]

/-- Unitary conjugation commutes with `shiftedPosPart M`. -/
theorem shiftedPosPart_conj_unitary (M : VonNeumannAlgebra H) (u : unitary M) (x : M) (r : ℝ) :
    shiftedPosPart M ((u : M) * x * star (u : M)) r =
      (u : M) * shiftedPosPart M x r * star (u : M) := by
  have hu₁ : star (u : M) * (u : M) = 1 := Unitary.coe_star_mul_self u
  have hu₂ : (u : M) * star (u : M) = 1 := Unitary.coe_mul_star_self u
  by_cases hx : IsSelfAdjoint x
  · let Φ : M →⋆ₐ[ℂ] M :=
      { toFun := fun a ↦ (u : M) * a * star (u : M)
        map_one' := by simp [hu₂]
        map_mul' := fun a b ↦ by
          calc
            (u : M) * (a * b) * star (u : M)
                = (u : M) * a * (1 * b) * star (u : M) := by simp only [one_mul, mul_assoc]
            _ = (u : M) * a * ((star (u : M) * (u : M)) * b) * star (u : M) := by rw [hu₁]
            _ = ((u : M) * a * star (u : M)) * ((u : M) * b * star (u : M)) := by
              simp only [mul_assoc]
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [mul_add, add_mul]
        commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, hu₂]
        map_star' := fun a ↦ by simp [mul_assoc] }
    have hcont : Continuous Φ := by
      change Continuous (fun a : M ↦ (u : M) * a * star (u : M))
      fun_prop
    have hΦx : IsSelfAdjoint (Φ x) := by
      rw [isSelfAdjoint_iff] at hx ⊢
      change star ((u : M) * x * star (u : M)) = (u : M) * x * star (u : M)
      simp [mul_assoc, hx]
    simpa [shiftedPosPart_def, Φ] using
      (StarAlgHom.map_cfc Φ (fun t : ℝ ↦ max (t - r) 0) x (ha := hx) (hφ := hcont)).symm
  · have hux : ¬ IsSelfAdjoint ((u : M) * x * star (u : M)) := by
      intro h
      apply hx
      have h' : IsSelfAdjoint (star (u : M) * ((u : M) * x * star (u : M)) * (u : M)) := by
        rw [isSelfAdjoint_iff] at h ⊢
        rw [star_mul, star_mul, h, star_star, ← mul_assoc]
      have heq : star (u : M) * ((u : M) * x * star (u : M)) * (u : M) = x := by
        calc
          star (u : M) * ((u : M) * x * star (u : M)) * (u : M)
              = (star (u : M) * (u : M)) * x * (star (u : M) * (u : M)) := by
                simp only [mul_assoc]
          _ = x := by rw [hu₁, one_mul, mul_one]
      rwa [heq] at h'
    rw [shiftedPosPart_def, shiftedPosPart_def,
      cfc_apply_of_not_predicate _ hux, cfc_apply_of_not_predicate _ hx, mul_zero, zero_mul]

/-- **Tracial majorization** $x \prec_\psi y$ of $x \in M$ by $y \in M$ with respect to a positive
linear functional $\psi : M \to \mathbb{C}$, defined by equality of expectations
$\psi(x) = \psi(y)$ together with the angle-function inequalities
$\mathrm{Re}\,\psi((x - r \cdot 1)_+) \le \mathrm{Re}\,\psi((y - r \cdot 1)_+)$ for all
$r \in \mathbb{R}$. -/
def IsTraciallyMajorizedBy (M : VonNeumannAlgebra H) (ψ : M →ₚ[ℂ] ℂ) (x y : M) : Prop :=
  ψ x = ψ y ∧ ∀ r : ℝ, (ψ (shiftedPosPart M x r)).re ≤ (ψ (shiftedPosPart M y r)).re

/-- Definitional unfolding of `PaperLib.VonNeumannAlgebra.IsTraciallyMajorizedBy`. -/
theorem isTraciallyMajorizedBy_def (M : VonNeumannAlgebra H) (ψ : M →ₚ[ℂ] ℂ) (x y : M) :
    IsTraciallyMajorizedBy M ψ x y =
      (ψ x = ψ y ∧ ∀ r : ℝ, (ψ (shiftedPosPart M x r)).re ≤ (ψ (shiftedPosPart M y r)).re) := by
  rfl

/-- Characterization of `IsTraciallyMajorizedBy M ψ x y`. -/
@[grind =]
theorem isTraciallyMajorizedBy_iff {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ} {x y : M} :
    IsTraciallyMajorizedBy M ψ x y ↔
      ψ x = ψ y ∧ ∀ r : ℝ, (ψ (shiftedPosPart M x r)).re ≤ (ψ (shiftedPosPart M y r)).re := by
  rfl

/-- Equality of expectations $\psi(x) = \psi(y)$ from `IsTraciallyMajorizedBy M ψ x y`. -/
theorem IsTraciallyMajorizedBy.map_eq {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ} {x y : M}
    (h : IsTraciallyMajorizedBy M ψ x y) : ψ x = ψ y := h.1

/-- Threshold inequality $\mathrm{Re}\,\psi((x - r \cdot 1)_+) \le
\mathrm{Re}\,\psi((y - r \cdot 1)_+)$ from `IsTraciallyMajorizedBy M ψ x y`. -/
theorem IsTraciallyMajorizedBy.re_map_shiftedPosPart_le {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} {x y : M} (h : IsTraciallyMajorizedBy M ψ x y) (r : ℝ) :
    (ψ (shiftedPosPart M x r)).re ≤ (ψ (shiftedPosPart M y r)).re := h.2 r

/-- Reflexivity of tracial majorization. -/
theorem IsTraciallyMajorizedBy.refl (M : VonNeumannAlgebra H) (ψ : M →ₚ[ℂ] ℂ) (x : M) :
    IsTraciallyMajorizedBy M ψ x x :=
  ⟨rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of tracial majorization. -/
theorem IsTraciallyMajorizedBy.trans {M : VonNeumannAlgebra H} {ψ : M →ₚ[ℂ] ℂ} {x y z : M}
    (hxy : IsTraciallyMajorizedBy M ψ x y) (hyz : IsTraciallyMajorizedBy M ψ y z) :
    IsTraciallyMajorizedBy M ψ x z :=
  ⟨hxy.1.trans hyz.1, fun r ↦ (hxy.2 r).trans (hyz.2 r)⟩

/-- For operators `x, y : M`, `IsTraciallyMajorizedBy M ψ x y` is equivalent to the complex-order
comparison `ψ (shiftedPosPart M x r) ≤ ψ (shiftedPosPart M y r)` for all `r : ℝ`, because
positivity of `ψ` forces the imaginary parts to vanish. -/
theorem isTraciallyMajorizedBy_iff_complexOrder (M : VonNeumannAlgebra H)
    (ψ : M →ₚ[ℂ] ℂ) (x y : M) :
    IsTraciallyMajorizedBy M ψ x y ↔
      ψ x = ψ y ∧ ∀ r : ℝ, ψ (shiftedPosPart M x r) ≤ ψ (shiftedPosPart M y r) := by
  rw [isTraciallyMajorizedBy_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  have hx0 : (0 : ℂ) ≤ ψ (shiftedPosPart M x r) :=
    map_nonneg ψ (shiftedPosPart_nonneg M x r)
  have hy0 : (0 : ℂ) ≤ ψ (shiftedPosPart M y r) :=
    map_nonneg ψ (shiftedPosPart_nonneg M y r)
  rw [Complex.le_def]
  have hxim : (ψ (shiftedPosPart M x r)).im = 0 := (Complex.nonneg_iff.mp hx0).2.symm
  have hyim : (ψ (shiftedPosPart M y r)).im = 0 := (Complex.nonneg_iff.mp hy0).2.symm
  simp [hxim, hyim]

/-- Under a tracial state `ψ`, every unitary conjugate `z ∈ unitaryOrbit M y` is tracially
majorized by `y` (with equality at every threshold). -/
theorem isTraciallyMajorizedBy_of_mem_unitaryOrbit {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} (htr : ψ.IsTracialState) {y z : M} (hz : z ∈ unitaryOrbit M y) :
    IsTraciallyMajorizedBy M ψ z y := by
  rcases hz with ⟨u, rfl⟩
  have hconj : ∀ a : M, ψ ((u : M) * a * star (u : M)) = ψ a := fun a ↦ by
    rw [htr.map_mul_comm ((u : M) * a) (star (u : M)), ← mul_assoc,
      Unitary.coe_star_mul_self u, one_mul]
  refine ⟨hconj y, fun r ↦ ?_⟩
  rw [shiftedPosPart_conj_unitary M u y r, hconj]

private lemma map_selfAdjoint_eq_ofReal_re {M : VonNeumannAlgebra H}
    (ψ : M →ₚ[ℂ] ℂ) {y : M} (hy : IsSelfAdjoint y) :
    ψ y = ((ψ y).re : ℂ) := by
  have hdecomp : y = cfc (fun t : ℝ ↦ max t 0) y - cfc (fun t : ℝ ↦ max (-t) 0) y := by
    conv_lhs => rw [← cfc_id' ℝ y]
    rw [← cfc_sub ..]
    refine cfc_congr fun t _ ↦ ?_
    rcases le_total 0 t with ht | ht
    · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
    · simp [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
  have hp : (0 : ℂ) ≤ ψ (cfc (fun t : ℝ ↦ max t 0) y) :=
    map_nonneg ψ (cfc_nonneg fun t _ ↦ le_max_right t 0)
  have hm : (0 : ℂ) ≤ ψ (cfc (fun t : ℝ ↦ max (-t) 0) y) :=
    map_nonneg ψ (cfc_nonneg fun t _ ↦ le_max_right (-t) 0)
  have him : (ψ y).im = 0 := by
    rw [hdecomp, map_sub, Complex.sub_im,
      (Complex.nonneg_iff.mp hp).2.symm, (Complex.nonneg_iff.mp hm).2.symm, sub_self]
  exact Complex.ext rfl him

/-- **Jensen tracial majorization for expectations**: for any unital positive linear functional
`ψ` (`ψ 1 = 1`) and any self-adjoint operator `y : M`, the scalar operator
`algebraMap ℝ M (ψ y).re` is tracially majorized by `y`. -/
theorem isTraciallyMajorizedBy_algebraMap_re_map {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} (hψ1 : ψ 1 = 1) {y : M} (hy : IsSelfAdjoint y) :
    IsTraciallyMajorizedBy M ψ (algebraMap ℝ M (ψ y).re) y := by
  have hmap_alg : ∀ c : ℝ, ψ (algebraMap ℝ M c) = (c : ℂ) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ M c, Algebra.algebraMap_eq_smul_one, map_smul, hψ1,
      smul_eq_mul, mul_one]
    rfl
  refine ⟨(hmap_alg (ψ y).re).trans (map_selfAdjoint_eq_ofReal_re ψ hy).symm, fun r ↦ ?_⟩
  rw [shiftedPosPart_algebraMap M (ψ y).re r, hmap_alg, Complex.ofReal_re]
  refine max_le ?_ ?_
  · have hsub_le : y - algebraMap ℝ M r ≤ shiftedPosPart M y r := by
      have hid : y - algebraMap ℝ M r = cfc (fun t : ℝ ↦ t - r) y := by
        rw [cfc_sub .., cfc_id' ℝ y, cfc_const r y]
      rw [hid, shiftedPosPart_def]
      exact cfc_mono fun t _ ↦ le_max_left (t - r) 0
    have hψ_le : ψ (y - algebraMap ℝ M r) ≤ ψ (shiftedPosPart M y r) :=
      OrderHomClass.mono ψ hsub_le
    have hre := (Complex.le_def.mp hψ_le).1
    rwa [map_sub, hmap_alg, Complex.sub_re, Complex.ofReal_re] at hre
  · exact (Complex.nonneg_iff.mp (map_nonneg ψ (shiftedPosPart_nonneg M y r))).1

/-! ### Section 3: Base Cases and Sharpness Counterexamples Under Standard Lean Axioms -/

/-- Every singleton `{y}` in a concrete von Neumann algebra `M` is ultraweakly closed. -/
@[simp]
theorem ultraweakClosure_singleton (M : VonNeumannAlgebra H) (y : M) :
    M.ultraweakClosure {y} = {y} := by
  ext x
  rw [mem_ultraweakClosure_iff, Set.image_singleton, closure_singleton, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact Subtype.ext (by simpa using congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h)

/-- **Commutative base case of Hiai–Nakamura Theorem 6.4** (proved under standard Lean axioms):
if `M` is commutative, then for every operator `y : M`, the ultraweak closure and operator-norm
closure of `convexHull ℝ (unitaryOrbit M y)` both coincide with `{y}`. -/
theorem ultraweakClosure_convexHull_unitaryOrbit_eq_closure_of_comm {M : VonNeumannAlgebra H}
    (hcomm : ∀ a b : M, a * b = b * a) (y : M) :
    M.ultraweakClosure (convexHull ℝ (unitaryOrbit M y)) =
      closure (convexHull ℝ (unitaryOrbit M y)) := by
  rw [unitaryOrbit_of_comm hcomm y, convexHull_singleton, ultraweakClosure_singleton M y,
    closure_singleton]

private lemma eq_zero_of_nonneg_of_re_map_nonpos {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} (hfaith : ψ.IsFaithful) {a : M} (ha : 0 ≤ a)
    (hre : (ψ a).re ≤ 0) : a = 0 := by
  have ha0 : (0 : ℂ) ≤ ψ a := map_nonneg ψ ha
  have hψa : ψ a = 0 := by
    apply Complex.ext
    · exact le_antisymm hre (Complex.nonneg_iff.mp ha0).1
    · exact (Complex.nonneg_iff.mp ha0).2.symm
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt a) :=
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have hstar_mul : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [hsqrt_sa.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  have hsqrt_zero : CFC.sqrt a = 0 := by
    apply hfaith (CFC.sqrt a)
    rw [hstar_mul, hψa]
  rw [← CFC.sqrt_mul_sqrt_self a ha, hsqrt_zero, mul_zero]

/-- **Scalar base case of tracial majorization** (proved under standard Lean axioms): under any
faithful positive linear functional `ψ` on `M`, a self-adjoint operator `x : M` is tracially
majorized by a real scalar operator `algebraMap ℝ M c` if and only if `x = algebraMap ℝ M c`. -/
theorem isTraciallyMajorizedBy_algebraMap_iff {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} (hfaith : ψ.IsFaithful) {x : M} (hx : IsSelfAdjoint x) (c : ℝ) :
    IsTraciallyMajorizedBy M ψ x (algebraMap ℝ M c) ↔ x = algebraMap ℝ M c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsTraciallyMajorizedBy.refl M ψ _⟩
  have hpos_zero : shiftedPosPart M x c = 0 := by
    apply eq_zero_of_nonneg_of_re_map_nonpos hfaith (shiftedPosPart_nonneg M x c)
    have hle := h.re_map_shiftedPosPart_le c
    rwa [shiftedPosPart_algebraMap_self M c, map_zero, Complex.zero_re] at hle
  have hsub_le_zero : x - algebraMap ℝ M c ≤ 0 := by
    have hid : x - algebraMap ℝ M c = cfc (fun t : ℝ ↦ t - c) x := by
      rw [cfc_sub .., cfc_id' ℝ x, cfc_const c x]
    calc
      x - algebraMap ℝ M c = cfc (fun t : ℝ ↦ t - c) x := hid
      _ ≤ shiftedPosPart M x c := by
        rw [shiftedPosPart_def]
        exact cfc_mono fun t _ ↦ le_max_left (t - c) 0
      _ = 0 := hpos_zero
  have hnonneg : 0 ≤ algebraMap ℝ M c - x := by
    simpa using neg_nonneg.mpr hsub_le_zero
  have hψ_diff : ψ (algebraMap ℝ M c - x) = 0 := by
    rw [map_sub, h.map_eq, sub_self]
  have hdiff_zero : algebraMap ℝ M c - x = 0 :=
    eq_zero_of_nonneg_of_re_map_nonpos hfaith hnonneg (by rw [hψ_diff, Complex.zero_re])
  exact (sub_eq_zero.mp hdiff_zero).symm

/-- **Scalar base case of Hiai–Nakamura Theorem 2.1** (proved under standard Lean axioms, without
factor, normality, or traciality hypotheses): under any faithful positive linear functional `ψ` on
`M`, for every self-adjoint `x : M` and `c : ℝ`, `x` belongs to the ultraweak closed convex hull of
the unitary orbit of `algebraMap ℝ M c` if and only if
`IsTraciallyMajorizedBy M ψ x (algebraMap ℝ M c)`. -/
theorem mem_ultraweakClosure_convexHull_unitaryOrbit_algebraMap_iff {M : VonNeumannAlgebra H}
    {ψ : M →ₚ[ℂ] ℂ} (hfaith : ψ.IsFaithful) {x : M} (hx : IsSelfAdjoint x) (c : ℝ) :
    x ∈ M.ultraweakClosure (convexHull ℝ (unitaryOrbit M (algebraMap ℝ M c))) ↔
      IsTraciallyMajorizedBy M ψ x (algebraMap ℝ M c) := by
  rw [unitaryOrbit_algebraMap M c, convexHull_singleton, ultraweakClosure_singleton M,
    Set.mem_singleton_iff, isTraciallyMajorizedBy_algebraMap_iff hfaith hx c]

end UnitaryOrbitAndMajorization

section DiagSharpnessWitnesses

/-- **Sharpness of the factor hypothesis in Hiai–Nakamura Theorem 2.1** (proved under standard Lean
axioms): on `EuclideanSpace ℂ (Fin 2)`, the commutative von Neumann algebra `diagVonNeumannAlgebra`
is not a factor, admits a faithful normal tracial state `ψ`, and contains self-adjoint operators
`x, y` satisfying `IsTraciallyMajorizedBy M ψ x y` while `x` does not lie in the ultraweak closed
convex hull of `unitaryOrbit M y`. -/
theorem exists_not_isFactor_isTraciallyMajorizedBy_not_mem_ultraweakClosure :
    ∃ (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (ψ : M →ₚ[ℂ] ℂ) (x y : M),
      ¬ M.IsFactor ∧ M.IsNormalState ψ ∧ ψ.IsTracialState ∧ ψ.IsFaithful ∧
        IsSelfAdjoint x ∧ IsSelfAdjoint y ∧ IsTraciallyMajorizedBy M ψ x y ∧
        x ∉ M.ultraweakClosure (convexHull ℝ (unitaryOrbit M y)) := by
  let M := diagVonNeumannAlgebra
  let ψ := diagFullNormalState
  have hnorm : M.IsNormalState ψ := isNormalState_and_isFaithful_diagFullNormalState.2.1
  have hfaith : ψ.IsFaithful := isNormalState_and_isFaithful_diagFullNormalState.2.2.1
  have hcomm : ∀ a b : M, a * b = b * a := fun a b ↦
    Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra a.2 b.2)
  have htr : ψ.IsTracialState := ⟨hnorm.map_one, fun a b ↦ by rw [hcomm a b]⟩
  let y : M := ⟨diagTwoStarAlgHom ![1, 0], by
    rw [mem_diagVonNeumannAlgebra_iff]
    exact ⟨![1, 0], diagTwoStarAlgHom_apply ![1, 0]⟩⟩
  let x : M := algebraMap ℝ M (ψ y).re
  have hy_sa : IsSelfAdjoint y := by
    rw [isSelfAdjoint_iff]
    apply Subtype.ext
    change star (diagTwoStarAlgHom ![1, 0]) = diagTwoStarAlgHom ![1, 0]
    rw [← map_star]
    congr 1; ext i; fin_cases i <;> simp
  have hx_sa : IsSelfAdjoint x := (IsSelfAdjoint.all (ψ y).re).algebraMap M
  have hmaj : IsTraciallyMajorizedBy M ψ x y :=
    isTraciallyMajorizedBy_algebraMap_re_map hnorm.map_one hy_sa
  have hx_ne_y : x ≠ y := by
    intro hxy
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 0 1) 0) (congrArg Subtype.val hxy)
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 1 1) 1) (congrArg Subtype.val hxy)
    simp only [x, y, Algebra.algebraMap_eq_smul_one] at h0 h1
    change ((ψ y).re • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (EuclideanSpace.single 0 1) 0 = diagTwoStarAlgHom ![1, 0] (EuclideanSpace.single 0 1) 0 at h0
    change ((ψ y).re • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (EuclideanSpace.single 1 1) 1 = diagTwoStarAlgHom ![1, 0] (EuclideanSpace.single 1 1) 1 at h1
    suffices (1 : ℂ) = 0 from one_ne_zero this
    simpa [diagTwoStarAlgHom_apply] using h0.symm.trans h1
  have hx_not_mem : x ∉ M.ultraweakClosure (convexHull ℝ (unitaryOrbit M y)) := by
    rw [unitaryOrbit_of_comm hcomm y, convexHull_singleton, ultraweakClosure_singleton M y,
      Set.mem_singleton_iff]
    exact hx_ne_y
  exact ⟨M, ψ, x, y, not_isFactor_diagVonNeumannAlgebra, hnorm, htr, hfaith, hx_sa, hy_sa, hmaj,
    hx_not_mem⟩

private noncomputable def diagCoordZeroStarAlgHom : diagVonNeumannAlgebra →⋆ₐ[ℂ] ℂ where
  toFun a := a.1 (EuclideanSpace.single 0 1) 0
  map_one' := by simp
  map_mul' a b := by
    obtain ⟨da, hda⟩ := mem_diagVonNeumannAlgebra_iff.mp a.2
    obtain ⟨db, hdb⟩ := mem_diagVonNeumannAlgebra_iff.mp b.2
    change a.1 (b.1 (EuclideanSpace.single 0 1)) 0 =
      a.1 (EuclideanSpace.single 0 1) 0 * b.1 (EuclideanSpace.single 0 1) 0
    rw [hda, hdb, hda]
    simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by
    change ((c • (1 : diagVonNeumannAlgebra)).1 (EuclideanSpace.single 0 1)) 0 = c
    simp
  map_star' a := by
    have ha : a.1 ∈ Set.range diagTwoStarAlgHom := by
      change a.1 ∈ (diagTwoStarAlgHom.range : Set _)
      rw [← diagVonNeumannAlgebra_def]
      exact a.2
    obtain ⟨d, hd⟩ := ha
    change (star a.1) (EuclideanSpace.single 0 1) 0 = star (a.1 (EuclideanSpace.single 0 1) 0)
    rw [← hd, ← map_star, diagTwoStarAlgHom_apply, diagTwoStarAlgHom_apply]
    simp

private lemma vectorPositiveLinearMap_single_zero_eq (a : diagVonNeumannAlgebra) :
    diagVonNeumannAlgebra.vectorPositiveLinearMap (EuclideanSpace.single 0 1) a =
      diagCoordZeroStarAlgHom a := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp a.2
  have hae : a.1 e₀ = d 0 • e₀ := by
    ext i
    fin_cases i <;> simp [hd, e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [vectorPositiveLinearMap_apply, hae, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]
  change d 0 * (↑(1 : ℝ) ^ 2 : ℂ) = a.1 e₀ 0
  rw [hd]
  simp [e₀]

/-- **Sharpness of faithfulness in scalar tracial majorization** (proved under standard Lean
axioms): on `diagVonNeumannAlgebra`, there exist a non-faithful normal tracial state `ψ` and a
nonzero self-adjoint operator `x` satisfying `IsTraciallyMajorizedBy _ ψ x (algebraMap ℝ _ 0)`. -/
theorem exists_not_isFaithful_isTraciallyMajorizedBy_algebraMap_ne :
    ∃ (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (ψ : M →ₚ[ℂ] ℂ) (x : M),
      M.IsNormalState ψ ∧ ψ.IsTracialState ∧ ¬ ψ.IsFaithful ∧
        IsSelfAdjoint x ∧ IsTraciallyMajorizedBy M ψ x (algebraMap ℝ M 0) ∧
        x ≠ algebraMap ℝ M 0 := by
  let M := diagVonNeumannAlgebra
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let ψ := M.vectorPositiveLinearMap e₀
  let x : M := ⟨diagTwoStarAlgHom ![0, -1], by
    rw [mem_diagVonNeumannAlgebra_iff]
    exact ⟨![0, -1], diagTwoStarAlgHom_apply ![0, -1]⟩⟩
  have hnorm : M.IsNormalState ψ := isNormalState_and_not_isFaithful_diagCoordZero.1
  have hnfaith : ¬ ψ.IsFaithful := isNormalState_and_not_isFaithful_diagCoordZero.2.1
  have htr : ψ.IsTracialState := ⟨hnorm.map_one, fun a b ↦ by
    have hcomm : a * b = b * a := Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra a.2 b.2)
    rw [hcomm]⟩
  have hx_sa : IsSelfAdjoint x := by
    rw [isSelfAdjoint_iff]
    apply Subtype.ext
    change star (diagTwoStarAlgHom ![0, -1]) = diagTwoStarAlgHom ![0, -1]
    rw [← map_star]
    congr 1
    ext i
    fin_cases i <;> simp
  have hΦx : diagCoordZeroStarAlgHom x = 0 := by
    change diagTwoStarAlgHom ![0, -1] e₀ 0 = 0
    simp [diagTwoStarAlgHom_apply, e₀]
  have hcont : Continuous diagCoordZeroStarAlgHom := by
    have heq : (diagCoordZeroStarAlgHom : M → ℂ) = fun a : M ↦ ⟪e₀, a.1 e₀⟫_ℂ := by
      ext a
      exact (vectorPositiveLinearMap_single_zero_eq a).symm.trans
        (M.vectorPositiveLinearMap_apply e₀ a)
    rw [heq]
    fun_prop
  have hΦx_sa : IsSelfAdjoint (diagCoordZeroStarAlgHom x) := by
    rw [hΦx]
    exact IsSelfAdjoint.zero ℂ
  have hΦ0_sa : IsSelfAdjoint (diagCoordZeroStarAlgHom (0 : M)) := by
    rw [map_zero]
    exact IsSelfAdjoint.zero ℂ
  have hmaj : IsTraciallyMajorizedBy M ψ x (algebraMap ℝ M 0) := by
    rw [map_zero]
    refine ⟨?_, fun r ↦ ?_⟩
    · rw [vectorPositiveLinearMap_single_zero_eq, hΦx, map_zero]
    · rw [vectorPositiveLinearMap_single_zero_eq, vectorPositiveLinearMap_single_zero_eq,
        shiftedPosPart_def, shiftedPosPart_def,
        StarAlgHom.map_cfc diagCoordZeroStarAlgHom (fun t : ℝ ↦ max (t - r) 0) x
          (ha := hx_sa) (hφ := hcont) (hφa := hΦx_sa),
        StarAlgHom.map_cfc diagCoordZeroStarAlgHom (fun t : ℝ ↦ max (t - r) 0) (0 : M)
          (ha := IsSelfAdjoint.zero M) (hφ := hcont) (hφa := hΦ0_sa),
        hΦx, map_zero]
  have hx_ne : x ≠ algebraMap ℝ M 0 := by
    rw [map_zero]
    intro hx0
    have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 1 1) 1) (congrArg Subtype.val hx0)
    change diagTwoStarAlgHom ![0, -1] (EuclideanSpace.single 1 1) 1 = 0 at h1
    simp [diagTwoStarAlgHom_apply] at h1
  exact ⟨M, ψ, x, hnorm, htr, hnfaith, hx_sa, hmaj, hx_ne⟩

end DiagSharpnessWitnesses

/-! ### Section 4: Published Hiai–Nakamura (1991) Megatheorems and Corollaries -/

section HiaiNakamuraMegatheorems

/-- **Hiai–Nakamura tracial majorization theorem** (F. Hiai and Y. Nakamura, *"Closed convex hulls
of unitary orbits in von Neumann algebras"*, *Trans. Amer. Math. Soc.* **323** (1991), no. 1,
1–38, Theorem 2.1; see also E. Kamei, *Math. Japon.* **28** (1983), 495–499): in a factor `M`
equipped with a faithful normal tracial state `ψ`, a self-adjoint operator `x : M` lies in the
ultraweak closure of the convex hull of the unitary orbit of a self-adjoint operator `y : M` if
and only if `x` is tracially majorized by `y` with respect to `ψ`. -/
megatheorem hiaiNakamura_tracial_majorization_iff
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hfac : M.IsFactor) {ψ : M →ₚ[ℂ] ℂ}
    (hnorm : M.IsNormalState ψ) (htr : ψ.IsTracialState) (hfaith : ψ.IsFaithful)
    {x y : M} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    x ∈ M.ultraweakClosure (convexHull ℝ (unitaryOrbit M y)) ↔
      IsTraciallyMajorizedBy M ψ x y

/-- **Hiai–Nakamura norm–ultraweak closure theorem for unitary orbits** (F. Hiai and Y. Nakamura,
*"Closed convex hulls of unitary orbits in von Neumann algebras"*, *Trans. Amer. Math. Soc.*
**323** (1991), no. 1, 1–38, Theorem 6.4): for every self-adjoint operator `y` in a $\sigma$-finite
concrete von Neumann algebra `M`, the ultraweak closure of the convex hull of `unitaryOrbit M y`
coincides with its operator-norm closure. -/
megatheorem hiaiNakamura_ultraweakClosure_convexHull_unitaryOrbit_eq_closure
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hσ : M.IsSigmaFinite) {y : M} (hy : IsSelfAdjoint y) :
    M.ultraweakClosure (convexHull ℝ (unitaryOrbit M y)) =
      closure (convexHull ℝ (unitaryOrbit M y))

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In a $\sigma$-finite concrete von Neumann algebra `M`, membership in the ultraweak closed
convex hull of the unitary orbit of a self-adjoint operator `y : M` is equivalent to membership in
its operator-norm closed convex hull. -/
@[megatheorem_corollary]
theorem mem_ultraweakClosure_convexHull_unitaryOrbit_iff_mem_closure
    (M : VonNeumannAlgebra H) (hσ : M.IsSigmaFinite) {x y : M} (hy : IsSelfAdjoint y) :
    x ∈ M.ultraweakClosure (convexHull ℝ (unitaryOrbit M y)) ↔
      x ∈ closure (convexHull ℝ (unitaryOrbit M y)) := by
  rw [hiaiNakamura_ultraweakClosure_convexHull_unitaryOrbit_eq_closure M hσ hy]

/-- In a factor `M` equipped with a faithful normal tracial state `ψ`, a self-adjoint operator
`x : M` lies in the operator-norm closed convex hull of the unitary orbit of a self-adjoint
operator `y : M` if and only if `IsTraciallyMajorizedBy M ψ x y`. -/
@[megatheorem_corollary]
theorem mem_closure_convexHull_unitaryOrbit_iff_isTraciallyMajorizedBy
    (M : VonNeumannAlgebra H) (hfac : M.IsFactor) {ψ : M →ₚ[ℂ] ℂ}
    (hnorm : M.IsNormalState ψ) (htr : ψ.IsTracialState) (hfaith : ψ.IsFaithful)
    {x y : M} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    x ∈ closure (convexHull ℝ (unitaryOrbit M y)) ↔
      IsTraciallyMajorizedBy M ψ x y := by
  rw [← mem_ultraweakClosure_convexHull_unitaryOrbit_iff_mem_closure M
      (IsSigmaFinite.of_isFaithful hfaith) hy,
    hiaiNakamura_tracial_majorization_iff M hfac hnorm htr hfaith hx hy]

/-- **Dixmier unitary averaging for self-adjoint elements of finite factors**: in a factor `M`
equipped with a faithful normal tracial state `ψ`, for every self-adjoint operator `y : M`, the
scalar multiple `algebraMap ℝ M (ψ y).re` belongs to the operator-norm closed convex hull of
`unitaryOrbit M y`. -/
@[megatheorem_corollary]
theorem algebraMap_re_map_mem_closure_convexHull_unitaryOrbit
    (M : VonNeumannAlgebra H) (hfac : M.IsFactor) {ψ : M →ₚ[ℂ] ℂ}
    (hnorm : M.IsNormalState ψ) (htr : ψ.IsTracialState) (hfaith : ψ.IsFaithful)
    {y : M} (hy : IsSelfAdjoint y) :
    algebraMap ℝ M (ψ y).re ∈ closure (convexHull ℝ (unitaryOrbit M y)) := by
  rw [mem_closure_convexHull_unitaryOrbit_iff_isTraciallyMajorizedBy M hfac hnorm htr hfaith
    ((IsSelfAdjoint.all (ψ y).re).algebraMap M) hy]
  exact isTraciallyMajorizedBy_algebraMap_re_map hnorm.map_one hy

end HiaiNakamuraMegatheorems

end PaperLib.VonNeumannAlgebra
