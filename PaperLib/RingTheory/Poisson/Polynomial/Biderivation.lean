module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.RingTheory.Poisson.Basic.Cohomology

/-!
# Universal Polynomial Biderivations and the Schouten–Jacobi Criterion

Building on `PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra` and
`MvPolynomial.mkDerivation`, this module constructs the universal polynomial `R`-biderivation
`MvPolynomial.polyBiderivation π` on `MvPolynomial σ R` attached to an arbitrary generator matrix
`π : σ → σ → MvPolynomial σ R` over any commutative ring `R` and arbitrary index type `σ` (without
`Fintype` or `DecidableEq` hypotheses), proves its finite-support sum expansions, existence and
uniqueness (`MvPolynomial.eq_polyBiderivation_of_biderivation`,
`MvPolynomial.existsUnique_biderivation_of_X_X`), the characteristic-free Schouten–Jacobi Poisson
bracket criterion (`MvPolynomial.isPoissonBracket_polyBiderivation_iff`), and the constant
skew-symmetric biderivation construction (`MvPolynomial.constBiderivation`,
`MvPolynomial.isPoissonBracket_constBiderivation`).

## Main declarations

- `MvPolynomial.polyBiderivation`, `MvPolynomial.polyBiderivation_def`,
  `MvPolynomial.polyBiderivation_X_X`, `MvPolynomial.polyBiderivation_mul_left`,
  `MvPolynomial.polyBiderivation_mul_right`,
  `MvPolynomial.polyBiderivation_eq_sum_of_vars_subset`,
  `MvPolynomial.polyBiderivation_eq_sum_vars`, `MvPolynomial.polyBiderivation_eq_sum`.
- `MvPolynomial.eq_polyBiderivation_of_biderivation`,
  `MvPolynomial.existsUnique_biderivation_of_X_X`,
  `MvPolynomial.isPoissonBracket_polyBiderivation_iff`.
- `MvPolynomial.constBiderivation`, `MvPolynomial.constBiderivation_def`,
  `MvPolynomial.constBiderivation_X_X`, `MvPolynomial.isPoissonBracket_constBiderivation`.
-/

public section

namespace MvPolynomial

/-! ### Universal polynomial biderivations and the Schouten–Jacobi criterion -/

section PolyBiderivation

variable {R σ : Type*} [CommRing R]

/-- The universal polynomial `R`-biderivation on `MvPolynomial σ R` attached to a family
`π : σ → σ → MvPolynomial σ R`, uniquely extending `{X i, X j} = π i j` as a derivation in each
slot without finiteness or decidable-equality assumptions on `σ`. -/
noncomputable def polyBiderivation (π : σ → σ → MvPolynomial σ R) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun f := (mkDerivation R (fun i ↦ mkDerivation R (π i)) f).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Evaluation unfolding of `MvPolynomial.polyBiderivation`. -/
theorem polyBiderivation_def (π : σ → σ → MvPolynomial σ R) (f g : MvPolynomial σ R) :
    polyBiderivation π f g = mkDerivation R (fun i ↦ mkDerivation R (π i)) f g := by rfl

private noncomputable def polyBiderivationLeftDer (π : σ → σ → MvPolynomial σ R)
    (g : MvPolynomial σ R) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (Derivation.evalLinear g).compDer (mkDerivation R fun i ↦ mkDerivation R (π i))

private lemma polyBiderivationLeftDer_apply (π : σ → σ → MvPolynomial σ R)
    (g f : MvPolynomial σ R) :
    polyBiderivationLeftDer π g f = polyBiderivation π f g := by
  simp [polyBiderivationLeftDer, polyBiderivation_def]

private lemma polyBiderivationLeftDer_X (π : σ → σ → MvPolynomial σ R)
    (g : MvPolynomial σ R) (i : σ) :
    polyBiderivationLeftDer π g (X i) = mkDerivation R (π i) g := by
  simp [polyBiderivationLeftDer]

/-- Evaluation of `polyBiderivation π` on coordinate indeterminates `X i, X j` yields `π i j`. -/
@[simp, grind =]
theorem polyBiderivation_X_X (π : σ → σ → MvPolynomial σ R) (i j : σ) :
    polyBiderivation π (X i) (X j) = π i j := by
  simp [polyBiderivation_def]

/-- Left Leibniz rule `{f₁ * f₂, g}_π = {f₁, g}_π * f₂ + f₁ * {f₂, g}_π` for `polyBiderivation`. -/
theorem polyBiderivation_mul_left (π : σ → σ → MvPolynomial σ R)
    (f₁ f₂ g : MvPolynomial σ R) :
    polyBiderivation π (f₁ * f₂) g =
      polyBiderivation π f₁ g * f₂ + f₁ * polyBiderivation π f₂ g := by
  simp only [polyBiderivation_def, Derivation.leibniz, add_apply, smul_apply, smul_eq_mul]; ring

/-- Right Leibniz rule `{f, g₁ * g₂}_π = {f, g₁}_π * g₂ + g₁ * {f, g₂}_π` for `polyBiderivation`. -/
theorem polyBiderivation_mul_right (π : σ → σ → MvPolynomial σ R)
    (f g₁ g₂ : MvPolynomial σ R) :
    polyBiderivation π f (g₁ * g₂) =
      polyBiderivation π f g₁ * g₂ + g₁ * polyBiderivation π f g₂ := by
  simp only [polyBiderivation_def, Derivation.leibniz, smul_eq_mul]; ring

/-- `polyBiderivation π` vanishes on constant polynomials `C r` in the left slot. -/
@[simp]
theorem polyBiderivation_C_left (π : σ → σ → MvPolynomial σ R) (r : R) (g : MvPolynomial σ R) :
    polyBiderivation π (C r) g = 0 := by
  rw [polyBiderivation_def, derivation_C, zero_apply]

/-- `polyBiderivation π` vanishes on constant polynomials `C r` in the right slot. -/
@[simp]
theorem polyBiderivation_C_right (π : σ → σ → MvPolynomial σ R) (f : MvPolynomial σ R) (r : R) :
    polyBiderivation π f (C r) = 0 := by
  rw [polyBiderivation_def]
  exact Derivation.map_algebraMap _ r

/-- `polyBiderivation π` vanishes at `1` in the left slot. -/
@[simp]
theorem polyBiderivation_one_left (π : σ → σ → MvPolynomial σ R) (g : MvPolynomial σ R) :
    polyBiderivation π 1 g = 0 := by
  simpa only [map_one] using polyBiderivation_C_left π 1 g

/-- `polyBiderivation π` vanishes at `1` in the right slot. -/
@[simp]
theorem polyBiderivation_one_right (π : σ → σ → MvPolynomial σ R) (f : MvPolynomial σ R) :
    polyBiderivation π f 1 = 0 := by
  rw [polyBiderivation_def]
  exact Derivation.map_one_eq_zero _

/-- Expansion of `polyBiderivation π f g` over any finite index sets `s, t : Finset σ` containing
the variables of `f` and `g`. -/
theorem polyBiderivation_eq_sum_of_vars_subset (π : σ → σ → MvPolynomial σ R)
    {f g : MvPolynomial σ R} {s t : Finset σ} (hf : f.vars ⊆ s) (hg : g.vars ⊆ t) :
    polyBiderivation π f g = ∑ i ∈ s, ∑ j ∈ t, π i j * pderiv i f * pderiv j g := by
  have hsum : ∀ (u : Finset σ) (a : σ → MvPolynomial σ R) (h : MvPolynomial σ R),
      (∑ i ∈ u, a i • pderiv i) h = ∑ i ∈ u, a i * pderiv i h := fun u a h ↦ by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp [smul_eq_mul]
  have hright : ∀ i : σ, mkDerivation R (π i) g = ∑ j ∈ t, π i j * pderiv j g := fun i ↦ by
    have heq : mkDerivation R (π i) g = (∑ j ∈ t, π i j • pderiv j) g :=
      derivation_eq_of_forall_mem_vars fun j hj ↦ by
        classical
        have hjt : j ∈ t := hg hj
        rw [mkDerivation_X, hsum]
        simp [pderiv_X, Pi.single_apply, mul_ite, hjt]
    rwa [hsum] at heq
  have heq : polyBiderivationLeftDer π g f =
      (∑ i ∈ s, (mkDerivation R (π i) g) • pderiv i) f :=
    derivation_eq_of_forall_mem_vars fun i hi ↦ by
      classical
      have his : i ∈ s := hf hi
      rw [polyBiderivationLeftDer_X, hsum]
      simp [pderiv_X, Pi.single_apply, mul_ite, his]
  rw [← polyBiderivationLeftDer_apply, heq, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hright i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Finite-support sum expansion of `polyBiderivation π f g` over `f.vars` and `g.vars`. -/
theorem polyBiderivation_eq_sum_vars (π : σ → σ → MvPolynomial σ R) (f g : MvPolynomial σ R) :
    polyBiderivation π f g = ∑ i ∈ f.vars, ∑ j ∈ g.vars, π i j * pderiv i f * pderiv j g :=
  polyBiderivation_eq_sum_of_vars_subset π Finset.Subset.rfl Finset.Subset.rfl

/-- Over a finite variable set `[Fintype σ]`, `polyBiderivation π f g` equals the double sum
`∑ i, ∑ j, π i j * pderiv i f * pderiv j g`. -/
theorem polyBiderivation_eq_sum [Fintype σ] (π : σ → σ → MvPolynomial σ R)
    (f g : MvPolynomial σ R) :
    polyBiderivation π f g = ∑ i : σ, ∑ j : σ, π i j * pderiv i f * pderiv j g :=
  polyBiderivation_eq_sum_of_vars_subset π (Finset.subset_univ _) (Finset.subset_univ _)

/-- Uniqueness of polynomial biderivations: any `R`-bilinear map `B` on `MvPolynomial σ R`
satisfying the left and right Leibniz rules with `B (X i) (X j) = π i j` equals
`polyBiderivation π`. -/
theorem eq_polyBiderivation_of_biderivation
    {B : MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R}
    (π : σ → σ → MvPolynomial σ R)
    (hleft : ∀ f₁ f₂ g : MvPolynomial σ R, B (f₁ * f₂) g = B f₁ g * f₂ + f₁ * B f₂ g)
    (hright : ∀ f g₁ g₂ : MvPolynomial σ R, B f (g₁ * g₂) = B f g₁ * g₂ + g₁ * B f g₂)
    (hXX : ∀ i j : σ, B (X i) (X j) = π i j) :
    B = polyBiderivation π := by
  have hXi : ∀ (i : σ) (g : MvPolynomial σ R), B (X i) g = polyBiderivation π (X i) g :=
    fun i g ↦ by
      have hg := Derivation.congr_fun
        (derivation_ext
          (D₁ := Derivation.mk' (B (X i)) fun a b ↦ by simp only [smul_eq_mul, hright]; ring)
          (D₂ := mkDerivation R (π i)) fun j ↦ by
            rw [Derivation.coe_mk', hXX, mkDerivation_X]) g
      rw [Derivation.coe_mk'] at hg
      rw [polyBiderivation_def, mkDerivation_X]
      exact hg
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  rw [← polyBiderivationLeftDer_apply]
  have hf := Derivation.congr_fun
    (derivation_ext
      (D₁ := Derivation.mk' (B.flip g) fun f₁ f₂ ↦ by
        simp only [LinearMap.flip_apply, smul_eq_mul, hleft]; ring)
      (D₂ := polyBiderivationLeftDer π g) fun i ↦ by
        rw [Derivation.coe_mk', LinearMap.flip_apply, polyBiderivationLeftDer_apply]
        exact hXi i g) f
  rwa [Derivation.coe_mk', LinearMap.flip_apply] at hf

/-- Universal existence and uniqueness of polynomial biderivations for an arbitrary family
`π : σ → σ → MvPolynomial σ R`. -/
theorem existsUnique_biderivation_of_X_X (π : σ → σ → MvPolynomial σ R) :
    ∃! B : MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R,
      (∀ f₁ f₂ g : MvPolynomial σ R, B (f₁ * f₂) g = B f₁ g * f₂ + f₁ * B f₂ g) ∧
        (∀ f g₁ g₂ : MvPolynomial σ R, B f (g₁ * g₂) = B f g₁ * g₂ + g₁ * B f g₂) ∧
        ∀ i j : σ, B (X i) (X j) = π i j :=
  ⟨polyBiderivation π,
    ⟨polyBiderivation_mul_left π, polyBiderivation_mul_right π, polyBiderivation_X_X π⟩,
    fun _ ⟨hl, hr, hX⟩ ↦ eq_polyBiderivation_of_biderivation π hl hr hX⟩

private lemma polyBiderivation_skew_of_gen {π : σ → σ → MvPolynomial σ R}
    (hskew : ∀ i j : σ, π i j = -π j i) (f g : MvPolynomial σ R) :
    polyBiderivation π f g = -polyBiderivation π g f := by
  suffices hsum : ∀ u v : MvPolynomial σ R, polyBiderivation π u v + polyBiderivation π v u = 0 from
    eq_neg_of_add_eq_zero_left (hsum f g)
  have hXi : ∀ (i : σ) (v : MvPolynomial σ R),
      polyBiderivation π (X i) v + polyBiderivation π v (X i) = 0 := fun i v ↦ by
    have hv := Derivation.congr_fun
      (derivation_ext (D₁ := mkDerivation R (π i) + polyBiderivationLeftDer π (X i))
        (D₂ := 0) fun j ↦ by
          rw [add_apply, zero_apply, polyBiderivationLeftDer_X,
            mkDerivation_X, mkDerivation_X, hskew i j, neg_add_cancel]) v
    rw [add_apply, zero_apply, polyBiderivationLeftDer_apply] at hv
    simpa only [polyBiderivation_def, mkDerivation_X] using hv
  intro u v
  have hu := Derivation.congr_fun
    (derivation_ext
      (D₁ := polyBiderivationLeftDer π v + mkDerivation R (fun i ↦ mkDerivation R (π i)) v)
      (D₂ := 0) fun i ↦ by
        rw [add_apply, zero_apply, polyBiderivationLeftDer_apply, ← polyBiderivation_def]
        exact hXi i v) u
  rw [add_apply, zero_apply, polyBiderivationLeftDer_apply, ← polyBiderivation_def] at hu
  exact hu

private noncomputable def jacobiatorLeftDer {π : σ → σ → MvPolynomial σ R}
    (hskew : ∀ i j : σ, π i j = -π j i) (v w : MvPolynomial σ R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  let B := polyBiderivation π
  Derivation.mk'
    { toFun := fun u ↦ B u (B v w) + B v (B w u) + B w (B u v)
      map_add' := fun u₁ u₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun r u ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
    fun u₁ u₂ ↦ by
      have hs := polyBiderivation_skew_of_gen hskew
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, B, polyBiderivation_mul_left,
        polyBiderivation_mul_right, map_add]
      rw [hs v u₂, hs v u₁]
      ring

private lemma jacobiatorLeftDer_apply {π : σ → σ → MvPolynomial σ R}
    (hskew : ∀ i j : σ, π i j = -π j i) (v w u : MvPolynomial σ R) :
    jacobiatorLeftDer hskew v w u =
      polyBiderivation π u (polyBiderivation π v w) +
        polyBiderivation π v (polyBiderivation π w u) +
        polyBiderivation π w (polyBiderivation π u v) := by
  simp [jacobiatorLeftDer]

/-- Characteristic-free Schouten–Jacobi criterion for polynomial biderivations: over any
commutative ring `R` and arbitrary index set `σ`, `polyBiderivation π` is an algebraic Poisson
bracket if and only if `π i i = 0`, `π i j = -π j i`, and
`{X i, π j k}_π + {X j, π k i}_π + {X k, π i j}_π = 0` for all `i, j, k : σ`. -/
theorem isPoissonBracket_polyBiderivation_iff (π : σ → σ → MvPolynomial σ R) :
    (polyBiderivation π).IsPoissonBracket ↔
      (∀ i : σ, π i i = 0) ∧
        (∀ i j : σ, π i j = -π j i) ∧
        ∀ i j k : σ,
          polyBiderivation π (X i) (π j k) +
            polyBiderivation π (X j) (π k i) +
            polyBiderivation π (X k) (π i j) = 0 := by
  refine ⟨fun hB ↦ ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_⟩,
    fun ⟨hdiag, hskew, hjac⟩ ↦ ?_⟩
  · simpa only [polyBiderivation_X_X] using hB.apply_self (X i)
  · simpa only [polyBiderivation_X_X] using hB.skew (X i) (X j)
  · simpa only [polyBiderivation_X_X] using hB.jacobi (X i) (X j) (X k)
  · rw [LinearMap.isPoissonBracket_iff]
    have hskew_all := polyBiderivation_skew_of_gen hskew
    refine ⟨fun f ↦ ?_, fun f g h ↦ ?_, polyBiderivation_mul_right π⟩
    · induction f using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply, hp, hq, hskew_all p q]; abel
      | mul_X p i hp =>
        rw [polyBiderivation_mul_left π p (X i) (p * X i),
          polyBiderivation_mul_right π p p (X i),
          polyBiderivation_mul_right π (X i) p (X i),
          polyBiderivation_X_X, hdiag i, hp, hskew_all (X i) p]
        ring
    · have hcyc : ∀ u v w : MvPolynomial σ R,
          jacobiatorLeftDer hskew v w u = jacobiatorLeftDer hskew w u v := fun u v w ↦ by
        rw [jacobiatorLeftDer_apply, jacobiatorLeftDer_apply]; abel
      have h1 : ∀ (i j : σ) (w : MvPolynomial σ R),
          jacobiatorLeftDer hskew (X i) (X j) w = 0 := fun i j w ↦
        Derivation.congr_fun
          (derivation_ext (D₁ := jacobiatorLeftDer hskew (X i) (X j)) (D₂ := 0) fun k ↦ by
            rw [jacobiatorLeftDer_apply, zero_apply, polyBiderivation_X_X,
              polyBiderivation_X_X, polyBiderivation_X_X]
            simpa only [add_comm, add_left_comm, add_assoc] using hjac i j k) w
      have h2 : ∀ (i : σ) (v w : MvPolynomial σ R),
          jacobiatorLeftDer hskew w (X i) v = 0 := fun i v w ↦
        Derivation.congr_fun
          (derivation_ext (D₁ := jacobiatorLeftDer hskew w (X i)) (D₂ := 0) fun j ↦ by
            rw [hcyc (X j) w (X i), zero_apply]
            exact h1 i j w) v
      have h3 : jacobiatorLeftDer hskew g h f = 0 :=
        Derivation.congr_fun
          (derivation_ext (D₁ := jacobiatorLeftDer hskew g h) (D₂ := 0) fun i ↦ by
            rw [hcyc (X i) g h, zero_apply]
            exact h2 i g h) f
      rwa [jacobiatorLeftDer_apply] at h3

/-- Constant skew-symmetric polynomial `R`-biderivation on `MvPolynomial σ R` attached to a scalar
family `ω : σ → σ → R`, determined by `{X i, X j}_ω = C (ω i j)`. -/
noncomputable def constBiderivation (ω : σ → σ → R) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  polyBiderivation fun i j ↦ C (ω i j)

/-- Definitional unfolding of `MvPolynomial.constBiderivation`. -/
theorem constBiderivation_def (ω : σ → σ → R) :
    constBiderivation ω = polyBiderivation fun i j ↦ C (ω i j) := by rfl

/-- Evaluation of `constBiderivation ω` on coordinate indeterminates `X i, X j` yields
`C (ω i j)`. -/
@[simp, grind =]
theorem constBiderivation_X_X (ω : σ → σ → R) (i j : σ) :
    constBiderivation ω (X i) (X j) = C (ω i j) :=
  polyBiderivation_X_X _ i j

/-- Every alternating (`ω i i = 0`) and skew-symmetric (`ω i j = -ω j i`) scalar matrix defines a
Poisson bracket `constBiderivation ω` on `MvPolynomial σ R`. -/
theorem isPoissonBracket_constBiderivation {ω : σ → σ → R} (hdiag : ∀ i : σ, ω i i = 0)
    (hskew : ∀ i j : σ, ω i j = -ω j i) :
    (constBiderivation ω).IsPoissonBracket := by
  rw [constBiderivation_def, isPoissonBracket_polyBiderivation_iff]
  refine ⟨fun i ↦ by simp [hdiag i], fun i j ↦ by simp [hskew i j], fun _ _ _ ↦ by simp⟩

end PolyBiderivation

end MvPolynomial
