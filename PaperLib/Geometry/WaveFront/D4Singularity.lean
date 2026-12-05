module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Dynamics.Flow.RestPoint

/-!
# Exact $D_4^\pm$ Singularity Recognition on $\mathbb{R}^2$

This module proves the exact $D_4^\pm$ singularity recognition theorem of Saji and Fukui–Hasegawa
for smooth function germs $g : (\mathbb{R}^2, p) \to (\mathbb{R}, 0)$ from first principles: $g$ is
locally right-equivalent ($\mathcal{R}$-equivalent) at $p$ to the umbilical normal form
$u^3 + u v^2$ (resp. $u^3 - u v^2$) at $0$ if and only if its $2$-jet vanishes at $p$ and its cubic
discriminant $\Delta_g(p)$ is positive (resp. negative).

The proof combines:
1. Local $\mathcal{R}$-equivalence, $2$-jet vanishing, third-derivative symmetry, and the
   weight-$6$ transformation law $\Delta_{g_1}(p_1) = (\det J)^6 \Delta_{g_2}(p_2)$.
2. Reduction of any non-degenerate real binary cubic to $u^3 \pm u v^2$ via an explicit invertible
   linear transformation over $\mathbb{R}$.
3. Moser's path method (`TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn`) paired
   with fourth-order Hadamard–Taylor factorization (`segmentAverage`) to establish $3$-determinacy
   of $u^3 \pm u v^2$.

## Main declarations

* `WaveFront.IsREquivAt`, `WaveFront.IsREquivAt.refl`, `WaveFront.IsREquivAt.symm`,
  `WaveFront.IsREquivAt.trans`, `WaveFront.IsREquivAt.congr_left`,
  `WaveFront.isREquivAt_of_linearEquiv`, `WaveFront.isREquivAt_of_contDiff_diffeo`: local smooth
  right equivalence of function germs on $\mathbb{R}^2$.
* `WaveFront.d4PlusModel`, `WaveFront.d4MinusModel`, `WaveFront.IsD4PlusAt`,
  `WaveFront.IsD4MinusAt`, `WaveFront.IsD4At`: normal forms and singularity predicates for $D_4^\pm$
  and $D_4$.
* `WaveFront.HasZeroTwoJetAt`, `WaveFront.thirdDerivCoeff`, `WaveFront.cubicDiscriminant`,
  `WaveFront.cubicDiscriminantAt`, `WaveFront.thirdDerivCoeff_eq_iterated_fderiv`,
  `WaveFront.cubicDiscriminant_d4PlusModel_zero`, `WaveFront.cubicDiscriminant_d4MinusModel_zero`,
  `WaveFront.IsREquivAt.hasZeroTwoJetAt`, `WaveFront.IsREquivAt.cubicDiscriminantAt_eq_mul_pow_six`:
  $2$-jet vanishing, third-order partial derivatives, and $\mathcal{R}$-invariance of the sign of
  the cubic discriminant.
* `WaveFront.exists_linearEquiv_binaryCubic_eq_d4PlusModel`,
  `WaveFront.exists_linearEquiv_binaryCubic_eq_d4MinusModel`: real binary cubic normal forms.
* `WaveFront.isREquivAt_d4PlusModel_of_sub_zeroThreeJet`,
  `WaveFront.isREquivAt_d4MinusModel_of_sub_zeroThreeJet`: Moser $3$-determinacy for $D_4^\pm$.
* `WaveFront.isD4PlusAt_iff`, `WaveFront.isD4MinusAt_iff`, `WaveFront.isD4At_iff`,
  `WaveFront.isD4PlusAt_d4PlusModel_zero`, `WaveFront.isD4MinusAt_d4MinusModel_zero`,
  `WaveFront.not_isD4At_cube_zero`: exact $D_4^\pm$ recognition theorems and witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix NNReal

namespace WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Local right equivalence (`\mathcal{R}`-equivalence) -/

/-- Two scalar functions `g₁, g₂ : ℝ² → ℝ` are locally smoothly right-equivalent
($\mathcal{R}$-equivalent) at `(p₁, p₂)` if there exists a local homeomorphism `φ` mapping `p₁` to
`p₂` such that `φ` is `C^∞` at `p₁`, `φ.symm` is `C^∞` at `p₂`, and `g₁ = g₂ ∘ φ` near `p₁`. -/
def IsREquivAt (g₁ g₂ : ℝ² → ℝ) (p₁ p₂ : ℝ²) : Prop :=
  ∃ φ : OpenPartialHomeomorph ℝ² ℝ²,
    p₁ ∈ φ.source ∧ φ p₁ = p₂ ∧ ContDiffAt ℝ ∞ φ p₁ ∧ ContDiffAt ℝ ∞ φ.symm p₂ ∧
      ∀ᶠ q in 𝓝 p₁, g₁ q = g₂ (φ q)

/-- Definitional unfolding of `WaveFront.IsREquivAt`. -/
theorem isREquivAt_def (g₁ g₂ : ℝ² → ℝ) (p₁ p₂ : ℝ²) :
    IsREquivAt g₁ g₂ p₁ p₂ ↔
      ∃ φ : OpenPartialHomeomorph ℝ² ℝ²,
        p₁ ∈ φ.source ∧ φ p₁ = p₂ ∧ ContDiffAt ℝ ∞ φ p₁ ∧ ContDiffAt ℝ ∞ φ.symm p₂ ∧
          ∀ᶠ q in 𝓝 p₁, g₁ q = g₂ (φ q) := Iff.rfl

/-- Local right equivalence is reflexive. -/
theorem IsREquivAt.refl (g : ℝ² → ℝ) (p : ℝ²) : IsREquivAt g g p p :=
  ⟨OpenPartialHomeomorph.refl ℝ², Set.mem_univ p, rfl, contDiffAt_id, contDiffAt_id,
    Eventually.of_forall fun _ ↦ rfl⟩

/-- Local right equivalence is symmetric. -/
theorem IsREquivAt.symm {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²} (h : IsREquivAt g₁ g₂ p₁ p₂) :
    IsREquivAt g₂ g₁ p₂ p₁ := by
  obtain ⟨φ, hp₁, hφp, hφ, hφs, heq⟩ := h
  have hp₂ : p₂ ∈ φ.symm.source := hφp ▸ φ.map_source hp₁
  have hφsp : φ.symm p₂ = p₁ := hφp ▸ φ.left_inv hp₁
  refine ⟨φ.symm, hp₂, hφsp, hφs, hφ, ?_⟩
  have hpull : ∀ᶠ q in 𝓝 p₂, g₁ (φ.symm q) = g₂ (φ (φ.symm q)) :=
    hφs.continuousAt.tendsto.eventually (hφsp ▸ heq)
  filter_upwards [φ.open_target.mem_nhds hp₂, hpull] with q hqt hq
  rw [hq, φ.right_inv hqt]

/-- Local right equivalence is transitive. -/
theorem IsREquivAt.trans {g₁ g₂ g₃ : ℝ² → ℝ} {p₁ p₂ p₃ : ℝ²}
    (h₁ : IsREquivAt g₁ g₂ p₁ p₂) (h₂ : IsREquivAt g₂ g₃ p₂ p₃) :
    IsREquivAt g₁ g₃ p₁ p₃ := by
  obtain ⟨φ₁, hp₁, hφ₁p, hφ₁, hφ₁s, heq₁⟩ := h₁
  obtain ⟨φ₂, hp₂, hφ₂p, hφ₂, hφ₂s, heq₂⟩ := h₂
  have hφ₂sp : φ₂.symm p₃ = p₂ := hφ₂p ▸ φ₂.left_inv hp₂
  refine ⟨φ₁.trans φ₂, ⟨hp₁, by simpa [hφ₁p] using hp₂⟩, by simp [hφ₁p, hφ₂p],
    (hφ₁p ▸ hφ₂).comp p₁ hφ₁, (hφ₂sp ▸ hφ₁s).comp p₃ hφ₂s, ?_⟩
  have hpull : ∀ᶠ q in 𝓝 p₁, g₂ (φ₁ q) = g₃ (φ₂ (φ₁ q)) :=
    hφ₁.continuousAt.tendsto.eventually (hφ₁p ▸ heq₂)
  filter_upwards [heq₁, hpull] with q hq₁ hq₂
  exact hq₁.trans hq₂

/-- Local right equivalence depends only on the germ of the left function at `p₁`. -/
theorem IsREquivAt.congr_left {g₁ g₁' g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²}
    (h : IsREquivAt g₁ g₂ p₁ p₂) (heq : g₁ =ᶠ[𝓝 p₁] g₁') :
    IsREquivAt g₁' g₂ p₁ p₂ := by
  obtain ⟨φ, hp₁, hφp, hφ, hφs, hcomp⟩ := h
  exact ⟨φ, hp₁, hφp, hφ, hφs, by filter_upwards [heq, hcomp] with q h1 h2; exact h1.symm.trans h2⟩

private lemma isREquivAt_of_homeomorph {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²}
    {φ φ' : ℝ² → ℝ²} (hφc : Continuous φ) (hφ'c : Continuous φ')
    (hl : Function.LeftInverse φ' φ) (hr : Function.RightInverse φ' φ)
    (hp : φ p₁ = p₂) (hφ : ContDiffAt ℝ ∞ φ p₁) (hφ' : ContDiffAt ℝ ∞ φ' p₂)
    (heq : ∀ᶠ q in 𝓝 p₁, g₁ q = g₂ (φ q)) : IsREquivAt g₁ g₂ p₁ p₂ :=
  ⟨(Homeomorph.mk ⟨φ, φ', hl, hr⟩ hφc hφ'c).toOpenPartialHomeomorph,
    Set.mem_univ p₁, hp, hφ, hφ', heq⟩

/-- A global `C^∞` diffeomorphism `φ` with `C^∞` inverse `φ'` mapping `p₁` to `p₂` and satisfying
`g₁ = g₂ ∘ φ` near `p₁` witnesses `IsREquivAt g₁ g₂ p₁ p₂`. -/
theorem isREquivAt_of_contDiff_diffeo {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²}
    {φ φ' : ℝ² → ℝ²} (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ')
    (hl : Function.LeftInverse φ' φ) (hr : Function.RightInverse φ' φ)
    (hp : φ p₁ = p₂) (heq : ∀ᶠ q in 𝓝 p₁, g₁ q = g₂ (φ q)) : IsREquivAt g₁ g₂ p₁ p₂ :=
  isREquivAt_of_homeomorph hφ.continuous hφ'.continuous hl hr hp hφ.contDiffAt hφ'.contDiffAt heq

/-- A continuous linear equivalence `L : ℝ² ≃L[ℝ] ℝ²` mapping `p₁` to `p₂` with `g₁ = g₂ ∘ L` near
`p₁` witnesses `IsREquivAt g₁ g₂ p₁ p₂`. -/
theorem isREquivAt_of_linearEquiv {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²}
    (L : ℝ² ≃L[ℝ] ℝ²) (hp : L p₁ = p₂) (heq : ∀ᶠ q in 𝓝 p₁, g₁ q = g₂ (L q)) :
    IsREquivAt g₁ g₂ p₁ p₂ :=
  isREquivAt_of_contDiff_diffeo L.contDiff L.symm.contDiff L.symm_apply_apply L.apply_symm_apply
    hp heq

private lemma isREquivAt_translate (g : ℝ² → ℝ) (p : ℝ²) :
    IsREquivAt g (fun q ↦ g (q + p)) p 0 :=
  isREquivAt_of_contDiff_diffeo (φ := fun q ↦ q - p) (φ' := fun q ↦ q + p)
    (contDiff_id.sub contDiff_const) (contDiff_id.add contDiff_const)
    (fun q ↦ sub_add_cancel q p) (fun q ↦ add_sub_cancel_right q p) (sub_self p)
    (Eventually.of_forall fun q ↦ by simp)

/-! ### 2. $D_4^\pm$ normal forms and singularity predicates -/

private def d4Model (s : ℝ) (q : ℝ²) : ℝ := q 0 ^ 3 + s * q 0 * q 1 ^ 2

/-- The canonical $D_4^+$ polynomial model `(u, v) ↦ u^3 + u * v^2` on `ℝ²`. -/
def d4PlusModel (q : ℝ²) : ℝ := q 0 ^ 3 + q 0 * q 1 ^ 2

/-- Definitional unfolding of `WaveFront.d4PlusModel`. -/
theorem d4PlusModel_def : d4PlusModel = fun q : ℝ² ↦ q 0 ^ 3 + q 0 * q 1 ^ 2 := rfl

/-- Evaluation formula for `WaveFront.d4PlusModel`. -/
@[simp, grind =] theorem d4PlusModel_apply (q : ℝ²) :
    d4PlusModel q = q 0 ^ 3 + q 0 * q 1 ^ 2 := rfl

/-- The canonical $D_4^-$ polynomial model `(u, v) ↦ u^3 - u * v^2` on `ℝ²`. -/
def d4MinusModel (q : ℝ²) : ℝ := q 0 ^ 3 - q 0 * q 1 ^ 2

/-- Definitional unfolding of `WaveFront.d4MinusModel`. -/
theorem d4MinusModel_def : d4MinusModel = fun q : ℝ² ↦ q 0 ^ 3 - q 0 * q 1 ^ 2 := rfl

/-- Evaluation formula for `WaveFront.d4MinusModel`. -/
@[simp, grind =] theorem d4MinusModel_apply (q : ℝ²) :
    d4MinusModel q = q 0 ^ 3 - q 0 * q 1 ^ 2 := rfl

private lemma d4Model_one : d4Model 1 = d4PlusModel := by ext q; simp [d4Model]

private lemma d4Model_neg_one : d4Model (-1) = d4MinusModel := by
  ext q; simp [d4Model, sub_eq_add_neg]

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun q : ℝ² ↦ q i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_d4Model (s : ℝ) : ContDiff ℝ ∞ (d4Model s) :=
  ((contDiff_coord 0).pow 3).add
    ((contDiff_const.mul (contDiff_coord 0)).mul ((contDiff_coord 1).pow 2))

/-- `d4PlusModel` is globally smooth. -/
theorem contDiff_d4PlusModel : ContDiff ℝ ∞ d4PlusModel := d4Model_one ▸ contDiff_d4Model 1

/-- `d4MinusModel` is globally smooth. -/
theorem contDiff_d4MinusModel : ContDiff ℝ ∞ d4MinusModel := d4Model_neg_one ▸ contDiff_d4Model (-1)

/-- A scalar function `g : ℝ² → ℝ` has a **$D_4^+$ singularity** at `p` if it is locally smoothly
right-equivalent at `p` to `d4PlusModel` at `0`. -/
def IsD4PlusAt (g : ℝ² → ℝ) (p : ℝ²) : Prop := IsREquivAt g d4PlusModel p 0

/-- Definitional unfolding of `WaveFront.IsD4PlusAt`. -/
theorem isD4PlusAt_def (g : ℝ² → ℝ) (p : ℝ²) :
    IsD4PlusAt g p ↔ IsREquivAt g d4PlusModel p 0 := Iff.rfl

/-- A scalar function `g : ℝ² → ℝ` has a **$D_4^-$ singularity** at `p` if it is locally smoothly
right-equivalent at `p` to `d4MinusModel` at `0`. -/
def IsD4MinusAt (g : ℝ² → ℝ) (p : ℝ²) : Prop := IsREquivAt g d4MinusModel p 0

/-- Definitional unfolding of `WaveFront.IsD4MinusAt`. -/
theorem isD4MinusAt_def (g : ℝ² → ℝ) (p : ℝ²) :
    IsD4MinusAt g p ↔ IsREquivAt g d4MinusModel p 0 := Iff.rfl

/-- A scalar function `g : ℝ² → ℝ` has a **$D_4$ singularity** at `p` if it has either a $D_4^+$
or a $D_4^-$ singularity at `p`. -/
def IsD4At (g : ℝ² → ℝ) (p : ℝ²) : Prop := IsD4PlusAt g p ∨ IsD4MinusAt g p

/-- Definitional unfolding of `WaveFront.IsD4At`. -/
theorem isD4At_def (g : ℝ² → ℝ) (p : ℝ²) :
    IsD4At g p ↔ IsD4PlusAt g p ∨ IsD4MinusAt g p := Iff.rfl

/-- `IsD4PlusAt` is invariant under local right equivalence. -/
theorem IsREquivAt.isD4PlusAt_iff {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²} (h : IsREquivAt g₁ g₂ p₁ p₂) :
    IsD4PlusAt g₁ p₁ ↔ IsD4PlusAt g₂ p₂ := ⟨fun h₁ ↦ h.symm.trans h₁, fun h₂ ↦ h.trans h₂⟩

/-- `IsD4MinusAt` is invariant under local right equivalence. -/
theorem IsREquivAt.isD4MinusAt_iff {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²} (h : IsREquivAt g₁ g₂ p₁ p₂) :
    IsD4MinusAt g₁ p₁ ↔ IsD4MinusAt g₂ p₂ := ⟨fun h₁ ↦ h.symm.trans h₁, fun h₂ ↦ h.trans h₂⟩

/-- `IsD4At` is invariant under local right equivalence. -/
theorem IsREquivAt.isD4At_iff {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²} (h : IsREquivAt g₁ g₂ p₁ p₂) :
    IsD4At g₁ p₁ ↔ IsD4At g₂ p₂ := or_congr h.isD4PlusAt_iff h.isD4MinusAt_iff

/-! ### 3. Vanishing 2-jets, third derivatives, and cubic discriminant invariance -/

/-- A function `g : ℝ² → ℝ` has vanishing $2$-jet at `p` if its value, first Fréchet derivative,
and second iterated Fréchet derivative all vanish at `p`. -/
def HasZeroTwoJetAt (g : ℝ² → ℝ) (p : ℝ²) : Prop :=
  g p = 0 ∧ fderiv ℝ g p = 0 ∧ iteratedFDeriv ℝ 2 g p = 0

/-- Definitional unfolding of `WaveFront.HasZeroTwoJetAt`. -/
theorem hasZeroTwoJetAt_def (g : ℝ² → ℝ) (p : ℝ²) :
    HasZeroTwoJetAt g p ↔ g p = 0 ∧ fderiv ℝ g p = 0 ∧ iteratedFDeriv ℝ 2 g p = 0 := Iff.rfl

/-- `HasZeroTwoJetAt g p` holds iff `iteratedFDeriv ℝ j g p = 0` for all `j < 3`. -/
theorem hasZeroTwoJetAt_iff_iteratedFDeriv (g : ℝ² → ℝ) (p : ℝ²) :
    HasZeroTwoJetAt g p ↔ ∀ j < 3, iteratedFDeriv ℝ j g p = 0 := by
  refine ⟨fun ⟨h0, h1, h2⟩ j hj ↦ ?_, fun h ↦ ⟨?_, ?_, h 2 (by omega)⟩⟩
  · match j with
    | 0 => rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]
    | 1 => rwa [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero]
    | 2 => exact h2
  · have h0 := h 0 (by omega); rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h0
  · have h1 := h 1 (by omega); rwa [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero] at h1

/-- Third-order coordinate partial derivative of `g : ℝ² → ℝ` at `p` along the standard basis
vectors `e_i, e_j, e_k`. -/
noncomputable def thirdDerivCoeff (g : ℝ² → ℝ) (p : ℝ²) (i j k : Fin 2) : ℝ :=
  iteratedFDeriv ℝ 3 g p
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1]

/-- Definitional unfolding of `WaveFront.thirdDerivCoeff`. -/
theorem thirdDerivCoeff_def (g : ℝ² → ℝ) (p : ℝ²) (i j k : Fin 2) :
    thirdDerivCoeff g p i j k =
      iteratedFDeriv ℝ 3 g p
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, EuclideanSpace.single k 1] := rfl

/-- The cubic discriminant of a binary cubic written in third-derivative coordinates
`(a, b, c, d) = (g_uuu, g_uuv, g_uvv, g_vvv)`:
`a^2 d^2 - 6 a b c d - 3 b^2 c^2 + 4 b^3 d + 4 a c^3`. -/
def cubicDiscriminant (a b c d : ℝ) : ℝ :=
  a ^ 2 * d ^ 2 - 6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 + 4 * b ^ 3 * d + 4 * a * c ^ 3

/-- Definitional unfolding of `WaveFront.cubicDiscriminant`. -/
theorem cubicDiscriminant_def (a b c d : ℝ) :
    cubicDiscriminant a b c d =
      a ^ 2 * d ^ 2 - 6 * a * b * c * d - 3 * b ^ 2 * c ^ 2 + 4 * b ^ 3 * d + 4 * a * c ^ 3 := rfl

/-- The cubic discriminant $\Delta_g(p)$ of the $3$-jet of `g : ℝ² → ℝ` at `p`. -/
noncomputable def cubicDiscriminantAt (g : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  cubicDiscriminant
    (thirdDerivCoeff g p 0 0 0) (thirdDerivCoeff g p 0 0 1)
    (thirdDerivCoeff g p 0 1 1) (thirdDerivCoeff g p 1 1 1)

/-- Definitional unfolding of `WaveFront.cubicDiscriminantAt`. -/
theorem cubicDiscriminantAt_def (g : ℝ² → ℝ) (p : ℝ²) :
    cubicDiscriminantAt g p =
      cubicDiscriminant
        (thirdDerivCoeff g p 0 0 0) (thirdDerivCoeff g p 0 0 1)
        (thirdDerivCoeff g p 0 1 1) (thirdDerivCoeff g p 1 1 1) := rfl

private lemma fderiv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ² → F} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (v : ℝ²) :
    fderiv ℝ (fun y ↦ L (f y)) x v = L (fderiv ℝ f x v) := by
  simpa [Function.comp_def] using DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

private lemma hasFDerivAt_coord (i : Fin 2) (q : ℝ²) :
    HasFDerivAt (fun x : ℝ² ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma iteratedFDeriv_three_eq_nested_fderiv_of_contDiff {g : ℝ² → ℝ}
    (hg : ContDiff ℝ 3 g) (p v₀ v₁ v₂ : ℝ²) :
    iteratedFDeriv ℝ 3 g p ![v₀, v₁, v₂] =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y v₂) x v₁) p v₀ := by
  have hD1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 : Differentiable ℝ (iteratedFDeriv ℝ 2 g) :=
    (hg.iteratedFDeriv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hinner : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ g y v₂) x v₁ =
      iteratedFDeriv ℝ 2 g x ![v₁, v₂] := fun x ↦ by
    have h1 := fderiv_clm_comp (ContinuousLinearMap.apply ℝ ℝ v₂) (hD1 x) v₁
    rw [show (fun y ↦ fderiv ℝ g y v₂) = fun y ↦ ContinuousLinearMap.apply ℝ ℝ v₂ (fderiv ℝ g y)
      from rfl, h1, ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]; rfl
  simp_rw [hinner]
  let M : (ℝ² [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ²) ℝ ![v₁, v₂]
  have h2 := fderiv_clm_comp M (hD2 p) v₀
  rw [show (fun x ↦ iteratedFDeriv ℝ 2 g x ![v₁, v₂]) = fun x ↦ M (iteratedFDeriv ℝ 2 g x)
    from rfl, h2, iteratedFDeriv_succ_apply_left]; rfl

private lemma iteratedFDeriv_three_eq_nested_fderiv {g : ℝ² → ℝ} {p : ℝ²}
    (hg : ContDiffAt ℝ 3 g p) (v₀ v₁ v₂ : ℝ²) :
    iteratedFDeriv ℝ 3 g p ![v₀, v₁, v₂] =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y v₂) x v₁) p v₀ := by
  obtain ⟨g', hg', -, hgg'⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional 3
  have h2 : (fun y ↦ fderiv ℝ g' y v₂) =ᶠ[𝓝 p] (fun y ↦ fderiv ℝ g y v₂) :=
    (hgg'.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp [hy]
  have h3 : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g' y v₂) x v₁) =ᶠ[𝓝 p]
      (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y v₂) x v₁) :=
    (h2.fderiv (𝕜 := ℝ)).mono fun x hx ↦ by simp [hx]
  rw [← (hgg'.iteratedFDeriv ℝ 3).eq_of_nhds, ← (h3.fderiv (𝕜 := ℝ)).eq_of_nhds]
  exact iteratedFDeriv_three_eq_nested_fderiv_of_contDiff hg' p v₀ v₁ v₂

/-- For a `C^3` germ `g` at `p`, `thirdDerivCoeff g p i j k` coincides with three nested directional
Fréchet derivatives along the standard basis vectors `e_k`, `e_j`, and `e_i`. -/
theorem thirdDerivCoeff_eq_iterated_fderiv {g : ℝ² → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 3 g p)
    (i j k : Fin 2) :
    thirdDerivCoeff g p i j k =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single k 1))
        x (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1) :=
  iteratedFDeriv_three_eq_nested_fderiv hg _ _ _

private lemma iteratedFDeriv_three_swap_snd_thd {g : ℝ² → ℝ} {p : ℝ²}
    (hg : ContDiffAt ℝ 3 g p) (v₀ v₁ v₂ : ℝ²) :
    iteratedFDeriv ℝ 3 g p ![v₀, v₁, v₂] = iteratedFDeriv ℝ 3 g p ![v₀, v₂, v₁] := by
  obtain ⟨g', hg', -, hgg'⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional 3
  rw [← (hgg'.iteratedFDeriv ℝ 3).eq_of_nhds,
    iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
  have hD2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g') p :=
    (hg'.iteratedFDeriv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  let M₁ : (ℝ² [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ²) ℝ ![v₁, v₂]
  let M₂ : (ℝ² [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ²) ℝ ![v₂, v₁]
  change M₁ (fderiv ℝ (iteratedFDeriv ℝ 2 g') p v₀) = M₂ (fderiv ℝ (iteratedFDeriv ℝ 2 g') p v₀)
  rw [← fderiv_clm_comp M₁ hD2 v₀, ← fderiv_clm_comp M₂ hD2 v₀]
  have hfun : (fun x ↦ M₁ (iteratedFDeriv ℝ 2 g' x)) = fun x ↦ M₂ (iteratedFDeriv ℝ 2 g' x) := by
    funext x
    simp only [M₁, M₂, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (hg'.contDiffAt.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) v₁ v₂
  rw [hfun]

private lemma iteratedFDeriv_three_swap_fst_snd {g : ℝ² → ℝ} {p : ℝ²}
    (hg : ContDiffAt ℝ 3 g p) (v₀ v₁ v₂ : ℝ²) :
    iteratedFDeriv ℝ 3 g p ![v₀, v₁, v₂] = iteratedFDeriv ℝ 3 g p ![v₁, v₀, v₂] := by
  obtain ⟨g', hg', -, hgg'⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional 3
  rw [← (hgg'.iteratedFDeriv ℝ 3).eq_of_nhds,
    iteratedFDeriv_three_eq_nested_fderiv_of_contDiff hg',
    iteratedFDeriv_three_eq_nested_fderiv_of_contDiff hg']
  set h : ℝ² → ℝ := fun y ↦ fderiv ℝ g' y v₂
  have hh : ContDiff ℝ 2 h := (hg'.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hDh : DifferentiableAt ℝ (fderiv ℝ h) p :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  change fderiv ℝ (fun x ↦ ContinuousLinearMap.apply ℝ ℝ v₁ (fderiv ℝ h x)) p v₀ =
    fderiv ℝ (fun x ↦ ContinuousLinearMap.apply ℝ ℝ v₀ (fderiv ℝ h x)) p v₁
  rw [fderiv_clm_comp _ hDh v₀, fderiv_clm_comp _ hDh v₁]
  exact hh.contDiffAt.isSymmSndFDerivAt (by simp) v₀ v₁

private noncomputable def binaryCubic (a b c d : ℝ) (q : ℝ²) : ℝ :=
  (a / 6) * q 0 ^ 3 + (b / 2) * q 0 ^ 2 * q 1 + (c / 2) * q 0 * q 1 ^ 2 + (d / 6) * q 1 ^ 3

private lemma contDiff_binaryCubic (a b c d : ℝ) : ContDiff ℝ ∞ (binaryCubic a b c d) :=
  (((contDiff_const.mul ((contDiff_coord 0).pow 3)).add
    ((contDiff_const.mul ((contDiff_coord 0).pow 2)).mul (contDiff_coord 1))).add
    ((contDiff_const.mul (contDiff_coord 0)).mul ((contDiff_coord 1).pow 2))).add
    (contDiff_const.mul ((contDiff_coord 1).pow 3))

private lemma fderiv_binaryCubic (a b c d : ℝ) (q v : ℝ²) :
    fderiv ℝ (binaryCubic a b c d) q v =
      (a / 2 * q 0 ^ 2 + b * q 0 * q 1 + c / 2 * q 1 ^ 2) * v 0 +
      (b / 2 * q 0 ^ 2 + c * q 0 * q 1 + d / 2 * q 1 ^ 2) * v 1 := by
  have h0 := hasFDerivAt_coord 0 q; have h1 := hasFDerivAt_coord 1 q
  have hd : HasFDerivAt (binaryCubic a b c d) _ q :=
    ((((h0.pow 3).const_mul (a / 6)).add (((h0.pow 2).const_mul (b / 2)).mul h1)).add
      ((h0.const_mul (c / 2)).mul (h1.pow 2))).add ((h1.pow 3).const_mul (d / 6))
  rw [hd.fderiv]; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

private lemma d4Model_eq_binaryCubic (s : ℝ) : d4Model s = binaryCubic 6 0 (2 * s) 0 := by
  ext q; simp only [d4Model, binaryCubic]; ring

private lemma fderiv_d4Model (s : ℝ) (q v : ℝ²) :
    fderiv ℝ (d4Model s) q v =
      (3 * q 0 ^ 2 + s * q 1 ^ 2) * v 0 + (2 * s * q 0 * q 1) * v 1 := by
  rw [d4Model_eq_binaryCubic, fderiv_binaryCubic]; ring

private lemma hasFDerivAt_quad (u v w : ℝ) (x : ℝ²) :
    HasFDerivAt (fun y : ℝ² ↦ u * y 0 ^ 2 + v * y 0 * y 1 + w * y 1 ^ 2)
      (((2 * u * x 0 + v * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 0) +
       ((v * x 0 + 2 * w * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
  have h0 := hasFDerivAt_coord 0 x; have h1 := hasFDerivAt_coord 1 x
  convert (((h0.pow 2).const_mul u).add ((h0.const_mul v).mul h1)).add
    ((h1.pow 2).const_mul w) using 1
  ext z; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

private lemma hasZeroTwoJetAt_binaryCubic (a b c d : ℝ) :
    HasZeroTwoJetAt (binaryCubic a b c d) 0 := by
  refine ⟨by simp [binaryCubic], by ext v; simp [fderiv_binaryCubic], ?_⟩
  ext m; rw [iteratedFDeriv_two_apply]
  have hD : DifferentiableAt ℝ (fderiv ℝ (binaryCubic a b c d)) 0 :=
    ((contDiff_binaryCubic a b c d).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) 0
  have h1 := (fderiv_clm_comp (ContinuousLinearMap.apply ℝ ℝ (m 1)) hD (m 0)).symm
  rw [show fderiv ℝ (fderiv ℝ (binaryCubic a b c d)) 0 (m 0) (m 1) =
      ContinuousLinearMap.apply ℝ ℝ (m 1) (fderiv ℝ (fderiv ℝ (binaryCubic a b c d)) 0 (m 0))
    from rfl, h1]
  simp only [ContinuousLinearMap.apply_apply]; simp_rw [fderiv_binaryCubic]
  have hd := ((hasFDerivAt_quad (a / 2) b (c / 2) 0).mul_const (m 1 0)).fun_add
    ((hasFDerivAt_quad (b / 2) c (d / 2) 0).mul_const (m 1 1))
  rw [hd.fderiv]; simp

private lemma thirdDerivCoeff_binaryCubic (a b c d : ℝ) (i j k : Fin 2) :
    thirdDerivCoeff (binaryCubic a b c d) 0 i j k =
      if i = 0 ∧ j = 0 ∧ k = 0 then a
      else if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0) then b
      else if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0) then c
      else d := by
  rw [thirdDerivCoeff_eq_iterated_fderiv
    ((contDiff_binaryCubic a b c d).contDiffAt.of_le (by simp))]
  let ek0 : ℝ := EuclideanSpace.single k (1 : ℝ) 0; let ek1 : ℝ := EuclideanSpace.single k (1 : ℝ) 1
  let ej0 : ℝ := EuclideanSpace.single j (1 : ℝ) 0; let ej1 : ℝ := EuclideanSpace.single j (1 : ℝ) 1
  have hf2 : ∀ x : ℝ², fderiv ℝ (fun y ↦ fderiv ℝ (binaryCubic a b c d) y
      (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1) =
      ((a * x 0 + b * x 1) * ej0 + (b * x 0 + c * x 1) * ej1) * ek0 +
      ((b * x 0 + c * x 1) * ej0 + (c * x 0 + d * x 1) * ej1) * ek1 := fun x ↦ by
    simp_rw [fderiv_binaryCubic]
    have hd := ((hasFDerivAt_quad (a / 2) b (c / 2) x).mul_const ek0).fun_add
      ((hasFDerivAt_quad (b / 2) c (d / 2) x).mul_const ek1)
    dsimp only [ek0, ek1] at hd
    rw [hd.fderiv]; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, ej0, ej1]; ring
  simp_rw [hf2]
  have h0 := hasFDerivAt_coord 0 0; have h1 := hasFDerivAt_coord 1 0
  have hd : HasFDerivAt (fun x : ℝ² ↦
      ((a * x 0 + b * x 1) * ej0 + (b * x 0 + c * x 1) * ej1) * ek0 +
      ((b * x 0 + c * x 1) * ej0 + (c * x 0 + d * x 1) * ej1) * ek1) _ 0 :=
    (((((h0.const_mul a).add (h1.const_mul b)).mul_const ej0).add
      (((h0.const_mul b).add (h1.const_mul c)).mul_const ej1)).mul_const ek0).add
    (((((h0.const_mul b).add (h1.const_mul c)).mul_const ej0).add
      (((h0.const_mul c).add (h1.const_mul d)).mul_const ej1)).mul_const ek1)
  rw [hd.fderiv]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [ek0, ek1, ej0, ej1, EuclideanSpace.single]

private lemma cubicDiscriminantAt_d4Model_zero (s : ℝ) :
    cubicDiscriminantAt (d4Model s) 0 = 192 * s ^ 3 := by
  rw [d4Model_eq_binaryCubic, cubicDiscriminantAt_def, cubicDiscriminant_def]
  simp only [thirdDerivCoeff_binaryCubic]; simp; ring

/-- The cubic discriminant of `d4PlusModel` at `0` equals `192`. -/
theorem cubicDiscriminant_d4PlusModel_zero : cubicDiscriminantAt d4PlusModel 0 = 192 := by
  rw [← d4Model_one, cubicDiscriminantAt_d4Model_zero]; norm_num

/-- The cubic discriminant of `d4MinusModel` at `0` equals `-192`. -/
theorem cubicDiscriminant_d4MinusModel_zero : cubicDiscriminantAt d4MinusModel 0 = -192 := by
  rw [← d4Model_neg_one, cubicDiscriminantAt_d4Model_zero]; norm_num

private lemma comp_chain_zeroTwoJet {g₂ : ℝ² → ℝ} {φ : ℝ² → ℝ²} {p₁ : ℝ²}
    (hg₂ : ContDiff ℝ 3 g₂) (hφ : ContDiff ℝ 3 φ) (h2 : HasZeroTwoJetAt g₂ (φ p₁)) :
    HasZeroTwoJetAt (g₂ ∘ φ) p₁ ∧
      ∀ v₀ v₁ v₂ : ℝ²,
        iteratedFDeriv ℝ 3 (g₂ ∘ φ) p₁ ![v₀, v₁, v₂] =
          iteratedFDeriv ℝ 3 g₂ (φ p₁)
            ![fderiv ℝ φ p₁ v₀, fderiv ℝ φ p₁ v₁, fderiv ℝ φ p₁ v₂] := by
  obtain ⟨hg0, hg1, hg2⟩ := h2
  have hDφ := fun x ↦ hφ.differentiable (by norm_num) x
  have hDg₂ := fun y ↦ hg₂.differentiable (by norm_num) y
  have hD2g₂ := fun y ↦ (hg₂.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) y
  have hD3g₂ := fun y ↦ ((hg₂.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num) y
  have hD2φ := fun x ↦ (hφ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) x
  have hD3φ := fun x ↦ ((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num) x
  have hff2 : fderiv ℝ (fderiv ℝ g₂) (φ p₁) = 0 := by
    ext v w; simpa [iteratedFDeriv_two_apply] using DFunLike.congr_fun hg2 ![v, w]
  have hf1 : ∀ x v, fderiv ℝ (g₂ ∘ φ) x v = fderiv ℝ g₂ (φ x) (fderiv ℝ φ x v) := fun x v ↦ by
    rw [fderiv_comp x (hDg₂ (φ x)) (hDφ x), ContinuousLinearMap.comp_apply]
  have hcomp_fderiv : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      (H : ℝ² → E') (x : ℝ²), DifferentiableAt ℝ H (φ x) →
      HasFDerivAt (fun z ↦ H (φ z)) ((fderiv ℝ H (φ x)).comp (fderiv ℝ φ x)) x :=
    fun H x hH ↦ hH.hasFDerivAt.comp x (hDφ x).hasFDerivAt
  have hfv : ∀ x v₂, HasFDerivAt (fun z ↦ fderiv ℝ φ z v₂)
      (ContinuousLinearMap.flip (fderiv ℝ (fderiv ℝ φ) x) v₂) x := fun x v₂ ↦ by
    convert (hD2φ x).hasFDerivAt.clm_apply (hasFDerivAt_const v₂ x) using 1; ext u; simp
  have hf2 : ∀ x v₁ v₂, fderiv ℝ (fun z ↦ fderiv ℝ (g₂ ∘ φ) z v₂) x v₁ =
      fderiv ℝ (fderiv ℝ g₂) (φ x) (fderiv ℝ φ x v₁) (fderiv ℝ φ x v₂) +
      fderiv ℝ g₂ (φ x) (fderiv ℝ (fderiv ℝ φ) x v₁ v₂) := fun x v₁ v₂ ↦ by
    simp_rw [hf1]
    rw [((hcomp_fderiv (fderiv ℝ g₂) x (hD2g₂ (φ x))).clm_apply (hfv x v₂)).fderiv]; simp [add_comm]
  have h2_comp : iteratedFDeriv ℝ 2 (g₂ ∘ φ) p₁ = 0 := by
    ext m; rw [iteratedFDeriv_two_apply]
    have hD := ((hg₂.comp hφ).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) p₁
    have h1 := (fderiv_clm_comp (ContinuousLinearMap.apply ℝ ℝ (m 1)) hD (m 0)).symm
    rw [show fderiv ℝ (fderiv ℝ (g₂ ∘ φ)) p₁ (m 0) (m 1) =
        ContinuousLinearMap.apply ℝ ℝ (m 1) (fderiv ℝ (fderiv ℝ (g₂ ∘ φ)) p₁ (m 0)) from rfl, h1]
    simp only [ContinuousLinearMap.apply_apply, hf2, hff2, hg1, zero_apply, add_zero]
  refine ⟨⟨hg0, by ext v; rw [hf1, hg1]; simp, h2_comp⟩, fun v₀ v₁ v₂ ↦ ?_⟩
  rw [iteratedFDeriv_three_eq_nested_fderiv_of_contDiff (hg₂.comp hφ)]; simp_rw [hf2]
  have hSum := (((hcomp_fderiv (fderiv ℝ (fderiv ℝ g₂)) p₁ (hD3g₂ (φ p₁))).clm_apply
    (hfv p₁ v₁)).clm_apply (hfv p₁ v₂)).fun_add
      ((hcomp_fderiv (fderiv ℝ g₂) p₁ (hD2g₂ (φ p₁))).clm_apply
        (((hD3φ p₁).hasFDerivAt.clm_apply (hasFDerivAt_const v₁ p₁)).clm_apply
          (hasFDerivAt_const v₂ p₁)))
  rw [hSum.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    hff2, hg1, zero_apply, add_zero, zero_add]
  rw [iteratedFDeriv_three_eq_nested_fderiv_of_contDiff hg₂ (φ p₁)
    (fderiv ℝ φ p₁ v₀) (fderiv ℝ φ p₁ v₁) (fderiv ℝ φ p₁ v₂)]
  have hinner : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ g₂ y (fderiv ℝ φ p₁ v₂)) x (fderiv ℝ φ p₁ v₁) =
      fderiv ℝ (fderiv ℝ g₂) x (fderiv ℝ φ p₁ v₁) (fderiv ℝ φ p₁ v₂) := fun x ↦
    fderiv_clm_comp (ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ φ p₁ v₂)) (hD2g₂ x) (fderiv ℝ φ p₁ v₁)
  simp_rw [hinner]
  let L₁ : (ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) →L[ℝ] ℝ² →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ (ℝ² →L[ℝ] ℝ) (fderiv ℝ φ p₁ v₁)
  let L₂ : (ℝ² →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ φ p₁ v₂)
  exact (fderiv_clm_comp (L₂.comp L₁) (hD3g₂ (φ p₁)) (fderiv ℝ φ p₁ v₀)).symm

private lemma germ_chain_zeroTwoJet {g₁ g₂ : ℝ² → ℝ} {φ : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (hφp : φ p₁ = p₂) (hφ : ContDiffAt ℝ ∞ φ p₁) (heq : ∀ᶠ q in 𝓝 p₁, g₁ q = g₂ (φ q))
    (hg₂ : ContDiffAt ℝ 3 g₂ p₂) (h2 : HasZeroTwoJetAt g₂ p₂) :
    HasZeroTwoJetAt g₁ p₁ ∧
      ∀ v₀ v₁ v₂ : ℝ²,
        iteratedFDeriv ℝ 3 g₁ p₁ ![v₀, v₁, v₂] =
          iteratedFDeriv ℝ 3 g₂ p₂ ![fderiv ℝ φ p₁ v₀, fderiv ℝ φ p₁ v₁, fderiv ℝ φ p₁ v₂] := by
  obtain ⟨g₂', hg₂', -, hg₂e⟩ := hg₂.exists_contDiff_eventuallyEq_of_finiteDimensional 3
  obtain ⟨φ', hφ', -, hφe⟩ :=
    (hφ.of_le (by simp)).exists_contDiff_eventuallyEq_of_finiteDimensional 3
  have hφ'p : φ' p₁ = p₂ := hφe.eq_of_nhds.trans hφp
  have h2' : HasZeroTwoJetAt g₂' (φ' p₁) := by
    rw [hφ'p, hasZeroTwoJetAt_iff_iteratedFDeriv]
    intro j hj
    rw [(hg₂e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hasZeroTwoJetAt_iff_iteratedFDeriv g₂ p₂).mp h2 j hj
  have hcomp_eq : g₁ =ᶠ[𝓝 p₁] g₂' ∘ φ' := by
    have hpull : ∀ᶠ q in 𝓝 p₁, g₂' (φ q) = g₂ (φ q) :=
      hφ.continuousAt.tendsto.eventually (hφp ▸ hg₂e)
    filter_upwards [heq, hφe, hpull] with q h1 h2 h3
    simp only [Function.comp_apply, h2, h3, h1]
  have hch := comp_chain_zeroTwoJet hg₂' hφ' h2'
  refine ⟨(hasZeroTwoJetAt_iff_iteratedFDeriv g₁ p₁).mpr fun j hj ↦ ?_, fun v₀ v₁ v₂ ↦ ?_⟩
  · rw [(hcomp_eq.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hasZeroTwoJetAt_iff_iteratedFDeriv _ _).mp hch.1 j hj
  · rw [(hcomp_eq.iteratedFDeriv ℝ 3).eq_of_nhds, hch.2, (hφe.fderiv (𝕜 := ℝ)).eq_of_nhds,
      hφ'p, (hg₂e.iteratedFDeriv ℝ 3).eq_of_nhds]

/-- Vanishing of the $2$-jet is invariant under local right equivalence (assuming `g₂` is `C^3` at
`p₂`). -/
theorem IsREquivAt.hasZeroTwoJetAt {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²}
    (h : IsREquivAt g₁ g₂ p₁ p₂) (hg₂ : ContDiffAt ℝ 3 g₂ p₂) (h2 : HasZeroTwoJetAt g₂ p₂) :
    HasZeroTwoJetAt g₁ p₁ := by
  obtain ⟨φ, -, hφp, hφ, -, heq⟩ := h
  exact (germ_chain_zeroTwoJet hφp hφ heq hg₂ h2).1

private lemma sum_fin3_fin2 (F : (Fin 3 → Fin 2) → ℝ) :
    ∑ f : Fin 3 → Fin 2, F f =
      F ![0, 0, 0] + F ![0, 0, 1] + F ![0, 1, 0] + F ![0, 1, 1] +
      F ![1, 0, 0] + F ![1, 0, 1] + F ![1, 1, 0] + F ![1, 1, 1] := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 3 ↦ Fin 2)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.consEquiv_apply]
  have h2 : ∀ a : Fin 2, ∑ g : Fin 2 → Fin 2, F (Fin.cons a g) =
      F ![a, 0, 0] + F ![a, 0, 1] + F ![a, 1, 0] + F ![a, 1, 1] := fun a ↦ by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 ↦ Fin 2)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.consEquiv_apply]
    have h1 : ∀ b : Fin 2, ∑ k : Fin 1 → Fin 2, F (Fin.cons a (Fin.cons b k)) =
        F ![a, b, 0] + F ![a, b, 1] := fun b ↦ by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm, Fin.sum_univ_two]
      congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
    rw [h1 0, h1 1]; ring
  rw [h2 0, h2 1]; ring

private lemma sum_fin4_fin2 (F : (Fin 4 → Fin 2) → ℝ) :
    ∑ f : Fin 4 → Fin 2, F f =
      ∑ a : Fin 2, (F ![a, 0, 0, 0] + F ![a, 0, 0, 1] + F ![a, 0, 1, 0] + F ![a, 0, 1, 1] +
        F ![a, 1, 0, 0] + F ![a, 1, 0, 1] + F ![a, 1, 1, 0] + F ![a, 1, 1, 1]) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 4 ↦ Fin 2), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa using sum_fin3_fin2 fun g ↦ F (Fin.cons a g)

private lemma multilinear_expand_fin (n : ℕ) (T : ℝ² [×n]→L[ℝ] ℝ) (v : Fin n → ℝ²) :
    T v = ∑ f : Fin n → Fin 2, (∏ i : Fin n, v i (f i)) *
      T (fun i ↦ EuclideanSpace.single (f i) 1) := by
  have hdecomp : ∀ x : ℝ², x = ∑ j : Fin 2, x j • EuclideanSpace.single j (1 : ℝ) := fun x ↦ by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, EuclideanSpace.single]
  conv_lhs => rw [show v = fun i ↦ ∑ j : Fin 2, v i j • EuclideanSpace.single j (1 : ℝ) from
    funext fun i ↦ hdecomp (v i)]
  rw [T.map_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [T.map_smul_univ, smul_eq_mul]

private lemma symmetric_trilinear_expand (T : ℝ² [×3]→L[ℝ] ℝ)
    (h12 : ∀ u v w, T ![u, v, w] = T ![v, u, w])
    (h23 : ∀ u v w, T ![u, v, w] = T ![u, w, v]) (u v w : ℝ²) :
    T ![u, v, w] =
      u 0 * v 0 * w 0 * T ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
          EuclideanSpace.single 0 1] +
      (u 0 * v 0 * w 1 + u 0 * v 1 * w 0 + u 1 * v 0 * w 0) *
        T ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] +
      (u 0 * v 1 * w 1 + u 1 * v 0 * w 1 + u 1 * v 1 * w 0) *
        T ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 1 1] +
      u 1 * v 1 * w 1 * T ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 1 1] := by
  rw [multilinear_expand_fin 3 T ![u, v, w], sum_fin3_fin2]
  let e (i : Fin 2) : ℝ² := EuclideanSpace.single i 1
  have hfn : ∀ a b c : Fin 2, (fun i : Fin 3 ↦ e (![a, b, c] i)) = ![e a, e b, e c] :=
    fun a b c ↦ by ext i; fin_cases i <;> rfl
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hfn, e]
  rw [h23 (e 0) (e 1) (e 0), (h12 (e 1) (e 0) (e 0)).trans (h23 (e 0) (e 1) (e 0)),
    h12 (e 1) (e 0) (e 1), (h23 (e 1) (e 1) (e 0)).trans (h12 (e 1) (e 0) (e 1))]
  ring

private lemma cubicDiscriminant_linear_transform (a b c d p q r s : ℝ) :
    cubicDiscriminant
      (p ^ 3 * a + 3 * p ^ 2 * r * b + 3 * p * r ^ 2 * c + r ^ 3 * d)
      (p ^ 2 * q * a + (p ^ 2 * s + 2 * p * q * r) * b +
        (2 * p * r * s + q * r ^ 2) * c + r ^ 2 * s * d)
      (p * q ^ 2 * a + (q ^ 2 * r + 2 * p * q * s) * b +
        (2 * q * r * s + p * s ^ 2) * c + r * s ^ 2 * d)
      (q ^ 3 * a + 3 * q ^ 2 * s * b + 3 * q * s ^ 2 * c + s ^ 3 * d) =
    (p * s - q * r) ^ 6 * cubicDiscriminant a b c d := by
  simp only [cubicDiscriminant_def]; ring

/-- Under a local right equivalence `IsREquivAt g₁ g₂ p₁ p₂` at a vanishing $2$-jet of a `C^3` germ
`g₂`, the cubic discriminant scales by `c ^ 6` for a nonzero scalar `c` (the Jacobian determinant of
the diffeomorphism at `p₁`). -/
theorem IsREquivAt.cubicDiscriminantAt_eq_mul_pow_six {g₁ g₂ : ℝ² → ℝ} {p₁ p₂ : ℝ²}
    (h : IsREquivAt g₁ g₂ p₁ p₂) (hg₂ : ContDiffAt ℝ 3 g₂ p₂) (h2 : HasZeroTwoJetAt g₂ p₂) :
    ∃ c : ℝ, c ≠ 0 ∧ cubicDiscriminantAt g₁ p₁ = c ^ 6 * cubicDiscriminantAt g₂ p₂ := by
  obtain ⟨φ, hp₁, hφp, hφ, hφs, heq⟩ := h
  have hchain := (germ_chain_zeroTwoJet hφp hφ heq hg₂ h2).2
  have hleft : (fun q ↦ φ.symm (φ q)) =ᶠ[𝓝 p₁] id :=
    Filter.eventually_of_mem (φ.open_source.mem_nhds hp₁) fun _ hq ↦ φ.left_inv hq
  have hJinv : (fderiv ℝ φ.symm p₂).comp (fderiv ℝ φ p₁) = ContinuousLinearMap.id ℝ ℝ² := by
    have hcomp := (hφp ▸ hφs.differentiableAt (by simp)).hasFDerivAt.comp p₁
      (hφ.differentiableAt (by simp)).hasFDerivAt
    have h1 : fderiv ℝ (fun q ↦ φ.symm (φ q)) p₁ = (fderiv ℝ φ.symm p₂).comp (fderiv ℝ φ p₁) := by
      simpa [hφp, Function.comp_def] using hcomp.fderiv
    rw [← h1, (hleft.fderiv (𝕜 := ℝ)).eq_of_nhds, fderiv_id]
  let J := fderiv ℝ φ p₁
  let p := J (EuclideanSpace.single 0 1) 0; let r := J (EuclideanSpace.single 0 1) 1
  let q := J (EuclideanSpace.single 1 1) 0; let s := J (EuclideanSpace.single 1 1) 1
  have hdet_ne : p * s - q * r ≠ 0 := by
    let hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hdetJ : LinearMap.det J.toLinearMap = p * s - q * r := by
      rw [← LinearMap.det_toMatrix hb, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hb, p, q, r, s]
    have hmul : LinearMap.det (fderiv ℝ φ.symm p₂).toLinearMap *
        LinearMap.det J.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show (fderiv ℝ φ.symm p₂).toLinearMap.comp J.toLinearMap =
        LinearMap.id from LinearMap.ext fun v ↦ DFunLike.congr_fun hJinv v, LinearMap.det_id]
    intro hzero; rw [hdetJ, hzero, mul_zero] at hmul; exact zero_ne_one hmul
  refine ⟨p * s - q * r, hdet_ne, ?_⟩
  have hT := symmetric_trilinear_expand (iteratedFDeriv ℝ 3 g₂ p₂)
    (iteratedFDeriv_three_swap_fst_snd hg₂) (iteratedFDeriv_three_swap_snd_thd hg₂)
  let a := thirdDerivCoeff g₂ p₂ 0 0 0; let b := thirdDerivCoeff g₂ p₂ 0 0 1
  let c := thirdDerivCoeff g₂ p₂ 0 1 1; let d := thirdDerivCoeff g₂ p₂ 1 1 1
  have h000 : thirdDerivCoeff g₁ p₁ 0 0 0 =
      p ^ 3 * a + 3 * p ^ 2 * r * b + 3 * p * r ^ 2 * c + r ^ 3 * d := by
    rw [thirdDerivCoeff_def, hchain, hT]; simp only [a, b, c, d, thirdDerivCoeff_def, J, p, r]; ring
  have h001 : thirdDerivCoeff g₁ p₁ 0 0 1 = p ^ 2 * q * a + (p ^ 2 * s + 2 * p * q * r) * b +
      (2 * p * r * s + q * r ^ 2) * c + r ^ 2 * s * d := by
    rw [thirdDerivCoeff_def, hchain, hT]
    simp only [a, b, c, d, thirdDerivCoeff_def, J, p, q, r, s]; ring
  have h011 : thirdDerivCoeff g₁ p₁ 0 1 1 = p * q ^ 2 * a + (q ^ 2 * r + 2 * p * q * s) * b +
      (2 * q * r * s + p * s ^ 2) * c + r * s ^ 2 * d := by
    rw [thirdDerivCoeff_def, hchain, hT]
    simp only [a, b, c, d, thirdDerivCoeff_def, J, p, q, r, s]; ring
  have h111 : thirdDerivCoeff g₁ p₁ 1 1 1 =
      q ^ 3 * a + 3 * q ^ 2 * s * b + 3 * q * s ^ 2 * c + s ^ 3 * d := by
    rw [thirdDerivCoeff_def, hchain, hT]; simp only [a, b, c, d, thirdDerivCoeff_def, J, q, s]; ring
  rw [cubicDiscriminantAt_def, cubicDiscriminantAt_def, h000, h001, h011, h111]
  exact cubicDiscriminant_linear_transform a b c d p q r s

/-! ### 4. Real binary cubic normal forms -/

private noncomputable def linEquivOfMatrix (m00 m01 m10 m11 : ℝ)
    (hdet : m00 * m11 - m01 * m10 ≠ 0) : ℝ² ≃L[ℝ] ℝ² := by
  let Δ := m00 * m11 - m01 * m10
  have hΔ : Δ ≠ 0 := hdet
  let e : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun q ↦ WithLp.toLp 2 ![m00 * q 0 + m01 * q 1, m10 * q 0 + m11 * q 1]
      invFun := fun q ↦ WithLp.toLp 2
        ![(m11 * q 0 - m01 * q 1) / Δ, (-m10 * q 0 + m00 * q 1) / Δ]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun q ↦ by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one];
            field_simp [hΔ]; dsimp only [Δ]; ring)
      right_inv := fun q ↦ by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one];
            field_simp [hΔ]; dsimp only [Δ]; ring) }
  exact e.toContinuousLinearEquiv

private lemma linEquivOfMatrix_apply_zero (m00 m01 m10 m11 : ℝ)
    (hdet : m00 * m11 - m01 * m10 ≠ 0) (q : ℝ²) :
    linEquivOfMatrix m00 m01 m10 m11 hdet q 0 = m00 * q 0 + m01 * q 1 := rfl

private lemma linEquivOfMatrix_apply_one (m00 m01 m10 m11 : ℝ)
    (hdet : m00 * m11 - m01 * m10 ≠ 0) (q : ℝ²) :
    linEquivOfMatrix m00 m01 m10 m11 hdet q 1 = m10 * q 0 + m11 * q 1 := rfl

private lemma exists_real_cubic_root (p q r : ℝ) :
    ∃ t : ℝ, t ^ 3 + p * t ^ 2 + q * t + r = 0 := by
  let h : ℝ → ℝ := fun t ↦ t ^ 3 + p * t ^ 2 + q * t + r
  let M : ℝ := 1 + |p| + |q| + |r|
  have hM1 : 1 ≤ M := by
    have := abs_nonneg p; have := abs_nonneg q; have := abs_nonneg r; linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : |p| * M ^ 2 + |q| * M + |r| + 1 ≤ M ^ 3 := by
    have h1 : |q| * M ≤ |q| * M ^ 2 := mul_le_mul_of_nonneg_left hM2 (abs_nonneg q)
    have h2 : |r| ≤ |r| * M ^ 2 := le_mul_of_one_le_right (abs_nonneg r) (by nlinarith)
    have h3 : M ^ 3 = (1 + |p| + |q| + |r|) * M ^ 2 := by ring
    nlinarith
  have hpos : 0 ≤ h M := by nlinarith [neg_abs_le p, neg_abs_le q, neg_abs_le r, sq_nonneg M]
  have hneg : h (-M) ≤ 0 := by
    have hval : h (-M) = -(M ^ 3) + p * M ^ 2 - q * M + r := by dsimp [h]; ring
    nlinarith [le_abs_self p, neg_abs_le q, le_abs_self r, sq_nonneg M]
  obtain ⟨t, -, ht⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ M) (by fun_prop : ContinuousOn h _) ⟨hneg, hpos⟩
  exact ⟨t, ht⟩

private lemma exists_linearEquiv_binaryCubic_eq_d4Model {a b c d s : ℝ}
    (hΔ : 0 < s * cubicDiscriminant a b c d) :
    ∃ L : ℝ² ≃L[ℝ] ℝ², ∀ q : ℝ², binaryCubic a b c d (L q) = d4Model s q := by
  have hstep1 : ∃ (L₁ : ℝ² ≃L[ℝ] ℝ²) (α β γ : ℝ),
      0 < s * cubicDiscriminant (6 * α) (2 * β) (2 * γ) 0 ∧
      ∀ q : ℝ², binaryCubic a b c d (L₁ q) =
        α * q 0 ^ 3 + β * q 0 ^ 2 * q 1 + γ * q 0 * q 1 ^ 2 := by
    by_cases hd : d = 0
    · refine ⟨ContinuousLinearEquiv.refl ℝ ℝ², a / 6, b / 2, c / 2, ?_,
        fun q ↦ by simp [binaryCubic, hd]⟩
      convert hΔ using 2; rw [hd]; ring_nf
    · obtain ⟨t₀, ht₀⟩ := exists_real_cubic_root (3 * c / d) (3 * b / d) (a / d)
      have ha : a = -(3 * b * t₀ + 3 * c * t₀ ^ 2 + d * t₀ ^ 3) := by
        have hmul := congrArg (fun x ↦ d * x) ht₀; field_simp at hmul; linarith
      let L₁ : ℝ² ≃L[ℝ] ℝ² := linEquivOfMatrix 0 1 1 t₀ (by norm_num)
      refine ⟨L₁, d / 6, c / 2 + d / 2 * t₀, b / 2 + c * t₀ + d / 2 * t₀ ^ 2, ?_, fun q ↦ ?_⟩
      · have hdisc : cubicDiscriminant (6 * (d / 6)) (2 * (c / 2 + d / 2 * t₀))
            (2 * (b / 2 + c * t₀ + d / 2 * t₀ ^ 2)) 0 = cubicDiscriminant a b c d := by
          rw [ha]; simp only [cubicDiscriminant_def]; ring
        rwa [hdisc]
      · simp only [binaryCubic, L₁, linEquivOfMatrix_apply_zero, linEquivOfMatrix_apply_one]
        rw [ha]; ring
  obtain ⟨L₁, α, β, γ, hΔ₁, hP₁⟩ := hstep1
  have hΔ_eq : cubicDiscriminant (6 * α) (2 * β) (2 * γ) 0 = 48 * γ ^ 2 * (4 * α * γ - β ^ 2) := by
    simp only [cubicDiscriminant_def]; ring
  rw [hΔ_eq] at hΔ₁
  have hγ : γ ≠ 0 := fun h0 ↦ by rw [h0] at hΔ₁; norm_num at hΔ₁
  have hquad_pos : 0 < s * (4 * α * γ - β ^ 2) :=
    pos_of_mul_pos_right (by linarith : 0 < (48 * γ ^ 2) * (s * (4 * α * γ - β ^ 2)))
      (by positivity)
  let δ : ℝ := (4 * α * γ - β ^ 2) / (4 * γ)
  have hγδ_pos : 0 < s * (γ * δ) := by
    rw [show γ * δ = (4 * α * γ - β ^ 2) / 4 by dsimp [δ]; field_simp]; linarith
  have hδ : δ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, mul_zero] at hγδ_pos; exact lt_irrefl 0 hγδ_pos
  let lam : ℝ := if 0 < δ then δ⁻¹ ^ ((1 : ℝ) / 3) else -((-δ)⁻¹ ^ ((1 : ℝ) / 3))
  have hδlam3 : δ * lam ^ 3 = 1 := by
    by_cases hδp : 0 < δ
    · simp only [lam, hδp, ↓reduceIte]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hδp.le)]
      norm_num; exact mul_inv_cancel₀ hδ
    · simp only [lam, hδp, ↓reduceIte]
      have hneg : 0 < -δ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hδp) hδ)
      have hcube : (-((-δ)⁻¹ ^ ((1 : ℝ) / 3))) ^ 3 = -(((-δ)⁻¹ ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) := by
        ring
      rw [hcube, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hneg.le)]
      norm_num; exact mul_inv_cancel₀ hδ
  have hlam : lam ≠ 0 := fun h0 ↦ by rw [h0] at hδlam3; norm_num at hδlam3
  have hδlam_pos : 0 < δ * lam :=
    pos_of_mul_pos_left (by linarith : 0 < (δ * lam) * lam ^ 2) (sq_nonneg lam)
  have hratio_pos : 0 < s / (γ * lam) := by
    have hnum : 0 < s * (γ * lam) := by
      have : (s * (γ * lam)) * δ ^ 2 = (s * (γ * δ)) * (δ * lam) := by ring
      exact pos_of_mul_pos_left (this ▸ mul_pos hγδ_pos hδlam_pos) (sq_nonneg δ)
    rw [show s / (γ * lam) = (s * (γ * lam)) / (γ * lam) ^ 2 by field_simp]
    exact div_pos hnum (sq_pos_of_ne_zero (mul_ne_zero hγ hlam))
  let mu : ℝ := Real.sqrt (s / (γ * lam))
  have hγlammu2 : γ * lam * mu ^ 2 = s := by rw [Real.sq_sqrt hratio_pos.le]; field_simp
  let L₂ : ℝ² ≃L[ℝ] ℝ² := linEquivOfMatrix 1 0 (-(β / (2 * γ))) 1 (by norm_num)
  let L₃ : ℝ² ≃L[ℝ] ℝ² := linEquivOfMatrix lam 0 0 mu
    (by simpa using mul_ne_zero hlam (Real.sqrt_pos.mpr hratio_pos).ne')
  refine ⟨L₃.trans (L₂.trans L₁), fun q ↦ ?_⟩
  change binaryCubic a b c d (L₁ (L₂ (L₃ q))) = d4Model s q
  rw [hP₁]
  simp only [L₂, L₃, linEquivOfMatrix_apply_zero, linEquivOfMatrix_apply_one, d4Model]
  have hstep2 : α * (lam * q 0) ^ 3 +
      β * (lam * q 0) ^ 2 * (-(β / (2 * γ)) * (lam * q 0) + mu * q 1) +
      γ * (lam * q 0) * (-(β / (2 * γ)) * (lam * q 0) + mu * q 1) ^ 2 =
      (δ * lam ^ 3) * q 0 ^ 3 + (γ * lam * mu ^ 2) * q 0 * q 1 ^ 2 := by
    dsimp [δ]; field_simp; ring
  calc _ = α * (lam * q 0) ^ 3 +
        β * (lam * q 0) ^ 2 * (-(β / (2 * γ)) * (lam * q 0) + mu * q 1) +
        γ * (lam * q 0) * (-(β / (2 * γ)) * (lam * q 0) + mu * q 1) ^ 2 := by ring
    _ = (δ * lam ^ 3) * q 0 ^ 3 + (γ * lam * mu ^ 2) * q 0 * q 1 ^ 2 := hstep2
    _ = q 0 ^ 3 + s * q 0 * q 1 ^ 2 := by rw [hδlam3, hγlammu2, one_mul]

/-- Any real binary cubic with positive discriminant `cubicDiscriminant a b c d > 0` is brought
into the $D_4^+$ normal form `d4PlusModel` by an invertible linear transformation of `ℝ²`. -/
theorem exists_linearEquiv_binaryCubic_eq_d4PlusModel {a b c d : ℝ}
    (hΔ : 0 < cubicDiscriminant a b c d) :
    ∃ L : ℝ² ≃L[ℝ] ℝ², ∀ q : ℝ²,
      (a / 6) * L q 0 ^ 3 + (b / 2) * L q 0 ^ 2 * L q 1 +
        (c / 2) * L q 0 * L q 1 ^ 2 + (d / 6) * L q 1 ^ 3 = d4PlusModel q :=
  d4Model_one ▸ exists_linearEquiv_binaryCubic_eq_d4Model (s := 1) (by simpa using hΔ)

/-- Any real binary cubic with negative discriminant `cubicDiscriminant a b c d < 0` is brought
into the $D_4^-$ normal form `d4MinusModel` by an invertible linear transformation of `ℝ²`. -/
theorem exists_linearEquiv_binaryCubic_eq_d4MinusModel {a b c d : ℝ}
    (hΔ : cubicDiscriminant a b c d < 0) :
    ∃ L : ℝ² ≃L[ℝ] ℝ², ∀ q : ℝ²,
      (a / 6) * L q 0 ^ 3 + (b / 2) * L q 0 ^ 2 * L q 1 +
        (c / 2) * L q 0 * L q 1 ^ 2 + (d / 6) * L q 1 ^ 3 = d4MinusModel q :=
  d4Model_neg_one ▸ exists_linearEquiv_binaryCubic_eq_d4Model (s := -1) (by linarith)

/-! ### 5. Moser $3$-determinacy for $D_4^\pm$ -/

private lemma contDiffOn_finset_prod {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ∞} {S : Set P} (t : Finset ι) {f : ι → P → ℝ}
    (hf : ∀ i ∈ t, ContDiffOn ℝ m (f i) S) :
    ContDiffOn ℝ m (fun p ↦ ∏ i ∈ t, f i p) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a t ha ih =>
    have hmul : (fun p ↦ ∏ i ∈ insert a t, f i p) = fun p ↦ f a p * ∏ i ∈ t, f i p :=
      funext fun p ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_matrix_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {m : ℕ∞} {S : Set P} {M : P → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ m (fun p ↦ M p i j) S) :
    ContDiffOn ℝ m (fun p ↦ (M p).det) S := by
  rw [show (fun p ↦ (M p).det) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M p (σ i) i from
    funext fun p ↦ Matrix.det_apply (M p)]
  exact ContDiffOn.sum fun σ _ ↦
    (contDiffOn_finset_prod Finset.univ fun i _ ↦ hM (σ i) i).const_smul (Equiv.Perm.sign σ)

private lemma contDiffOn_matrix_adjugate {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {m : ℕ∞} {S : Set P} {M : P → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ m (fun p ↦ M p i j) S) (i j : Fin n) :
    ContDiffOn ℝ m (fun p ↦ (M p).adjugate i j) S := by
  rw [show (fun p ↦ (M p).adjugate i j) = fun p ↦ ((M p).updateRow j (Pi.single i 1)).det from
    funext fun p ↦ Matrix.adjugate_apply (M p) i j]
  refine contDiffOn_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; simpa [Matrix.updateRow_self] using contDiffOn_const
  · simpa [Matrix.updateRow_ne ha] using hM a b

private noncomputable def taylorFactor (n : ℕ) (f : ℝ² → ℝ) (q : ℝ²) : ℝ² [×(n + 1)]→L[ℝ] ℝ :=
  (n.factorial : ℝ)⁻¹ • segmentAverage (fun t ↦ (1 - t) ^ n) (iteratedFDeriv ℝ (n + 1) f) 0 q

private lemma taylorFactor_congr_ball {n : ℕ} {f₁ f₂ : ℝ² → ℝ} {ρ : ℝ}
    (heq : ∀ y ∈ Metric.ball (0 : ℝ²) ρ, f₁ y = f₂ y)
    {q : ℝ²} (hq : q ∈ Metric.ball (0 : ℝ²) ρ) :
    taylorFactor n f₁ q = taylorFactor n f₂ q := by
  simp only [taylorFactor, segmentAverage_eq_integral_Icc]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have htq : 0 + t • q ∈ Metric.ball (0 : ℝ²) ρ := by
    rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    have hq' : ‖q‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hq
    calc t * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg q)
      _ = ‖q‖ := one_mul _
      _ < ρ := hq'
  have hfeq : f₁ =ᶠ[𝓝 (0 + t • q)] f₂ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds htq) heq
  rw [(hfeq.iteratedFDeriv ℝ (n + 1)).eq_of_nhds]

private lemma contDiff_taylorFactor {n : ℕ} {m : ℕ} {f : ℝ² → ℝ}
    (hf : ContDiff ℝ (m + (n + 1) : ℕ) f) : ContDiff ℝ m (taylorFactor n f) := by
  have hd : ContDiff ℝ m (iteratedFDeriv ℝ (n + 1) f) :=
    hf.iteratedFDeriv_right (by norm_cast)
  exact (hd.contDiff_segmentAverage
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).intervalIntegrable 0 1) 0).const_smul _

private lemma eq_taylorFactor_of_zeroJet {n : ℕ} {f : ℝ² → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (hjet : ∀ j < n + 1, iteratedFDeriv ℝ j f 0 = 0) (q : ℝ²) :
    f q = taylorFactor n f q (fun _ ↦ q) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) (x := (0 : ℝ²)) (y := q)
    (fun _ _ ↦ hf.contDiffAt)
  have hsum : ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k f 0 (fun _ ↦ q) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hjet k (Finset.mem_range.mp hk)]; simp
  rw [zero_add, hsum, zero_add] at hT
  rw [hT, taylorFactor, smul_apply]
  congr 1
  have hcont : Continuous fun t : ℝ ↦ (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (0 + t • q) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).smul
      ((hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop))
  have hApply := ContinuousLinearMap.segmentAverage_apply
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ ℝ²) ℝ fun _ ↦ q)
    (fun t ↦ (1 - t) ^ n) (iteratedFDeriv ℝ (n + 1) f) 0 q (hcont.intervalIntegrable 0 1)
  simpa using hApply.symm

private noncomputable def moserA (r : ℝ² → ℝ) (idx : Fin 4) (q : ℝ²) : ℝ :=
  let e : Fin 2 → ℝ² := fun i ↦ EuclideanSpace.single i 1
  let T₄ := taylorFactor 3 r q
  match idx with
  | 0 => ∑ k : Fin 2, q k * T₄ ![e 0, e 0, e 0, e k]
  | 1 => ∑ k : Fin 2, q k * (T₄ ![e 0, e 0, e 1, e k] + T₄ ![e 0, e 1, e 0, e k] +
      T₄ ![e 1, e 0, e 0, e k])
  | 2 => ∑ k : Fin 2, q k * (T₄ ![e 0, e 1, e 1, e k] + T₄ ![e 1, e 0, e 1, e k] +
      T₄ ![e 1, e 1, e 0, e k])
  | 3 => ∑ k : Fin 2, q k * T₄ ![e 1, e 1, e 1, e k]

private noncomputable def moserBC (r : ℝ² → ℝ) (d : Fin 2) (idx : Fin 3) (q : ℝ²) : ℝ :=
  let e : Fin 2 → ℝ² := fun i ↦ EuclideanSpace.single i 1
  let S₃ := taylorFactor 2 (fun y ↦ fderiv ℝ r y (e d)) q
  match idx with
  | 0 => ∑ k : Fin 2, q k * S₃ ![e 0, e 0, e k]
  | 1 => ∑ k : Fin 2, q k * (S₃ ![e 0, e 1, e k] + S₃ ![e 1, e 0, e k])
  | 2 => ∑ k : Fin 2, q k * S₃ ![e 1, e 1, e k]

private noncomputable def moserMatrix (s : ℝ) (r : ℝ² → ℝ) (t : ℝ) (q : ℝ²) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 + t * moserBC r 0 0 q
    | 0, 2 => t * moserBC r 1 0 q
    | 1, 0 => t * moserBC r 0 1 q
    | 1, 1 => 3 + t * moserBC r 0 0 q
    | 1, 2 => 2 * s + t * moserBC r 1 1 q
    | 1, 3 => t * moserBC r 1 0 q
    | 2, 0 => s + t * moserBC r 0 2 q
    | 2, 1 => t * moserBC r 0 1 q
    | 2, 2 => t * moserBC r 1 2 q
    | 2, 3 => 2 * s + t * moserBC r 1 1 q
    | 3, 1 => s + t * moserBC r 0 2 q
    | 3, 3 => t * moserBC r 1 2 q
    | _, _ => 0

private noncomputable def moserW (s : ℝ) (r : ℝ² → ℝ) (t : ℝ) (q : ℝ²) : Fin 4 → ℝ :=
  -((moserMatrix s r t q).det)⁻¹ • ((moserMatrix s r t q).adjugate *ᵥ fun i ↦ moserA r i q)

private noncomputable def moserField (s : ℝ) (r : ℝ² → ℝ) (t : ℝ) (q : ℝ²) : ℝ² :=
  WithLp.toLp 2
    ![moserW s r t q 0 * q 0 + moserW s r t q 1 * q 1,
      moserW s r t q 2 * q 0 + moserW s r t q 3 * q 1]

private lemma moserMatrix_det_zero (s : ℝ) (r : ℝ² → ℝ) (t : ℝ) :
    (moserMatrix s r t 0).det = 12 * s ^ 3 := by
  have hBC0 : ∀ d i, moserBC r d i 0 = 0 := fun d i ↦ by fin_cases i <;> simp [moserBC]
  have hEq : moserMatrix s r t 0 = Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => (3 : ℝ) | 1, 1 => 3 | 1, 2 => 2 * s
      | 2, 0 => s | 2, 3 => 2 * s | 3, 1 => s | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [moserMatrix, hBC0]
  rw [hEq]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

private lemma contDiffOn_moserMatrix {s : ℝ} {r : ℝ² → ℝ} {m : ℕ} {T : Set ℝ} {U : Set ℝ²}
    (hBC : ∀ d i, ContDiffOn ℝ m (moserBC r d i) U) (i j : Fin 4) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ² ↦ moserMatrix s r p.1 p.2 i j) (T ×ˢ U) := by
  have hBC_p : ∀ d i, ContDiffOn ℝ m (fun p : ℝ × ℝ² ↦ moserBC r d i p.2) (T ×ˢ U) := fun d i ↦
    (hBC d i).comp contDiffOn_snd (fun _ hp ↦ hp.2)
  fin_cases i <;> fin_cases j <;> dsimp [moserMatrix]
  all_goals first
    | exact contDiffOn_const
    | exact contDiffOn_fst.mul (hBC_p _ _)
    | exact contDiffOn_const.add (contDiffOn_fst.mul (hBC_p _ _))

private lemma contDiffOn_moserField {s : ℝ} {r : ℝ² → ℝ} {m : ℕ} {T : Set ℝ} {U : Set ℝ²}
    (hA : ∀ i, ContDiffOn ℝ m (moserA r i) U) (hBC : ∀ d i, ContDiffOn ℝ m (moserBC r d i) U)
    (hdet_ne : ∀ t ∈ T, ∀ q ∈ U, (moserMatrix s r t q).det ≠ 0) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ² ↦ moserField s r p.1 p.2) (T ×ˢ U) := by
  have hA_p : ∀ i, ContDiffOn ℝ m (fun p : ℝ × ℝ² ↦ moserA r i p.2) (T ×ˢ U) := fun i ↦
    (hA i).comp contDiffOn_snd (fun _ hp ↦ hp.2)
  have hN_cd := contDiffOn_moserMatrix (s := s) (T := T) hBC
  have hdet_cd := contDiffOn_matrix_det hN_cd
  have hadj_cd := contDiffOn_matrix_adjugate hN_cd
  have hw_cd : ∀ i, ContDiffOn ℝ m (fun p : ℝ × ℝ² ↦ moserW s r p.1 p.2 i) (T ×ˢ U) := fun i ↦ by
    have hinv := hdet_cd.inv fun p hp ↦ hdet_ne p.1 hp.1 p.2 hp.2
    have hmul : ContDiffOn ℝ m
        (fun p : ℝ × ℝ² ↦ ((moserMatrix s r p.1 p.2).adjugate *ᵥ fun j ↦ moserA r j p.2) i)
        (T ×ˢ U) := by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiffOn.sum fun j _ ↦ (hadj_cd i j).mul (hA_p j)
    simpa [moserW, Pi.smul_apply, smul_eq_mul] using (hinv.mul hmul).neg
  have hq_cd : ∀ k : Fin 2, ContDiffOn ℝ m (fun p : ℝ × ℝ² ↦ p.2 k) (T ×ˢ U) := fun k ↦
    ((contDiff_coord k).of_le (by simp)).comp_contDiffOn contDiffOn_snd
  have h0 := ((hw_cd 0).mul (hq_cd 0)).add ((hw_cd 1).mul (hq_cd 1))
  have h1 := ((hw_cd 2).mul (hq_cd 0)).add ((hw_cd 3).mul (hq_cd 1))
  have hXeq : (fun p : ℝ × ℝ² ↦ moserField s r p.1 p.2) =
      fun p ↦ (moserW s r p.1 p.2 0 * p.2 0 + moserW s r p.1 p.2 1 * p.2 1) •
          EuclideanSpace.single 0 (1 : ℝ) +
        (moserW s r p.1 p.2 2 * p.2 0 + moserW s r p.1 p.2 3 * p.2 1) •
          EuclideanSpace.single 1 (1 : ℝ) := by
    funext p; ext i; fin_cases i <;> simp [moserField, EuclideanSpace.single]
  rw [hXeq]
  exact (h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)

private lemma moser_ball_factorization {r : ℝ² → ℝ} (hr : ContDiffAt ℝ ∞ r 0)
    (hjet : ∀ j < 4, iteratedFDeriv ℝ j r 0 = 0) (m : ℕ) :
    ∃ ρ > 0, ContDiffOn ℝ (m + 4 : ℕ) r (Metric.ball 0 ρ) ∧
      (∀ i, ContDiffOn ℝ m (moserA r i) (Metric.ball 0 ρ)) ∧
      (∀ d i, ContDiffOn ℝ m (moserBC r d i) (Metric.ball 0 ρ)) ∧
      (∀ q ∈ Metric.ball 0 ρ,
        r q = q 0 ^ 3 * moserA r 0 q + q 0 ^ 2 * q 1 * moserA r 1 q +
          q 0 * q 1 ^ 2 * moserA r 2 q + q 1 ^ 3 * moserA r 3 q ∧
        ∀ d : Fin 2, fderiv ℝ r q (EuclideanSpace.single d 1) =
          q 0 ^ 2 * moserBC r d 0 q + q 0 * q 1 * moserBC r d 1 q +
            q 1 ^ 2 * moserBC r d 2 q) := by
  let e : Fin 2 → ℝ² := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨rm, hrm, -, hrm_eq⟩ :=
    (hr.of_le (by simp)).exists_contDiff_eventuallyEq_of_finiteDimensional (m + 4)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hrm_eq
  have hT4_eq : ∀ q ∈ Metric.ball 0 ρ, taylorFactor 3 r q = taylorFactor 3 rm q :=
    fun q hq ↦ taylorFactor_congr_ball (fun y hy ↦ (hball y hy).symm) hq
  have hS3_eq : ∀ d q, q ∈ Metric.ball 0 ρ →
      taylorFactor 2 (fun y ↦ fderiv ℝ r y (e d)) q =
      taylorFactor 2 (fun y ↦ fderiv ℝ rm y (e d)) q := fun d q hq ↦
    taylorFactor_congr_ball (fun y hy ↦ by
      have hloc : r =ᶠ[𝓝 y] rm :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ (hball z hz).symm
      rw [(hloc.fderiv (𝕜 := ℝ)).eq_of_nhds]) hq
  have hT4_eval : ∀ v : Fin 4 → ℝ²,
      ContDiffOn ℝ m (fun q ↦ taylorFactor 3 r q v) (Metric.ball 0 ρ) := fun v ↦
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ ℝ²) ℝ v).contDiff.comp
      (contDiff_taylorFactor (n := 3) (m := m) hrm)).contDiffOn.congr
      fun q hq ↦ by simp [hT4_eq q hq]
  have hS3_eval : ∀ d (v : Fin 3 → ℝ²),
      ContDiffOn ℝ m (fun q ↦ taylorFactor 2 (fun y ↦ fderiv ℝ r y (e d)) q v)
        (Metric.ball 0 ρ) := fun d v ↦ by
    have hdrm : ContDiff ℝ (m + 3 : ℕ) (fun y ↦ fderiv ℝ rm y (e d)) :=
      (hrm.fderiv_right (m := (m + 3 : ℕ)) (by norm_cast)).clm_apply contDiff_const
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ²) ℝ v).contDiff.comp
      (contDiff_taylorFactor (n := 2) (m := m) hdrm)).contDiffOn.congr
      fun q hq ↦ by simp [hS3_eq d q hq]
  have hcoord : ∀ k : Fin 2, ContDiffOn ℝ m (fun q : ℝ² ↦ q k) (Metric.ball 0 ρ) :=
    fun k ↦ ((contDiff_coord k).of_le (by simp)).contDiffOn
  refine ⟨ρ, hρ, hrm.contDiffOn.congr (fun y hy ↦ (hball y hy).symm), ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul (hT4_eval _)
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul
        (((hT4_eval _).add (hT4_eval _)).add (hT4_eval _))
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul
        (((hT4_eval _).add (hT4_eval _)).add (hT4_eval _))
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul (hT4_eval _)
  · intro d i; fin_cases i
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul (hS3_eval d _)
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul ((hS3_eval d _).add (hS3_eval d _))
    · exact ContDiffOn.sum fun k _ ↦ (hcoord k).mul (hS3_eval d _)
  · intro q hq
    have hrm_jet : ∀ j < 4, iteratedFDeriv ℝ j rm 0 = 0 := fun j hj ↦ by
      rw [(hrm_eq.iteratedFDeriv ℝ j).eq_of_nhds]; exact hjet j hj
    have hr_eq : r q = taylorFactor 3 r q (fun _ ↦ q) := by
      rw [← hball q hq, hT4_eq q hq]
      exact eq_taylorFactor_of_zeroJet (hrm.of_le (by norm_cast; omega)) hrm_jet q
    have hfact4 : taylorFactor 3 r q (fun _ ↦ q) = q 0 ^ 3 * moserA r 0 q +
        q 0 ^ 2 * q 1 * moserA r 1 q + q 0 * q 1 ^ 2 * moserA r 2 q + q 1 ^ 3 * moserA r 3 q := by
      rw [multilinear_expand_fin 4 (taylorFactor 3 r q) (fun _ ↦ q), sum_fin4_fin2]
      have hfn : ∀ a b c d : Fin 2,
          (fun i : Fin 4 ↦ EuclideanSpace.single (![a, b, c, d] i) (1 : ℝ)) =
            ![e a, e b, e c, e d] := fun a b c d ↦ by ext i; fin_cases i <;> rfl
      simp only [Fin.sum_univ_two, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hfn, moserA, e]
      ring
    refine ⟨hr_eq.trans hfact4, fun d ↦ ?_⟩
    have hloc : r =ᶠ[𝓝 q] rm :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun z hz ↦ (hball z hz).symm
    have hderiv_eq : fderiv ℝ r q (e d) =
        taylorFactor 2 (fun y ↦ fderiv ℝ r y (e d)) q (fun _ ↦ q) := by
      rw [(hloc.fderiv (𝕜 := ℝ)).eq_of_nhds, hS3_eq d q hq]
      have hdrm3 : ContDiff ℝ (2 + 1 : ℕ) (fun y ↦ fderiv ℝ rm y (e d)) :=
        (hrm.fderiv_right (m := 3) (by norm_cast; omega)).clm_apply contDiff_const
      refine eq_taylorFactor_of_zeroJet hdrm3 (fun k hk ↦ ?_) q
      have hcomm := hrm.iteratedFDeriv_fderiv_apply (i := k)
        (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast; omega) (e d) 0
      ext v; rw [hcomm]
      have hsucc : iteratedFDeriv ℝ (k + 1) rm 0 (Fin.cons (e d) v) = 0 := by
        rw [hrm_jet (k + 1) (by omega)]; simp
      simpa [iteratedFDeriv_succ_apply_left] using hsucc
    have hfact3 : taylorFactor 2 (fun y ↦ fderiv ℝ r y (e d)) q (fun _ ↦ q) =
        q 0 ^ 2 * moserBC r d 0 q + q 0 * q 1 * moserBC r d 1 q + q 1 ^ 2 * moserBC r d 2 q := by
      rw [multilinear_expand_fin 3 _ (fun _ ↦ q), sum_fin3_fin2]
      have hfn : ∀ a b c : Fin 2,
          (fun i : Fin 3 ↦ EuclideanSpace.single (![a, b, c] i) (1 : ℝ)) =
            ![e a, e b, e c] := fun a b c ↦ by ext i; fin_cases i <;> rfl
      simp only [Fin.sum_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hfn, moserBC, e]
      ring
    exact hderiv_eq.trans hfact3

private lemma moser_cancel {s : ℝ} {r : ℝ² → ℝ} {t : ℝ} {q : ℝ²}
    (hdet : (moserMatrix s r t q).det ≠ 0)
    (hr : r q = q 0 ^ 3 * moserA r 0 q + q 0 ^ 2 * q 1 * moserA r 1 q +
      q 0 * q 1 ^ 2 * moserA r 2 q + q 1 ^ 3 * moserA r 3 q)
    (hru : fderiv ℝ r q (EuclideanSpace.single 0 1) =
      q 0 ^ 2 * moserBC r 0 0 q + q 0 * q 1 * moserBC r 0 1 q + q 1 ^ 2 * moserBC r 0 2 q)
    (hrv : fderiv ℝ r q (EuclideanSpace.single 1 1) =
      q 0 ^ 2 * moserBC r 1 0 q + q 0 * q 1 * moserBC r 1 1 q + q 1 ^ 2 * moserBC r 1 2 q) :
    r q + (fderiv ℝ (d4Model s) q (moserField s r t q) +
      t * fderiv ℝ r q (moserField s r t q)) = 0 := by
  have hNw : moserMatrix s r t q *ᵥ moserW s r t q = -(fun i ↦ moserA r i q) := by
    dsimp [moserW]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, neg_mul, inv_mul_cancel₀ hdet, neg_one_smul]
  have hX_lin : fderiv ℝ r q (moserField s r t q) =
      moserField s r t q 0 * fderiv ℝ r q (EuclideanSpace.single 0 1) +
      moserField s r t q 1 * fderiv ℝ r q (EuclideanSpace.single 1 1) := by
    have hdecomp : moserField s r t q =
        moserField s r t q 0 • EuclideanSpace.single 0 1 +
        moserField s r t q 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0 := congrFun hNw 0; have h1 := congrFun hNw 1
  have h2 := congrFun hNw 2; have h3 := congrFun hNw 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, moserMatrix, Matrix.of_apply,
    Pi.neg_apply] at h0 h1 h2 h3
  rw [hr, fderiv_d4Model, hX_lin, hru, hrv]
  simp only [moserField, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination q 0 ^ 3 * h0 + q 0 ^ 2 * q 1 * h1 + q 0 * q 1 ^ 2 * h2 + q 1 ^ 3 * h3

private lemma moser_lipschitz_on_ball {s : ℝ} {r : ℝ² → ℝ} {T : Set ℝ} {U' : Set ℝ²} {ε' : ℝ}
    (hT_open : IsOpen T) (hU'_open : IsOpen U') (hTI : Set.Icc (0 : ℝ) 1 ⊆ T)
    (hcb_sub : Metric.closedBall (0 : ℝ²) ε' ⊆ U')
    (hX_cd1_U' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ² ↦ moserField s r p.1 p.2) (T ×ˢ U')) :
    ∃ K : ℝ≥0, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      LipschitzOnWith K (moserField s r t) (Metric.ball (0 : ℝ²) ε') := by
  have hball_sub : Metric.ball (0 : ℝ²) ε' ⊆ U' := Metric.ball_subset_closedBall.trans hcb_sub
  have hD_cont : ContinuousOn
      (fun p : ℝ × ℝ² ↦ ‖fderiv ℝ (fun z : ℝ × ℝ² ↦ moserField s r z.1 z.2) p‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ²) ε') := by
    have hf := (hX_cd1_U'.continuousOn_fderivWithin
      (hT_open.prod hU'_open).uniqueDiffOn le_rfl).mono (Set.prod_mono hTI hcb_sub)
    exact (hf.congr fun p hp ↦
      (fderivWithin_of_isOpen (hT_open.prod hU'_open) ⟨hTI hp.1, hcb_sub hp.2⟩).symm).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ²) ε')).exists_bound_of_continuousOn hD_cont
  refine ⟨Real.toNNReal (max C 0), fun t ht ↦
    (convex_ball (0 : ℝ²) ε').lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun q hq ↦ ?_) (fun q hq ↦ ?_)⟩
  · have hp : (t, q) ∈ T ×ˢ U' := ⟨hTI ⟨ht.1, ht.2.le⟩, hball_sub hq⟩
    exact ((hX_cd1_U'.differentiableOn (by simp) (t, q) hp).differentiableAt
      ((hT_open.prod hU'_open).mem_nhds hp)).comp q
      ((differentiableAt_const t).prodMk differentiableAt_id)
  · have hp : (t, q) ∈ T ×ˢ U' := ⟨hTI ⟨ht.1, ht.2.le⟩, hball_sub hq⟩
    have hdiff := (hX_cd1_U'.differentiableOn (by simp) (t, q) hp).differentiableAt
      ((hT_open.prod hU'_open).mem_nhds hp)
    have hcomp : HasFDerivAt (moserField s r t)
        ((fderiv ℝ (fun z : ℝ × ℝ² ↦ moserField s r z.1 z.2) (t, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ²)) q :=
      hdiff.hasFDerivAt.comp q ((hasFDerivAt_const t q).prodMk (hasFDerivAt_id q))
    rw [hcomp.fderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
    have hle := hC (t, q) ⟨⟨ht.1, ht.2.le⟩, Metric.ball_subset_closedBall hq⟩
    calc ‖(fderiv ℝ (fun z : ℝ × ℝ² ↦ moserField s r z.1 z.2) (t, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ²)‖
        ≤ ‖fderiv ℝ (fun z : ℝ × ℝ² ↦ moserField s r z.1 z.2) (t, q)‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ ℝ²‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fun z : ℝ × ℝ² ↦ moserField s r z.1 z.2) (t, q)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ..) (norm_nonneg _)
      _ ≤ max C 0 := by rw [mul_one]; exact (le_abs_self _).trans (hle.trans (le_max_left C 0))

private lemma moser_flow_contDiffAt_infty {s : ℝ} {r : ℝ² → ℝ} {T : Set ℝ} {U' : Set ℝ²} {ε' : ℝ}
    {ψ : ℝ → ℝ² → ℝ²} {ψ' : ℝ² → ℝ²} {K : ℝ≥0}
    (hr : ContDiffAt ℝ ∞ r 0) (hjet : ∀ j < 4, iteratedFDeriv ℝ j r 0 = 0)
    (hT_open : IsOpen T) (hTI : Set.Icc (0 : ℝ) 1 ⊆ T) (hε' : 0 < ε')
    (hball_sub : Metric.ball (0 : ℝ²) ε' ⊆ U')
    (hdet_ne_U' : ∀ t ∈ T, ∀ q ∈ U', (moserMatrix s r t q).det ≠ 0)
    (hX0 : ∀ t, moserField s r t 0 = 0)
    (hK : ∀ t ∈ Set.Ico (0 : ℝ) 1, LipschitzOnWith K (moserField s r t) (Metric.ball (0 : ℝ²) ε'))
    (hψ'_cd1 : ContDiff ℝ (1 : ℕ) ψ') (hψ_right : Function.RightInverse ψ' (ψ 1))
    (hψ0 : ψ 0 = id) (hψ'0 : ψ' 0 = 0)
    (hψ_orb : ∀ᶠ q in 𝓝 (0 : ℝ²), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ t q ∈ Metric.ball 0 ε' ∧ HasDerivAt (fun τ ↦ ψ τ q) (moserField s r t (ψ t q)) t) :
    ContDiffAt ℝ ∞ (ψ 1) 0 ∧ ContDiffAt ℝ ∞ ψ' 0 := by
  rw [contDiffAt_infty, contDiffAt_infty]
  suffices h : ∀ m : ℕ, 1 ≤ m → ContDiffAt ℝ m (ψ 1) 0 ∧ ContDiffAt ℝ m ψ' 0 by
    exact ⟨fun m ↦ match m with
      | 0 => (h 1 le_rfl).1.of_le (by norm_num) | m + 1 => (h (m + 1) (by omega)).1,
      fun m ↦ match m with
      | 0 => (h 1 le_rfl).2.of_le (by norm_num) | m + 1 => (h (m + 1) (by omega)).2⟩
  intro m hm
  obtain ⟨ρm, hρm, -, hAm, hBCm, -⟩ := moser_ball_factorization hr hjet m
  have hX_cdm := contDiffOn_moserField (s := s) (T := T)
    (fun i ↦ (hAm i).mono Set.inter_subset_right)
    (fun d i ↦ (hBCm d i).mono Set.inter_subset_right)
    (fun t ht q hq ↦ hdet_ne_U' t ht q (hball_sub hq.1))
  obtain ⟨ψm, ψm', hψm1_cd, hψm'_cd, hψm_left, -, hψm0, -, hψm_orb⟩ :=
    TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn (r := m)
      (by exact_mod_cast hm) hT_open (Metric.isOpen_ball.inter Metric.isOpen_ball) hTI
      ⟨Metric.mem_ball_self hε', Metric.mem_ball_self hρm⟩ hX_cdm (fun t _ ↦ hX0 t)
  have hψ1_eq : ψ 1 =ᶠ[𝓝 0] ψm 1 := by
    filter_upwards [hψ_orb, hψm_orb] with q hq hqm
    exact ODE_solution_unique_of_mem_Icc_right (K := K) (v := moserField s r)
      (s := fun _ ↦ Metric.ball 0 ε') hK
      (fun t ht ↦ (hq t ht).2.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hq t ⟨ht.1, ht.2.le⟩).2.hasDerivWithinAt)
      (fun t ht ↦ (hq t ⟨ht.1, ht.2.le⟩).1)
      (fun t ht ↦ (hqm t ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hqm t ⟨ht.1, ht.2.le⟩).2.1.hasDerivWithinAt)
      (fun t ht ↦ (hqm t ⟨ht.1, ht.2.le⟩).1.1)
      (by simp [hψ0, hψm0]) (Set.right_mem_Icc.mpr zero_le_one)
  have hψ'_eq : ψ' =ᶠ[𝓝 0] ψm' := by
    have hpull := hψ'_cd1.continuous.continuousAt.tendsto.eventually (hψ'0 ▸ hψ1_eq)
    filter_upwards [hpull] with y hy
    calc ψ' y = ψm' (ψm 1 (ψ' y)) := (hψm_left (ψ' y)).symm
      _ = ψm' (ψ 1 (ψ' y)) := by rw [hy]
      _ = ψm' y := by rw [hψ_right y]
  exact ⟨hψm1_cd.contDiffAt.congr_of_eventuallyEq hψ1_eq,
    hψm'_cd.contDiffAt.congr_of_eventuallyEq hψ'_eq⟩

private lemma isREquivAt_d4Model_of_sub_zeroThreeJet {s : ℝ} (hs : s ^ 2 = 1) {g : ℝ² → ℝ}
    (hg : ContDiffAt ℝ ∞ g 0)
    (hjet : ∀ j < 4, iteratedFDeriv ℝ j (fun q ↦ g q - d4Model s q) 0 = 0) :
    IsREquivAt g (d4Model s) 0 0 := by
  let r : ℝ² → ℝ := fun q ↦ g q - d4Model s q
  have hr : ContDiffAt ℝ ∞ r 0 := hg.sub (contDiff_d4Model s).contDiffAt
  have hX0 : ∀ t, moserField s r t 0 = 0 := fun t ↦ by ext i; fin_cases i <;> simp [moserField]
  have hs_ne : 12 * s ^ 3 ≠ 0 := by
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
    positivity
  obtain ⟨ρ₁, hρ₁, hr_cd1, hA_cd1, hBC_cd1, hfact1⟩ := moser_ball_factorization hr hjet 1
  let T : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hT_open : IsOpen T := isOpen_Ioo
  have hTI : Set.Icc (0 : ℝ) 1 ⊆ T := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdet_cont : ContinuousOn (fun p : ℝ × ℝ² ↦ (moserMatrix s r p.1 p.2).det)
      (Set.univ ×ˢ Metric.ball (0 : ℝ²) ρ₁) :=
    (contDiffOn_matrix_det (contDiffOn_moserMatrix (s := s) (T := Set.univ) hBC_cd1)).continuousOn
  have hO_open : IsOpen
      {p : ℝ × ℝ² | p.2 ∈ Metric.ball 0 ρ₁ ∧ (moserMatrix s r p.1 p.2).det ≠ 0} := by
    rw [show {p : ℝ × ℝ² | p.2 ∈ Metric.ball 0 ρ₁ ∧ (moserMatrix s r p.1 p.2).det ≠ 0} =
        (Set.univ ×ˢ Metric.ball 0 ρ₁) ∩
          (fun p : ℝ × ℝ² ↦ (moserMatrix s r p.1 p.2).det) ⁻¹' {0}ᶜ by ext p; simp]
    exact hdet_cont.isOpen_inter_preimage
      (isOpen_univ.prod Metric.isOpen_ball) isOpen_compl_singleton
  obtain ⟨_, U', -, hU'_open, hIT', h0U', hsubO⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) (isCompact_singleton (x := (0 : ℝ²))) hO_open
    fun p hp ↦ by
      change p.2 ∈ Metric.ball 0 ρ₁ ∧ (moserMatrix s r p.1 p.2).det ≠ 0
      rw [Set.mem_singleton_iff.mp hp.2]
      exact ⟨Metric.mem_ball_self hρ₁, by rw [moserMatrix_det_zero]; exact hs_ne⟩
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU'_open 0 (h0U' rfl)
  let ε' := ε / 2
  have hε' : 0 < ε' := half_pos hε
  have hcb_sub : Metric.closedBall (0 : ℝ²) ε' ⊆ U' := fun q hq ↦
    hball_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖q‖ ≤ ε / 2 := by simpa [ε', Metric.mem_closedBall, dist_zero_right] using hq
      linarith)
  have hdet_ne_U' : ∀ t ∈ T, ∀ q ∈ U', (moserMatrix s r t q).det ≠ 0 := fun t ht q hq ↦
    (hsubO (Set.mk_mem_prod (hIT' ⟨ht.1.le, ht.2.le⟩) hq)).2
  have hU'_sub_ρ₁ : U' ⊆ Metric.ball 0 ρ₁ := fun q hq ↦
    (hsubO (Set.mk_mem_prod (hIT' (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 2)) hq)).1
  have hballε'_sub_U' : Metric.ball (0 : ℝ²) ε' ⊆ U' := Metric.ball_subset_closedBall.trans hcb_sub
  have hX_cd1_U' : ContDiffOn ℝ 1 (fun p : ℝ × ℝ² ↦ moserField s r p.1 p.2) (T ×ˢ U') :=
    contDiffOn_moserField (fun i ↦ (hA_cd1 i).mono hU'_sub_ρ₁)
      (fun d i ↦ (hBC_cd1 d i).mono hU'_sub_ρ₁) hdet_ne_U'
  obtain ⟨ψ, ψ', hψ1_cd1, hψ'_cd1, hψ_left, hψ_right, hψ0, hψ_fix, hψ_orb⟩ :=
    TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn (r := 1) le_rfl hT_open
      Metric.isOpen_ball hTI (Metric.mem_ball_self hε')
      (hX_cd1_U'.mono (Set.prod_mono Subset.rfl hballε'_sub_U')) (fun t _ ↦ hX0 t)
  have hψ'0 : ψ' 0 = 0 := by
    calc ψ' 0 = ψ' (ψ 1 0) := by rw [hψ_fix 0 (fun t _ ↦ hX0 t) 1]
      _ = 0 := hψ_left 0
  obtain ⟨K, hK⟩ := moser_lipschitz_on_ball hT_open hU'_open hTI hcb_sub hX_cd1_U'
  have hψ_inf := moser_flow_contDiffAt_infty hr hjet hT_open hTI hε' hballε'_sub_U'
    hdet_ne_U' hX0 hK hψ'_cd1 hψ_right hψ0 hψ'0
    (hψ_orb.mono fun q hq t ht ↦ ⟨(hq t ht).1, (hq t ht).2.1⟩)
  have hcomp_eq : ∀ᶠ q in 𝓝 (0 : ℝ²), g (ψ 1 q) = d4Model s q := by
    filter_upwards [hψ_orb] with q hq
    let Φ : ℝ → ℝ := fun τ ↦ d4Model s (ψ τ q) + τ * r (ψ τ q)
    have hΦ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ 0 τ := fun τ hτ ↦ by
      have hψτ := (hq τ hτ).2.1; have hqτ := (hq τ hτ).1
      have hqρ := hU'_sub_ρ₁ (hballε'_sub_U' hqτ)
      have hDr := (hr_cd1.differentiableOn (by norm_num) (ψ τ q) hqρ).differentiableAt
        (Metric.isOpen_ball.mem_nhds hqρ)
      have hd1 :=
        ((contDiff_d4Model s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ hψτ
      have hd3 := (hasDerivAt_id τ).mul (hDr.hasFDerivAt.comp_hasDerivAt τ hψτ)
      have hsum : HasDerivAt Φ
          (fderiv ℝ (d4Model s) (ψ τ q) (moserField s r τ (ψ τ q)) +
            (1 * r (ψ τ q) + τ * fderiv ℝ r (ψ τ q) (moserField s r τ (ψ τ q)))) τ :=
        hd1.add hd3
      have h0 : fderiv ℝ (d4Model s) (ψ τ q) (moserField s r τ (ψ τ q)) +
          (1 * r (ψ τ q) + τ * fderiv ℝ r (ψ τ q) (moserField s r τ (ψ τ q))) = 0 := by
        linarith [moser_cancel (hdet_ne_U' τ (hTI hτ) (ψ τ q) (hballε'_sub_U' hqτ))
          (hfact1 (ψ τ q) hqρ).1 ((hfact1 (ψ τ q) hqρ).2 0) ((hfact1 (ψ τ q) hqρ).2 1)]
      exact h0 ▸ hsum
    have hconst : Φ 1 = Φ 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hΦ_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ by
          rw [(hΦ_deriv τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc zero_lt_one τ hτ)]; simp)
        (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
    simpa [Φ, hψ0, r] using hconst
  refine isREquivAt_of_homeomorph hψ'_cd1.continuous hψ1_cd1.continuous hψ_right hψ_left
    hψ'0 hψ_inf.2 hψ_inf.1 ?_
  have hpull := hψ'_cd1.continuous.continuousAt.tendsto.eventually (hψ'0 ▸ hcomp_eq)
  filter_upwards [hpull] with y hy
  rwa [hψ_right y] at hy

/-- **Moser $3$-determinacy for $D_4^+$**: any `C^∞` germ `g` at `0` whose $3$-jet agrees with
`d4PlusModel` is locally right-equivalent to `d4PlusModel` at `0`. -/
theorem isREquivAt_d4PlusModel_of_sub_zeroThreeJet {g : ℝ² → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hjet : ∀ j < 4, iteratedFDeriv ℝ j (fun q ↦ g q - d4PlusModel q) 0 = 0) :
    IsREquivAt g d4PlusModel 0 0 := by
  rw [← d4Model_one] at hjet ⊢
  exact isREquivAt_d4Model_of_sub_zeroThreeJet (s := 1) (by norm_num) hg hjet

/-- **Moser $3$-determinacy for $D_4^-$**: any `C^∞` germ `g` at `0` whose $3$-jet agrees with
`d4MinusModel` is locally right-equivalent to `d4MinusModel` at `0`. -/
theorem isREquivAt_d4MinusModel_of_sub_zeroThreeJet {g : ℝ² → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hjet : ∀ j < 4, iteratedFDeriv ℝ j (fun q ↦ g q - d4MinusModel q) 0 = 0) :
    IsREquivAt g d4MinusModel 0 0 := by
  rw [← d4Model_neg_one] at hjet ⊢
  exact isREquivAt_d4Model_of_sub_zeroThreeJet (s := -1) (by norm_num) hg hjet

/-! ### 6. Main $D_4^\pm$ recognition theorems and witnesses -/

private lemma isREquivAt_d4Model_iff {s : ℝ} (hs : s ^ 2 = 1) {g : ℝ² → ℝ} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) :
    IsREquivAt g (d4Model s) p 0 ↔ HasZeroTwoJetAt g p ∧ 0 < s * cubicDiscriminantAt g p := by
  have hd4_cd : ContDiffAt ℝ 3 (d4Model s) 0 := (contDiff_d4Model s).contDiffAt.of_le (by simp)
  have hd4_2 : HasZeroTwoJetAt (d4Model s) 0 :=
    d4Model_eq_binaryCubic s ▸ hasZeroTwoJetAt_binaryCubic 6 0 (2 * s) 0
  constructor
  · intro h
    refine ⟨h.hasZeroTwoJetAt hd4_cd hd4_2, ?_⟩
    obtain ⟨c, hc, hscale⟩ := h.cubicDiscriminantAt_eq_mul_pow_six hd4_cd hd4_2
    rw [hscale, cubicDiscriminantAt_d4Model_zero]
    have hcsq : 0 < c ^ 6 := by
      rw [show c ^ 6 = (c ^ 3) ^ 2 by ring]; exact sq_pos_of_ne_zero (pow_ne_zero 3 hc)
    have hs4 : s * (192 * s ^ 3) = 192 := by
      rw [show s * (192 * s ^ 3) = 192 * (s ^ 2) ^ 2 by ring, hs]; norm_num
    nlinarith
  · rintro ⟨h2, hΔ⟩
    let g₀ : ℝ² → ℝ := fun q ↦ g (q + p)
    have htr : IsREquivAt g g₀ p 0 := isREquivAt_translate g p
    have hg₀ : ContDiffAt ℝ ∞ g₀ 0 :=
      (show ContDiffAt ℝ ∞ g (0 + p) by simpa using hg).comp 0 (contDiffAt_id.add contDiffAt_const)
    have h2₀ : HasZeroTwoJetAt g₀ 0 := htr.symm.hasZeroTwoJetAt (hg.of_le (by simp)) h2
    have hΔ₀ : 0 < s * cubicDiscriminantAt g₀ 0 := by
      obtain ⟨c, hc, hscale⟩ := htr.symm.cubicDiscriminantAt_eq_mul_pow_six (hg.of_le (by simp)) h2
      rw [hscale, show s * (c ^ 6 * cubicDiscriminantAt g p) = c ^ 6 * (s * cubicDiscriminantAt g p)
        by ring]
      have hcsq : 0 < c ^ 6 := by
        rw [show c ^ 6 = (c ^ 3) ^ 2 by ring]; exact sq_pos_of_ne_zero (pow_ne_zero 3 hc)
      exact mul_pos hcsq hΔ
    let a := thirdDerivCoeff g₀ 0 0 0 0; let b := thirdDerivCoeff g₀ 0 0 0 1
    let c := thirdDerivCoeff g₀ 0 0 1 1; let d := thirdDerivCoeff g₀ 0 1 1 1
    obtain ⟨L, hL⟩ :=
      exists_linearEquiv_binaryCubic_eq_d4Model (a := a) (b := b) (c := c) (d := d) hΔ₀
    let g₁ : ℝ² → ℝ := fun q ↦ g₀ (L q)
    have hlin : IsREquivAt g₀ g₁ 0 0 :=
      isREquivAt_of_linearEquiv L.symm (map_zero L.symm) (Eventually.of_forall fun q ↦ by simp [g₁])
    have hg₁ : ContDiffAt ℝ ∞ g₁ 0 :=
      (show ContDiffAt ℝ ∞ g₀ (L 0) by simpa using hg₀).comp 0 L.contDiff.contDiffAt
    have hjet : ∀ j < 4, iteratedFDeriv ℝ j (fun q ↦ g₁ q - d4Model s q) 0 = 0 := by
      have h2₁ : HasZeroTwoJetAt g₁ 0 := hlin.symm.hasZeroTwoJetAt (hg₀.of_le (by simp)) h2₀
      have hPcd : ContDiffAt ℝ 3 (binaryCubic a b c d) 0 :=
        (contDiff_binaryCubic a b c d).contDiffAt.of_le (by simp)
      have h3P_eq : iteratedFDeriv ℝ 3 (binaryCubic a b c d) 0 = iteratedFDeriv ℝ 3 g₀ 0 := by
        ext v
        rw [show v = ![v 0, v 1, v 2] by ext i; fin_cases i <;> rfl,
          symmetric_trilinear_expand (iteratedFDeriv ℝ 3 (binaryCubic a b c d) 0)
            (iteratedFDeriv_three_swap_fst_snd hPcd) (iteratedFDeriv_three_swap_snd_thd hPcd),
          symmetric_trilinear_expand (iteratedFDeriv ℝ 3 g₀ 0)
            (iteratedFDeriv_three_swap_fst_snd (hg₀.of_le (by simp)))
            (iteratedFDeriv_three_swap_snd_thd (hg₀.of_le (by simp)))]
        have hc (i j k : Fin 2) := thirdDerivCoeff_binaryCubic a b c d i j k
        simp only [thirdDerivCoeff_def] at hc
        rw [hc 0 0 0, hc 0 0 1, hc 0 1 1, hc 1 1 1]; simp [a, b, c, d, thirdDerivCoeff_def]
      have h3_eq : iteratedFDeriv ℝ 3 g₁ 0 = iteratedFDeriv ℝ 3 (d4Model s) 0 := by
        have hd4_eq : d4Model s = binaryCubic a b c d ∘ L := funext fun q ↦ (hL q).symm
        change iteratedFDeriv ℝ 3 (g₀ ∘ L) 0 = iteratedFDeriv ℝ 3 (d4Model s) 0
        rw [hd4_eq, L.iteratedFDeriv_comp_right, L.iteratedFDeriv_comp_right, map_zero, h3P_eq]
      intro j hj
      rw [fun_iteratedFDeriv_sub_apply (hg₁.of_le (by simp))
        ((contDiff_d4Model s).contDiffAt.of_le (by simp))]
      match j with
      | 0 | 1 | 2 =>
        rw [(hasZeroTwoJetAt_iff_iteratedFDeriv g₁ 0).mp h2₁ _ (by omega),
          (hasZeroTwoJetAt_iff_iteratedFDeriv (d4Model s) 0).mp hd4_2 _ (by omega), sub_self]
      | 3 => rw [h3_eq, sub_self]
    exact htr.trans (hlin.trans (isREquivAt_d4Model_of_sub_zeroThreeJet hs hg₁ hjet))

/-- **Exact $D_4^+$ recognition theorem (Saji / Fukui–Hasegawa)**: a smooth germ `g : (ℝ², p) → ℝ`
has a $D_4^+$ singularity at `p` iff its $2$-jet vanishes at `p` and `0 < cubicDiscriminantAt g p`.
-/
theorem isD4PlusAt_iff {g : ℝ² → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ ∞ g p) :
    IsD4PlusAt g p ↔ HasZeroTwoJetAt g p ∧ 0 < cubicDiscriminantAt g p := by
  rw [isD4PlusAt_def, ← d4Model_one, isREquivAt_d4Model_iff (s := 1) (by norm_num) hg]; simp

/-- **Exact $D_4^-$ recognition theorem (Saji / Fukui–Hasegawa)**: a smooth germ `g : (ℝ², p) → ℝ`
has a $D_4^-$ singularity at `p` iff its $2$-jet vanishes at `p` and `cubicDiscriminantAt g p < 0`.
-/
theorem isD4MinusAt_iff {g : ℝ² → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ ∞ g p) :
    IsD4MinusAt g p ↔ HasZeroTwoJetAt g p ∧ cubicDiscriminantAt g p < 0 := by
  rw [isD4MinusAt_def, ← d4Model_neg_one, isREquivAt_d4Model_iff (s := -1) (by norm_num) hg]
  constructor <;> rintro ⟨h2, hΔ⟩ <;> exact ⟨h2, by linarith⟩

/-- **Exact $D_4$ recognition theorem**: a smooth germ `g : (ℝ², p) → ℝ` has a $D_4$ singularity at
`p` iff its $2$-jet vanishes at `p` and `cubicDiscriminantAt g p ≠ 0`. -/
theorem isD4At_iff {g : ℝ² → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ ∞ g p) :
    IsD4At g p ↔ HasZeroTwoJetAt g p ∧ cubicDiscriminantAt g p ≠ 0 := by
  rw [isD4At_def, isD4PlusAt_iff hg, isD4MinusAt_iff hg]
  constructor
  · rintro (⟨h2, hpos⟩ | ⟨h2, hneg⟩)
    · exact ⟨h2, hpos.ne'⟩
    · exact ⟨h2, hneg.ne⟩
  · rintro ⟨h2, hne⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inr ⟨h2, hneg⟩
    · exact Or.inl ⟨h2, hpos⟩

/-- Non-vacuity witness: `d4PlusModel` has a $D_4^+$ singularity at `0`. -/
theorem isD4PlusAt_d4PlusModel_zero : IsD4PlusAt d4PlusModel 0 := IsREquivAt.refl d4PlusModel 0

/-- Non-vacuity witness: `d4MinusModel` has a $D_4^-$ singularity at `0`. -/
theorem isD4MinusAt_d4MinusModel_zero : IsD4MinusAt d4MinusModel 0 := IsREquivAt.refl d4MinusModel 0

/-- Separation witness: `d4MinusModel` does not have a $D_4^+$ singularity at `0`. -/
theorem not_isD4PlusAt_d4MinusModel_zero : ¬ IsD4PlusAt d4MinusModel 0 := by
  rw [isD4PlusAt_iff contDiff_d4MinusModel.contDiffAt, cubicDiscriminant_d4MinusModel_zero]
  norm_num

/-- Separation witness: `d4PlusModel` does not have a $D_4^-$ singularity at `0`. -/
theorem not_isD4MinusAt_d4PlusModel_zero : ¬ IsD4MinusAt d4PlusModel 0 := by
  rw [isD4MinusAt_iff contDiff_d4PlusModel.contDiffAt, cubicDiscriminant_d4PlusModel_zero]
  norm_num

/-- Degenerate non-example: `(u, v) ↦ u^3` does not have a $D_4$ singularity at `0`. -/
theorem not_isD4At_cube_zero : ¬ IsD4At (fun q : ℝ² ↦ q 0 ^ 3) 0 := by
  have hcd : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ q 0 ^ 3) 0 := ((contDiff_coord 0).pow 3).contDiffAt
  rw [isD4At_iff hcd]
  rintro ⟨-, hne⟩
  apply hne
  have heq : (fun q : ℝ² ↦ q 0 ^ 3) = binaryCubic 6 0 0 0 := by ext q; simp [binaryCubic]
  rw [cubicDiscriminantAt_def, heq, cubicDiscriminant_def]
  simp only [thirdDerivCoeff_binaryCubic]; simp

end WaveFront
