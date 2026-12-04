module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.SetTheory.Ordinal.Topology

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Locally Unital $C^*$-Algebras and Local Units

This module develops local units and locally unital $C^*$-algebras. A *local unit* for an element
$a$ in a $*$-magma is a self-adjoint element $h$ satisfying $a h = h a = a$, and a $*$-magma is
*locally unital* if every element admits a local unit.

We establish algebraic closure and $*$-isomorphism invariance for local units, positive contractive
normalization via continuous functional calculus in the minimal unitization, order heredity for
positive elements, the quadratic cancellation laws $h (a a^*) = a a^* \implies h a = a$ and
$(a^* a) h = a^* a \implies a h = a$, the existence of a common positive contractive local unit for
every countable family of elements in a locally unital $C^*$-algebra, and concrete nontrivial
non-unital witnesses separating locally unital from non-locally-unital $C^*$-algebras
($C_0([0, \omega_1), \mathbb{C})$ versus $C_0(\mathbb{N}, \mathbb{C})$, where any `C₀(X, ℂ)`
acquires `[PartialOrder]` and `[StarOrderedRing]` canonically via `CStarAlgebra.spectralOrder` and
`CStarAlgebra.spectralOrderedRing`).

## Main declarations

- `CStarAlgebra.IsLocalUnit`, `CStarAlgebra.isLocalUnit_def`, `CStarAlgebra.isLocalUnit_iff`,
  `CStarAlgebra.IsLocalUnit.isSelfAdjoint`, `CStarAlgebra.IsLocalUnit.mul_right`,
  `CStarAlgebra.IsLocalUnit.mul_left`, `CStarAlgebra.IsLocalUnit.star`,
  `CStarAlgebra.IsLocalUnit.smul`, `CStarAlgebra.IsLocalUnit.add`,
  `CStarAlgebra.IsLocalUnit.zero`, `CStarAlgebra.IsLocalUnit.map`,
  `CStarAlgebra.IsLocalUnit.map_equiv`: local units and their algebraic closure and functoriality.
- `CStarAlgebra.IsLocallyUnital`, `CStarAlgebra.isLocallyUnital_def`,
  `CStarAlgebra.isLocallyUnital_iff`, `CStarAlgebra.isLocallyUnital_of_unital`,
  `StarAlgEquiv.isLocallyUnital_iff`: locally unital $*$-algebras, unital realization, and
  $*$-isomorphism invariance.
- `CStarAlgebra.IsLocalUnit.exists_nonneg_le_one`, `CStarAlgebra.IsLocalUnit.of_le_of_nonneg`:
  positive contractive normalization and order heredity for local units in a $C^*$-algebra.
- `CStarAlgebra.mul_eq_self_of_mul_self_star`, `CStarAlgebra.eq_mul_of_star_mul_self_mul`:
  quadratic cancellation criteria for left and right local units.
- `CStarAlgebra.IsLocallyUnital.exists_common_localUnit`,
  `CStarAlgebra.IsLocallyUnital.exists_common_localUnit_nonneg_le_one`,
  `CStarAlgebra.IsLocallyUnital.exists_common_localUnit_of_countable`: common (positive contractive)
  local units for countable sequences and countable subsets.
- `CStarAlgebra.nontrivial_zeroAtInfty_Iio_omegaOne`,
  `CStarAlgebra.isLocallyUnital_zeroAtInfty_Iio_omegaOne`,
  `CStarAlgebra.not_exists_unit_zeroAtInfty_Iio_omegaOne`,
  `CStarAlgebra.nontrivial_zeroAtInfty_nat`,
  `CStarAlgebra.not_isLocallyUnital_zeroAtInfty_nat`: concrete nontrivial non-unital witnesses.
-/

@[expose] public section

open Filter Set Topology Unitization
open scoped CStarAlgebra ComplexOrder ZeroAtInfty

namespace CStarAlgebra

/-! ### Local Units and Locally Unital Algebras -/

section Basic

variable {A : Type*} [Mul A] [Star A]

/-- A self-adjoint element $h$ in a $*$-magma $A$ is a *local unit* for $a \in A$ if
$a h = a$ and $h a = a$. -/
def IsLocalUnit (h a : A) : Prop :=
  IsSelfAdjoint h ∧ a * h = a ∧ h * a = a

/-- Definitional unfolding of `CStarAlgebra.IsLocalUnit`. -/
theorem isLocalUnit_def {h a : A} :
    IsLocalUnit h a ↔ IsSelfAdjoint h ∧ a * h = a ∧ h * a = a := Iff.rfl

/-- Characterization of `CStarAlgebra.IsLocalUnit`. -/
@[simp, grind =]
theorem isLocalUnit_iff {h a : A} :
    IsLocalUnit h a ↔ IsSelfAdjoint h ∧ a * h = a ∧ h * a = a := Iff.rfl

/-- Every local unit is self-adjoint. -/
theorem IsLocalUnit.isSelfAdjoint {h a : A} (ha : IsLocalUnit h a) : IsSelfAdjoint h :=
  ha.1

/-- Right identity law $a h = a$ for a local unit $h$ of $a$. -/
theorem IsLocalUnit.mul_right {h a : A} (ha : IsLocalUnit h a) : a * h = a :=
  ha.2.1

/-- Left identity law $h a = a$ for a local unit $h$ of $a$. -/
theorem IsLocalUnit.mul_left {h a : A} (ha : IsLocalUnit h a) : h * a = a :=
  ha.2.2

end Basic

section LocallyUnitalBasic

/-- A $*$-magma $A$ is *locally unital* if every element $a \in A$ admits a local unit $h \in A$. -/
def IsLocallyUnital (A : Type*) [Mul A] [Star A] : Prop :=
  ∀ a : A, ∃ h : A, IsLocalUnit h a

/-- Definitional unfolding of `CStarAlgebra.IsLocallyUnital`. -/
theorem isLocallyUnital_def {A : Type*} [Mul A] [Star A] :
    IsLocallyUnital A ↔ ∀ a : A, ∃ h : A, IsLocalUnit h a := Iff.rfl

/-- Characterization of `CStarAlgebra.IsLocallyUnital`. -/
@[simp, grind =]
theorem isLocallyUnital_iff {A : Type*} [Mul A] [Star A] :
    IsLocallyUnital A ↔ ∀ a : A, ∃ h : A, IsLocalUnit h a := Iff.rfl

end LocallyUnitalBasic

section AlgebraicClosure

/-- If $h$ is a local unit for $a$ in a $*$-magma with antimultiplicative star, then $h$ is also a
local unit for $a^*$. -/
theorem IsLocalUnit.star {A : Type*} [Mul A] [StarMul A]
    {h a : A} (ha : IsLocalUnit h a) : IsLocalUnit h (Star.star a) :=
  ⟨ha.1, by rw [← ha.1.star_eq, ← star_mul h a, ha.2.2],
    by rw [← ha.1.star_eq, ← star_mul a h, ha.2.1]⟩

/-- Local units are preserved under scalar multiplication on the target element. -/
theorem IsLocalUnit.smul {R A : Type*} [Mul A] [Star A] [SMul R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {h a : A} (ha : IsLocalUnit h a) (r : R) :
    IsLocalUnit h (r • a) :=
  ⟨ha.1, by rw [smul_mul_assoc, ha.2.1], by rw [mul_smul_comm, ha.2.2]⟩

/-- A common local unit for $a$ and $b$ is a local unit for $a + b$. -/
theorem IsLocalUnit.add {A : Type*} [NonUnitalNonAssocSemiring A] [Star A]
    {h a b : A} (ha : IsLocalUnit h a) (hb : IsLocalUnit h b) :
    IsLocalUnit h (a + b) :=
  ⟨ha.1, by rw [add_mul, ha.2.1, hb.2.1], by rw [mul_add, ha.2.2, hb.2.2]⟩

/-- Every self-adjoint element is a local unit for $0$. -/
theorem IsLocalUnit.zero {A : Type*} [MulZeroClass A] [Star A]
    {h : A} (hh : IsSelfAdjoint h) : IsLocalUnit h 0 :=
  ⟨hh, zero_mul h, mul_zero h⟩

/-- Non-unital $*$-algebra homomorphisms preserve local units. -/
theorem IsLocalUnit.map {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Star A] [Star B] [DistribMulAction R A] [DistribMulAction R B]
    (φ : A →⋆ₙₐ[R] B) {h a : A} (ha : IsLocalUnit h a) :
    IsLocalUnit (φ h) (φ a) :=
  ⟨ha.1.map φ, by rw [← map_mul, ha.2.1], by rw [← map_mul, ha.2.2]⟩

/-- $*$-algebra equivalences preserve local units. -/
theorem IsLocalUnit.map_equiv {R A B : Type*} [Add A] [Add B] [Mul A] [Mul B]
    [SMul R A] [SMul R B] [Star A] [Star B] (e : A ≃⋆ₐ[R] B) {h a : A} (ha : IsLocalUnit h a) :
    IsLocalUnit (e h) (e a) :=
  ⟨ha.1.map e, by rw [← map_mul, ha.2.1], by rw [← map_mul, ha.2.2]⟩

/-- Every unital $*$-monoid is locally unital, with `1` serving as a local unit for every
element. -/
theorem isLocallyUnital_of_unital (A : Type*) [Monoid A] [StarMul A] :
    IsLocallyUnital A :=
  fun a ↦ ⟨1, IsSelfAdjoint.one A, mul_one a, one_mul a⟩

end AlgebraicClosure

end CStarAlgebra

namespace StarAlgEquiv

/-- Being locally unital is invariant under $*$-algebra equivalence. -/
theorem isLocallyUnital_iff {R A B : Type*} [Add A] [Add B] [Mul A] [Mul B]
    [SMul R A] [SMul R B] [Star A] [Star B] (e : A ≃⋆ₐ[R] B) :
    CStarAlgebra.IsLocallyUnital A ↔ CStarAlgebra.IsLocallyUnital B :=
  ⟨fun hA b ↦ let ⟨h, hh⟩ := hA (e.symm b); ⟨e h, by simpa using hh.map_equiv e⟩,
   fun hB a ↦ let ⟨h, hh⟩ := hB (e a); ⟨e.symm h, by simpa using hh.map_equiv e.symm⟩⟩

end StarAlgEquiv

namespace CStarAlgebra

/-! ### Positive Contractive Normalization and Order Heredity -/

section NormalizationAndHeredity

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private noncomputable def localUnitClamp (t : ℝ) : ℝ := min 1 (max 0 (2 * t))

private lemma continuous_localUnitClamp : Continuous localUnitClamp := by
  unfold localUnitClamp; fun_prop

private lemma localUnitClamp_zero : localUnitClamp 0 = 0 := by simp [localUnitClamp]

private lemma localUnitClamp_nonneg (t : ℝ) : 0 ≤ localUnitClamp t := by simp [localUnitClamp]

private lemma localUnitClamp_le_one (t : ℝ) : localUnitClamp t ≤ 1 := by simp [localUnitClamp]

private lemma localUnitClamp_eq_one {t : ℝ} (ht : (1 : ℝ) / 2 ≤ t) : localUnitClamp t = 1 := by
  unfold localUnitClamp
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private noncomputable def localUnitQuot (t : ℝ) : ℝ :=
  (1 - localUnitClamp t) / (1 - min t ((1 : ℝ) / 2))

private lemma continuous_localUnitQuot : Continuous localUnitQuot := by
  unfold localUnitQuot
  refine (continuous_const.sub continuous_localUnitClamp).div
    (continuous_const.sub (continuous_id.min continuous_const)) fun t ↦ ?_
  linarith [min_le_right t ((1 : ℝ) / 2)]

private lemma one_sub_localUnitClamp_eq (t : ℝ) :
    1 - localUnitClamp t = localUnitQuot t * (1 - t) := by
  unfold localUnitQuot
  by_cases ht : t ≤ (1 : ℝ) / 2
  · rw [min_eq_left ht]; exact (div_mul_cancel₀ _ (by linarith)).symm
  · push Not at ht; rw [localUnitClamp_eq_one ht.le]; ring

/-- Every element admitting a local unit in a complex $C^*$-algebra admits a positive contractive
local unit $h'$ satisfying $0 \le h'$, $\|h'\| \le 1$, and $h' \le 1$ in the minimal unitization
$A^{+1}$. -/
theorem IsLocalUnit.exists_nonneg_le_one {h a : A} (ha : IsLocalUnit h a) :
    ∃ h' : A, IsLocalUnit h' a ∧ 0 ≤ h' ∧ ‖h'‖ ≤ 1 ∧ (h' : A⁺¹) ≤ 1 := by
  let h' : A := cfcₙ localUnitClamp h
  have hsa_u : IsSelfAdjoint (h : A⁺¹) := ha.1.inr ℂ
  have h_coe : (h' : A⁺¹) = cfc localUnitClamp (h : A⁺¹) :=
    Unitization.real_cfcₙ_eq_cfc_inr h localUnitClamp localUnitClamp_zero
  have h_nonneg : 0 ≤ h' := cfcₙ_nonneg fun t _ ↦ localUnitClamp_nonneg t
  have h_le_one_u : (h' : A⁺¹) ≤ 1 := by
    rw [h_coe, ← cfc_one ℝ (h : A⁺¹)]
    exact cfc_mono (fun t _ ↦ localUnitClamp_le_one t)
      continuous_localUnitClamp.continuousOn continuous_const.continuousOn
  have h_norm : ‖h'‖ ≤ 1 := by
    rw [← Unitization.norm_inr (𝕜 := ℂ) h']
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg h_le_one_u h_nonneg.inr).trans
      (norm_one (α := A⁺¹)).le
  let q : A⁺¹ := cfc localUnitQuot (h : A⁺¹)
  have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) (h : A⁺¹) = 1 := cfc_one ℝ (h : A⁺¹)
  have h_sub_id : cfc (fun t : ℝ ↦ 1 - t) (h : A⁺¹) = (1 : A⁺¹) - (h : A⁺¹) := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) (h : A⁺¹)
      continuous_const.continuousOn continuous_id.continuousOn, h1, cfc_id' ℝ (h : A⁺¹)]
  have h_sub_clamp : (1 : A⁺¹) - (h' : A⁺¹) =
      cfc (fun t : ℝ ↦ 1 - localUnitClamp t) (h : A⁺¹) := by
    rw [← h1, h_coe, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) localUnitClamp (h : A⁺¹)
      continuous_const.continuousOn continuous_localUnitClamp.continuousOn]
  have h_one_sub : (1 : A⁺¹) - (h' : A⁺¹) = q * ((1 : A⁺¹) - (h : A⁺¹)) := by
    rw [h_sub_clamp, show (fun t : ℝ ↦ 1 - localUnitClamp t) =
      fun t : ℝ ↦ localUnitQuot t * (1 - t) from funext one_sub_localUnitClamp_eq,
      cfc_mul localUnitQuot (fun t : ℝ ↦ 1 - t) (h : A⁺¹)
        continuous_localUnitQuot.continuousOn (continuous_const.sub continuous_id).continuousOn,
      h_sub_id]
  have h_one_sub_comm : (1 : A⁺¹) - (h' : A⁺¹) = ((1 : A⁺¹) - (h : A⁺¹)) * q := by
    rw [h_sub_clamp, show (fun t : ℝ ↦ 1 - localUnitClamp t) =
      fun t : ℝ ↦ (1 - t) * localUnitQuot t from
        funext (fun t ↦ (one_sub_localUnitClamp_eq t).trans (mul_comm _ _)),
      cfc_mul (fun t : ℝ ↦ 1 - t) localUnitQuot (h : A⁺¹)
        (continuous_const.sub continuous_id).continuousOn continuous_localUnitQuot.continuousOn,
      h_sub_id]
  have h_mul_left : h' * a = a := by
    apply Unitization.inr_injective (R := ℂ)
    have h_zero : ((1 : A⁺¹) - (h : A⁺¹)) * (a : A⁺¹) = 0 := by
      rw [sub_mul, one_mul, ← Unitization.inr_mul, ha.2.2, sub_self]
    have h_zero' : ((1 : A⁺¹) - (h' : A⁺¹)) * (a : A⁺¹) = 0 := by
      rw [h_one_sub, mul_assoc, h_zero, mul_zero]
    rwa [sub_mul, one_mul, ← Unitization.inr_mul, sub_eq_zero, eq_comm] at h_zero'
  have h_mul_right : a * h' = a := by
    apply Unitization.inr_injective (R := ℂ)
    have h_zero : (a : A⁺¹) * ((1 : A⁺¹) - (h : A⁺¹)) = 0 := by
      rw [mul_sub, mul_one, ← Unitization.inr_mul, ha.2.1, sub_self]
    have h_zero' : (a : A⁺¹) * ((1 : A⁺¹) - (h' : A⁺¹)) = 0 := by
      rw [h_one_sub_comm, ← mul_assoc, h_zero, zero_mul]
    rwa [mul_sub, mul_one, ← Unitization.inr_mul, sub_eq_zero, eq_comm] at h_zero'
  exact ⟨h', ⟨h_nonneg.isSelfAdjoint, h_mul_right, h_mul_left⟩, h_nonneg, h_norm, h_le_one_u⟩

/-- Order heredity for local units: if $0 \le b \le a$ in a complex $C^*$-algebra and $h$ is a
local unit for $a$, then $h$ is also a local unit for $b$. -/
theorem IsLocalUnit.of_le_of_nonneg {h a b : A} (hb0 : 0 ≤ b) (hba : b ≤ a)
    (ha : IsLocalUnit h a) : IsLocalUnit h b := by
  let u : A⁺¹ := (1 : A⁺¹) - (h : A⁺¹)
  have hu_sa : IsSelfAdjoint u := (IsSelfAdjoint.one A⁺¹).sub (ha.1.inr ℂ)
  have hu_a : u * (a : A⁺¹) * u = 0 := by
    have h1 : u * (a : A⁺¹) = 0 := by
      dsimp [u]; rw [sub_mul, one_mul, ← Unitization.inr_mul, ha.2.2, sub_self]
    rw [h1, zero_mul]
  have h_le : u * (b : A⁺¹) * u ≤ u * (a : A⁺¹) * u := by
    simpa only [hu_sa.star_eq] using
      star_left_conjugate_le_conjugate (Unitization.inr_mono hba) u
  have h_ge : (0 : A⁺¹) ≤ u * (b : A⁺¹) * u := by
    simpa only [hu_sa.star_eq, mul_zero, zero_mul] using
      star_left_conjugate_le_conjugate (Unitization.inr_nonneg b hb0) u
  have hu_b_u : u * (b : A⁺¹) * u = 0 := le_antisymm (hu_a ▸ h_le) h_ge
  let s : A⁺¹ := CFC.sqrt (b : A⁺¹)
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg (b : A⁺¹)).isSelfAdjoint
  have hs_mul : s * s = (b : A⁺¹) := CFC.sqrt_mul_sqrt_self (b : A⁺¹) (Unitization.inr_nonneg b hb0)
  have h_norm_sq : ‖u * s‖ * ‖u * s‖ = 0 := by
    have hmul : (u * s) * Star.star (u * s) = u * (b : A⁺¹) * u := by
      rw [star_mul, hs_sa.star_eq, hu_sa.star_eq, mul_assoc u s (s * u),
        ← mul_assoc s s u, hs_mul, ← mul_assoc u (b : A⁺¹) u]
    rw [← CStarRing.norm_self_mul_star (x := u * s), hmul, hu_b_u, norm_zero]
  have hu_s : u * s = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp h_norm_sq)
  have hu_b : u * (b : A⁺¹) = 0 := by rw [← hs_mul, ← mul_assoc, hu_s, zero_mul]
  have h_mul_left : h * b = b := by
    apply Unitization.inr_injective (R := ℂ)
    dsimp [u] at hu_b
    rwa [sub_mul, one_mul, ← Unitization.inr_mul, sub_eq_zero, eq_comm] at hu_b
  have h_mul_right : b * h = b := by
    calc
      b * h = Star.star b * Star.star h := by rw [hb0.isSelfAdjoint.star_eq, ha.1.star_eq]
      _ = Star.star (h * b) := (star_mul h b).symm
      _ = b := by rw [h_mul_left, hb0.isSelfAdjoint.star_eq]
  exact ⟨ha.1, h_mul_right, h_mul_left⟩

end NormalizationAndHeredity

/-! ### Quadratic Cancellation and Countable Common Local Units -/

section QuadraticCancellation

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- In any complex $C^*$-algebra, if $h (a a^*) = a a^*$, then $h a = a$. -/
theorem mul_eq_self_of_mul_self_star {h a : A} (hh : h * (a * star a) = a * star a) :
    h * a = a := by
  apply Unitization.inr_injective (R := ℂ)
  let u : A⁺¹ := (1 : A⁺¹) - (h : A⁺¹)
  have hu_aa : u * ((a : A⁺¹) * star (a : A⁺¹)) = 0 := by
    dsimp [u]
    rw [sub_mul, one_mul, ← Unitization.inr_star, ← Unitization.inr_mul, ← Unitization.inr_mul,
      hh, sub_self]
  have h_norm_sq : ‖u * (a : A⁺¹)‖ * ‖u * (a : A⁺¹)‖ = 0 := by
    have hmul : (u * (a : A⁺¹)) * star (u * (a : A⁺¹)) =
        (u * ((a : A⁺¹) * star (a : A⁺¹))) * star u := by
      rw [star_mul, mul_assoc u (a : A⁺¹) _, ← mul_assoc (a : A⁺¹) (star (a : A⁺¹)) (star u),
        ← mul_assoc u ((a : A⁺¹) * star (a : A⁺¹)) (star u)]
    rw [← CStarRing.norm_self_mul_star (x := u * (a : A⁺¹)), hmul, hu_aa, zero_mul, norm_zero]
  have hu_a : u * (a : A⁺¹) = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp h_norm_sq)
  dsimp [u] at hu_a
  rwa [sub_mul, one_mul, ← Unitization.inr_mul, sub_eq_zero, eq_comm] at hu_a

/-- In any complex $C^*$-algebra, if $(a^* a) h = a^* a$, then $a h = a$. -/
theorem eq_mul_of_star_mul_self_mul {h a : A} (hh : (star a * a) * h = star a * a) :
    a * h = a := by
  have hstar : star h * (star a * star (star a)) = star a * star (star a) := by
    simpa only [star_mul, star_star] using congrArg star hh
  have h_left : star h * star a = star a := mul_eq_self_of_mul_self_star hstar
  simpa only [star_mul, star_star] using congrArg star h_left

end QuadraticCancellation

section CountableCommonLocalUnit

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma common_localUnit_of_sequence_sum (a : ℕ → A) :
    ∃ s : A, ∀ h : A, IsLocalUnit h s → ∀ n : ℕ, IsLocalUnit h (a n) := by
  let c : ℕ → ℝ := fun n ↦ (‖a n‖ + 1)⁻¹
  let b : ℕ → A := fun n ↦ c n • a n
  have hc_pos : ∀ n, 0 < c n := fun n ↦ inv_pos.mpr (by positivity)
  have hb_norm : ∀ n, ‖b n‖ ≤ 1 := fun n ↦ by
    dsimp [b, c]
    rw [norm_smul, Real.norm_of_nonneg (hc_pos n).le, inv_mul_le_iff₀ (by positivity)]
    linarith
  let term : ℕ → A := fun n ↦ ((2 : ℝ) ^ n)⁻¹ • (star (b n) * b n + b n * star (b n))
  have hterm_nonneg : ∀ n, 0 ≤ term n := fun n ↦
    smul_nonneg (by positivity)
      (add_nonneg (star_mul_self_nonneg (b n)) (mul_star_self_nonneg (b n)))
  have hterm_summable : Summable term := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 * ((2 : ℝ)⁻¹) ^ n)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 2) fun n ↦ ?_
    dsimp [term]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← inv_pow]
    have h1 : ‖star (b n) * b n‖ ≤ 1 := by
      rw [CStarRing.norm_star_mul_self]; nlinarith [hb_norm n, norm_nonneg (b n)]
    have h2 : ‖b n * star (b n)‖ ≤ 1 := by
      rw [CStarRing.norm_self_mul_star]; nlinarith [hb_norm n, norm_nonneg (b n)]
    have h3 : ‖star (b n) * b n + b n * star (b n)‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith)
    calc
      ((2 : ℝ)⁻¹) ^ n * ‖star (b n) * b n + b n * star (b n)‖
          ≤ ((2 : ℝ)⁻¹) ^ n * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * ((2 : ℝ)⁻¹) ^ n := mul_comm _ _
  refine ⟨∑' n : ℕ, term n, fun h hs n ↦ ?_⟩
  have hterm_le : term n ≤ ∑' m : ℕ, term m := hterm_summable.le_tsum n fun m _ ↦ hterm_nonneg m
  have h_lu1 : IsLocalUnit h (((2 : ℝ) ^ n)⁻¹ • (star (b n) * b n)) :=
    hs.of_le_of_nonneg (smul_nonneg (by positivity) (star_mul_self_nonneg (b n)))
      ((smul_le_smul_of_nonneg_left
        (le_add_of_nonneg_right (mul_star_self_nonneg (b n))) (by positivity)).trans hterm_le)
  have h_lu2 : IsLocalUnit h (((2 : ℝ) ^ n)⁻¹ • (b n * star (b n))) :=
    hs.of_le_of_nonneg (smul_nonneg (by positivity) (mul_star_self_nonneg (b n)))
      ((smul_le_smul_of_nonneg_left
        (le_add_of_nonneg_left (star_mul_self_nonneg (b n))) (by positivity)).trans hterm_le)
  have h_unscale1 : IsLocalUnit h (star (b n) * b n) := by
    simpa only [smul_smul, mul_inv_cancel₀ (show (2 : ℝ) ^ n ≠ 0 by positivity), one_smul]
      using h_lu1.smul ((2 : ℝ) ^ n)
  have h_unscale2 : IsLocalUnit h (b n * star (b n)) := by
    simpa only [smul_smul, mul_inv_cancel₀ (show (2 : ℝ) ^ n ≠ 0 by positivity), one_smul]
      using h_lu2.smul ((2 : ℝ) ^ n)
  have hb_lu : IsLocalUnit h (b n) :=
    ⟨hs.1, eq_mul_of_star_mul_self_mul h_unscale1.2.1, mul_eq_self_of_mul_self_star h_unscale2.2.2⟩
  simpa only [b, c, smul_smul, mul_inv_cancel₀ (show ‖a n‖ + 1 ≠ 0 by positivity), one_smul]
    using hb_lu.smul (‖a n‖ + 1)

/-- In a locally unital complex $C^*$-algebra, every sequence $(a_n)_{n \in \mathbb{N}}$ admits a
common positive contractive local unit $h \in A$ with $0 \le h$, $\|h\| \le 1$, and $h \le 1$ in
$A^{+1}$. -/
theorem IsLocallyUnital.exists_common_localUnit_nonneg_le_one (hA : IsLocallyUnital A)
    (a : ℕ → A) :
    ∃ h : A, (∀ n : ℕ, IsLocalUnit h (a n)) ∧ 0 ≤ h ∧ ‖h‖ ≤ 1 ∧ (h : A⁺¹) ≤ 1 := by
  obtain ⟨s, hs⟩ := common_localUnit_of_sequence_sum a
  obtain ⟨h₀, hh₀⟩ := hA s
  obtain ⟨h, hh, h0, hnorm, hle1⟩ := hh₀.exists_nonneg_le_one
  exact ⟨h, hs h hh, h0, hnorm, hle1⟩

/-- In a locally unital complex $C^*$-algebra, every sequence $(a_n)_{n \in \mathbb{N}}$ admits a
common local unit $h \in A$. -/
theorem IsLocallyUnital.exists_common_localUnit (hA : IsLocallyUnital A) (a : ℕ → A) :
    ∃ h : A, ∀ n : ℕ, IsLocalUnit h (a n) :=
  let ⟨h, hh, _, _, _⟩ := hA.exists_common_localUnit_nonneg_le_one a; ⟨h, hh⟩

/-- In a locally unital complex $C^*$-algebra, every countable subset $S \subseteq A$ admits a
common positive contractive local unit. -/
theorem IsLocallyUnital.exists_common_localUnit_of_countable (hA : IsLocallyUnital A)
    {S : Set A} (hS : S.Countable) :
    ∃ h : A, (∀ x ∈ S, IsLocalUnit h x) ∧ 0 ≤ h ∧ ‖h‖ ≤ 1 ∧ (h : A⁺¹) ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ hx ↦ False.elim hx, le_rfl, by simp, by simp⟩
  · obtain ⟨f, hf⟩ := hS.exists_eq_range hne
    obtain ⟨h, hh, h0, hnorm, hle1⟩ := hA.exists_common_localUnit_nonneg_le_one f
    refine ⟨h, fun x hx ↦ ?_, h0, hnorm, hle1⟩
    rw [hf] at hx
    obtain ⟨n, rfl⟩ := hx
    exact hh n

end CountableCommonLocalUnit

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

universe u

private lemma omegaOne_isSuccLimit : Order.IsSuccLimit (Cardinal.aleph.{u} 1).ord :=
  Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma omegaOne_pos : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord :=
  omegaOne_isSuccLimit.bot_lt

private lemma isCompact_Iic_omegaOne (α : Set.Iio (Cardinal.aleph.{u} 1).ord) :
    IsCompact (Set.Iic α) := by
  have h_sub : (Subtype.val '' Set.Iic α : Set Ordinal.{u}) = Set.Icc (0 : Ordinal.{u}) α.1 := by
    ext x; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc, Subtype.exists]
    exact ⟨fun ⟨_, _, hyα, h⟩ ↦ ⟨bot_le, h ▸ hyα⟩, fun ⟨_, hxα⟩ ↦ ⟨x, hxα.trans_lt α.2, hxα, rfl⟩⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (h_sub ▸ isCompact_Icc)

private lemma isClopen_Iic_omegaOne (α : Set.Iio (Cardinal.aleph.{u} 1).ord) :
    IsClopen (Set.Iic α) := by
  refine ⟨isClosed_Iic.preimage continuous_subtype_val, ?_⟩
  have h_pre : Set.Iic α = Subtype.val ⁻¹' Set.Iio (Order.succ α.1) := by ext x; simp
  exact h_pre ▸ isOpen_Iio.preimage continuous_subtype_val

private noncomputable def indicatorIicOmegaOne (α : Set.Iio (Cardinal.aleph.{u} 1).ord) :
    C₀(Set.Iio (Cardinal.aleph.{u} 1).ord, ℂ) := by
  classical
  exact
    { toFun := fun x ↦ if x ≤ α then (1 : ℂ) else 0
      continuous_toFun := continuous_const.piecewise (s := Set.Iic α) (by
        rw [frontier_eq_closure_inter_closure, (isClopen_Iic_omegaOne α).isClosed.closure_eq,
          (isClopen_Iic_omegaOne α).isOpen.isClosed_compl.closure_eq, Set.inter_compl_self]
        intro _ hx; exact False.elim hx) continuous_const
      zero_at_infty' := tendsto_nhds.mpr fun s _ h0 ↦ by
        filter_upwards [(isCompact_Iic_omegaOne α).compl_mem_cocompact] with x hx
        have hnot : ¬ x ≤ α := hx; simp [hnot, h0] }

private lemma indicatorIicOmegaOne_apply (α x : Set.Iio (Cardinal.aleph.{u} 1).ord) :
    indicatorIicOmegaOne α x = if x ≤ α then (1 : ℂ) else 0 := by classical rfl

private lemma exists_bound_zero_of_zeroAtInfty_omegaOne
    (f : C₀(Set.Iio (Cardinal.aleph.{u} 1).ord, ℂ)) :
    ∃ α : Set.Iio (Cardinal.aleph.{u} 1).ord,
      ∀ x : Set.Iio (Cardinal.aleph.{u} 1).ord, α < x → f x = 0 := by
  have hbound_n : ∀ n : ℕ, ∃ β : Set.Iio (Cardinal.aleph.{u} 1).ord,
      ∀ x : Set.Iio (Cardinal.aleph.{u} 1).ord, β < x → ‖f x‖ < (n + 1 : ℝ)⁻¹ := fun n ↦ by
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hev : ∀ᶠ x in Filter.cocompact (Set.Iio (Cardinal.aleph.{u} 1).ord),
        ‖f x‖ < (n + 1 : ℝ)⁻¹ :=
      (Metric.tendsto_nhds.mp f.zero_at_infty') _ hpos |>.mono fun x hx ↦ by
        simpa [dist_zero_right] using hx
    obtain ⟨K, hK_comp, hK⟩ := Filter.mem_cocompact.mp hev
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨⟨0, omegaOne_pos⟩, fun x _ ↦ hK (Set.notMem_empty x)⟩
    · obtain ⟨_, ⟨β, _, rfl⟩, hm_max⟩ :=
        (hK_comp.image continuous_subtype_val).exists_isMaxOn (hKne.image _) continuousOn_id
      exact ⟨β, fun x hx ↦ hK fun hxK ↦ (not_le_of_gt hx) (hm_max ⟨x, hxK, rfl⟩)⟩
  choose β hβ using hbound_n
  have hsup_lt : (⨆ n : ℕ, (β n).1) < (Cardinal.aleph.{u} 1).ord := by
    refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun n ↦ (β n).2
    rw [← Ordinal.lift_cof, Cardinal.isRegular_aleph_one.cof_ord]; simp
  refine ⟨⟨⨆ n : ℕ, (β n).1, hsup_lt⟩, fun x hx ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  by_contra hpos; push Not at hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have hlt := hβ n x (lt_of_le_of_lt (Ordinal.le_iSup (fun m : ℕ ↦ (β m).1) n) hx)
  rw [one_div] at hn; linarith

/-- The commutative $C^*$-algebra $C_0([0, \omega_1), \mathbb{C})$ is nontrivial. -/
theorem nontrivial_zeroAtInfty_Iio_omegaOne :
    Nontrivial C₀(Set.Iio (Cardinal.aleph.{u} 1).ord, ℂ) := by
  let α₀ : Set.Iio (Cardinal.aleph.{u} 1).ord := ⟨0, omegaOne_pos⟩
  refine ⟨⟨indicatorIicOmegaOne α₀, 0, fun h ↦ ?_⟩⟩
  have heval := DFunLike.congr_fun h α₀; simp [indicatorIicOmegaOne_apply] at heval

/-- The commutative $C^*$-algebra $C_0([0, \omega_1), \mathbb{C})$ is locally unital. -/
theorem isLocallyUnital_zeroAtInfty_Iio_omegaOne :
    IsLocallyUnital C₀(Set.Iio (Cardinal.aleph.{u} 1).ord, ℂ) := by
  intro f
  obtain ⟨α, hα⟩ := exists_bound_zero_of_zeroAtInfty_omegaOne f
  refine ⟨indicatorIicOmegaOne α, ?_, ?_, ?_⟩
  · ext x; simp only [ZeroAtInftyContinuousMap.star_apply, indicatorIicOmegaOne_apply]
    split_ifs <;> simp
  · ext x; simp only [mul_apply, indicatorIicOmegaOne_apply]
    by_cases hx : x ≤ α
    · simp [hx]
    · simp [hx, hα x (lt_of_not_ge hx)]
  · ext x; simp only [mul_apply, indicatorIicOmegaOne_apply]
    by_cases hx : x ≤ α
    · simp [hx]
    · simp [hx, hα x (lt_of_not_ge hx)]

/-- The commutative $C^*$-algebra $C_0([0, \omega_1), \mathbb{C})$ is non-unital: no element acts
as a multiplicative identity on all of $C_0([0, \omega_1), \mathbb{C})$. -/
theorem not_exists_unit_zeroAtInfty_Iio_omegaOne :
    ¬ ∃ e : C₀(Set.Iio (Cardinal.aleph.{u} 1).ord, ℂ),
      ∀ f : C₀(Set.Iio (Cardinal.aleph.{u} 1).ord, ℂ), e * f = f ∧ f * e = f := by
  rintro ⟨e, he⟩
  obtain ⟨α, hα⟩ := exists_bound_zero_of_zeroAtInfty_omegaOne e
  let β : Set.Iio (Cardinal.aleph.{u} 1).ord :=
    ⟨Order.succ α.1, omegaOne_isSuccLimit.succ_lt α.2⟩
  have h1 := DFunLike.congr_fun (he (indicatorIicOmegaOne β)).1 β
  simp only [mul_apply, indicatorIicOmegaOne_apply, le_rfl, ↓reduceIte,
    mul_one, hα β (Order.lt_succ α.1)] at h1
  exact zero_ne_one h1

/-- The commutative non-unital $C^*$-algebra $C_0(\mathbb{N}, \mathbb{C})$ is nontrivial. -/
theorem nontrivial_zeroAtInfty_nat : Nontrivial C₀(ℕ, ℂ) := by
  let δ : C₀(ℕ, ℂ) :=
    { toFun := fun n ↦ if n = 0 then (1 : ℂ) else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite]
        refine tendsto_nhds.mpr fun s _ h0 ↦ ?_
        have hmem : ({(0 : ℕ)} : Set ℕ)ᶜ ∈ Filter.cofinite := Filter.mem_cofinite.mpr (by simp)
        filter_upwards [hmem] with n hn
        have hne : n ≠ 0 := hn; simp [hne, h0] }
  refine ⟨⟨δ, 0, fun h ↦ ?_⟩⟩
  have heval := DFunLike.congr_fun h 0; simp [δ] at heval

/-- The commutative non-unital $C^*$-algebra $C_0(\mathbb{N}, \mathbb{C})$ is not locally unital,
as witnessed by the strictly positive sequence $n \mapsto (n + 1)^{-1}$. -/
theorem not_isLocallyUnital_zeroAtInfty_nat : ¬ IsLocallyUnital C₀(ℕ, ℂ) := by
  intro hlu
  let f : C₀(ℕ, ℂ) :=
    { toFun := fun n ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        have hreal : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp hreal }
  obtain ⟨h, hh⟩ := hlu f
  have heq_one : ∀ n : ℕ, h n = 1 := fun n ↦ by
    have hmul := DFunLike.congr_fun hh.2.1 n; simp only [mul_apply] at hmul
    have hfn : f n ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    exact mul_left_cancel₀ hfn (by simpa [mul_one] using hmul)
  have hlim : Tendsto (fun n : ℕ ↦ h n) atTop (𝓝 0) := by
    have h0 := h.zero_at_infty'
    rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h0
  have hlim1 : Tendsto (fun n : ℕ ↦ h n) atTop (𝓝 (1 : ℂ)) := by
    simp only [heq_one]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

end Witnesses

end CStarAlgebra
