/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Field.CrossRatio
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.LoopAtInfinity

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Anharmonic Symmetries, Modular Invariants, and Abelianized Winding on the Thrice-Punctured Sphere

This module develops the symmetric-group action of $\mathfrak{S}_3$ (`Equiv.Perm (Fin 3)`) on the
thrice-punctured sphere $U = \mathbb{C} \setminus \{0, 1\}$ (`TauCeti.ThricePuncturedSphere`), its
cross-ratio equivariance and fixed-point classification into harmonic and equianharmonic loci, the
rational modular invariant $I(z) = (z^2 - z + 1)^3 / (z^2 (z - 1)^2)$ and Klein's $j$-invariant
$j(z) = 256 \, I(z)$ together with orbit separation and the $\{2, 3, 6\}$ orbit-cardinality
trichotomy, and the peripheral winding isomorphism
$\pi_1(U, 1/2)^{\mathrm{ab}} \simeq^* \mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$ with
its induced anharmonic automorphisms and infinite-order and commutator witnesses.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.ThricePuncturedSphere.anharmonicHom`, `PaperLib.ThricePuncturedSphere.smul_def`,
  `PaperLib.ThricePuncturedSphere.instSMulPermFinThree`,
  `PaperLib.ThricePuncturedSphere.instMulActionPermFinThree`,
  `PaperLib.ThricePuncturedSphere.instContinuousConstSMulPermFinThree`,
  `PaperLib.ThricePuncturedSphere.instFaithfulSMulPermFinThree`,
  `PaperLib.Equiv.Perm.anharmonic_injective`: the anharmonic homomorphism
  $\mathfrak{S}_3 \to \mathrm{Homeo}(U)$ and its faithful continuous left action on $U$.
* `PaperLib.ThricePuncturedSphere.harmonicTwo`, `PaperLib.ThricePuncturedSphere.harmonicNegOne`,
  `PaperLib.ThricePuncturedSphere.genericThree`,
  `PaperLib.ThricePuncturedSphere.equianharmonicPlus`,
  `PaperLib.ThricePuncturedSphere.equianharmonicMinus`,
  `PaperLib.ThricePuncturedSphere.IsHarmonic`, `PaperLib.ThricePuncturedSphere.IsEquianharmonic`:
  harmonic points, equianharmonic sixth roots of unity, generic witness $3$, and harmonic /
  equianharmonic loci.
* `PaperLib.ThricePuncturedSphere.modularInvariant`, `PaperLib.ThricePuncturedSphere.jInvariant`,
  `PaperLib.ThricePuncturedSphere.modularInvariant_eq_iff_mem_orbit`,
  `PaperLib.ThricePuncturedSphere.jInvariant_eq_iff_mem_orbit`,
  `PaperLib.ThricePuncturedSphere.card_orbit_eq_two_iff`,
  `PaperLib.ThricePuncturedSphere.card_orbit_eq_three_iff`,
  `PaperLib.ThricePuncturedSphere.card_orbit_eq_six_iff`,
  `PaperLib.ThricePuncturedSphere.card_orbit_mem`: continuous modular invariants, complete
  $\mathfrak{S}_3$-orbit separation, and the $\{2, 3, 6\}$ orbit trichotomy.
* `PaperLib.ThricePuncturedSphere.crossRatioPoint`: the point of $U$ attached to four pairwise
  distinct complex numbers via `Field.crossRatio`, with $\mathfrak{S}_3$-equivariance.
* `PaperLib.ThricePuncturedSphere.windingHom`,
  `PaperLib.ThricePuncturedSphere.abelianizationMulEquiv`,
  `PaperLib.ThricePuncturedSphere.toAdd_windingHom_homeomorphMulEquivOfEq_mob01`,
  `PaperLib.ThricePuncturedSphere.toAdd_windingHom_mob1InfMulAut`,
  `PaperLib.ThricePuncturedSphere.not_isOfFinOrder_periph0`,
  `PaperLib.ThricePuncturedSphere.not_isOfFinOrder_periph1`,
  `PaperLib.ThricePuncturedSphere.not_isOfFinOrder_periphInf`,
  `PaperLib.ThricePuncturedSphere.periph0_mul_periph1_ne_periph1_mul_periph0`,
  `PaperLib.ThricePuncturedSphere.commutatorElement_periph0_periph1_ne_one`:
  peripheral winding homomorphism, abelianization isomorphism, anharmonic winding automorphisms,
  infinite order of peripheral loops, and nontrivial commutator in $\ker W$.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants* (2011), Cambridge University Press, DOI 10.1017/cbo9781139048910.
* O. Forster, *Lectures on Riemann Surfaces* (1981), Graduate Texts in Mathematics 81,
  Springer-Verlag, DOI 10.1007/978-1-4612-5961-9.

## Tags

thrice-punctured sphere, anharmonic group, cross-ratio, j-invariant, abelianization, winding
-/

public section

noncomputable section

open Complex Equiv Set TauCeti TauCeti.ThricePuncturedSphere
open scoped commutatorElement

namespace PaperLib.ThricePuncturedSphere

/-! ### Anharmonic homomorphism and left action -/

/-- The covariant group homomorphism $\mathfrak{S}_3 \to \mathrm{Homeo}(U)$ sending each puncture
permutation $\rho \in \mathfrak{S}_3$ to its anharmonic Möbius self-homeomorphism
`Equiv.Perm.anharmonic ρ` of the thrice-punctured sphere $U = \mathbb{C} \setminus \{0, 1\}$. -/
def anharmonicHom :
    Equiv.Perm (Fin 3) →* (ThricePuncturedSphere ≃ₜ ThricePuncturedSphere) where
  toFun := Equiv.Perm.anharmonic
  map_one' := Equiv.Perm.anharmonic_one
  map_mul' := Equiv.Perm.anharmonic_mul

/-- Defining equation for `PaperLib.ThricePuncturedSphere.anharmonicHom`. -/
theorem anharmonicHom_def :
    (anharmonicHom : Equiv.Perm (Fin 3) → (ThricePuncturedSphere ≃ₜ ThricePuncturedSphere)) =
      Equiv.Perm.anharmonic := by rfl

/-- Evaluation of `anharmonicHom` on a puncture permutation $\rho \in \mathfrak{S}_3$. -/
@[simp, grind =] theorem anharmonicHom_apply (ρ : Equiv.Perm (Fin 3)) :
    anharmonicHom ρ = Equiv.Perm.anharmonic ρ := by rfl

/-- Scalar multiplication of the symmetric group $\mathfrak{S}_3$ on the thrice-punctured sphere
via anharmonic Möbius transformations: $\rho \cdot z = \alpha_\rho(z)$. -/
scoped instance instSMulPermFinThree :
    SMul (Equiv.Perm (Fin 3)) ThricePuncturedSphere where
  smul ρ z := Equiv.Perm.anharmonic ρ z

/-- Defining formula for the anharmonic action $\rho \cdot z = \alpha_\rho(z)$ on $U$. -/
theorem smul_def (ρ : Equiv.Perm (Fin 3)) (z : ThricePuncturedSphere) :
    ρ • z = Equiv.Perm.anharmonic ρ z := rfl

/-- Left `MulAction` of $\mathfrak{S}_3$ on the thrice-punctured sphere by anharmonic Möbius
self-homeomorphisms. -/
scoped instance instMulActionPermFinThree :
    MulAction (Equiv.Perm (Fin 3)) ThricePuncturedSphere where
  one_smul z := by rw [smul_def, Equiv.Perm.anharmonic_one]; rfl
  mul_smul ρ τ z := by
    rw [smul_def, smul_def, smul_def, Equiv.Perm.anharmonic_mul, Homeomorph.trans_apply]

/-- Each anharmonic symmetry in $\mathfrak{S}_3$ acts continuously on $U$. -/
scoped instance instContinuousConstSMulPermFinThree :
    ContinuousConstSMul (Equiv.Perm (Fin 3)) ThricePuncturedSphere where
  continuous_const_smul ρ := (Equiv.Perm.anharmonic ρ).continuous

/-- Action of the transposition $(0\,1)$ on $U$ is `mob01` ($z \mapsto 1 - z$). -/
@[simp, grind =] theorem swap_zero_one_smul (z : ThricePuncturedSphere) :
    Equiv.swap (0 : Fin 3) 1 • z = mob01 z := by
  rw [smul_def, Equiv.Perm.anharmonic_swap_zero_one]

/-- Action of the transposition $(1\,2)$ on $U$ is `mob1Inf` ($z \mapsto z / (z - 1)$). -/
@[simp, grind =] theorem swap_one_two_smul (z : ThricePuncturedSphere) :
    Equiv.swap (1 : Fin 3) 2 • z = mob1Inf z := by
  rw [smul_def, Equiv.Perm.anharmonic_swap_one_two]

/-- Action of the transposition $(0\,2)$ on $U$ is `mob0Inf` ($z \mapsto 1 / z$). -/
@[simp, grind =] theorem swap_zero_two_smul (z : ThricePuncturedSphere) :
    Equiv.swap (0 : Fin 3) 2 • z = mob0Inf z := by
  rw [smul_def, Equiv.Perm.anharmonic_swap_zero_two]

/-- Action of the three-cycle $(0\,1\,2)$ on $U$ is `mobRot`. -/
@[simp, grind =] theorem finRotate_three_smul (z : ThricePuncturedSphere) :
    finRotate 3 • z = mobRot z := by
  rw [smul_def, Equiv.Perm.anharmonic_finRotate]

/-- Action of the inverse three-cycle $(0\,2\,1)$ on $U$ is `mobRotInv`. -/
@[simp, grind =] theorem finRotate_three_inv_smul (z : ThricePuncturedSphere) :
    (finRotate 3)⁻¹ • z = mobRotInv z := by
  rw [smul_def, Equiv.Perm.anharmonic_finRotate_inv]

/-! ### Harmonic, equianharmonic, and generic witness points -/

/-- The harmonic point $h_2 = 2 \in \mathbb{C} \setminus \{0, 1\}$, fixed by $(1\,2)$. -/
@[expose] def harmonicTwo : ThricePuncturedSphere := ⟨2, by norm_num, by norm_num⟩

/-- Defining equation for `harmonicTwo`. -/
theorem harmonicTwo_def : harmonicTwo = ⟨2, harmonicTwo.2⟩ := rfl

/-- Complex coordinate of `harmonicTwo` is $2$. -/
@[simp, grind =] theorem coe_harmonicTwo : (harmonicTwo : ℂ) = 2 := rfl

/-- The harmonic point $h_{-1} = -1 \in \mathbb{C} \setminus \{0, 1\}$, fixed by $(0\,2)$. -/
@[expose] def harmonicNegOne : ThricePuncturedSphere := ⟨-1, by norm_num, by norm_num⟩

/-- Defining equation for `harmonicNegOne`. -/
theorem harmonicNegOne_def : harmonicNegOne = ⟨-1, harmonicNegOne.2⟩ := rfl

/-- Complex coordinate of `harmonicNegOne` is $-1$. -/
@[simp, grind =] theorem coe_harmonicNegOne : (harmonicNegOne : ℂ) = -1 := rfl

/-- The concrete generic real point $z_3 = 3 \in \mathbb{C} \setminus \{0, 1\}$ with six-element
$\mathfrak{S}_3$-orbit. -/
@[expose] def genericThree : ThricePuncturedSphere := ⟨3, by norm_num, by norm_num⟩

/-- Defining equation for `genericThree`. -/
theorem genericThree_def : genericThree = ⟨3, genericThree.2⟩ := rfl

/-- Complex coordinate of `genericThree` is $3$. -/
@[simp, grind =] theorem coe_genericThree : (genericThree : ℂ) = 3 := rfl

/-- The upper equianharmonic point $\omega_+ = (1 + i\sqrt{3}) / 2 \in \mathbb{C} \setminus
\{0, 1\}$, a primitive sixth root of unity fixed by the three-cycles of $\mathfrak{S}_3$. -/
@[expose] def equianharmonicPlus : ThricePuncturedSphere :=
  ⟨(1 + I * Real.sqrt 3) / 2,
    fun h ↦ by have him := congrArg im h; simp at him,
    fun h ↦ by have him := congrArg im h; simp at him⟩

/-- Defining equation for `equianharmonicPlus`. -/
theorem equianharmonicPlus_def :
    equianharmonicPlus = ⟨(1 + I * Real.sqrt 3) / 2, equianharmonicPlus.2⟩ := rfl

/-- Complex coordinate of `equianharmonicPlus` is $(1 + i\sqrt{3}) / 2$. -/
@[simp, grind =] theorem coe_equianharmonicPlus :
    (equianharmonicPlus : ℂ) = (1 + I * Real.sqrt 3) / 2 := rfl

/-- The lower equianharmonic point $\omega_- = (1 - i\sqrt{3}) / 2 \in \mathbb{C} \setminus
\{0, 1\}$, a primitive sixth root of unity fixed by the three-cycles of $\mathfrak{S}_3$. -/
@[expose] def equianharmonicMinus : ThricePuncturedSphere :=
  ⟨(1 - I * Real.sqrt 3) / 2,
    fun h ↦ by have him := congrArg im h; simp [sub_eq_add_neg] at him,
    fun h ↦ by have him := congrArg im h; simp [sub_eq_add_neg] at him⟩

/-- Defining equation for `equianharmonicMinus`. -/
theorem equianharmonicMinus_def :
    equianharmonicMinus = ⟨(1 - I * Real.sqrt 3) / 2, equianharmonicMinus.2⟩ := rfl

/-- Complex coordinate of `equianharmonicMinus` is $(1 - i\sqrt{3}) / 2$. -/
@[simp, grind =] theorem coe_equianharmonicMinus :
    (equianharmonicMinus : ℂ) = (1 - I * Real.sqrt 3) / 2 := rfl

/-- A point $z \in \mathbb{C} \setminus \{0, 1\}$ is **harmonic** if $z \in \{1/2, 2, -1\}$. -/
def IsHarmonic (z : ThricePuncturedSphere) : Prop :=
  z = basePt ∨ z = harmonicTwo ∨ z = harmonicNegOne

/-- Defining equation for `PaperLib.ThricePuncturedSphere.IsHarmonic`. -/
theorem isHarmonic_def (z : ThricePuncturedSphere) :
    IsHarmonic z = (z = basePt ∨ z = harmonicTwo ∨ z = harmonicNegOne) := by rfl

/-- Characterization of `PaperLib.ThricePuncturedSphere.IsHarmonic` by membership in
$\{1/2, 2, -1\}$. -/
@[grind =] theorem isHarmonic_iff {z : ThricePuncturedSphere} :
    IsHarmonic z ↔ z = basePt ∨ z = harmonicTwo ∨ z = harmonicNegOne := by rfl

/-- A point $z \in \mathbb{C} \setminus \{0, 1\}$ is **equianharmonic** if $z^2 - z + 1 = 0$. -/
def IsEquianharmonic (z : ThricePuncturedSphere) : Prop := (z : ℂ) ^ 2 - (z : ℂ) + 1 = 0

/-- Defining equation for `PaperLib.ThricePuncturedSphere.IsEquianharmonic`. -/
theorem isEquianharmonic_def (z : ThricePuncturedSphere) :
    IsEquianharmonic z = ((z : ℂ) ^ 2 - (z : ℂ) + 1 = 0) := by rfl

/-- Characterization of `PaperLib.ThricePuncturedSphere.IsEquianharmonic` by
$z^2 - z + 1 = 0$. -/
@[simp, grind =] theorem isEquianharmonic_iff {z : ThricePuncturedSphere} :
    IsEquianharmonic z ↔ (z : ℂ) ^ 2 - (z : ℂ) + 1 = 0 := by rfl

/-- The basepoint $1/2$ is harmonic. -/
theorem isHarmonic_basePt : IsHarmonic basePt := Or.inl rfl

/-- The point $2 \in U$ is harmonic. -/
theorem isHarmonic_harmonicTwo : IsHarmonic harmonicTwo := Or.inr (Or.inl rfl)

/-- The point $-1 \in U$ is harmonic. -/
theorem isHarmonic_harmonicNegOne : IsHarmonic harmonicNegOne := Or.inr (Or.inr rfl)

/-- The harmonic points $1/2$ and $2$ are distinct. -/
theorem basePt_ne_harmonicTwo : basePt ≠ harmonicTwo := fun h ↦ by
  have hc := congrArg Subtype.val h; rw [coe_basePt, coe_harmonicTwo] at hc; norm_num at hc

/-- The harmonic points $1/2$ and $-1$ are distinct. -/
theorem basePt_ne_harmonicNegOne : basePt ≠ harmonicNegOne := fun h ↦ by
  have hc := congrArg Subtype.val h; rw [coe_basePt, coe_harmonicNegOne] at hc; norm_num at hc

/-- The harmonic points $2$ and $-1$ are distinct. -/
theorem harmonicTwo_ne_harmonicNegOne : harmonicTwo ≠ harmonicNegOne := fun h ↦ by
  have hc := congrArg Subtype.val h; rw [coe_harmonicTwo, coe_harmonicNegOne] at hc; norm_num at hc

private lemma ofReal_sqrt_three_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma mul_sub_equianharmonic (z : ℂ) :
    (z - (1 + I * Real.sqrt 3) / 2) * (z - (1 - I * Real.sqrt 3) / 2) = z ^ 2 - z + 1 := by
  calc (z - (1 + I * Real.sqrt 3) / 2) * (z - (1 - I * Real.sqrt 3) / 2)
      = z ^ 2 - z + (1 - I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = z ^ 2 - z + 1 := by rw [I_sq, ofReal_sqrt_three_sq]; ring

/-- A point $z \in \mathbb{C} \setminus \{0, 1\}$ is equianharmonic if and only if $z$ equals one
of the two primitive sixth roots of unity $\omega_+$ or $\omega_-$. -/
theorem isEquianharmonic_iff_eq {z : ThricePuncturedSphere} :
    IsEquianharmonic z ↔ z = equianharmonicPlus ∨ z = equianharmonicMinus := by
  rw [isEquianharmonic_iff, ← mul_sub_equianharmonic, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    ← coe_equianharmonicPlus, ← coe_equianharmonicMinus, Subtype.ext_iff, Subtype.ext_iff]

/-- The point $\omega_+$ is equianharmonic. -/
theorem isEquianharmonic_equianharmonicPlus :
    IsEquianharmonic equianharmonicPlus := isEquianharmonic_iff_eq.mpr (Or.inl rfl)

/-- The point $\omega_-$ is equianharmonic. -/
theorem isEquianharmonic_equianharmonicMinus : IsEquianharmonic equianharmonicMinus :=
  isEquianharmonic_iff_eq.mpr (Or.inr rfl)

/-- The two equianharmonic points $\omega_+$ and $\omega_-$ are distinct. -/
theorem equianharmonicPlus_ne_equianharmonicMinus :
    equianharmonicPlus ≠ equianharmonicMinus := fun h ↦ by
  have hc : (equianharmonicPlus : ℂ) - equianharmonicMinus = 0 :=
    sub_eq_zero.mpr (congrArg Subtype.val h)
  rw [coe_equianharmonicPlus, coe_equianharmonicMinus] at hc
  rcases mul_eq_zero.mp (by linear_combination hc : I * (Real.sqrt 3 : ℂ) = 0) with hI | hs
  · exact I_ne_zero hI
  · exact Real.sqrt_ne_zero'.mpr (by norm_num) (ofReal_eq_zero.mp hs)

/-- Image of `basePt` ($1/2$) under `mob1Inf` is `harmonicNegOne` ($-1$). -/
@[simp] theorem mob1Inf_basePt : mob1Inf basePt = harmonicNegOne :=
  Subtype.ext (coe_mob1Inf_basePt.trans coe_harmonicNegOne.symm)

/-- Image of `basePt` ($1/2$) under `mob0Inf` is `harmonicTwo` ($2$). -/
@[simp] theorem mob0Inf_basePt : mob0Inf basePt = harmonicTwo :=
  Subtype.ext (coe_mob0Inf_basePt.trans coe_harmonicTwo.symm)

/-- Image of `basePt` ($1/2$) under `mobRot` is `harmonicTwo` ($2$). -/
@[simp] theorem mobRot_basePt : mobRot basePt = harmonicTwo :=
  Subtype.ext (coe_mobRot_basePt.trans coe_harmonicTwo.symm)

/-- Image of `basePt` ($1/2$) under `mobRotInv` is `harmonicNegOne` ($-1$). -/
@[simp] theorem mobRotInv_basePt : mobRotInv basePt = harmonicNegOne :=
  Subtype.ext (coe_mobRotInv_basePt.trans coe_harmonicNegOne.symm)

/-! ### Anharmonic modular invariant and Klein's $j$-invariant -/

/-- For every $z \in \mathbb{C} \setminus \{0, 1\}$, $z^2 (z - 1)^2 \neq 0$. -/
theorem sq_mul_sub_one_sq_ne_zero (z : ThricePuncturedSphere) :
    (z : ℂ) ^ 2 * ((z : ℂ) - 1) ^ 2 ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 z.ne_zero) (pow_ne_zero 2 (sub_ne_zero.mpr z.ne_one))

/-- The anharmonic rational modular invariant $I(z) = (z^2 - z + 1)^3 / (z^2 (z - 1)^2)$ on $U$. -/
def modularInvariant (z : ThricePuncturedSphere) : ℂ :=
  ((z : ℂ) ^ 2 - (z : ℂ) + 1) ^ 3 / ((z : ℂ) ^ 2 * ((z : ℂ) - 1) ^ 2)

/-- Defining equation for `PaperLib.ThricePuncturedSphere.modularInvariant`. -/
theorem modularInvariant_def (z : ThricePuncturedSphere) :
    modularInvariant z = ((z : ℂ) ^ 2 - z + 1) ^ 3 / ((z : ℂ) ^ 2 * (z - 1) ^ 2) := by rfl

/-- Klein's $j$-invariant $j(z) = 256 \, I(z)$ on $U$, normalized for the Legendre family. -/
def jInvariant (z : ThricePuncturedSphere) : ℂ := 256 * modularInvariant z

/-- Defining equation for `PaperLib.ThricePuncturedSphere.jInvariant`. -/
theorem jInvariant_def (z : ThricePuncturedSphere) :
    jInvariant z = 256 * modularInvariant z := by rfl

/-- Explicit rational quotient formula for Klein's $j$-invariant on $U$. -/
theorem jInvariant_eq_div (z : ThricePuncturedSphere) :
    jInvariant z = 256 * (((z : ℂ) ^ 2 - z + 1) ^ 3 / ((z : ℂ) ^ 2 * (z - 1) ^ 2)) := by rfl

/-- The anharmonic modular invariant $I \colon U \to \mathbb{C}$ is continuous. -/
theorem continuous_modularInvariant : Continuous modularInvariant :=
  (((continuous_subtype_val.pow 2).sub continuous_subtype_val |>.add continuous_const).pow 3).div
    ((continuous_subtype_val.pow 2).mul ((continuous_subtype_val.sub continuous_const).pow 2))
    sq_mul_sub_one_sq_ne_zero

/-- Klein's $j$-invariant $j \colon U \to \mathbb{C}$ is continuous. -/
theorem continuous_jInvariant : Continuous jInvariant :=
  continuous_const.mul continuous_modularInvariant

/-- Value of `modularInvariant` at `basePt` ($1/2$) is $27 / 4$. -/
@[simp] theorem modularInvariant_basePt : modularInvariant basePt = 27 / 4 := by
  rw [modularInvariant_def, coe_basePt]; norm_num

/-- Value of `modularInvariant` at `harmonicTwo` ($2$) is $27 / 4$. -/
@[simp] theorem modularInvariant_harmonicTwo : modularInvariant harmonicTwo = 27 / 4 := by
  rw [modularInvariant_def, coe_harmonicTwo]; norm_num

/-- Value of `modularInvariant` at `harmonicNegOne` ($-1$) is $27 / 4$. -/
@[simp] theorem modularInvariant_harmonicNegOne : modularInvariant harmonicNegOne = 27 / 4 := by
  rw [modularInvariant_def, coe_harmonicNegOne]; norm_num

/-- Value of `modularInvariant` at `equianharmonicPlus` ($\omega_+$) is $0$. -/
@[simp] theorem modularInvariant_equianharmonicPlus : modularInvariant equianharmonicPlus = 0 := by
  rw [modularInvariant_def, isEquianharmonic_iff.mp isEquianharmonic_equianharmonicPlus]; norm_num

/-- Value of `modularInvariant` at `equianharmonicMinus` ($\omega_-$) is $0$. -/
@[simp] theorem modularInvariant_equianharmonicMinus :
    modularInvariant equianharmonicMinus = 0 := by
  rw [modularInvariant_def, isEquianharmonic_iff.mp isEquianharmonic_equianharmonicMinus]; norm_num

/-- Value of `jInvariant` at `basePt` ($1/2$) is $1728$. -/
@[simp] theorem jInvariant_basePt : jInvariant basePt = 1728 := by
  rw [jInvariant_def, modularInvariant_basePt]; norm_num

/-- Value of `jInvariant` at `harmonicTwo` ($2$) is $1728$. -/
@[simp] theorem jInvariant_harmonicTwo : jInvariant harmonicTwo = 1728 := by
  rw [jInvariant_def, modularInvariant_harmonicTwo]; norm_num

/-- Value of `jInvariant` at `harmonicNegOne` ($-1$) is $1728$. -/
@[simp] theorem jInvariant_harmonicNegOne : jInvariant harmonicNegOne = 1728 := by
  rw [jInvariant_def, modularInvariant_harmonicNegOne]; norm_num

/-- Value of `jInvariant` at `equianharmonicPlus` ($\omega_+$) is $0$. -/
@[simp] theorem jInvariant_equianharmonicPlus : jInvariant equianharmonicPlus = 0 := by
  rw [jInvariant_def, modularInvariant_equianharmonicPlus, mul_zero]

/-- Value of `jInvariant` at `equianharmonicMinus` ($\omega_-$) is $0$. -/
@[simp] theorem jInvariant_equianharmonicMinus : jInvariant equianharmonicMinus = 0 := by
  rw [jInvariant_def, modularInvariant_equianharmonicMinus, mul_zero]

/-! ### Faithfulness, cross-ratio bridge, and fixed-point classification -/

private lemma smul_genericThree_eq_self_iff {ρ : Equiv.Perm (Fin 3)} :
    ρ • genericThree = genericThree ↔ ρ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  have hc := congrArg Subtype.val h
  rcases Equiv.Perm.fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals simp only [swap_zero_one_smul, swap_one_two_smul, swap_zero_two_smul,
    finRotate_three_smul, finRotate_three_inv_smul, coe_mob01, coe_mob1Inf, coe_mob0Inf,
    coe_mobRot, coe_mobRotInv, coe_genericThree] at hc; norm_num at hc

/-- **Orbit faithfulness at $z_3 = 3$**: two permutations in $\mathfrak{S}_3$ have the same
anharmonic image at `genericThree` if and only if they are equal. -/
theorem smul_genericThree_eq_iff {ρ τ : Equiv.Perm (Fin 3)} :
    ρ • genericThree = τ • genericThree ↔ ρ = τ := by
  rw [← inv_smul_eq_iff, ← mul_smul, smul_genericThree_eq_self_iff, inv_mul_eq_one, eq_comm]

/-- The anharmonic action of $\mathfrak{S}_3$ on the thrice-punctured sphere is faithful. -/
scoped instance instFaithfulSMulPermFinThree :
    FaithfulSMul (Equiv.Perm (Fin 3)) ThricePuncturedSphere where
  eq_of_smul_eq_smul h := smul_genericThree_eq_iff.mp (h genericThree)

/-- The anharmonic group homomorphism $\mathfrak{S}_3 \to \mathrm{Homeo}(U)$ is injective. -/
theorem anharmonicHom_injective : Function.Injective anharmonicHom := fun _ _ h ↦
  eq_of_smul_eq_smul fun z ↦ DFunLike.congr_fun h z

end PaperLib.ThricePuncturedSphere

namespace PaperLib.Equiv.Perm

/-- Indexing anharmonic self-homeomorphisms of the thrice-punctured sphere by puncture permutations
in $\mathfrak{S}_3$ is injective. -/
theorem anharmonic_injective : Function.Injective _root_.Equiv.Perm.anharmonic :=
  PaperLib.ThricePuncturedSphere.anharmonicHom_injective

end PaperLib.Equiv.Perm

namespace PaperLib.ThricePuncturedSphere

section CrossRatioBridge

/-- The point $\Lambda(a, b, c, d) \in \mathbb{C} \setminus \{0, 1\}$ attached to four pairwise
distinct complex numbers $a, b, c, d \in \mathbb{C}$ via `Field.crossRatio a b c d`. -/
def crossRatioPoint (a b c d : ℂ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ThricePuncturedSphere :=
  ⟨Field.crossRatio a b c d,
    Field.crossRatio_ne_zero hab.symm hcd.symm hbc had.symm,
    Field.crossRatio_ne_one hab.symm hcd.symm hac.symm hbd.symm⟩

/-- Defining equation for `PaperLib.ThricePuncturedSphere.crossRatioPoint`. -/
theorem crossRatioPoint_def (a b c d : ℂ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatioPoint a b c d hab hac had hbc hbd hcd =
      ⟨Field.crossRatio a b c d,
        Field.crossRatio_ne_zero hab.symm hcd.symm hbc had.symm,
        Field.crossRatio_ne_one hab.symm hcd.symm hac.symm hbd.symm⟩ := by rfl

/-- Complex coordinate of `crossRatioPoint` equals `Field.crossRatio a b c d`. -/
@[simp, grind =] theorem coe_crossRatioPoint (a b c d : ℂ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (crossRatioPoint a b c d hab hac had hbc hbd hcd : ℂ) = Field.crossRatio a b c d := by rfl

/-- Explicit complex quotient formula for the coordinate of `crossRatioPoint`. -/
theorem coe_crossRatioPoint_eq_div (a b c d : ℂ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (crossRatioPoint a b c d hab hac had hbc hbd hcd : ℂ) =
      (d - a) * (b - c) / ((d - c) * (b - a)) :=
  Field.crossRatio_def a b c d

variable {a b c d : ℂ}

/-- Swapping $(a, b)$ acts on `crossRatioPoint` by $(0\,1)$. -/
theorem crossRatioPoint_swap_first_second (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatioPoint b a c d hab.symm hbc hbd hac had hcd =
      Equiv.swap (0 : Fin 3) 1 • crossRatioPoint a b c d hab hac had hbc hbd hcd :=
  Subtype.ext <| by
    rw [coe_crossRatioPoint, swap_zero_one_smul, coe_mob01, coe_crossRatioPoint,
      Field.crossRatio_swap_first_second hab.symm hcd.symm]

/-- Swapping $(b, c)$ acts on `crossRatioPoint` by $(1\,2)$. -/
theorem crossRatioPoint_swap_second_third (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatioPoint a c b d hac hab had hbc.symm hcd hbd =
      Equiv.swap (1 : Fin 3) 2 • crossRatioPoint a b c d hab hac had hbc hbd hcd :=
  Subtype.ext <| by
    rw [coe_crossRatioPoint, swap_one_two_smul, coe_mob1Inf, coe_crossRatioPoint,
      Field.crossRatio_swap_second_third hab.symm hcd.symm]

/-- Swapping $(a, c)$ acts on `crossRatioPoint` by $(0\,2)$. -/
theorem crossRatioPoint_swap_first_third (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatioPoint c b a d hbc.symm hac.symm hcd hab.symm hbd had =
      Equiv.swap (0 : Fin 3) 2 • crossRatioPoint a b c d hab hac had hbc hbd hcd :=
  Subtype.ext <| by
    rw [coe_crossRatioPoint, swap_zero_two_smul, coe_mob0Inf, coe_crossRatioPoint,
      Field.crossRatio_swap_first_third, one_div]

/-- Four pairwise distinct complex numbers $(a, b, c, d)$ form a harmonic quadruple if and only if
their cross-ratio point in $U$ equals `harmonicNegOne` ($-1$). -/
theorem crossRatioPoint_eq_harmonicNegOne_iff (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossRatioPoint a b c d hab hac had hbc hbd hcd = harmonicNegOne ↔
      Field.IsHarmonicQuadruple a b c d := by
  rw [Subtype.ext_iff, coe_crossRatioPoint, coe_harmonicNegOne,
    Field.crossRatio_eq_neg_one_iff hab.symm hcd.symm]

end CrossRatioBridge

/-- The transposition $(0\,1)$ fixes $z \in U$ if and only if $z = 1/2$ (`basePt`). -/
theorem swap_zero_one_smul_eq_self_iff {z : ThricePuncturedSphere} :
    Equiv.swap (0 : Fin 3) 1 • z = z ↔ z = basePt := by
  rw [Subtype.ext_iff, Subtype.ext_iff, swap_zero_one_smul, coe_mob01, coe_basePt]
  exact ⟨fun h ↦ by linear_combination -h / 2, fun h ↦ by linear_combination -2 * h⟩

/-- The transposition $(1\,2)$ fixes $z \in U$ if and only if $z = 2$ (`harmonicTwo`). -/
theorem swap_one_two_smul_eq_self_iff {z : ThricePuncturedSphere} :
    Equiv.swap (1 : Fin 3) 2 • z = z ↔ z = harmonicTwo := by
  have hz1 : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr z.ne_one
  rw [Subtype.ext_iff, Subtype.ext_iff, swap_one_two_smul, coe_mob1Inf, coe_harmonicTwo,
    div_eq_iff hz1]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
    (z : ℂ) * ((z : ℂ) - 2) = 0)).resolve_left z.ne_zero)

/-- The transposition $(0\,2)$ fixes $z \in U$ if and only if $z = -1$ (`harmonicNegOne`). -/
theorem swap_zero_two_smul_eq_self_iff {z : ThricePuncturedSphere} :
    Equiv.swap (0 : Fin 3) 2 • z = z ↔ z = harmonicNegOne := by
  rw [Subtype.ext_iff, Subtype.ext_iff, swap_zero_two_smul, coe_mob0Inf, coe_harmonicNegOne,
    div_eq_iff z.ne_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  have hadd : (z : ℂ) + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h :
      ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0)).resolve_left (sub_ne_zero.mpr z.ne_one)
  linear_combination hadd

/-- The three-cycle $(0\,1\,2)$ fixes $z \in U$ if and only if $z$ is equianharmonic. -/
theorem finRotate_three_smul_eq_self_iff {z : ThricePuncturedSphere} :
    finRotate 3 • z = z ↔ IsEquianharmonic z := by
  rw [Subtype.ext_iff, finRotate_three_smul, coe_mobRot,
    div_eq_iff (sub_ne_zero.mpr z.ne_one.symm), isEquianharmonic_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- The inverse three-cycle $(0\,2\,1)$ fixes $z \in U$ if and only if $z$ is equianharmonic. -/
theorem finRotate_three_inv_smul_eq_self_iff {z : ThricePuncturedSphere} :
    (finRotate 3)⁻¹ • z = z ↔ IsEquianharmonic z := by
  rw [Subtype.ext_iff, finRotate_three_inv_smul, coe_mobRotInv, div_eq_iff z.ne_zero,
    isEquianharmonic_iff]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- The transposition $(0\,1)$ sends $\omega_+$ to $\omega_-$. -/
theorem swap_zero_one_smul_equianharmonicPlus :
    Equiv.swap (0 : Fin 3) 1 • equianharmonicPlus = equianharmonicMinus :=
  Subtype.ext <| by
    rw [swap_zero_one_smul, coe_mob01, coe_equianharmonicPlus, coe_equianharmonicMinus]; ring

/-- The transposition $(0\,1)$ sends $\omega_-$ to $\omega_+$. -/
theorem swap_zero_one_smul_equianharmonicMinus :
    Equiv.swap (0 : Fin 3) 1 • equianharmonicMinus = equianharmonicPlus :=
  Subtype.ext <| by
    rw [swap_zero_one_smul, coe_mob01, coe_equianharmonicMinus, coe_equianharmonicPlus]; ring

/-- The transposition $(1\,2)$ sends $\omega_+$ to $\omega_-$. -/
theorem swap_one_two_smul_equianharmonicPlus :
    Equiv.swap (1 : Fin 3) 2 • equianharmonicPlus = equianharmonicMinus := by
  have h : Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 1 * finRotate 3 := by decide
  rw [h, mul_smul, finRotate_three_smul_eq_self_iff.mpr isEquianharmonic_equianharmonicPlus,
    swap_zero_one_smul_equianharmonicPlus]

/-- The transposition $(1\,2)$ sends $\omega_-$ to $\omega_+$. -/
theorem swap_one_two_smul_equianharmonicMinus :
    Equiv.swap (1 : Fin 3) 2 • equianharmonicMinus = equianharmonicPlus := by
  have h : Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 1 * finRotate 3 := by decide
  rw [h, mul_smul, finRotate_three_smul_eq_self_iff.mpr isEquianharmonic_equianharmonicMinus,
    swap_zero_one_smul_equianharmonicMinus]

/-- The transposition $(0\,2)$ sends $\omega_+$ to $\omega_-$. -/
theorem swap_zero_two_smul_equianharmonicPlus :
    Equiv.swap (0 : Fin 3) 2 • equianharmonicPlus = equianharmonicMinus := by
  have h : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * (finRotate 3)⁻¹ := by decide
  rw [h, mul_smul, finRotate_three_inv_smul_eq_self_iff.mpr isEquianharmonic_equianharmonicPlus,
    swap_zero_one_smul_equianharmonicPlus]

/-- The transposition $(0\,2)$ sends $\omega_-$ to $\omega_+$. -/
theorem swap_zero_two_smul_equianharmonicMinus :
    Equiv.swap (0 : Fin 3) 2 • equianharmonicMinus = equianharmonicPlus := by
  have h : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * (finRotate 3)⁻¹ := by decide
  rw [h, mul_smul, finRotate_three_inv_smul_eq_self_iff.mpr isEquianharmonic_equianharmonicMinus,
    swap_zero_one_smul_equianharmonicMinus]

/-- The harmonic and equianharmonic loci in $U = \mathbb{C} \setminus \{0, 1\}$ are disjoint. -/
theorem not_isHarmonic_and_isEquianharmonic (z : ThricePuncturedSphere) :
    ¬ (IsHarmonic z ∧ IsEquianharmonic z) := by
  rintro ⟨rfl | rfl | rfl, heq⟩ <;> rw [isEquianharmonic_iff] at heq
  · rw [coe_basePt] at heq; norm_num at heq
  · rw [coe_harmonicTwo] at heq; norm_num at heq
  · rw [coe_harmonicNegOne] at heq; norm_num at heq

/-- Harmonic points are never equianharmonic. -/
theorem IsHarmonic.not_isEquianharmonic {z : ThricePuncturedSphere} (h : IsHarmonic z) :
    ¬ IsEquianharmonic z := fun heq ↦ not_isHarmonic_and_isEquianharmonic z ⟨h, heq⟩

/-- Equianharmonic points are never harmonic. -/
theorem IsEquianharmonic.not_isHarmonic {z : ThricePuncturedSphere} (h : IsEquianharmonic z) :
    ¬ IsHarmonic z := fun hharm ↦ not_isHarmonic_and_isEquianharmonic z ⟨hharm, h⟩

/-! ### Modular invariance, orbit separation, and orbit-cardinality trichotomy -/

private lemma modularInvariant_sub_eq_prod (z w : ThricePuncturedSphere) :
    modularInvariant w - modularInvariant z =
      (((w : ℂ) - (z : ℂ)) * ((w : ℂ) - (mob01 z : ℂ)) * ((w : ℂ) - (mob1Inf z : ℂ)) *
        ((w : ℂ) - (mob0Inf z : ℂ)) * ((w : ℂ) - (mobRot z : ℂ)) *
        ((w : ℂ) - (mobRotInv z : ℂ))) / ((w : ℂ) ^ 2 * ((w : ℂ) - 1) ^ 2) := by
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hz1 : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr z.ne_one
  have h1z : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.ne_one.symm
  have hw0 : (w : ℂ) ≠ 0 := w.ne_zero
  have hw1 : (w : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr w.ne_one
  rw [modularInvariant_def, modularInvariant_def, coe_mob01, coe_mob1Inf, coe_mob0Inf, coe_mobRot,
    coe_mobRotInv]
  field_simp; ring

private lemma orbit_eq_six_set (z : ThricePuncturedSphere) :
    MulAction.orbit (Equiv.Perm (Fin 3)) z =
      {z, mob01 z, mob1Inf z, mob0Inf z, mobRot z, mobRotInv z} := by
  ext w; simp only [MulAction.mem_orbit_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨ρ, hρ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Equiv.Perm.fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [← hρ]
  · rcases h with h | h | h | h | h | h <;> rw [h]
    exacts [⟨1, one_smul _ z⟩, ⟨Equiv.swap 0 1, swap_zero_one_smul z⟩,
      ⟨Equiv.swap 1 2, swap_one_two_smul z⟩, ⟨Equiv.swap 0 2, swap_zero_two_smul z⟩,
      ⟨finRotate 3, finRotate_three_smul z⟩, ⟨(finRotate 3)⁻¹, finRotate_three_inv_smul z⟩]

/-- **Complete orbit separation by the modular invariant**: for any $z, w \in U$, $I(z) = I(w)$
holds if and only if $w$ belongs to the anharmonic $\mathfrak{S}_3$-orbit of $z$. -/
theorem modularInvariant_eq_iff_mem_orbit {z w : ThricePuncturedSphere} :
    modularInvariant z = modularInvariant w ↔ w ∈ MulAction.orbit (Equiv.Perm (Fin 3)) z := by
  rw [eq_comm, ← sub_eq_zero, modularInvariant_sub_eq_prod, div_eq_zero_iff,
    or_iff_left (sq_mul_sub_one_sq_ne_zero w), orbit_eq_six_set]
  simp only [mul_eq_zero, sub_eq_zero, ← Subtype.ext_iff, mem_insert_iff, mem_singleton_iff,
    or_assoc]

/-- The anharmonic modular invariant $I \colon U \to \mathbb{C}$ is $\mathfrak{S}_3$-invariant. -/
@[simp, grind =]
theorem modularInvariant_smul (ρ : Equiv.Perm (Fin 3)) (z : ThricePuncturedSphere) :
    modularInvariant (ρ • z) = modularInvariant z :=
  (modularInvariant_eq_iff_mem_orbit.mpr ⟨ρ, rfl⟩).symm

/-- Klein's $j$-invariant $j \colon U \to \mathbb{C}$ is $\mathfrak{S}_3$-invariant. -/
@[simp, grind =]
theorem jInvariant_smul (ρ : Equiv.Perm (Fin 3)) (z : ThricePuncturedSphere) :
    jInvariant (ρ • z) = jInvariant z := by
  rw [jInvariant_def, jInvariant_def, modularInvariant_smul]

/-- **Complete orbit separation by Klein's $j$-invariant**: $j(z) = j(w)$ holds if and only if $w$
belongs to the anharmonic $\mathfrak{S}_3$-orbit of $z$. -/
theorem jInvariant_eq_iff_mem_orbit {z w : ThricePuncturedSphere} :
    jInvariant z = jInvariant w ↔ w ∈ MulAction.orbit (Equiv.Perm (Fin 3)) z := by
  rw [jInvariant_def, jInvariant_def, mul_right_inj' (by norm_num : (256 : ℂ) ≠ 0),
    modularInvariant_eq_iff_mem_orbit]

/-- Three-way equivalence between $\mathfrak{S}_3$-orbit membership, equality of modular
invariants, and equality of $j$-invariants on $U$. -/
theorem mem_orbit_tfae (z w : ThricePuncturedSphere) :
    List.TFAE [w ∈ MulAction.orbit (Equiv.Perm (Fin 3)) z,
      modularInvariant z = modularInvariant w, jInvariant z = jInvariant w] := by
  tfae_have 2 ↔ 1 := modularInvariant_eq_iff_mem_orbit
  tfae_have 3 ↔ 1 := jInvariant_eq_iff_mem_orbit
  tfae_finish

/-- The anharmonic $\mathfrak{S}_3$-orbit of $1/2$ is $\{1/2, 2, -1\}$. -/
theorem orbit_basePt :
    MulAction.orbit (Equiv.Perm (Fin 3)) basePt = {basePt, harmonicTwo, harmonicNegOne} := by
  ext z; rw [orbit_eq_six_set]
  simp only [mob01_basePt, mob1Inf_basePt, mob0Inf_basePt, mobRot_basePt, mobRotInv_basePt,
    mem_insert_iff, mem_singleton_iff]
  tauto

/-- A point $z \in U$ belongs to the $\mathfrak{S}_3$-orbit of `basePt` if and only if $z$ is
harmonic. -/
theorem mem_orbit_basePt_iff {z : ThricePuncturedSphere} :
    z ∈ MulAction.orbit (Equiv.Perm (Fin 3)) basePt ↔ IsHarmonic z := by
  rw [orbit_basePt, isHarmonic_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff]

/-- A point $z \in U$ is harmonic if and only if one of its anharmonic images equals $-1$. -/
theorem isHarmonic_iff_exists_smul_eq_harmonicNegOne {z : ThricePuncturedSphere} :
    IsHarmonic z ↔ ∃ ρ : Equiv.Perm (Fin 3), ρ • z = harmonicNegOne := by
  rw [← mem_orbit_basePt_iff]
  have hneg : harmonicNegOne ∈ MulAction.orbit (Equiv.Perm (Fin 3)) basePt := by
    rw [orbit_basePt]; simp
  rw [← MulAction.orbit_eq_iff.mpr hneg, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ⁻¹, by rw [← hρ, inv_smul_smul]⟩,
    fun ⟨ρ, hρ⟩ ↦ ⟨ρ⁻¹, by rw [← hρ, inv_smul_smul]⟩⟩

/-- The anharmonic $\mathfrak{S}_3$-orbit of $\omega_+$ is $\{\omega_+, \omega_-\}$. -/
theorem orbit_equianharmonicPlus :
    MulAction.orbit (Equiv.Perm (Fin 3)) equianharmonicPlus =
      {equianharmonicPlus, equianharmonicMinus} := by
  ext z; rw [orbit_eq_six_set, ← swap_zero_one_smul, ← swap_one_two_smul, ← swap_zero_two_smul,
    ← finRotate_three_smul, ← finRotate_three_inv_smul,
    swap_zero_one_smul_equianharmonicPlus, swap_one_two_smul_equianharmonicPlus,
    swap_zero_two_smul_equianharmonicPlus,
    finRotate_three_smul_eq_self_iff.mpr isEquianharmonic_equianharmonicPlus,
    finRotate_three_inv_smul_eq_self_iff.mpr isEquianharmonic_equianharmonicPlus]
  simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- A point $z \in U$ belongs to the $\mathfrak{S}_3$-orbit of `equianharmonicPlus` if and only if
$z$ is equianharmonic. -/
theorem mem_orbit_equianharmonicPlus_iff {z : ThricePuncturedSphere} :
    z ∈ MulAction.orbit (Equiv.Perm (Fin 3)) equianharmonicPlus ↔ IsEquianharmonic z := by
  rw [orbit_equianharmonicPlus, isEquianharmonic_iff_eq, mem_insert_iff, mem_singleton_iff]

/-- The modular invariant vanishes at $z \in U$ if and only if $z$ is equianharmonic. -/
theorem modularInvariant_eq_zero_iff {z : ThricePuncturedSphere} :
    modularInvariant z = 0 ↔ IsEquianharmonic z := by
  rw [← modularInvariant_equianharmonicPlus, eq_comm, modularInvariant_eq_iff_mem_orbit,
    mem_orbit_equianharmonicPlus_iff]

/-- Klein's $j$-invariant vanishes at $z \in U$ if and only if $z$ is equianharmonic. -/
theorem jInvariant_eq_zero_iff {z : ThricePuncturedSphere} :
    jInvariant z = 0 ↔ IsEquianharmonic z := by
  rw [← jInvariant_equianharmonicPlus, eq_comm, jInvariant_eq_iff_mem_orbit,
    mem_orbit_equianharmonicPlus_iff]

/-- The modular invariant equals $27 / 4$ at $z \in U$ if and only if $z$ is harmonic. -/
theorem modularInvariant_eq_iff_isHarmonic {z : ThricePuncturedSphere} :
    modularInvariant z = 27 / 4 ↔ IsHarmonic z := by
  rw [← modularInvariant_basePt, eq_comm, modularInvariant_eq_iff_mem_orbit, mem_orbit_basePt_iff]

/-- Klein's $j$-invariant equals $1728$ at $z \in U$ if and only if $z$ is harmonic. -/
theorem jInvariant_eq_iff_isHarmonic {z : ThricePuncturedSphere} :
    jInvariant z = 1728 ↔ IsHarmonic z := by
  rw [← jInvariant_basePt, eq_comm, jInvariant_eq_iff_mem_orbit, mem_orbit_basePt_iff]

/-- Harmonicity is invariant under the anharmonic $\mathfrak{S}_3$-action. -/
theorem isHarmonic_smul_iff (ρ : Equiv.Perm (Fin 3)) (z : ThricePuncturedSphere) :
    IsHarmonic (ρ • z) ↔ IsHarmonic z := by
  rw [← modularInvariant_eq_iff_isHarmonic, modularInvariant_smul,
    modularInvariant_eq_iff_isHarmonic]

/-- Equianharmonicity is invariant under the anharmonic $\mathfrak{S}_3$-action. -/
theorem isEquianharmonic_smul_iff (ρ : Equiv.Perm (Fin 3)) (z : ThricePuncturedSphere) :
    IsEquianharmonic (ρ • z) ↔ IsEquianharmonic z := by
  rw [← modularInvariant_eq_zero_iff, modularInvariant_smul, modularInvariant_eq_zero_iff]

/-- The stabilizer of $z \in U$ in $\mathfrak{S}_3$ is trivial if and only if $z$ is neither
equianharmonic nor harmonic. -/
theorem stabilizer_eq_bot_iff {z : ThricePuncturedSphere} :
    MulAction.stabilizer (Equiv.Perm (Fin 3)) z = ⊥ ↔
      ¬ IsEquianharmonic z ∧ ¬ IsHarmonic z := by
  rw [Subgroup.eq_bot_iff_forall]
  refine ⟨fun h ↦ ⟨fun heq ↦ absurd (h (finRotate 3)
    (finRotate_three_smul_eq_self_iff.mpr heq)) (by decide), fun hharm ↦ ?_⟩,
    fun ⟨hneq, hnharm⟩ ρ hρ ↦ ?_⟩
  · rcases hharm with rfl | rfl | rfl
    · exact absurd (h (Equiv.swap 0 1) (swap_zero_one_smul_eq_self_iff.mpr rfl)) (by decide)
    · exact absurd (h (Equiv.swap 1 2) (swap_one_two_smul_eq_self_iff.mpr rfl)) (by decide)
    · exact absurd (h (Equiv.swap 0 2) (swap_zero_two_smul_eq_self_iff.mpr rfl)) (by decide)
  · rw [MulAction.mem_stabilizer_iff] at hρ
    rcases Equiv.Perm.fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, absurd (Or.inl (swap_zero_one_smul_eq_self_iff.mp hρ)) hnharm,
      absurd (Or.inr (Or.inl (swap_one_two_smul_eq_self_iff.mp hρ))) hnharm,
      absurd (Or.inr (Or.inr (swap_zero_two_smul_eq_self_iff.mp hρ))) hnharm,
      absurd (finRotate_three_smul_eq_self_iff.mp hρ) hneq,
      absurd (finRotate_three_inv_smul_eq_self_iff.mp hρ) hneq]

private lemma card_orbit_of_isEquianharmonic {z : ThricePuncturedSphere} (h : IsEquianharmonic z) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) = 2 := by
  rw [(MulAction.orbit_eq_iff.mpr (mem_orbit_equianharmonicPlus_iff.mpr h)).trans
    orbit_equianharmonicPlus, Nat.card_coe_set_eq,
    Set.ncard_pair equianharmonicPlus_ne_equianharmonicMinus]

private lemma card_orbit_of_isHarmonic {z : ThricePuncturedSphere} (h : IsHarmonic z) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) = 3 := by
  have hnotMem : basePt ∉ ({harmonicTwo, harmonicNegOne} : Set ThricePuncturedSphere) := by
    simp [basePt_ne_harmonicTwo, basePt_ne_harmonicNegOne]
  rw [(MulAction.orbit_eq_iff.mpr (mem_orbit_basePt_iff.mpr h)).trans orbit_basePt,
    Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
    Set.ncard_pair harmonicTwo_ne_harmonicNegOne]

private lemma card_orbit_of_generic {z : ThricePuncturedSphere}
    (h : ¬ IsEquianharmonic z ∧ ¬ IsHarmonic z) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) = 6 := by
  have hstab := stabilizer_eq_bot_iff.mpr h
  have hbij : Function.Bijective (fun ρ : Equiv.Perm (Fin 3) ↦
      (⟨ρ • z, ⟨ρ, rfl⟩⟩ : MulAction.orbit (Equiv.Perm (Fin 3)) z)) := by
    refine ⟨fun ρ τ hρτ ↦ ?_, fun ⟨w, ρ, hw⟩ ↦ ⟨ρ, Subtype.ext hw⟩⟩
    have heq : (τ⁻¹ * ρ) • z = z := by
      rw [mul_smul, inv_smul_eq_iff]; exact congrArg Subtype.val hρτ
    exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp
      (hstab ▸ MulAction.mem_stabilizer_iff.mpr heq))).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  decide

/-- The anharmonic $\mathfrak{S}_3$-orbit of $z \in U$ has cardinality $2$ if and only if $z$ is
equianharmonic. -/
theorem card_orbit_eq_two_iff {z : ThricePuncturedSphere} :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) = 2 ↔ IsEquianharmonic z := by
  refine ⟨fun hcard ↦ ?_, card_orbit_of_isEquianharmonic⟩
  by_contra hneq; by_cases hharm : IsHarmonic z
  · have := card_orbit_of_isHarmonic hharm; omega
  · have := card_orbit_of_generic ⟨hneq, hharm⟩; omega

/-- The anharmonic $\mathfrak{S}_3$-orbit of $z \in U$ has cardinality $3$ if and only if $z$ is
harmonic. -/
theorem card_orbit_eq_three_iff {z : ThricePuncturedSphere} :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) = 3 ↔ IsHarmonic z := by
  refine ⟨fun hcard ↦ ?_, card_orbit_of_isHarmonic⟩
  by_contra hnharm; by_cases heq : IsEquianharmonic z
  · have := card_orbit_of_isEquianharmonic heq; omega
  · have := card_orbit_of_generic ⟨heq, hnharm⟩; omega

/-- The anharmonic $\mathfrak{S}_3$-orbit of $z \in U$ has cardinality $6$ if and only if $z$ is
neither equianharmonic nor harmonic. -/
theorem card_orbit_eq_six_iff {z : ThricePuncturedSphere} :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) = 6 ↔
      ¬ IsEquianharmonic z ∧ ¬ IsHarmonic z := by
  refine ⟨fun hcard ↦ ⟨fun heq ↦ ?_, fun hharm ↦ ?_⟩, card_orbit_of_generic⟩
  · have := card_orbit_of_isEquianharmonic heq; omega
  · have := card_orbit_of_isHarmonic hharm; omega

/-- For every point $z \in U$, $\lvert \mathfrak{S}_3 \cdot z \rvert \in \{2, 3, 6\}$. -/
theorem card_orbit_mem (z : ThricePuncturedSphere) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) z) ∈ ({2, 3, 6} : Set ℕ) := by
  by_cases heq : IsEquianharmonic z
  · exact Or.inl (card_orbit_of_isEquianharmonic heq)
  · by_cases hharm : IsHarmonic z
    · exact Or.inr (Or.inl (card_orbit_of_isHarmonic hharm))
    · exact Or.inr (Or.inr (card_orbit_of_generic ⟨heq, hharm⟩))

/-! ### Peripheral winding homomorphism and abelianization isomorphism -/

/-- The peripheral winding homomorphism
$W \colon \pi_1(U, 1/2) \to^* \mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$ sending
`periph0` to $(1, 0)$ and `periph1` to $(0, 1)$. -/
def windingHom : FundamentalGroup ThricePuncturedSphere basePt →* Multiplicative (ℤ × ℤ) :=
  peripheralBasis.lift ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

/-- Defining equation for `PaperLib.ThricePuncturedSphere.windingHom`. -/
theorem windingHom_def :
    windingHom =
      peripheralBasis.lift ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)] := by rfl

/-- `windingHom` sends `periph0` to `Multiplicative.ofAdd (1, 0)`. -/
theorem windingHom_periph0 : windingHom periph0 = Multiplicative.ofAdd (1, 0) := by
  rw [windingHom_def]; simp

/-- `windingHom` sends `periph1` to `Multiplicative.ofAdd (0, 1)`. -/
theorem windingHom_periph1 : windingHom periph1 = Multiplicative.ofAdd (0, 1) := by
  rw [windingHom_def]; simp

/-- `windingHom` sends `periphInf` to `Multiplicative.ofAdd (-1, -1)`. -/
theorem windingHom_periphInf :
    windingHom periphInf = Multiplicative.ofAdd (-1, -1) := by
  rw [periphInf_def, map_inv, map_mul, windingHom_periph1, windingHom_periph0, ← ofAdd_add,
    ← ofAdd_neg]; rfl

/-- `windingHom` maps `periph0` to the additive winding pair $(1, 0)$. -/
@[simp, grind =] theorem toAdd_windingHom_periph0 :
    Multiplicative.toAdd (windingHom periph0) = (1, 0) := by rw [windingHom_periph0, toAdd_ofAdd]

/-- `windingHom` maps `periph1` to the additive winding pair $(0, 1)$. -/
@[simp, grind =] theorem toAdd_windingHom_periph1 :
    Multiplicative.toAdd (windingHom periph1) = (0, 1) := by rw [windingHom_periph1, toAdd_ofAdd]

/-- `windingHom` maps `periphInf` to the additive winding pair $(-1, -1)$. -/
@[simp, grind =] theorem toAdd_windingHom_periphInf :
    Multiplicative.toAdd (windingHom periphInf) = (-1, -1) := by
  rw [windingHom_periphInf, toAdd_ofAdd]

/-- **Abelianization isomorphism of $\pi_1(U, 1/2)$**: the peripheral winding homomorphism factors
through an explicit group isomorphism
$\pi_1(U, 1/2)^{\mathrm{ab}} \simeq^* \mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$ whose
inverse sends $(m, n)$ to $\mathrm{ab}(g_0)^m \, \mathrm{ab}(g_1)^n$. -/
def abelianizationMulEquiv :
    Group.Abelianization (FundamentalGroup ThricePuncturedSphere basePt) ≃*
      Multiplicative (ℤ × ℤ) :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift windingHom)
    { toFun := fun x ↦
        Group.Abelianization.of periph0 ^ (Multiplicative.toAdd x).1 *
          Group.Abelianization.of periph1 ^ (Multiplicative.toAdd x).2
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact mul_mul_mul_comm _ _ _ _ }
    (by
      apply Group.Abelianization.hom_ext
      refine fundamentalGroup_hom_ext ?_ ?_
      · simp [windingHom_periph0]
      · simp [windingHom_periph1])
    (by
      refine MonoidHom.ext fun x ↦ ?_
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        map_mul, map_zpow, Group.Abelianization.lift_apply_of, windingHom_periph0,
        windingHom_periph1, ← ofAdd_zsmul, ← ofAdd_add]
      rw [← ofAdd_toAdd x]
      congr 1; ext <;> simp)

/-- Defining equation for `PaperLib.ThricePuncturedSphere.abelianizationMulEquiv`. -/
theorem abelianizationMulEquiv_def :
    (abelianizationMulEquiv :
        Group.Abelianization (FundamentalGroup ThricePuncturedSphere basePt) →*
          Multiplicative (ℤ × ℤ)) =
      Group.Abelianization.lift windingHom := by rfl

/-- Evaluating `abelianizationMulEquiv` on `Group.Abelianization.of γ` recovers
`windingHom γ`. -/
theorem abelianizationMulEquiv_of
    (γ : FundamentalGroup ThricePuncturedSphere basePt) :
    abelianizationMulEquiv (Group.Abelianization.of γ) = windingHom γ := by rfl

/-- Additive winding pair of `abelianizationMulEquiv (Group.Abelianization.of γ)` agrees with
`windingHom γ`. -/
@[simp, grind =]
theorem toAdd_abelianizationMulEquiv_of (γ : FundamentalGroup ThricePuncturedSphere basePt) :
    Multiplicative.toAdd (abelianizationMulEquiv (Group.Abelianization.of γ)) =
      Multiplicative.toAdd (windingHom γ) := by rfl

/-- `abelianizationMulEquiv` sends `Group.Abelianization.of periph0` to
`Multiplicative.ofAdd (1, 0)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_periph0 :
    abelianizationMulEquiv (Group.Abelianization.of periph0) = Multiplicative.ofAdd (1, 0) :=
  windingHom_periph0

/-- `abelianizationMulEquiv` sends `Group.Abelianization.of periph1` to
`Multiplicative.ofAdd (0, 1)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_periph1 :
    abelianizationMulEquiv (Group.Abelianization.of periph1) = Multiplicative.ofAdd (0, 1) :=
  windingHom_periph1

/-- `abelianizationMulEquiv` sends `Group.Abelianization.of periphInf` to
`Multiplicative.ofAdd (-1, -1)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_of_periphInf :
    abelianizationMulEquiv (Group.Abelianization.of periphInf) = Multiplicative.ofAdd (-1, -1) :=
  windingHom_periphInf

/-- The inverse of `abelianizationMulEquiv` sends $(m, n)$ to
$\mathrm{ab}(g_0)^m \, \mathrm{ab}(g_1)^n$. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_ofAdd (p : ℤ × ℤ) :
    abelianizationMulEquiv.symm (Multiplicative.ofAdd p) =
      Group.Abelianization.of periph0 ^ p.1 * Group.Abelianization.of periph1 ^ p.2 := by rfl

/-- The basepoint-preserving automorphism of $\pi_1(U, 1/2)$ induced by $\alpha_{(0\,1)}(z) =
1 - z$ exchanges the two peripheral winding coordinates. -/
theorem toAdd_windingHom_homeomorphMulEquivOfEq_mob01
    (γ : FundamentalGroup ThricePuncturedSphere basePt) :
    Multiplicative.toAdd
        (windingHom (FundamentalGroup.homeomorphMulEquivOfEq mob01 mob01_basePt γ)) =
      (Multiplicative.toAdd (windingHom γ)).swap := by
  let swapAdd : ℤ × ℤ →+ ℤ × ℤ := (AddMonoidHom.snd ℤ ℤ).prod (AddMonoidHom.fst ℤ ℤ)
  have hhom :
      windingHom.comp (FundamentalGroup.homeomorphMulEquivOfEq mob01 mob01_basePt).toMonoidHom =
        (AddMonoidHom.toMultiplicative swapAdd).comp windingHom := by
    refine fundamentalGroup_hom_ext ?_ ?_
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, homeomorphMulEquivOfEq_mob01_periph0,
        MonoidHom.comp_apply, windingHom_periph1, windingHom_periph0]; rfl
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, homeomorphMulEquivOfEq_mob01_periph1,
        MonoidHom.comp_apply, windingHom_periph0, windingHom_periph1]; rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom γ)

/-- The automorphism `mob1InfMulAut` of $\pi_1(U, 1/2)$ induced by $\alpha_{(1\,2)}(z) =
z / (z - 1)$ transforms peripheral winding pairs $(m, n)$ to $(m - n, -n)$. -/
theorem toAdd_windingHom_mob1InfMulAut (γ : FundamentalGroup ThricePuncturedSphere basePt) :
    Multiplicative.toAdd (windingHom (mob1InfMulAut γ)) =
      ((Multiplicative.toAdd (windingHom γ)).1 - (Multiplicative.toAdd (windingHom γ)).2,
        -(Multiplicative.toAdd (windingHom γ)).2) := by
  let shearAdd : ℤ × ℤ →+ ℤ × ℤ :=
    (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ).prod (-AddMonoidHom.snd ℤ ℤ)
  have hhom :
      windingHom.comp mob1InfMulAut.toMonoidHom =
        (AddMonoidHom.toMultiplicative shearAdd).comp windingHom := by
    refine fundamentalGroup_hom_ext ?_ ?_
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, mob1InfMulAut_periph0,
        MonoidHom.comp_apply, windingHom_periph0]; rfl
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, mob1InfMulAut_periph1,
        MonoidHom.comp_apply, windingHom_periphInf, windingHom_periph1]; rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom γ)

/-- The inverse automorphism `mob1InfMulAut.symm` acts by the same involutive transformation
$(m, n) \mapsto (m - n, -n)$ on peripheral winding numbers. -/
theorem toAdd_windingHom_mob1InfMulAut_symm (γ : FundamentalGroup ThricePuncturedSphere basePt) :
    Multiplicative.toAdd (windingHom (mob1InfMulAut.symm γ)) =
      ((Multiplicative.toAdd (windingHom γ)).1 - (Multiplicative.toAdd (windingHom γ)).2,
        -(Multiplicative.toAdd (windingHom γ)).2) := by
  have h := toAdd_windingHom_mob1InfMulAut (mob1InfMulAut.symm γ)
  rw [MulEquiv.apply_symm_apply] at h
  ext <;> [have h1 := congrArg Prod.fst h; skip] <;> have h2 := congrArg Prod.snd h <;> omega

/-- Induced action of `mob01` on $\mathbb{Z} \times \mathbb{Z}$ under `abelianizationMulEquiv`. -/
theorem toAdd_abelianizationMulEquiv_mob01 (p : ℤ × ℤ) :
    Multiplicative.toAdd (abelianizationMulEquiv
      ((FundamentalGroup.homeomorphMulEquivOfEq mob01 mob01_basePt).abelianizationCongr
        (abelianizationMulEquiv.symm (Multiplicative.ofAdd p)))) = p.swap := by
  rw [abelianizationMulEquiv_symm_ofAdd, ← map_zpow, ← map_zpow, ← map_mul,
    Group.abelianizationCongr_of, toAdd_abelianizationMulEquiv_of,
    toAdd_windingHom_homeomorphMulEquivOfEq_mob01, map_mul, map_zpow, map_zpow]
  ext <;> simp

/-- Induced action of `mob1InfMulAut` on $\mathbb{Z} \times \mathbb{Z}$ under
`abelianizationMulEquiv`. -/
theorem toAdd_abelianizationMulEquiv_mob1InfMulAut (p : ℤ × ℤ) :
    Multiplicative.toAdd (abelianizationMulEquiv
      (mob1InfMulAut.abelianizationCongr
        (abelianizationMulEquiv.symm (Multiplicative.ofAdd p)))) = (p.1 - p.2, -p.2) := by
  rw [abelianizationMulEquiv_symm_ofAdd, ← map_zpow, ← map_zpow, ← map_mul,
    Group.abelianizationCongr_of, toAdd_abelianizationMulEquiv_of, toAdd_windingHom_mob1InfMulAut,
    map_mul, map_zpow, map_zpow]
  ext <;> simp

/-! ### Infinite-order peripheral generators, non-abelian commutator, and generic witnesses -/

/-- Winding pair of `periph0 ^ k` for $k \in \mathbb{Z}$. -/
theorem toAdd_windingHom_periph0_zpow (k : ℤ) :
    Multiplicative.toAdd (windingHom (periph0 ^ k)) = (k, 0) := by simp

/-- Winding pair of `periph1 ^ k` for $k \in \mathbb{Z}$. -/
theorem toAdd_windingHom_periph1_zpow (k : ℤ) :
    Multiplicative.toAdd (windingHom (periph1 ^ k)) = (0, k) := by simp

/-- Winding pair of `periphInf ^ k` for $k \in \mathbb{Z}$. -/
theorem toAdd_windingHom_periphInf_zpow (k : ℤ) :
    Multiplicative.toAdd (windingHom (periphInf ^ k)) = (-k, -k) := by simp

/-- An integer power of `periph0` is trivial in $\pi_1(U, 1/2)$ if and only if $k = 0$. -/
@[simp] theorem periph0_zpow_eq_one_iff {k : ℤ} : periph0 ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  simpa [Function.comp_apply] using congrArg (Prod.fst ∘ Multiplicative.toAdd ∘ windingHom) h

/-- An integer power of `periph1` is trivial in $\pi_1(U, 1/2)$ if and only if $k = 0$. -/
@[simp] theorem periph1_zpow_eq_one_iff {k : ℤ} : periph1 ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  simpa [Function.comp_apply] using congrArg (Prod.snd ∘ Multiplicative.toAdd ∘ windingHom) h

/-- An integer power of `periphInf` is trivial in $\pi_1(U, 1/2)$ if and only if $k = 0$. -/
@[simp] theorem periphInf_zpow_eq_one_iff {k : ℤ} : periphInf ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  simpa [Function.comp_apply] using congrArg (Prod.fst ∘ Multiplicative.toAdd ∘ windingHom) h

/-- The peripheral generator `periph0` is nontrivial. -/
theorem periph0_ne_one : periph0 ≠ 1 := by simpa using (periph0_zpow_eq_one_iff (k := 1)).not

/-- The peripheral generator `periph1` is nontrivial. -/
theorem periph1_ne_one : periph1 ≠ 1 := by simpa using (periph1_zpow_eq_one_iff (k := 1)).not

/-- The peripheral generator `periphInf` is nontrivial. -/
theorem periphInf_ne_one : periphInf ≠ 1 := by
  simpa using (periphInf_zpow_eq_one_iff (k := 1)).not

/-- The peripheral generators `periph0` and `periph1` are distinct. -/
theorem periph0_ne_periph1 : periph0 ≠ periph1 := fun h ↦ by
  simpa using congrArg (Prod.fst ∘ Multiplicative.toAdd ∘ windingHom) h

/-- The peripheral generators `periph0` and `periphInf` are distinct. -/
theorem periph0_ne_periphInf : periph0 ≠ periphInf := fun h ↦ by
  simpa using congrArg (Prod.fst ∘ Multiplicative.toAdd ∘ windingHom) h

/-- The peripheral generators `periph1` and `periphInf` are distinct. -/
theorem periph1_ne_periphInf : periph1 ≠ periphInf := fun h ↦ by
  simpa using congrArg (Prod.snd ∘ Multiplicative.toAdd ∘ windingHom) h

/-- The peripheral generator `periph0` has infinite order in $\pi_1(U, 1/2)$. -/
theorem not_isOfFinOrder_periph0 : ¬ IsOfFinOrder periph0 := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have := (periph0_zpow_eq_one_iff (k := (n : ℤ))).mp (by simpa [zpow_natCast] using hpow); omega

/-- The peripheral generator `periph1` has infinite order in $\pi_1(U, 1/2)$. -/
theorem not_isOfFinOrder_periph1 : ¬ IsOfFinOrder periph1 := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have := (periph1_zpow_eq_one_iff (k := (n : ℤ))).mp (by simpa [zpow_natCast] using hpow); omega

/-- The peripheral generator `periphInf` has infinite order in $\pi_1(U, 1/2)$. -/
theorem not_isOfFinOrder_periphInf : ¬ IsOfFinOrder periphInf := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have := (periphInf_zpow_eq_one_iff (k := (n : ℤ))).mp (by simpa [zpow_natCast] using hpow); omega

/-- The two peripheral generators `periph0` and `periph1` do not commute in $\pi_1(U, 1/2)$. -/
theorem periph0_mul_periph1_ne_periph1_mul_periph0 :
    periph0 * periph1 ≠ periph1 * periph0 := by
  intro hcomm
  let φ : FundamentalGroup ThricePuncturedSphere basePt →* Equiv.Perm (Fin 3) :=
    peripheralBasis.lift ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]
  have hφ : φ (periph0 * periph1) = φ (periph1 * periph0) := congrArg φ hcomm
  rw [map_mul, map_mul, show φ periph0 = Equiv.swap 0 1 by simp [φ],
    show φ periph1 = Equiv.swap 1 2 by simp [φ]] at hφ
  exact absurd hφ (by decide)

/-- The commutator $[g_0, g_1] = g_0 g_1 g_0^{-1} g_1^{-1}$ of the two peripheral generators is
nontrivial in $\pi_1(U, 1/2)$. -/
theorem commutatorElement_periph0_periph1_ne_one : ⁅periph0, periph1⁆ ≠ 1 := by
  rw [ne_eq, commutatorElement_eq_one_iff_mul_comm]
  exact periph0_mul_periph1_ne_periph1_mul_periph0

/-- The kernel of `windingHom` is the commutator subgroup of $\pi_1(U, 1/2)$. -/
theorem ker_windingHom_eq_commutator :
    windingHom.ker = commutator (FundamentalGroup ThricePuncturedSphere basePt) := by
  ext γ
  rw [MonoidHom.mem_ker, ← abelianizationMulEquiv_of,
    MulEquiv.map_eq_one_iff abelianizationMulEquiv, Group.Abelianization.of_eq_one_iff]

/-- The nontrivial peripheral commutator $[g_0, g_1]$ lies in the kernel of `windingHom`. -/
theorem commutatorElement_periph0_periph1_mem_ker_windingHom :
    ⁅periph0, periph1⁆ ∈ windingHom.ker := by
  rw [ker_windingHom_eq_commutator]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The concrete witness $z_3 = 3 \in U$ is not harmonic. -/
theorem not_isHarmonic_genericThree : ¬ IsHarmonic genericThree := by
  rw [isHarmonic_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, coe_genericThree,
    coe_basePt, coe_harmonicTwo, coe_harmonicNegOne]
  norm_num

/-- The concrete witness $z_3 = 3 \in U$ is not equianharmonic. -/
theorem not_isEquianharmonic_genericThree : ¬ IsEquianharmonic genericThree := by
  rw [isEquianharmonic_iff, coe_genericThree]; norm_num

/-- At $z_3 = 3$, the modular invariant equals $343 / 36$. -/
@[simp] theorem modularInvariant_genericThree : modularInvariant genericThree = 343 / 36 := by
  rw [modularInvariant_def, coe_genericThree]; norm_num

/-- At $z_3 = 3$, Klein's $j$-invariant equals $21952 / 9$. -/
@[simp] theorem jInvariant_genericThree : jInvariant genericThree = 21952 / 9 := by
  rw [jInvariant_def, modularInvariant_genericThree]; norm_num

/-- In $\mathbb{C}$, the anharmonic $\mathfrak{S}_3$-orbit of $z_3 = 3$ is
$\{3, -2, 3/2, 1/3, -(1 / 2), 2/3\}$. -/
theorem orbit_genericThree :
    ((↑) : ThricePuncturedSphere → ℂ) '' MulAction.orbit (Equiv.Perm (Fin 3)) genericThree =
      {3, -2, 3 / 2, 1 / 3, -(1 / 2), 2 / 3} := by
  rw [orbit_eq_six_set]
  simp only [image_insert_eq, image_singleton, coe_genericThree, coe_mob01, coe_mob1Inf,
    coe_mob0Inf, coe_mobRot, coe_mobRotInv]
  ext w; simp only [mem_insert_iff, mem_singleton_iff]; norm_num

/-- The anharmonic $\mathfrak{S}_3$-orbit of $z_3 = 3 \in U$ has full cardinality $6$. -/
theorem card_orbit_genericThree :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) genericThree) = 6 :=
  card_orbit_eq_six_iff.mpr ⟨not_isEquianharmonic_genericThree, not_isHarmonic_genericThree⟩

/-- Non-vacuity witness: there exists a harmonic point in $U$. -/
theorem exists_isHarmonic : ∃ z : ThricePuncturedSphere, IsHarmonic z := ⟨basePt, isHarmonic_basePt⟩

/-- Non-tautology witness: there exists a non-harmonic point in $U$. -/
theorem exists_not_isHarmonic :
    ∃ z : ThricePuncturedSphere, ¬ IsHarmonic z := ⟨genericThree, not_isHarmonic_genericThree⟩

/-- Non-vacuity witness: there exists an equianharmonic point in $U$. -/
theorem exists_isEquianharmonic : ∃ z : ThricePuncturedSphere, IsEquianharmonic z :=
  ⟨equianharmonicPlus, isEquianharmonic_equianharmonicPlus⟩

/-- Non-tautology witness: there exists a non-equianharmonic point in $U$. -/
theorem exists_not_isEquianharmonic : ∃ z : ThricePuncturedSphere, ¬ IsEquianharmonic z :=
  ⟨genericThree, not_isEquianharmonic_genericThree⟩

end PaperLib.ThricePuncturedSphere

end
