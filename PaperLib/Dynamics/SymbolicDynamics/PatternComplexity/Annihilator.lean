module

public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.Basic
public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.LaurentAlgebra
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Convolution, Annihilator Ideals, Algebraic Subshifts, and Line-Polynomial Periodicity

Algebraic annihilator theory for multidimensional configurations $c : G \to R$ over an additive
abelian group $G$ and a commutative ring or integral domain $R$, proved under standard Lean
axioms. Formal convolution $(f \cdot c)_n = \sum_{m \in \mathrm{supp}(f)} f_m c_{n - m}$ endows
$R^G$ with a faithful left $R[G]$-action commuting with translations and ring homomorphisms,
organizes annihilating Laurent polynomials into the annihilator ideal $\mathrm{Ann}_R(c)$ and
principal algebraic subshifts $X_f$, produces nontrivial annihilators from low pattern complexity
over any infinite additive abelian group and integral domain, forces directional periodicity of
finitary planar configurations annihilated by collinear or line Laurent polynomials, and reduces
Maurice Nivat's rectangular complexity conjecture to principal algebraic subshifts over prime
finite fields $\mathbb{F}_p$.

## Main declarations

- `PaperLib.SymbolicDynamics.groupAlgAction`, `PaperLib.SymbolicDynamics.groupAlgEndHom`,
  `PaperLib.SymbolicDynamics.comp_groupAlgAction`,
  `PaperLib.SymbolicDynamics.groupAlgAction_single_sub_one_eq_zero_iff`,
  `PaperLib.SymbolicDynamics.bivUnitMonomial_sub_one_groupAlgAction_eq_zero_iff`: formal
  convolution action of `AddMonoidAlgebra R G` on `G → R`, diamond-free ring homomorphism into
  `Module.End R (G → R)`, faithfulness on Kronecker delta configurations, coefficient
  functoriality, and equivalence between binomial annihilation $(X^t - 1) \cdot c = 0$ and
  translation periodicity $\tau_t(c) = c$.
- `PaperLib.SymbolicDynamics.configAnnihilator`, `PaperLib.SymbolicDynamics.IsFinitaryConfig`,
  `PaperLib.SymbolicDynamics.IsFinitaryConfig.groupAlgAction`: the annihilator ideal
  $\mathrm{Ann}_R(c) \subseteq R[G]$, translation invariance and ring-homomorphism transport, and
  finitary configurations closed under formal convolution.
- `PaperLib.SymbolicDynamics.algebraicSubshiftSet`, `PaperLib.SymbolicDynamics.algebraicSubshift`,
  `PaperLib.SymbolicDynamics.hasWindow_algebraicSubshift`,
  `PaperLib.SymbolicDynamics.isOfFiniteType_algebraicSubshift`: principal algebraic subshifts
  $X_f$, bounded-window forbidden-pattern presentation on $-\mathrm{supp}(f)$ over discrete rings,
  and finite-type property when $R$ is finite and discrete.
- `PaperLib.SymbolicDynamics.exists_ne_zero_mem_configAnnihilator_of_hasLowComplexityAt`,
  `PaperLib.SymbolicDynamics.exists_ne_zero_mem_configAnnihilator_of_hasLowComplexity`,
  `PaperLib.SymbolicDynamics.hasHighComplexity_of_configAnnihilator_eq_bot`: Kari–Szabados
  low-complexity annihilator theorem over arbitrary integral domains and infinite additive abelian
  groups, via fraction-field dimension counting and denominator clearing.
- `PaperLib.SymbolicDynamics.exists_pos_nsmul_period_of_collinear_annihilator`,
  `PaperLib.SymbolicDynamics.isPeriodicInDir_of_collinear_annihilator`,
  `PaperLib.SymbolicDynamics.IsLinePolynomialInDir.isPeriodicInDir_of_mem_configAnnihilator`,
  `PaperLib.SymbolicDynamics.IsLinePolynomialInDir.hasGeneralizedNivatProperty_algebraicSubshiftSet`
  gives bidirectional linear-recurrence determinism and uniform factorial periodicity for finitary
  planar configurations annihilated by collinear or line Laurent polynomials over integral domains.
- `PaperLib.SymbolicDynamics.nivatConjecture_iff_algebraicSubshifts_zmod`: equivalence of Nivat's
  conjecture with periodicity of low-rectangular-complexity configurations inside principal
  algebraic subshifts $X_f \subseteq \mathbb{F}_p^{\mathbb{Z}^2}$ across all primes $p$.
-/

public section

open scoped BigOperators

namespace PaperLib.SymbolicDynamics

open _root_.SymbolicDynamics

/-! ### 1. Formal Convolution, Endomorphism Ring Homomorphism, and Translation Binomials -/

section FormalConvolution

/-- Formal convolution $(f \cdot c)_n = \sum_{m \in \mathrm{supp}(f)} f_m c_{n - m}$ of an additive
group algebra element $f \in R[G]$ with a configuration $c : G \to R$. -/
@[expose] noncomputable def groupAlgAction {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) (c : G → R) : G → R :=
  fun n ↦ f.coeff.sum fun m a ↦ a * c (n - m)

/-- Unfolding lemma for `groupAlgAction`. -/
theorem groupAlgAction_def {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction f c = fun n ↦ f.coeff.sum fun m a ↦ a * c (n - m) :=
  rfl

/-- Pointwise evaluation of `groupAlgAction`. -/
@[grind =]
theorem groupAlgAction_apply {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) (c : G → R) (n : G) :
    groupAlgAction f c n = f.coeff.sum fun m a ↦ a * c (n - m) :=
  rfl

/-- Expansion of `groupAlgAction f c n` as an explicit finite sum over `f.coeff.support`. -/
theorem groupAlgAction_apply_sum_support {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) (c : G → R) (n : G) :
    groupAlgAction f c n = ∑ m ∈ f.coeff.support, f.coeff m * c (n - m) :=
  rfl

/-- Acting by $0 \in R[G]$ annihilates every configuration. -/
@[simp]
theorem groupAlgAction_zero_left {G R : Type*} [AddCommGroup G] [Semiring R] (c : G → R) :
    groupAlgAction (0 : AddMonoidAlgebra R G) c = 0 := by
  ext _
  simp [groupAlgAction_apply]

/-- Every group algebra element maps the zero configuration to zero. -/
@[simp]
theorem groupAlgAction_zero_right {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) :
    groupAlgAction f (0 : G → R) = 0 := by
  ext n
  simp [groupAlgAction_apply, Finsupp.sum]

/-- Acting by a single monomial $a X^m \in R[G]$ scales right translation $\tau_m(c)$ by $a$. -/
@[simp]
theorem groupAlgAction_single {G R : Type*} [AddCommGroup G] [Semiring R]
    (m : G) (a : R) (c : G → R) :
    groupAlgAction (AddMonoidAlgebra.single m a) c = a • configTranslate m c := by
  ext n
  rw [groupAlgAction_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  rfl

/-- Pointwise formula for acting by a single monomial $a X^m \in R[G]$. -/
theorem groupAlgAction_single_apply {G R : Type*} [AddCommGroup G] [Semiring R]
    (m : G) (a : R) (c : G → R) (n : G) :
    groupAlgAction (AddMonoidAlgebra.single m a) c n = a * c (n - m) := by
  rw [groupAlgAction_single]
  rfl

/-- Acting by a monic monomial $X^t \in R[G]$ coincides with right translation $\tau_t$. -/
theorem groupAlgAction_single_one {G R : Type*} [AddCommGroup G] [Semiring R]
    (t : G) (c : G → R) :
    groupAlgAction (AddMonoidAlgebra.single t (1 : R)) c = configTranslate t c := by
  rw [groupAlgAction_single, one_smul]

/-- Acting by $1 \in R[G]$ is the identity on $R^G$. -/
@[simp]
theorem groupAlgAction_one_left {G R : Type*} [AddCommGroup G] [Semiring R] (c : G → R) :
    groupAlgAction (1 : AddMonoidAlgebra R G) c = c := by
  rw [AddMonoidAlgebra.one_def, groupAlgAction_single_one, configTranslate_zero]

/-- Left additivity of `groupAlgAction` in the group algebra argument. -/
theorem groupAlgAction_add_left {G R : Type*} [AddCommGroup G] [Semiring R]
    (f g : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction (f + g) c = groupAlgAction f c + groupAlgAction g c := by
  ext n
  rw [groupAlgAction_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  rfl

/-- Right additivity of `groupAlgAction` in the configuration argument. -/
theorem groupAlgAction_add_right {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) (c₁ c₂ : G → R) :
    groupAlgAction f (c₁ + c₂) = groupAlgAction f c₁ + groupAlgAction f c₂ := by
  ext n
  simp only [groupAlgAction_apply_sum_support, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication compatibility on the right over a commutative semiring. -/
theorem groupAlgAction_smul_right {G R : Type*} [AddCommGroup G] [CommSemiring R]
    (r : R) (f : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction f (r • c) = r • groupAlgAction f c := by
  ext n
  simp only [groupAlgAction_apply_sum_support, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Scalar-multiplication compatibility on the left in `AddMonoidAlgebra R G`. -/
theorem groupAlgAction_smul_left {G R : Type*} [AddCommGroup G] [Semiring R]
    (r : R) (f : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction (r • f) c = r • groupAlgAction f c := by
  ext n
  rw [Pi.smul_apply, smul_eq_mul, groupAlgAction_apply, groupAlgAction_apply_sum_support,
    AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (fun _ ↦ zero_mul _),
    Finsupp.sum, Finset.mul_sum]
  simp only [mul_assoc]

/-- Left negation law for `groupAlgAction` over a ring. -/
@[simp]
theorem groupAlgAction_neg_left {G R : Type*} [AddCommGroup G] [Ring R]
    (f : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction (-f) c = -groupAlgAction f c := by
  ext n
  rw [Pi.neg_apply, groupAlgAction_apply, groupAlgAction_apply_sum_support,
    AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (fun _ ↦ zero_mul _), Finsupp.sum]
  simp only [neg_mul, Finset.sum_neg_distrib]

/-- Right negation law for `groupAlgAction` over a ring. -/
@[simp]
theorem groupAlgAction_neg_right {G R : Type*} [AddCommGroup G] [Ring R]
    (f : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction f (-c) = -groupAlgAction f c := by
  ext n
  simp only [groupAlgAction_apply_sum_support, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Left subtraction law for `groupAlgAction` over a ring. -/
theorem groupAlgAction_sub_left {G R : Type*} [AddCommGroup G] [Ring R]
    (f g : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction (f - g) c = groupAlgAction f c - groupAlgAction g c := by
  rw [sub_eq_add_neg, groupAlgAction_add_left, groupAlgAction_neg_left, sub_eq_add_neg]

/-- Right subtraction law for `groupAlgAction` over a ring. -/
theorem groupAlgAction_sub_right {G R : Type*} [AddCommGroup G] [Ring R]
    (f : AddMonoidAlgebra R G) (c₁ c₂ : G → R) :
    groupAlgAction f (c₁ - c₂) = groupAlgAction f c₁ - groupAlgAction f c₂ := by
  rw [sub_eq_add_neg, groupAlgAction_add_right, groupAlgAction_neg_right, sub_eq_add_neg]

/-- Associativity of formal convolution with multiplication in `AddMonoidAlgebra R G`:
$(f g) \cdot c = f \cdot (g \cdot c)$. -/
theorem groupAlgAction_mul {G R : Type*} [AddCommGroup G] [Semiring R]
    (f g : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction (f * g) c = groupAlgAction f (groupAlgAction g c) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, groupAlgAction_add_left, groupAlgAction_add_left, ih₁, ih₂]
  | single m₁ a₁ =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, groupAlgAction_add_left, groupAlgAction_add_left,
        groupAlgAction_add_right, ih₁, ih₂]
    | single m₂ a₂ =>
      ext n
      simp only [AddMonoidAlgebra.single_mul_single, groupAlgAction_single, Pi.smul_apply,
        configTranslate_apply, smul_eq_mul, mul_assoc, sub_sub]

/-- Formal convolution commutes with right translation `configTranslate`. -/
theorem groupAlgAction_configTranslate {G R : Type*} [AddCommGroup G] [Semiring R]
    (t : G) (f : AddMonoidAlgebra R G) (c : G → R) :
    configTranslate t (groupAlgAction f c) = groupAlgAction f (configTranslate t c) := by
  ext n
  simp only [configTranslate_apply, groupAlgAction_apply_sum_support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sub_right_comm]

/-- Formal convolution commutes with the symbolic-dynamics left shift `FullShift.shift`. -/
theorem groupAlgAction_shift {G R : Type*} [AddCommGroup G] [Semiring R]
    (g : G) (f : AddMonoidAlgebra R G) (c : G → R) :
    FullShift.shift g (groupAlgAction f c) = groupAlgAction f (FullShift.shift g c) := by
  ext n
  simp only [FullShift.shift_apply, groupAlgAction_apply_sum_support, add_sub_assoc]

/-- Action of a finite sum in `AddMonoidAlgebra R G` on a configuration. -/
theorem groupAlgAction_finset_sum {G R ι : Type*} [AddCommGroup G] [Semiring R]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R G) (c : G → R) :
    groupAlgAction (∑ i ∈ s, f i) c = ∑ i ∈ s, groupAlgAction (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, groupAlgAction_add_left, ih]

/-- Formal convolution of any $f \in R[G]$ with a constant configuration $(n \mapsto b)$ produces
the constant configuration with value $(\sum_{m \in \mathrm{supp}(f)} f_m) b$. -/
theorem groupAlgAction_const {G R : Type*} [AddCommGroup G] [Semiring R]
    (f : AddMonoidAlgebra R G) (b : R) :
    groupAlgAction f (fun _ : G ↦ b) = fun _ ↦ (∑ m ∈ f.coeff.support, f.coeff m) * b := by
  ext n
  rw [groupAlgAction_apply_sum_support, Finset.sum_mul]

/-- Diamond-free $R$-linear endomorphism ring homomorphism $R[G] \to \mathrm{End}_R(R^G)$ sending
each $f \in R[G]$ to the formal convolution operator $c \mapsto f \cdot c$. -/
noncomputable def groupAlgEndHom (G R : Type*) [AddCommGroup G] [CommSemiring R] :
    AddMonoidAlgebra R G →+* Module.End R (G → R) where
  toFun f :=
    { toFun := groupAlgAction f
      map_add' := by intro c₁ c₂; exact groupAlgAction_add_right f c₁ c₂
      map_smul' := by intro r c; simpa using groupAlgAction_smul_right r f c }
  map_one' := by refine LinearMap.ext fun c ↦ groupAlgAction_one_left c
  map_mul' := by intro f g; refine LinearMap.ext fun c ↦ groupAlgAction_mul f g c
  map_zero' := by refine LinearMap.ext fun c ↦ groupAlgAction_zero_left c
  map_add' := by intro f g; refine LinearMap.ext fun c ↦ groupAlgAction_add_left f g c

/-- Evaluation of `groupAlgEndHom` on an algebra element and configuration. -/
@[simp, grind =]
theorem groupAlgEndHom_apply (G R : Type*) [AddCommGroup G] [CommSemiring R]
    (f : AddMonoidAlgebra R G) (c : G → R) :
    groupAlgEndHom G R f c = groupAlgAction f c := by
  ext n
  rfl

/-- Formal convolution of $f \in R[G]$ with the Kronecker delta
$\delta_0 = \mathrm{Pi.single}\ 0\ 1$ recovers the coefficient function $n \mapsto f_n$. -/
theorem groupAlgAction_piSingle_zero_one {G R : Type*} [AddCommGroup G] [Semiring R]
    [DecidableEq G] (f : AddMonoidAlgebra R G) (n : G) :
    groupAlgAction f (Pi.single (0 : G) (1 : R)) n = f.coeff n := by
  rw [groupAlgAction_apply_sum_support]
  by_cases hn : n ∈ f.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [Pi.single_eq_of_ne (sub_ne_zero.mpr (Ne.symm hmn))]
    · intro hnot
      exact absurd hn hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hn]
    intro m hm
    have hmn : n ≠ m := fun h ↦ hn (h ▸ hm)
    simp [Pi.single_eq_of_ne (sub_ne_zero.mpr hmn)]

/-- The formal convolution representation `groupAlgEndHom G R` is faithful (injective). -/
theorem groupAlgEndHom_injective (G R : Type*) [AddCommGroup G] [CommSemiring R] :
    Function.Injective (groupAlgEndHom G R) := by
  classical
  intro f g hfg
  ext n
  have heval := congr_fun (LinearMap.congr_fun hfg (Pi.single (0 : G) (1 : R))) n
  rwa [groupAlgEndHom_apply, groupAlgEndHom_apply,
    groupAlgAction_piSingle_zero_one, groupAlgAction_piSingle_zero_one] at heval

/-- Functoriality of formal convolution under a ring homomorphism $\varphi : R \to S$:
$\varphi \circ (f \cdot c) = (\varphi_* f) \cdot (\varphi \circ c)$. -/
theorem comp_groupAlgAction {G R S : Type*} [AddCommGroup G] [Semiring R] [Semiring S]
    (φ : R →+* S) (f : AddMonoidAlgebra R G) (c : G → R) :
    φ ∘ groupAlgAction f c = groupAlgAction (AddMonoidAlgebra.mapRingHom G φ f) (φ ∘ c) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    ext n
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    ext n
    have h₁ := congr_fun ih₁ n
    have h₂ := congr_fun ih₂ n
    simp only [Function.comp_apply, map_add, groupAlgAction_add_left, Pi.add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | single m a =>
    ext n
    simp [Function.comp_apply, AddMonoidAlgebra.mapRingHom_single, groupAlgAction_single]

/-- Bivariate specialization of `comp_groupAlgAction` using `mapBivariateLaurent`. -/
theorem comp_groupAlgAction_bivariateLaurent {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (f : BivariateLaurent R) (c : ℤ × ℤ → R) :
    φ ∘ groupAlgAction f c = groupAlgAction (mapBivariateLaurent φ f) (φ ∘ c) :=
  comp_groupAlgAction φ f c

/-- Action of `bivMonomial R p a` on a planar configuration. -/
@[simp]
theorem groupAlgAction_bivMonomial {R : Type*} [Semiring R]
    (p : ℤ × ℤ) (a : R) (c : ℤ × ℤ → R) :
    groupAlgAction (bivMonomial R p a) c = a • configTranslate p c := by
  rw [bivMonomial_def, groupAlgAction_single]

/-- Pointwise action of `bivMonomial R p a` on a planar configuration. -/
theorem groupAlgAction_bivMonomial_apply {R : Type*} [Semiring R]
    (p : ℤ × ℤ) (a : R) (c : ℤ × ℤ → R) (n : ℤ × ℤ) :
    groupAlgAction (bivMonomial R p a) c n = a * c (n - p) := by
  rw [groupAlgAction_bivMonomial]
  rfl

/-- Action of a monic bivariate Laurent monomial `bivUnitMonomial R p` equals `configTranslate p`.
-/
@[simp]
theorem groupAlgAction_bivUnitMonomial {R : Type*} [Semiring R]
    (p : ℤ × ℤ) (c : ℤ × ℤ → R) :
    groupAlgAction (bivUnitMonomial R p) c = configTranslate p c := by
  rw [bivUnitMonomial_def, groupAlgAction_bivMonomial, one_smul]

/-- Action of `bivX R` shifts horizontally by $(1, 0)$. -/
@[simp]
theorem groupAlgAction_bivX {R : Type*} [Semiring R] (c : ℤ × ℤ → R) :
    groupAlgAction (bivX R) c = configTranslate (1, 0) c := by
  rw [bivX_def, groupAlgAction_bivUnitMonomial]

/-- Action of `bivY R` shifts vertically by $(0, 1)$. -/
@[simp]
theorem groupAlgAction_bivY {R : Type*} [Semiring R] (c : ℤ × ℤ → R) :
    groupAlgAction (bivY R) c = configTranslate (0, 1) c := by
  rw [bivY_def, groupAlgAction_bivUnitMonomial]

/-- Over any ring $R$, the difference binomial $X^t - 1 \in R[G]$ annihilates $c : G \to R$ if and
only if $\tau_t(c) = c$. -/
theorem groupAlgAction_single_sub_one_eq_zero_iff {G R : Type*} [AddCommGroup G] [Ring R]
    (t : G) (c : G → R) :
    groupAlgAction (AddMonoidAlgebra.single t (1 : R) - 1) c = 0 ↔ configTranslate t c = c := by
  rw [groupAlgAction_sub_left, groupAlgAction_single_one, groupAlgAction_one_left, sub_eq_zero]

/-- Over any ring $R$, the bivariate difference binomial $X^{t_1} Y^{t_2} - 1$ annihilates
$c : \mathbb{Z}^2 \to R$ if and only if $\tau_t(c) = c$. -/
theorem bivUnitMonomial_sub_one_groupAlgAction_eq_zero_iff {R : Type*} [Ring R]
    (t : ℤ × ℤ) (c : ℤ × ℤ → R) :
    groupAlgAction (bivUnitMonomial R t - 1) c = 0 ↔ configTranslate t c = c := by
  rw [groupAlgAction_sub_left, groupAlgAction_bivUnitMonomial, groupAlgAction_one_left, sub_eq_zero]

end FormalConvolution

/-! ### 2. Configuration Annihilator Ideals and Finitary Configurations -/

section AnnihilatorAndFinitary

/-- The annihilator ideal $\mathrm{Ann}_R(c) = \{f \in R[G] \mid f \cdot c = 0\}$ of a configuration
$c : G \to R$ over a commutative ring $R$. -/
noncomputable def configAnnihilator {G : Type*} [AddCommGroup G] (R : Type*) [CommRing R]
    (c : G → R) : Ideal (AddMonoidAlgebra R G) where
  carrier := {f | groupAlgAction f c = 0}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [groupAlgAction_add_left, hf, hg, add_zero]
  zero_mem' := by
    simp
  smul_mem' := by
    intro f g hg
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hg ⊢
    rw [groupAlgAction_mul, hg, groupAlgAction_zero_right]

/-- Underlying carrier of `configAnnihilator`. -/
theorem configAnnihilator_def {G : Type*} [AddCommGroup G] (R : Type*) [CommRing R] (c : G → R) :
    (configAnnihilator R c : Set (AddMonoidAlgebra R G)) = {f | groupAlgAction f c = 0} := by
  ext f
  rfl

/-- Membership characterization for `configAnnihilator`. -/
@[simp, grind =]
theorem mem_configAnnihilator_iff {G R : Type*} [AddCommGroup G] [CommRing R]
    {c : G → R} {f : AddMonoidAlgebra R G} :
    f ∈ configAnnihilator R c ↔ groupAlgAction f c = 0 :=
  Iff.rfl

/-- `configAnnihilator R c` coincides with the kernel of the evaluation homomorphism
`f ↦ groupAlgEndHom G R f c`. -/
theorem mem_configAnnihilator_iff_groupAlgEndHom {G R : Type*} [AddCommGroup G] [CommRing R]
    {c : G → R} {f : AddMonoidAlgebra R G} :
    f ∈ configAnnihilator R c ↔ groupAlgEndHom G R f c = 0 :=
  Iff.rfl

/-- The annihilator ideal of the zero configuration is the unit ideal $\top$. -/
@[simp]
theorem configAnnihilator_zero {G : Type*} [AddCommGroup G] (R : Type*) [CommRing R] :
    configAnnihilator R (0 : G → R) = ⊤ := by
  ext f
  simp

/-- The annihilator ideal of $c$ equals $\top$ if and only if $c = 0$. -/
@[simp]
theorem configAnnihilator_eq_top_iff {G R : Type*} [AddCommGroup G] [CommRing R] {c : G → R} :
    configAnnihilator R c = ⊤ ↔ c = 0 := by
  rw [Ideal.eq_top_iff_one, mem_configAnnihilator_iff, groupAlgAction_one_left]

/-- Pushing an annihilator $f \in \mathrm{Ann}_R(c)$ forward along a ring homomorphism
$\varphi : R \to S$ yields an annihilator of $\varphi \circ c$. -/
theorem mem_configAnnihilator_map_of_mem {G R S : Type*} [AddCommGroup G] [CommRing R] [CommRing S]
    (φ : R →+* S) {c : G → R} {f : AddMonoidAlgebra R G} (hf : f ∈ configAnnihilator R c) :
    AddMonoidAlgebra.mapRingHom G φ f ∈ configAnnihilator S (φ ∘ c) := by
  rw [mem_configAnnihilator_iff] at hf ⊢
  rw [← comp_groupAlgAction, hf]
  ext n
  simp

/-- Bivariate specialization of `mem_configAnnihilator_map_of_mem` via `mapBivariateLaurent`. -/
theorem mem_configAnnihilator_mapBivariateLaurent_of_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {c : ℤ × ℤ → R} {f : BivariateLaurent R} (hf : f ∈ configAnnihilator R c) :
    mapBivariateLaurent φ f ∈ configAnnihilator S (φ ∘ c) :=
  mem_configAnnihilator_map_of_mem φ hf

/-- Right translation preserves the annihilator ideal: $\mathrm{Ann}_R(\tau_t(c)) =
\mathrm{Ann}_R(c)$. -/
@[simp]
theorem configAnnihilator_configTranslate {G R : Type*} [AddCommGroup G] [CommRing R]
    (t : G) (c : G → R) :
    configAnnihilator R (configTranslate t c) = configAnnihilator R c := by
  ext f
  simp only [mem_configAnnihilator_iff, ← groupAlgAction_configTranslate]
  exact ⟨fun h ↦ configTranslate_injective t (h.trans rfl), fun h ↦ by rw [h]; rfl⟩

/-- Negating a configuration preserves its annihilator ideal. -/
@[simp]
theorem configAnnihilator_neg {G R : Type*} [AddCommGroup G] [CommRing R] (c : G → R) :
    configAnnihilator R (-c) = configAnnihilator R c := by
  ext f
  simp

/-- Annihilator containment under formal convolution: $\mathrm{Ann}_R(c) \le
\mathrm{Ann}_R(g \cdot c)$. -/
theorem configAnnihilator_le_groupAlgAction {G R : Type*} [AddCommGroup G] [CommRing R]
    (g : AddMonoidAlgebra R G) (c : G → R) :
    configAnnihilator R c ≤ configAnnihilator R (groupAlgAction g c) := by
  intro f hf
  rw [mem_configAnnihilator_iff] at hf ⊢
  rw [← groupAlgAction_mul, mul_comm, groupAlgAction_mul, hf, groupAlgAction_zero_right]

/-- A translation binomial $X^t - 1$ belongs to $\mathrm{Ann}_R(c)$ if and only if
$\tau_t(c) = c$. -/
theorem single_sub_one_mem_configAnnihilator_iff {G R : Type*} [AddCommGroup G] [CommRing R]
    (t : G) (c : G → R) :
    AddMonoidAlgebra.single t (1 : R) - 1 ∈ configAnnihilator R c ↔ configTranslate t c = c := by
  rw [mem_configAnnihilator_iff, groupAlgAction_single_sub_one_eq_zero_iff]

/-- A bivariate translation binomial $X^{t_1} Y^{t_2} - 1$ belongs to $\mathrm{Ann}_R(c)$ if and
only if $\tau_t(c) = c$. -/
theorem bivUnitMonomial_sub_one_mem_configAnnihilator_iff {R : Type*} [CommRing R]
    (t : ℤ × ℤ) (c : ℤ × ℤ → R) :
    bivUnitMonomial R t - 1 ∈ configAnnihilator R c ↔ configTranslate t c = c := by
  rw [mem_configAnnihilator_iff, bivUnitMonomial_sub_one_groupAlgAction_eq_zero_iff]

/-- The annihilator ideal of the Kronecker delta configuration
$\delta_0 = \mathrm{Pi.single}\ 0\ 1$ is the zero ideal $\bot$. -/
@[simp]
theorem configAnnihilator_piSingle_zero_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    (R : Type*) [CommRing R] :
    configAnnihilator R (Pi.single (0 : G) (1 : R)) = ⊥ := by
  ext f
  simp only [mem_configAnnihilator_iff, Ideal.mem_bot]
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ groupAlgAction_zero_left _⟩
  ext n
  have hn := congr_fun hf n
  rwa [groupAlgAction_piSingle_zero_one, Pi.zero_apply] at hn

/-- A configuration $c : G \to R$ is finitary if its image $c(G) \subseteq R$ is finite. -/
@[expose] def IsFinitaryConfig {G R : Type*} (c : G → R) : Prop :=
  (Set.range c).Finite

/-- Unfolding lemma for `IsFinitaryConfig`. -/
theorem isFinitaryConfig_def {G R : Type*} (c : G → R) :
    IsFinitaryConfig c = (Set.range c).Finite :=
  rfl

/-- Equivalence characterization of `IsFinitaryConfig`. -/
@[grind =]
theorem isFinitaryConfig_iff {G R : Type*} {c : G → R} :
    IsFinitaryConfig c ↔ (Set.range c).Finite :=
  Iff.rfl

/-- Every configuration taking values in a finite alphabet is finitary. -/
theorem IsFinitaryConfig.of_finite {G R : Type*} [Finite R] (c : G → R) :
    IsFinitaryConfig c :=
  Set.toFinite (Set.range c)

/-- Constant configurations are finitary. -/
theorem isFinitaryConfig_const {G R : Type*} (a : R) :
    IsFinitaryConfig (fun _ : G ↦ a) := by
  refine (Set.finite_singleton a).subset ?_
  rintro _ ⟨_, rfl⟩
  exact Set.mem_singleton a

/-- Post-composition with any map preserves finitariness. -/
theorem IsFinitaryConfig.comp {G R S : Type*} {c : G → R} (hc : IsFinitaryConfig c) (g : R → S) :
    IsFinitaryConfig (g ∘ c) := by
  rw [isFinitaryConfig_iff, Set.range_comp]
  exact hc.image g

/-- Post-composition with an injective map preserves and reflects finitariness. -/
theorem isFinitaryConfig_comp_iff_of_injective {G R S : Type*} {g : R → S}
    (hg : Function.Injective g) {c : G → R} :
    IsFinitaryConfig (g ∘ c) ↔ IsFinitaryConfig c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp g⟩
  rw [isFinitaryConfig_iff, Set.range_comp] at h
  exact h.of_finite_image hg.injOn

/-- Right translation preserves the range of a configuration. -/
@[simp]
theorem range_configTranslate {G A : Type*} [AddCommGroup G] (t : G) (c : G → A) :
    Set.range (configTranslate t c) = Set.range c := by
  ext r
  simp only [Set.mem_range, configTranslate_apply]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n - t, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n + t, by simpa using hn⟩⟩

/-- Right translation preserves and reflects finitariness. -/
theorem isFinitaryConfig_configTranslate_iff {G R : Type*} [AddCommGroup G] (t : G) (c : G → R) :
    IsFinitaryConfig (configTranslate t c) ↔ IsFinitaryConfig c := by
  simp [isFinitaryConfig_iff]

/-- Low complexity on any finite shape implies finitariness. -/
theorem HasLowComplexityAt.isFinitaryConfig {G R : Type*} [AddCommGroup G]
    {c : G → R} {D : Finset G} (h : HasLowComplexityAt c D) :
    IsFinitaryConfig c :=
  h.finite_range.1

/-- Low pattern complexity implies finitariness. -/
theorem HasLowComplexity.isFinitaryConfig {G R : Type*} [AddCommGroup G]
    {c : G → R} (h : HasLowComplexity c) :
    IsFinitaryConfig c :=
  h.finite_range

/-- Formal convolution preserves finitariness: if $c : G \to R$ takes finitely many values, then
$f \cdot c$ also takes finitely many values, since $(f \cdot c)_n$ depends only on the restriction
of $c$ to $n - \mathrm{supp}(f)$. -/
theorem IsFinitaryConfig.groupAlgAction {G R : Type*} [AddCommGroup G] [Semiring R]
    {c : G → R} (hc : IsFinitaryConfig c) (f : AddMonoidAlgebra R G) :
    IsFinitaryConfig (groupAlgAction f c) := by
  let S := f.coeff.support
  let E := Set.range c
  have : Finite E := hc.to_subtype
  let evalPat : (S → E) → R := fun w ↦ ∑ m : S, f.coeff m.1 * (w m).1
  refine (Set.finite_range evalPat).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨fun m ↦ ⟨c (n - m.1), n - m.1, rfl⟩, ?_⟩
  change ∑ m ∈ S.attach, f.coeff m.1 * c (n - m.1) =
    ∑ m ∈ S, f.coeff m * c (n - m)
  exact Finset.sum_attach S fun m ↦ f.coeff m * c (n - m)

/-- The Kronecker delta configuration $\mathrm{Pi.single}\ g\ a$ on an additive group is finitary.
-/
theorem isFinitaryConfig_piSingle {G R : Type*} [Zero R] [DecidableEq G] (g : G) (a : R) :
    IsFinitaryConfig (Pi.single g a) := by
  refine (({a, 0} : Set R).toFinite).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hng : n = g
  · subst hng; simp
  · simp [Pi.single_eq_of_ne hng]

end AnnihilatorAndFinitary

/-! ### 3. Principal Algebraic Subshifts and Finite-Type Presentations -/

section AlgebraicSubshifts

/-- The underlying configuration set $X_f = \{c \in R^G \mid f \cdot c = 0\}$ of the principal
algebraic subshift defined by $f \in R[G]$. -/
@[expose] def algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    (f : AddMonoidAlgebra R G) : Set (G → R) :=
  {c | groupAlgAction f c = 0}

/-- Unfolding lemma for `algebraicSubshiftSet`. -/
theorem algebraicSubshiftSet_def {G R : Type*} [AddCommGroup G] [CommRing R]
    (f : AddMonoidAlgebra R G) :
    algebraicSubshiftSet f = {c | groupAlgAction f c = 0} :=
  rfl

/-- Membership characterization for `algebraicSubshiftSet`. -/
@[simp, grind =]
theorem mem_algebraicSubshiftSet_iff {G R : Type*} [AddCommGroup G] [CommRing R]
    {f : AddMonoidAlgebra R G} {c : G → R} :
    c ∈ algebraicSubshiftSet f ↔ groupAlgAction f c = 0 :=
  Iff.rfl

/-- Duality between `algebraicSubshiftSet` and `configAnnihilator`: $c \in X_f \iff
f \in \mathrm{Ann}_R(c)$. -/
theorem mem_algebraicSubshiftSet_iff_mem_configAnnihilator {G R : Type*}
    [AddCommGroup G] [CommRing R] {f : AddMonoidAlgebra R G} {c : G → R} :
    c ∈ algebraicSubshiftSet f ↔ f ∈ configAnnihilator R c :=
  Iff.rfl

/-- The principal algebraic subshift of $0$ is the full configuration space $R^G$. -/
@[simp]
theorem algebraicSubshiftSet_zero {G R : Type*} [AddCommGroup G] [CommRing R] :
    algebraicSubshiftSet (0 : AddMonoidAlgebra R G) = Set.univ := by
  ext c
  simp

/-- The principal algebraic subshift of $1$ consists solely of the zero configuration. -/
@[simp]
theorem algebraicSubshiftSet_one {G R : Type*} [AddCommGroup G] [CommRing R] :
    algebraicSubshiftSet (1 : AddMonoidAlgebra R G) = {0} := by
  ext c
  simp

/-- The zero configuration belongs to every principal algebraic subshift $X_f$. -/
theorem zero_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    (f : AddMonoidAlgebra R G) :
    (0 : G → R) ∈ algebraicSubshiftSet f := by
  simp

/-- Closure of `algebraicSubshiftSet f` under addition of configurations. -/
theorem add_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    {f : AddMonoidAlgebra R G} {c₁ c₂ : G → R}
    (hc₁ : c₁ ∈ algebraicSubshiftSet f) (hc₂ : c₂ ∈ algebraicSubshiftSet f) :
    c₁ + c₂ ∈ algebraicSubshiftSet f := by
  rw [mem_algebraicSubshiftSet_iff] at hc₁ hc₂ ⊢
  rw [groupAlgAction_add_right, hc₁, hc₂, add_zero]

/-- Closure of `algebraicSubshiftSet f` under negation of configurations. -/
theorem neg_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    {f : AddMonoidAlgebra R G} {c : G → R} (hc : c ∈ algebraicSubshiftSet f) :
    -c ∈ algebraicSubshiftSet f := by
  rw [mem_algebraicSubshiftSet_iff] at hc ⊢
  rw [groupAlgAction_neg_right, hc, neg_zero]

/-- Closure of `algebraicSubshiftSet f` under subtraction of configurations. -/
theorem sub_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    {f : AddMonoidAlgebra R G} {c₁ c₂ : G → R}
    (hc₁ : c₁ ∈ algebraicSubshiftSet f) (hc₂ : c₂ ∈ algebraicSubshiftSet f) :
    c₁ - c₂ ∈ algebraicSubshiftSet f := by
  rw [sub_eq_add_neg]
  exact add_mem_algebraicSubshiftSet hc₁ (neg_mem_algebraicSubshiftSet hc₂)

/-- Closure of `algebraicSubshiftSet f` under scalar multiplication by $R$. -/
theorem smul_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    (r : R) {f : AddMonoidAlgebra R G} {c : G → R} (hc : c ∈ algebraicSubshiftSet f) :
    r • c ∈ algebraicSubshiftSet f := by
  rw [mem_algebraicSubshiftSet_iff] at hc ⊢
  rw [groupAlgAction_smul_right, hc, smul_zero]

/-- Closure of `algebraicSubshiftSet f` under right translation `configTranslate`. -/
theorem configTranslate_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    (t : G) {f : AddMonoidAlgebra R G} {c : G → R} (hc : c ∈ algebraicSubshiftSet f) :
    configTranslate t c ∈ algebraicSubshiftSet f := by
  rw [mem_algebraicSubshiftSet_iff] at hc ⊢
  rw [← groupAlgAction_configTranslate, hc]
  rfl

/-- Closure of `algebraicSubshiftSet f` under left shift `FullShift.shift`. -/
theorem shift_mem_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    (g : G) {f : AddMonoidAlgebra R G} {c : G → R} (hc : c ∈ algebraicSubshiftSet f) :
    FullShift.shift g c ∈ algebraicSubshiftSet f := by
  rw [mem_algebraicSubshiftSet_iff] at hc ⊢
  rw [← groupAlgAction_shift, hc]
  rfl

/-- Right-factor monotonicity of principal algebraic subshifts: $X_g \subseteq X_{f g}$. -/
theorem algebraicSubshiftSet_mul_subset_right {G R : Type*} [AddCommGroup G] [CommRing R]
    (f g : AddMonoidAlgebra R G) :
    algebraicSubshiftSet g ⊆ algebraicSubshiftSet (f * g) := by
  intro c hc
  rw [mem_algebraicSubshiftSet_iff] at hc ⊢
  rw [groupAlgAction_mul, hc, groupAlgAction_zero_right]

/-- Left-factor monotonicity of principal algebraic subshifts: $X_f \subseteq X_{f g}$. -/
theorem algebraicSubshiftSet_mul_subset_left {G R : Type*} [AddCommGroup G] [CommRing R]
    (f g : AddMonoidAlgebra R G) :
    algebraicSubshiftSet f ⊆ algebraicSubshiftSet (f * g) := by
  rw [mul_comm]
  exact algebraicSubshiftSet_mul_subset_right g f

/-- Divisibility reverses inclusion of principal algebraic subshifts: if $g \mid h$, then
$X_g \subseteq X_h$. -/
theorem algebraicSubshiftSet_subset_of_dvd {G R : Type*} [AddCommGroup G] [CommRing R]
    {g h : AddMonoidAlgebra R G} (hdvd : g ∣ h) :
    algebraicSubshiftSet g ⊆ algebraicSubshiftSet h := by
  rcases hdvd with ⟨q, rfl⟩
  exact algebraicSubshiftSet_mul_subset_left g q

/-- When $R$ carries the discrete topology, each coordinate functional $c \mapsto (f \cdot c)_n$ is
continuous in the product topology on $G \to R$. -/
@[fun_prop]
theorem continuous_groupAlgAction_apply {G R : Type*} [AddCommGroup G] [Semiring R]
    [TopologicalSpace R] [DiscreteTopology R] (f : AddMonoidAlgebra R G) (n : G) :
    Continuous fun c : G → R ↦ groupAlgAction f c n := by
  let S := f.coeff.support
  let restrictS : (G → R) → (S → R) := fun c m ↦ c (n - m.1)
  let evalS : (S → R) → R := fun w ↦ ∑ m ∈ S.attach, f.coeff m.1 * w m
  have hrest : Continuous restrictS := continuous_pi fun m ↦ continuous_apply (n - m.1)
  have heval : Continuous evalS := continuous_of_discreteTopology
  have hcomp : (fun c : G → R ↦ groupAlgAction f c n) = evalS ∘ restrictS := by
    ext c
    change ∑ m ∈ S, f.coeff m * c (n - m) = ∑ m ∈ S.attach, f.coeff m.1 * c (n - m.1)
    exact (Finset.sum_attach S fun m ↦ f.coeff m * c (n - m)).symm
  rw [hcomp]
  exact heval.comp hrest

/-- When $R$ carries the discrete topology, `algebraicSubshiftSet f` is closed in the product
topology on $G \to R$. -/
theorem isClosed_algebraicSubshiftSet {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (f : AddMonoidAlgebra R G) :
    IsClosed (algebraicSubshiftSet f) := by
  have heq : algebraicSubshiftSet f =
      ⋂ n : G, (fun c : G → R ↦ groupAlgAction f c n) ⁻¹' ({0} : Set R) := by
    ext c
    simp [funext_iff]
  rw [heq]
  exact isClosed_iInter fun n ↦
    (isClosed_discrete ({0} : Set R)).preimage (continuous_groupAlgAction_apply f n)

/-- The principal algebraic subshift $X_f$ packaged as a topological additive subshift
`SymbolicDynamics.FullShift.Subshift R G` when $R$ carries the discrete topology. -/
def algebraicSubshift {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (f : AddMonoidAlgebra R G) :
    FullShift.Subshift R G where
  carrier := algebraicSubshiftSet f
  isClosed := by exact isClosed_algebraicSubshiftSet f
  mapsTo := by intro g c hc; exact shift_mem_algebraicSubshiftSet g hc

/-- Unfolding lemma for the carrier of `algebraicSubshift`. -/
theorem algebraicSubshift_def {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (f : AddMonoidAlgebra R G) :
    (algebraicSubshift f : Set (G → R)) = algebraicSubshiftSet f := by
  ext c
  rfl

/-- Coercion of `algebraicSubshift f` to `Set (G → R)` is `algebraicSubshiftSet f`. -/
@[simp, norm_cast]
theorem coe_algebraicSubshift {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (f : AddMonoidAlgebra R G) :
    ((algebraicSubshift f : FullShift.Subshift R G) : Set (G → R)) = algebraicSubshiftSet f := by
  ext c
  rfl

/-- Membership in `algebraicSubshift f` is equivalent to $f \cdot c = 0$. -/
@[simp, grind =]
theorem mem_algebraicSubshift_iff {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] {f : AddMonoidAlgebra R G} {c : G → R} :
    c ∈ algebraicSubshift f ↔ groupAlgAction f c = 0 :=
  Iff.rfl

/-- Over any discrete commutative ring $R$, the principal algebraic subshift $X_f$ admits the finite
window $-\mathrm{supp}(f)$, presented by forbidding all patterns on $-\mathrm{supp}(f)$ whose
formal convolution with $f$ at $0$ is nonzero. -/
theorem hasWindow_algebraicSubshift {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] [Inhabited R] (f : AddMonoidAlgebra R G) :
    (algebraicSubshift f).HasWindow (f.coeff.support.map ⟨Neg.neg, neg_injective⟩) := by
  classical
  let W : Finset G := f.coeff.support.map ⟨Neg.neg, neg_injective⟩
  let F : Set (FullShift.Pattern R G) :=
    {p | p.support = W ∧ groupAlgAction f p.config 0 ≠ 0}
  refine ⟨F, fun p hp ↦ hp.1.le, ?_⟩
  ext c
  rw [mem_algebraicSubshift_iff, FullShift.Subshift.mem_ofForbidden_iff, funext_iff]
  simp only [Pi.zero_apply]
  constructor
  · intro hc p hp g hoc
    apply hp.2
    rw [← hc g, groupAlgAction_apply_sum_support, groupAlgAction_apply_sum_support]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hneg_mem : -m ∈ p.support := by
      rw [hp.1]
      exact Finset.mem_map.mpr ⟨m, hm, rfl⟩
    have hoc_m := FullShift.Pattern.occursInAt_iff.mp hoc (-m) hneg_mem
    rw [zero_sub, ← hoc_m, sub_eq_add_neg]
  · intro hnot g
    by_contra hne
    let p₀ : FullShift.Pattern R G := FullShift.Pattern.fromConfig (FullShift.shift g c) W
    have hp₀_supp : p₀.support = W := rfl
    have hp₀_conv : groupAlgAction f p₀.config 0 = groupAlgAction f c g := by
      rw [groupAlgAction_apply_sum_support, groupAlgAction_apply_sum_support]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hneg_mem : -m ∈ W := Finset.mem_map.mpr ⟨m, hm, rfl⟩
      have hcfg : p₀.config (0 - m) = c (g - m) := by
        change (if 0 - m ∈ W then FullShift.shift g c (0 - m) else default) = c (g - m)
        rw [zero_sub, ite_eq_left hneg_mem, FullShift.shift_apply, sub_eq_add_neg]
      rw [hcfg]
    have hp₀_mem : p₀ ∈ F := ⟨hp₀_supp, hp₀_conv ▸ hne⟩
    refine hnot p₀ hp₀_mem g (FullShift.Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
    have hhW : h ∈ W := hh
    change c (g + h) = if h ∈ W then FullShift.shift g c h else default
    rw [ite_eq_left hhW, FullShift.shift_apply]

/-- Over any finite discrete commutative ring $R$, every principal algebraic subshift $X_f$ is a
subshift of finite type. -/
theorem isOfFiniteType_algebraicSubshift {G R : Type*} [AddCommGroup G] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] [Finite R] [Inhabited R]
    (f : AddMonoidAlgebra R G) :
    (algebraicSubshift f).IsOfFiniteType :=
  (hasWindow_algebraicSubshift f).isOfFiniteType

end AlgebraicSubshifts

/-! ### 4. Kari–Szabados Low-Complexity Annihilator Theorem -/

section LowComplexityAnnihilator

/-- **Kari–Szabados low-complexity annihilator theorem (fixed-shape form)**: over any integral
domain $R$ and any infinite additive abelian group $G$, if a configuration $c : G \to R$ has low
complexity $p_c(D) \le |D|$ on a finite shape $D \subseteq G$, then its annihilator ideal
$\mathrm{Ann}_R(c)$ contains a nonzero element $f \neq 0$. -/
theorem exists_ne_zero_mem_configAnnihilator_of_hasLowComplexityAt {G R : Type*}
    [AddCommGroup G] [Infinite G] [CommRing R] [IsDomain R]
    {c : G → R} {D : Finset G} (hc : HasLowComplexityAt c D) :
    ∃ f ∈ configAnnihilator R c, f ≠ 0 := by
  classical
  obtain ⟨hfin, hncard_le⟩ := hasLowComplexityAt_iff_finite_and_ncard_le.mp hc
  let P : Finset (D → R) := hfin.toFinset
  have hP_card : P.card ≤ D.card := by
    rwa [← Set.ncard_eq_toFinset_card (shapePatterns c D) hfin]
  obtain ⟨w₀, hw₀_mem⟩ := shapePatterns_nonempty c D
  have hw₀P : w₀ ∈ P := hfin.mem_toFinset.mpr hw₀_mem
  let P' : Finset (D → R) := P.erase w₀
  have hP'_lt : P'.card < D.card := by
    have herase : P'.card + 1 = P.card := Finset.card_erase_add_one hw₀P
    omega
  let K := FractionRing R
  have hinj_K : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let T : (D → K) →ₗ[K] (P' → K) :=
    { toFun := fun α w ↦ ∑ d : D, α d * algebraMap R K (w.1 d - w₀ d)
      map_add' := fun α₁ α₂ ↦ by
        ext w
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by
        ext w
        simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinjT
    have hrank := LinearMap.finrank_le_finrank_of_injective hinjT
    rw [Module.finrank_fintype_fun_eq_card K, Module.finrank_fintype_fun_eq_card K,
      Fintype.card_coe, Fintype.card_coe] at hrank
    omega
  have hex_ker : ∃ α : D → K, α ≠ 0 ∧ T α = 0 := by
    by_contra! hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).mpr fun α hα ↦ ?_
    by_contra hα0
    exact hall α hα0 hα
  obtain ⟨α, hα_ne, hTα⟩ := hex_ker
  have hα_orth : ∀ w ∈ shapePatterns c D, ∑ d : D, α d * algebraMap R K (w d - w₀ d) = 0 := by
    intro w hw
    by_cases hww₀ : w = w₀
    · subst hww₀
      simp
    · have hwP' : w ∈ P' := Finset.mem_erase.mpr ⟨hww₀, hfin.mem_toFinset.mpr hw⟩
      exact congr_fun hTα ⟨w, hwP'⟩
  let r : D → R := fun d ↦ (IsLocalization.sec (nonZeroDivisors R) (α d)).1
  let s : D → R := fun d ↦ (IsLocalization.sec (nonZeroDivisors R) (α d)).2.1
  have hs_ne : ∀ d : D, s d ≠ 0 := fun d ↦
    mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.sec (nonZeroDivisors R) (α d)).2.2
  have hsec : ∀ d : D, α d * algebraMap R K (s d) = algebraMap R K (r d) := fun d ↦
    IsLocalization.sec_spec (nonZeroDivisors R) (α d)
  let S_prod : R := ∏ d' : D, s d'
  have hS_ne : S_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d' _ ↦ hs_ne d'
  have hSK_ne : algebraMap R K S_prod ≠ 0 :=
    fun h0 ↦ hS_ne (hinj_K (h0.trans (map_zero _).symm))
  let a : D → R := fun d ↦ r d * ∏ d' ∈ Finset.univ.erase d, s d'
  have ha_map : ∀ d : D, algebraMap R K (a d) = α d * algebraMap R K S_prod := by
    intro d
    dsimp only [a, S_prod]
    rw [map_mul, ← hsec d, map_prod, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun x ↦ algebraMap R K (s x)) (Finset.mem_univ d),
      ← map_prod]
  obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hα_ne
  have ha_d₀ : a d₀ ≠ 0 := by
    intro ha0
    have hK0 : α d₀ * algebraMap R K S_prod = 0 := by
      rw [← ha_map d₀, ha0, map_zero]
    exact (mul_ne_zero hd₀ hSK_ne) hK0
  let β : R := ∑ d : D, a d * w₀ d
  have ha_const : ∀ w ∈ shapePatterns c D, ∑ d : D, a d * w d = β := by
    intro w hw
    suffices hdiff : ∑ d : D, a d * (w d - w₀ d) = 0 by
      have hsub : (∑ d : D, a d * w d) - β = ∑ d : D, a d * (w d - w₀ d) := by
        dsimp only [β]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
      exact sub_eq_zero.mp (hsub.trans hdiff)
    apply hinj_K
    rw [map_zero, map_sum]
    calc ∑ d : D, (algebraMap R K) (a d * (w d - w₀ d))
        = ∑ d : D, (α d * algebraMap R K S_prod) * algebraMap R K (w d - w₀ d) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [map_mul, ha_map d]
      _ = algebraMap R K S_prod * ∑ d : D, α d * algebraMap R K (w d - w₀ d) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
      _ = 0 := by rw [hα_orth w hw, mul_zero]
  let h : AddMonoidAlgebra R G := ∑ d : D, AddMonoidAlgebra.single (-d.1) (a d)
  have hh_coeff_d₀ : h.coeff (-d₀.1) = a d₀ := by
    rw [← groupAlgAction_piSingle_zero_one]
    dsimp only [h]
    rw [groupAlgAction_finset_sum, Finset.sum_apply]
    simp only [groupAlgAction_piSingle_zero_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, neg_inj]
    rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hdd₀
      have hval : d.1 ≠ d₀.1 := fun heq ↦ hdd₀ (Subtype.ext heq)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ d₀) hnot
  have hh_act : groupAlgAction h c = fun _ : G ↦ β := by
    ext n
    dsimp only [h]
    rw [groupAlgAction_finset_sum, Finset.sum_apply]
    have hpat : (fun d : D ↦ configTranslate (-n) c d.1) ∈ shapePatterns c D := ⟨-n, rfl⟩
    rw [← ha_const _ hpat]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [groupAlgAction_single_apply, configTranslate_apply]
    have heq_idx : n - -d.1 = d.1 - -n := by abel
    rw [heq_idx]
  let B : Finset G := h.coeff.support.image (· + d₀.1)
  obtain ⟨g, hgB⟩ := Infinite.exists_notMem_finset B
  have hg_not_supp : -d₀.1 + g ∉ h.coeff.support := by
    intro hmem
    apply hgB
    have himg := Finset.mem_image_of_mem (· + d₀.1) hmem
    have hsimp : (-d₀.1 + g) + d₀.1 = g := by abel
    rwa [hsimp] at himg
  have hh_coeff_g : h.coeff (-d₀.1 + g) = 0 := Finsupp.notMem_support_iff.mp hg_not_supp
  let f : AddMonoidAlgebra R G := (AddMonoidAlgebra.single g (1 : R) - 1) * h
  refine ⟨f, ?_, ?_⟩
  · rw [mem_configAnnihilator_iff, groupAlgAction_mul, hh_act,
      groupAlgAction_sub_left, groupAlgAction_single_one, groupAlgAction_one_left,
      configTranslate_const, sub_self]
  · intro hf0
    have hc_eval := congr_arg (fun q : AddMonoidAlgebra R G ↦ q.coeff (-d₀.1 + g)) hf0
    dsimp only [f] at hc_eval
    rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc_eval
    have hidx : -g + (-d₀.1 + g) = -d₀.1 := by abel
    rw [hidx, hh_coeff_d₀, hh_coeff_g, sub_zero] at hc_eval
    exact ha_d₀ hc_eval

/-- **Kari–Szabados low-complexity annihilator theorem**: over any integral domain $R$ and any
infinite additive abelian group $G$, every configuration $c : G \to R$ of low pattern complexity
admits a nonzero annihilator $f \in \mathrm{Ann}_R(c) \setminus \{0\}$. -/
theorem exists_ne_zero_mem_configAnnihilator_of_hasLowComplexity {G R : Type*}
    [AddCommGroup G] [Infinite G] [CommRing R] [IsDomain R]
    {c : G → R} (hc : HasLowComplexity c) :
    ∃ f ∈ configAnnihilator R c, f ≠ 0 := by
  rcases hc with ⟨D, hD⟩
  exact exists_ne_zero_mem_configAnnihilator_of_hasLowComplexityAt hD

/-- Contrapositive of the Kari–Szabados low-complexity annihilator theorem: over an integral domain
$R$ and an infinite additive abelian group $G$, any configuration $c : G \to R$ with trivial
annihilator ideal $\mathrm{Ann}_R(c) = \bot$ has high pattern complexity ($p_c(D) > |D|$ for every
finite shape $D \subseteq G$). -/
theorem hasHighComplexity_of_configAnnihilator_eq_bot {G R : Type*}
    [AddCommGroup G] [Infinite G] [CommRing R] [IsDomain R]
    {c : G → R} (hbot : configAnnihilator R c = ⊥) :
    HasHighComplexity c := by
  rw [hasHighComplexity_def]
  intro hc
  obtain ⟨f, hf_mem, hf_ne⟩ := exists_ne_zero_mem_configAnnihilator_of_hasLowComplexity hc
  rw [hbot, Ideal.mem_bot] at hf_mem
  exact hf_ne hf_mem

/-- Over any integral domain $R$ and infinite additive abelian group $G$, the Kronecker delta
configuration $\delta_0 = \mathrm{Pi.single}\ 0\ 1 : G \to R$ has high pattern complexity on all
finite shapes. -/
theorem hasHighComplexity_piSingle_zero_one {G R : Type*}
    [AddCommGroup G] [Infinite G] [DecidableEq G] [CommRing R] [IsDomain R] :
    HasHighComplexity (Pi.single (0 : G) (1 : R)) :=
  hasHighComplexity_of_configAnnihilator_eq_bot (configAnnihilator_piSingle_zero_one R)

end LowComplexityAnnihilator

/-! ### 5. Line-Polynomial Periodicity and Algebraic Reduction of Nivat's Conjecture -/

section LinePolynomialPeriodicity

/-- Orthogonality of $w \in \mathbb{Z}^2$ to $u^\perp$ is equivalent to planar parallelism
`AreParallelZ2 w u`. -/
theorem z2Dot_z2Perp_eq_zero_iff_areParallelZ2 {w u : ℤ × ℤ} :
    z2Dot w (z2Perp u) = 0 ↔ AreParallelZ2 w u := by
  simp only [z2Dot_def, z2Perp_def, areParallelZ2_iff]
  constructor <;> intro h <;> linarith

/-- **Collinear annihilator periodicity (explicit positive-multiple form)**: over an integral
domain $R$, if a finitary planar configuration $c : \mathbb{Z}^2 \to R$ is annihilated by a nonzero
bivariate Laurent polynomial $f \in R[X^{\pm 1}, Y^{\pm 1}] \setminus \{0\}$ whose support lies on a
single line in direction $u \in \mathbb{Z}^2 \setminus \{0\}$ (including the singleton-support
monomial case), then there exists a positive integer $N \ge 1$ such that $\tau_{N u}(c) = c$. -/
theorem exists_pos_nsmul_period_of_collinear_annihilator {R : Type*} [CommRing R] [IsDomain R]
    {u : ℤ × ℤ} (hu : u ≠ 0) {f : BivariateLaurent R} (hf : f ≠ 0)
    (hcol : ∀ x ∈ f.coeff.support, ∀ y ∈ f.coeff.support, z2Dot (x - y) (z2Perp u) = 0)
    {c : ℤ × ℤ → R} (hfin : IsFinitaryConfig c) (hann : f ∈ configAnnihilator R c) :
    ∃ N : ℕ, 0 < N ∧ configTranslate ((N : ℤ) • u) c = c := by
  classical
  set d : ℕ := Int.gcd u.1 u.2
  have hd_ne : d ≠ 0 := by
    intro hd0
    rcases Int.gcd_eq_zero_iff.mp hd0 with ⟨hu1, hu2⟩
    exact hu (Prod.ext hu1 hu2)
  have hd_int_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_ne
  let u' : ℤ × ℤ := (u.1 / (d : ℤ), u.2 / (d : ℤ))
  have hu1_eq : (d : ℤ) * u'.1 = u.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left u.1 u.2)
  have hu2_eq : (d : ℤ) * u'.2 = u.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right u.1 u.2)
  have hu_smul : (d : ℤ) • u' = u := Prod.ext hu1_eq hu2_eq
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hu (by rw [← hu_smul, h0, smul_zero])
  let lam : ℤ := Int.gcdA u.1 u.2
  let mu : ℤ := Int.gcdB u.1 u.2
  have hbezout : u'.1 * lam + u'.2 * mu = 1 := by
    apply mul_left_cancel₀ hd_int_ne
    have hgcd : (d : ℤ) = u.1 * lam + u.2 * mu := Int.gcd_eq_gcd_ab u.1 u.2
    linear_combination -hgcd + lam * hu1_eq + mu * hu2_eq
  have hparam : ∀ w : ℤ × ℤ, z2Dot w (z2Perp u) = 0 → (w.1 * lam + w.2 * mu) • u' = w := by
    intro w hw
    have hpar : w.1 * u.2 = w.2 * u.1 := z2Dot_z2Perp_eq_zero_iff_areParallelZ2.mp hw
    have hpar' : w.1 * u'.2 = w.2 * u'.1 := by
      apply mul_left_cancel₀ hd_int_ne
      linear_combination hpar + w.1 * hu2_eq - w.2 * hu1_eq
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      linear_combination w.1 * hbezout - mu * hpar'
    · simp only [Prod.smul_snd, smul_eq_mul]
      linear_combination w.2 * hbezout + lam * hpar'
  set S := f.coeff.support
  have hS : S.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hf)
  obtain ⟨q₀, hq₀⟩ := hS
  let κ : ℤ × ℤ → ℤ := fun p ↦ (p.1 - q₀.1) * lam + (p.2 - q₀.2) * mu
  have hp_eq : ∀ p ∈ S, q₀ + κ p • u' = p := by
    intro p hp
    have hsub := hparam (p - q₀) (hcol p hp q₀ hq₀)
    dsimp only [κ]
    change q₀ + ((p - q₀).1 * lam + (p - q₀).2 * mu) • u' = p
    rw [hsub, add_sub_cancel]
  have hSκ : (S.image κ).Nonempty := Finset.image_nonempty.mpr ⟨q₀, hq₀⟩
  let k_min : ℤ := (S.image κ).min' hSκ
  let k_max : ℤ := (S.image κ).max' hSκ
  have hk_le : k_min ≤ k_max := Finset.min'_le _ _ (Finset.max'_mem _ hSκ)
  let p₀ : ℤ × ℤ := q₀ + k_min • u'
  let L : ℕ := (k_max - k_min).toNat
  have hL_cast : (L : ℤ) = k_max - k_min := Int.toNat_of_nonneg (sub_nonneg.mpr hk_le)
  have hp₀_mem : p₀ ∈ S := by
    obtain ⟨p₁, hp₁, hκ₁⟩ := Finset.mem_image.mp (Finset.min'_mem _ hSκ)
    change κ p₁ = k_min at hκ₁
    have heq : p₀ = p₁ := by dsimp only [p₀]; rw [← hκ₁, hp_eq p₁ hp₁]
    rwa [heq]
  have hpL_mem : p₀ + (L : ℤ) • u' ∈ S := by
    obtain ⟨p₂, hp₂, hκ₂⟩ := Finset.mem_image.mp (Finset.max'_mem _ hSκ)
    change κ p₂ = k_max at hκ₂
    have heq : p₀ + (L : ℤ) • u' = p₂ := by
      dsimp only [p₀]
      rw [add_assoc, ← add_smul, hL_cast, add_sub_cancel, ← hκ₂, hp_eq p₂ hp₂]
    rwa [heq]
  let φ : ℕ → ℤ × ℤ := fun k ↦ p₀ + (k : ℤ) • u'
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hk
    have hsmul : (k₁ : ℤ) • u' = (k₂ : ℤ) • u' := add_left_cancel hk
    have hdiff : ((k₁ : ℤ) - (k₂ : ℤ)) • u' = 0 := by rw [sub_smul, hsmul, sub_self]
    have hkeq : (k₁ : ℤ) = (k₂ : ℤ) :=
      sub_eq_zero.mp ((IsAddTorsionFree.zsmul_eq_zero_iff_left hu'_ne).mp hdiff)
    exact Int.ofNat.inj hkeq
  have hS_sub : S ⊆ (Finset.range (L + 1)).image φ := by
    intro p hp
    have hmin_p : k_min ≤ κ p := Finset.min'_le _ _ (Finset.mem_image_of_mem κ hp)
    have hmax_p : κ p ≤ k_max := Finset.le_max' _ _ (Finset.mem_image_of_mem κ hp)
    let k : ℕ := (κ p - k_min).toNat
    have hk_cast : (k : ℤ) = κ p - k_min := Int.toNat_of_nonneg (sub_nonneg.mpr hmin_p)
    have hk_lt : k < L + 1 := by omega
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    dsimp only [φ, p₀]
    rw [add_assoc, ← add_smul, hk_cast, add_sub_cancel, hp_eq p hp]
  let b : ℕ → R := fun k ↦ f.coeff (p₀ + (k : ℤ) • u')
  have hb0 : b 0 ≠ 0 := by
    dsimp only [b]
    simpa using Finsupp.mem_support_iff.mp hp₀_mem
  have hbL : b L ≠ 0 := Finsupp.mem_support_iff.mp hpL_mem
  have hact_eq : ∀ n : ℤ × ℤ,
      ∑ k ∈ Finset.range (L + 1), b k * c (n - (p₀ + (k : ℤ) • u')) = 0 := by
    intro n
    have hn0 : groupAlgAction f c n = 0 := by
      rw [mem_configAnnihilator_iff] at hann
      exact congr_fun hann n
    rw [groupAlgAction_apply,
      Finsupp.sum_of_support_subset f.coeff hS_sub (fun m a ↦ a * c (n - m))
        (fun _ _ ↦ zero_mul _),
      Finset.sum_image (fun k₁ _ k₂ _ hk ↦ hφ_inj hk)] at hn0
    exact hn0
  by_cases hL0 : L = 0
  · refine ⟨1, Nat.one_pos, ?_⟩
    have hc_zero : ∀ x : ℤ × ℤ, c x = 0 := by
      intro x
      have hx := hact_eq (x + p₀)
      rw [hL0, Finset.sum_range_one] at hx
      simp only [Nat.cast_zero, zero_smul, add_zero, add_sub_cancel_right] at hx
      exact (mul_eq_zero.mp hx).resolve_left hb0
    ext x
    rw [configTranslate_apply, hc_zero, hc_zero]
  · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    let E := Set.range c
    have : Finite E := hfin.to_subtype
    cases nonempty_fintype E
    let M : ℕ := Fintype.card (Fin L → E)
    let N : ℕ := M.factorial
    have hN_pos : 0 < N := Nat.factorial_pos M
    suffices hu'_per : configTranslate ((N : ℤ) • u') c = c by
      refine ⟨N, hN_pos, ?_⟩
      have hNu : (N : ℤ) • u = (d : ℤ) • ((N : ℤ) • u') := by
        rw [← hu_smul, smul_comm]
      rw [hNu]
      exact configTranslate_zsmul_eq_self hu'_per (d : ℤ)
    ext x
    rw [configTranslate_apply]
    let s : ℤ → R := fun j ↦ c (x + j • u')
    have hrec : ∀ j : ℤ, ∑ k ∈ Finset.range (L + 1), b k * s (j + (L : ℤ) - (k : ℤ)) = 0 := by
      intro j
      have hj := hact_eq (x + p₀ + (j + (L : ℤ)) • u')
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [s]
      congr 2
      have hvec : (j + (L : ℤ) - (k : ℤ)) • u' = (j + (L : ℤ)) • u' - (k : ℤ) • u' :=
        sub_smul (j + (L : ℤ)) (k : ℤ) u'
      rw [hvec]
      abel
    let W : ℤ → (Fin L → R) := fun j i ↦ s (j + (i.1 : ℤ))
    have hstep_fwd : ∀ j₁ j₂ : ℤ, W j₁ = W j₂ → W (j₁ + 1) = W (j₂ + 1) := by
      intro j₁ j₂ hW
      ext ⟨i, hi⟩
      by_cases hi1 : i + 1 < L
      · have hval := congr_fun hW ⟨i + 1, hi1⟩
        dsimp only [W] at hval ⊢
        have hidx₁ : j₁ + 1 + (i : ℤ) = j₁ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        have hidx₂ : j₂ + 1 + (i : ℤ) = j₂ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hidx₁, hidx₂, hval]
      · have _hi_eq : i + 1 = L := by omega
        dsimp only [W]
        have hidx₁ : j₁ + 1 + (i : ℤ) = j₁ + (L : ℤ) := by omega
        have hidx₂ : j₂ + 1 + (i : ℤ) = j₂ + (L : ℤ) := by omega
        rw [hidx₁, hidx₂]
        have hr₁ := hrec j₁
        have hr₂ := hrec j₂
        rw [Finset.sum_range_succ'] at hr₁ hr₂
        simp only [Nat.cast_zero, sub_zero] at hr₁ hr₂
        have htail :
            (∑ k ∈ Finset.range L, b (k + 1) * s (j₁ + (L : ℤ) - ((k + 1 : ℕ) : ℤ))) =
              ∑ k ∈ Finset.range L, b (k + 1) * s (j₂ + (L : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          let idx : Fin L := ⟨L - 1 - k, by omega⟩
          have hval := congr_fun hW idx
          dsimp only [W, idx] at hval
          have hm₁ : j₁ + (L : ℤ) - ((k + 1 : ℕ) : ℤ) = j₁ + ((L - 1 - k : ℕ) : ℤ) := by omega
          have hm₂ : j₂ + (L : ℤ) - ((k + 1 : ℕ) : ℤ) = j₂ + ((L - 1 - k : ℕ) : ℤ) := by omega
          rw [hm₁, hm₂, hval]
        have hmul_eq : b 0 * s (j₁ + (L : ℤ)) = b 0 * s (j₂ + (L : ℤ)) := by
          linear_combination hr₁ - hr₂ - htail
        exact mul_left_cancel₀ hb0 hmul_eq
    have hstep_bwd : ∀ j₁ j₂ : ℤ, W (j₁ + 1) = W (j₂ + 1) → W j₁ = W j₂ := by
      intro j₁ j₂ hW
      ext ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0
        dsimp only [W]
        simp only [Nat.cast_zero, add_zero]
        have hr₁ := hrec j₁
        have hr₂ := hrec j₂
        rw [Finset.sum_range_succ] at hr₁ hr₂
        simp only [add_sub_cancel_right] at hr₁ hr₂
        have hinit :
            (∑ k ∈ Finset.range L, b k * s (j₁ + (L : ℤ) - (k : ℤ))) =
              ∑ k ∈ Finset.range L, b k * s (j₂ + (L : ℤ) - (k : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          let idx : Fin L := ⟨L - 1 - k, by omega⟩
          have hval := congr_fun hW idx
          dsimp only [W, idx] at hval
          have hm₁ : j₁ + (L : ℤ) - (k : ℤ) = j₁ + 1 + ((L - 1 - k : ℕ) : ℤ) := by omega
          have hm₂ : j₂ + (L : ℤ) - (k : ℤ) = j₂ + 1 + ((L - 1 - k : ℕ) : ℤ) := by omega
          rw [hm₁, hm₂, hval]
        have hmul_eq : b L * s j₁ = b L * s j₂ := by
          linear_combination hr₁ - hr₂ - hinit
        exact mul_left_cancel₀ hbL hmul_eq
      · let idx : Fin L := ⟨i - 1, by omega⟩
        have hval := congr_fun hW idx
        dsimp only [W, idx] at hval ⊢
        have hm₁ : j₁ + (i : ℤ) = j₁ + 1 + ((i - 1 : ℕ) : ℤ) := by omega
        have hm₂ : j₂ + (i : ℤ) = j₂ + 1 + ((i - 1 : ℕ) : ℤ) := by omega
        rw [hm₁, hm₂, hval]
    let WE : Fin (M + 1) → (Fin L → E) :=
      fun t i ↦ ⟨s ((t.1 : ℤ) + (i.1 : ℤ)), x + ((t.1 : ℤ) + (i.1 : ℤ)) • u', rfl⟩
    have hcard_lt : Fintype.card (Fin L → E) < Fintype.card (Fin (M + 1)) := by
      simp [M]
    obtain ⟨t₁, t₂, ht_ne, ht_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt WE hcard_lt
    have hex_coll : ∃ (j₀ : ℕ) (r : ℕ), 1 ≤ r ∧ r ≤ M ∧ W (j₀ : ℤ) = W ((j₀ : ℤ) + (r : ℤ)) := by
      have hW_t : W (t₁.1 : ℤ) = W (t₂.1 : ℤ) := by
        ext i
        exact congr_arg Subtype.val (congr_fun ht_eq i)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ht_ne) with hlt | hgt
      · refine ⟨t₁.1, t₂.1 - t₁.1, by omega, by omega, ?_⟩
        have hsum : (t₁.1 : ℤ) + ((t₂.1 - t₁.1 : ℕ) : ℤ) = (t₂.1 : ℤ) := by omega
        rw [hsum, hW_t]
      · refine ⟨t₂.1, t₁.1 - t₂.1, by omega, by omega, ?_⟩
        have hsum : (t₂.1 : ℤ) + ((t₁.1 - t₂.1 : ℕ) : ℤ) = (t₁.1 : ℤ) := by omega
        rw [hsum, hW_t.symm]
    obtain ⟨j₀, r, hr_pos, hr_le, hW_coll⟩ := hex_coll
    have hW_fwd : ∀ n : ℕ, W ((j₀ : ℤ) + (n : ℤ)) = W ((j₀ : ℤ) + (n : ℤ) + (r : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using hW_coll
      | succ n ih =>
        have hstep := hstep_fwd ((j₀ : ℤ) + (n : ℤ)) ((j₀ : ℤ) + (n : ℤ) + (r : ℤ)) ih
        have hl : (j₀ : ℤ) + ((n + 1 : ℕ) : ℤ) = (j₀ : ℤ) + (n : ℤ) + 1 := by push_cast; ring
        have hr' : (j₀ : ℤ) + (n : ℤ) + 1 + (r : ℤ) = (j₀ : ℤ) + (n : ℤ) + (r : ℤ) + 1 := by ring
        rw [hl, hr', hstep]
    have hW_bwd : ∀ n : ℕ, W ((j₀ : ℤ) - (n : ℤ)) = W ((j₀ : ℤ) - (n : ℤ) + (r : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using hW_coll
      | succ n ih =>
        apply hstep_bwd
        have hl : (j₀ : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = (j₀ : ℤ) - (n : ℤ) := by push_cast; ring
        have hr : (j₀ : ℤ) - ((n + 1 : ℕ) : ℤ) + (r : ℤ) + 1 =
            (j₀ : ℤ) - (n : ℤ) + (r : ℤ) := by push_cast; ring
        rw [hl, hr, ih]
    have hW_all : ∀ j : ℤ, W (j + (r : ℤ)) = W j := by
      intro j
      by_cases hj : (j₀ : ℤ) ≤ j
      · let n : ℕ := (j - (j₀ : ℤ)).toNat
        have hj_eq : j = (j₀ : ℤ) + (n : ℤ) := by omega
        rw [hj_eq, (hW_fwd n).symm]
      · let n : ℕ := ((j₀ : ℤ) - j).toNat
        have hj_eq : j = (j₀ : ℤ) - (n : ℤ) := by omega
        rw [hj_eq, (hW_bwd n).symm]
    have hW_mul : ∀ (q : ℕ) (j : ℤ), W (j + (q : ℤ) * (r : ℤ)) = W j := by
      intro q
      induction q with
      | zero => intro j; simp
      | succ q ih =>
        intro j
        have hsplit : j + ((q + 1 : ℕ) : ℤ) * (r : ℤ) = (j + (q : ℤ) * (r : ℤ)) + (r : ℤ) := by
          push_cast; ring
        rw [hsplit, hW_all, ih]
    obtain ⟨q, hNq⟩ := Nat.dvd_factorial hr_pos hr_le
    have hW_negN : W (-(N : ℤ)) = W 0 := by
      have h0 := hW_mul q (-(N : ℤ))
      have hcancel : -(N : ℤ) + (q : ℤ) * (r : ℤ) = 0 := by
        have _hN_cast : (N : ℤ) = (r : ℤ) * (q : ℤ) := by exact_mod_cast hNq
        linarith
      rw [hcancel] at h0
      exact h0.symm
    have hs_eq := congr_fun hW_negN ⟨0, hL_pos⟩
    dsimp only [W, s] at hs_eq
    simp only [Nat.cast_zero, add_zero, zero_smul, neg_smul, ← sub_eq_add_neg] at hs_eq
    exact hs_eq

/-- **Collinear annihilator periodicity**: over an integral domain $R$, if a finitary planar
configuration $c : \mathbb{Z}^2 \to R$ is annihilated by a nonzero Laurent polynomial
$f \in R[X^{\pm 1}, Y^{\pm 1}] \setminus \{0\}$ whose support is collinear in direction
$u \in \mathbb{Z}^2 \setminus \{0\}$, then $c$ is periodic in direction $u$. -/
theorem isPeriodicInDir_of_collinear_annihilator {R : Type*} [CommRing R] [IsDomain R]
    {u : ℤ × ℤ} (hu : u ≠ 0) {f : BivariateLaurent R} (hf : f ≠ 0)
    (hcol : ∀ x ∈ f.coeff.support, ∀ y ∈ f.coeff.support, z2Dot (x - y) (z2Perp u) = 0)
    {c : ℤ × ℤ → R} (hfin : IsFinitaryConfig c) (hann : f ∈ configAnnihilator R c) :
    IsPeriodicInDir u c :=
  isPeriodicInDir_iff_exists_nsmul.mpr
    ⟨hu, exists_pos_nsmul_period_of_collinear_annihilator hu hf hcol hfin hann⟩

/-- **Line-polynomial periodicity over integral domains (explicit positive-multiple form)**: if a
finitary planar configuration $c : \mathbb{Z}^2 \to R$ over an integral domain $R$ is annihilated by
a line polynomial $f$ in direction $u$, then $\tau_{N u}(c) = c$ for some integer $N \ge 1$. -/
theorem IsLinePolynomialInDir.exists_pos_nsmul_period_of_mem_configAnnihilator
    {R : Type*} [CommRing R] [IsDomain R] {u : ℤ × ℤ} {f : BivariateLaurent R}
    (hline : IsLinePolynomialInDir u f) {c : ℤ × ℤ → R} (hfin : IsFinitaryConfig c)
    (hann : f ∈ configAnnihilator R c) :
    ∃ N : ℕ, 0 < N ∧ configTranslate ((N : ℤ) • u) c = c := by
  have hall := (isLinePolynomialInDir_iff_forall_z2Dot_z2Perp_eq.mp hline).2.2
  refine exists_pos_nsmul_period_of_collinear_annihilator hline.1 hline.ne_zero
    (fun x hx y hy ↦ ?_) hfin hann
  rw [z2Dot_sub_left, hall x hx y hy, sub_self]

/-- **Line-polynomial periodicity over integral domains**: if a finitary planar configuration
$c : \mathbb{Z}^2 \to R$ over an integral domain $R$ is annihilated by a line polynomial $f$ in
direction $u$, then $c$ is periodic in direction $u$. -/
theorem IsLinePolynomialInDir.isPeriodicInDir_of_mem_configAnnihilator
    {R : Type*} [CommRing R] [IsDomain R] {u : ℤ × ℤ} {f : BivariateLaurent R}
    (hline : IsLinePolynomialInDir u f) {c : ℤ × ℤ → R} (hfin : IsFinitaryConfig c)
    (hann : f ∈ configAnnihilator R c) :
    IsPeriodicInDir u c :=
  isPeriodicInDir_iff_exists_nsmul.mpr
    ⟨hline.1, hline.exists_pos_nsmul_period_of_mem_configAnnihilator hfin hann⟩

/-- Over a finite integral domain (i.e. a finite field), every configuration annihilated by a line
polynomial in direction $u$ is automatically finitary and hence periodic in direction $u$. -/
theorem IsLinePolynomialInDir.isPeriodicInDir_of_mem_configAnnihilator_of_finite
    {R : Type*} [CommRing R] [IsDomain R] [Finite R] {u : ℤ × ℤ} {f : BivariateLaurent R}
    (hline : IsLinePolynomialInDir u f) {c : ℤ × ℤ → R} (hann : f ∈ configAnnihilator R c) :
    IsPeriodicInDir u c :=
  hline.isPeriodicInDir_of_mem_configAnnihilator (IsFinitaryConfig.of_finite c) hann

/-- Over an integral domain $R$, any finitary planar configuration annihilated by a line polynomial
is periodic. -/
theorem IsLinePolynomial.isPeriodicConfig_of_mem_configAnnihilator
    {R : Type*} [CommRing R] [IsDomain R] {f : BivariateLaurent R}
    (hline : IsLinePolynomial f) {c : ℤ × ℤ → R} (hfin : IsFinitaryConfig c)
    (hann : f ∈ configAnnihilator R c) :
    IsPeriodicConfig c := by
  rcases hline with ⟨u, hu⟩
  exact (hu.isPeriodicInDir_of_mem_configAnnihilator hfin hann).isPeriodicConfig

/-- Over an integral domain $R$, the principal algebraic subshift $X_f$ of any line polynomial $f$
in direction $u$ satisfies the generalized Nivat property: every low-complexity configuration in
$X_f$ is periodic. -/
theorem IsLinePolynomialInDir.hasGeneralizedNivatProperty_algebraicSubshiftSet
    {R : Type*} [CommRing R] [IsDomain R] {u : ℤ × ℤ} {f : BivariateLaurent R}
    (hline : IsLinePolynomialInDir u f) :
    HasGeneralizedNivatProperty (algebraicSubshiftSet f) := by
  intro c hc_mem hc_low
  exact (hline.isPeriodicInDir_of_mem_configAnnihilator
    hc_low.isFinitaryConfig hc_mem).isPeriodicConfig

/-- Over an integral domain $R$, the principal algebraic subshift $X_f$ of any line polynomial $f$
satisfies the generalized Nivat property. -/
theorem IsLinePolynomial.hasGeneralizedNivatProperty_algebraicSubshiftSet
    {R : Type*} [CommRing R] [IsDomain R] {f : BivariateLaurent R}
    (hline : IsLinePolynomial f) :
    HasGeneralizedNivatProperty (algebraicSubshiftSet f) := by
  rcases hline with ⟨_, hu⟩
  exact hu.hasGeneralizedNivatProperty_algebraicSubshiftSet

/-- **Algebraic subshift reduction of Nivat's conjecture over prime finite fields**: Nivat's
conjecture holds for all finite alphabets if and only if for every prime $p$, every nonzero
bivariate Laurent polynomial $f \in \mathbb{F}_p[X^{\pm 1}, Y^{\pm 1}] \setminus \{0\}$, every
configuration $c \in X_f$, and all $n, m \in \mathbb{N}$, low rectangular complexity
$p_c(R_{n,m}) \le n m$ implies that $c$ is periodic. -/
theorem nivatConjecture_iff_algebraicSubshifts_zmod :
    NivatConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime] (f : BivariateLaurent (ZMod p)),
        f ≠ 0 → ∀ c ∈ algebraicSubshiftSet f, ∀ (n m : ℕ),
          HasLowComplexityAt c (rectShape n m) → IsPeriodicConfig c := by
  constructor
  · intro hNivat p _ _ _ c _ n m hc
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact hNivat (ZMod p) c n m hc
  · intro hAlg A _ c n m hc
    cases nonempty_fintype A
    obtain ⟨p, hcard_le, hp⟩ := Nat.exists_infinite_primes (Fintype.card A)
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let ι : A → ZMod p := fun a ↦ ((eA a : ℕ) : ZMod p)
    have hι : Function.Injective ι := by
      intro a₁ a₂ heq
      have hlt₁ : (eA a₁ : ℕ) < p := (eA a₁).isLt.trans_le hcard_le
      have hlt₂ : (eA a₂ : ℕ) < p := (eA a₂).isLt.trans_le hcard_le
      have hval := congr_arg ZMod.val heq
      dsimp only [ι] at hval
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      exact eA.injective (Fin.ext hval)
    let c' : ℤ × ℤ → ZMod p := ι ∘ c
    have hc' : HasLowComplexityAt c' (rectShape n m) :=
      (hasLowComplexityAt_comp_iff_of_injective hι).mpr hc
    obtain ⟨f, hf_mem, hf_ne⟩ := exists_ne_zero_mem_configAnnihilator_of_hasLowComplexityAt hc'
    exact (isPeriodicConfig_comp_iff hι).mp (hAlg p f hf_ne c' hf_mem n m hc')

end LinePolynomialPeriodicity

end PaperLib.SymbolicDynamics
