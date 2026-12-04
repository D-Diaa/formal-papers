module

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.FieldTheory.Galois.SemilinearGroup.Defs
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

import Mathlib.Data.Nat.Choose.Lucas
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.PowerSums

/-!
# Affine Semilinear Groups, Paley Subgroups, and Carlitz Semilinear Rigidity

This module develops the $1$-dimensional affine semilinear group
$\mathrm{A\Gamma L}_1(R) \le \mathrm{Perm}(R)$, the Paley index-$2$ affine semilinear subgroup
$\tilde{G}(F)$ and affine square subgroup over a field $F$, exact parameter bijections, iterated
semidirect product decompositions, cardinality/parity formulas over finite fields, $2$-transitivity
and $2$-homogeneity separation properties, the Paley tournament automorphism group, and Carlitz's
(1960) unconditional semilinear rigidity theorem over every odd-order finite field. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.SemilinearGroup.affineSemilinearPerm`, `PaperLib.SemilinearGroup.affinePerm`,
  `PaperLib.SemilinearGroup.affineSemilinearSubgroup`: maps $x \mapsto m\sigma(x) + b$ and
  $\mathrm{A\Gamma L}_1(R)$.
- `PaperLib.SemilinearGroup.paleySemilinearSubgroup`,
  `PaperLib.SemilinearGroup.paleyAffineSubgroup`: Paley semilinear and affine subgroups.
- `PaperLib.SemilinearGroup.paleyAffineParamEquiv`,
  `PaperLib.SemilinearGroup.paleySemilinearParamEquiv`,
  `PaperLib.SemilinearGroup.paleySemilinearMulEquivSemidirect`,
  `PaperLib.SemilinearGroup.exists_mulEquiv_iterated_semidirect_zmod`,
  `PaperLib.SemilinearGroup.card_paleyAffineSubgroup`,
  `PaperLib.SemilinearGroup.card_paleySemilinearSubgroup`,
  `PaperLib.SemilinearGroup.odd_card_paleySemilinearSubgroup`: parameter bijections, iterated
  semidirect products, and order/parity formulas.
- `PaperLib.SemilinearGroup.isPretransitive_powersetCard_two_paleyAffineSubgroup`,
  `PaperLib.SemilinearGroup.isPretransitive_powersetCard_two_paleySemilinearSubgroup`,
  `PaperLib.SemilinearGroup.not_isMultiplyPretransitive_two_paleySemilinearSubgroup`,
  `PaperLib.SemilinearGroup.isMultiplyPretransitive_two_affineSemilinearSubgroup`: transitivity.
- `PaperLib.SemilinearGroup.PreservesPaleyTournament`,
  `PaperLib.SemilinearGroup.paleyTournamentAutSubgroup`,
  `PaperLib.SemilinearGroup.paleyTournamentAutSubgroup_eq_paleySemilinearSubgroup`: Carlitz's
  theorem $\mathrm{Aut}(T_q) = \tilde{G}(\mathbb{F}_q)$.
- `PaperLib.SemilinearGroup.eq_paleySemilinearSubgroup_iff_two_homogeneous_not_two_transitive`,
  `PaperLib.SemilinearGroup.eq_map_paleySemilinearSubgroup_iff`: overgroup characterization.

## References

- J. D. Dixon & B. Mortimer, *Permutation Groups*, Springer (1996), doi:10.1007/978-1-4612-0731-3.
- B. Huppert, *Endliche Gruppen I*, Springer (1967), doi:10.1007/978-3-642-64981-3.
- R. E. A. C. Paley, *On Orthogonal Matrices*, J. Math. Phys. 12 (1933), doi:10.1002/sapm1933121311.
- L. Carlitz, *A Theorem on Permutations in a Finite Field*, Proc. AMS 11 (1960),
  doi:10.1090/s0002-9939-1960-0117223-6.
- R. McConnel, *Pseudo-ordered polynomials over a finite field*, Acta Arith. 8 (1963),
  doi:10.4064/aa-8-2-127-151.
- W. M. Kantor, *k-Homogeneous groups*, Math. Z. 124 (1972), doi:10.1007/bf01113919.

## Tags

affine semilinear group, Paley tournament, Carlitz theorem, 2-homogeneous group, finite field
-/

public section

namespace PaperLib.SemilinearGroup

section AffineSemilinear

section Ring

variable {R : Type*} [Ring R]

/-- The $1$-dimensional affine semilinear permutation $x \mapsto m \cdot \sigma(x) + b$ on $R$. -/
def affineSemilinearPerm (m : Rˣ) (σ : RingAut R) (b : R) : Equiv.Perm R where
  toFun x := (m : R) * σ x + b
  invFun y := σ.symm ((m⁻¹ : Rˣ) * (y - b))
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul, σ.symm_apply_apply]
  right_inv y := by
    dsimp only
    rw [σ.apply_symm_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      sub_add_cancel]

/-- Definitional underlying function of `PaperLib.SemilinearGroup.affineSemilinearPerm`. -/
lemma affineSemilinearPerm_def (m : Rˣ) (σ : RingAut R) (b : R) :
    (affineSemilinearPerm m σ b : R → R) = fun x ↦ (m : R) * σ x + b := by rfl

/-- Evaluating `PaperLib.SemilinearGroup.affineSemilinearPerm` $m\ \sigma\ b$ at $x$. -/
@[simp, grind =] theorem affineSemilinearPerm_apply (m : Rˣ) (σ : RingAut R) (b x : R) :
    affineSemilinearPerm m σ b x = (m : R) * σ x + b := by rfl

/-- Evaluating the inverse of `PaperLib.SemilinearGroup.affineSemilinearPerm` $m\ \sigma\ b$
at $y$. -/
@[simp, grind =] theorem affineSemilinearPerm_symm_apply (m : Rˣ) (σ : RingAut R) (b y : R) :
    (affineSemilinearPerm m σ b).symm y = σ.symm ((m⁻¹ : Rˣ) * (y - b)) := by rfl

/-- Applying `PaperLib.SemilinearGroup.affineSemilinearPerm` to $(1, 1, 0)$ gives the
identity. -/
@[simp, grind =] theorem affineSemilinearPerm_one :
    affineSemilinearPerm (1 : Rˣ) (1 : RingAut R) (0 : R) = 1 := by ext x; simp

/-- Composition law for `PaperLib.SemilinearGroup.affineSemilinearPerm` in
$\mathrm{A\Gamma L}_1(R)$. -/
theorem affineSemilinearPerm_mul (m₁ m₂ : Rˣ) (σ₁ σ₂ : RingAut R) (b₁ b₂ : R) :
    affineSemilinearPerm m₁ σ₁ b₁ * affineSemilinearPerm m₂ σ₂ b₂ =
      affineSemilinearPerm (m₁ * ringAutToMulAut R σ₁ m₂) (σ₁ * σ₂) ((m₁ : R) * σ₁ b₂ + b₁) := by
  ext x; simp [mul_add, mul_assoc, add_assoc]

/-- Inversion law for `PaperLib.SemilinearGroup.affineSemilinearPerm` in
$\mathrm{A\Gamma L}_1(R)$. -/
theorem affineSemilinearPerm_inv (m : Rˣ) (σ : RingAut R) (b : R) :
    (affineSemilinearPerm m σ b)⁻¹ =
      affineSemilinearPerm (ringAutToMulAut R σ⁻¹ m⁻¹) σ⁻¹ (-σ⁻¹ ((m⁻¹ : Rˣ) * b)) := by
  refine mul_eq_one_iff_inv_eq.mp ?_; ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineSemilinearPerm_apply,
    Equiv.Perm.coe_one, id_eq, map_add, map_mul, map_neg, coe_ringAutToMulAut_apply,
    mul_add, mul_neg]
  rw [show σ (σ⁻¹ (m⁻¹ : Rˣ)) = (m⁻¹ : Rˣ) from σ.apply_symm_apply _,
    show σ (σ⁻¹ x) = x from σ.apply_symm_apply _, show σ (σ⁻¹ b) = b from σ.apply_symm_apply _,
    ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, one_mul,
    neg_add_cancel_right]

/-- Two affine semilinear permutations agree if and only if their parameters coincide. -/
theorem affineSemilinearPerm_eq_iff {m₁ m₂ : Rˣ} {σ₁ σ₂ : RingAut R} {b₁ b₂ : R} :
    affineSemilinearPerm m₁ σ₁ b₁ = affineSemilinearPerm m₂ σ₂ b₂ ↔
      m₁ = m₂ ∧ σ₁ = σ₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hb : b₁ = b₂ := by simpa using DFunLike.congr_fun h 0
  have hm : m₁ = m₂ := Units.ext <| by
    have h1 := DFunLike.congr_fun h 1
    simp only [affineSemilinearPerm_apply, map_one, mul_one, hb] at h1; exact add_right_cancel h1
  refine ⟨hm, ?_, hb⟩; ext x
  have hx := DFunLike.congr_fun h x; simp only [affineSemilinearPerm_apply, hm, hb] at hx
  simpa [← mul_assoc] using congrArg ((m₂⁻¹ : Rˣ) * · : R → R) (add_right_cancel hx)

/-- The $1$-dimensional affine permutation $x \mapsto m x + b$ on a ring $R$. -/
def affinePerm (m : Rˣ) (b : R) : Equiv.Perm R := affineSemilinearPerm m 1 b

/-- Definitional unfolding of `PaperLib.SemilinearGroup.affinePerm`. -/
lemma affinePerm_def (m : Rˣ) (b : R) : affinePerm m b = affineSemilinearPerm m 1 b := by rfl

/-- Evaluating `PaperLib.SemilinearGroup.affinePerm` $m\ b$ at $x$ yields $m x + b$. -/
@[simp, grind =] theorem affinePerm_apply (m : Rˣ) (b x : R) :
    affinePerm m b x = (m : R) * x + b := by rfl

/-- Evaluating the inverse of `PaperLib.SemilinearGroup.affinePerm` $m\ b$ at $y$. -/
@[simp, grind =] theorem affinePerm_symm_apply (m : Rˣ) (b y : R) :
    (affinePerm m b).symm y = (m⁻¹ : Rˣ) * (y - b) := by rfl

/-- Applying `PaperLib.SemilinearGroup.affinePerm` to $(1, 0)$ gives the identity permutation. -/
@[simp, grind =] theorem affinePerm_one : affinePerm (1 : Rˣ) (0 : R) = 1 :=
  affineSemilinearPerm_one

/-- Composition law for `PaperLib.SemilinearGroup.affinePerm`. -/
theorem affinePerm_mul (m₁ m₂ : Rˣ) (b₁ b₂ : R) :
    affinePerm m₁ b₁ * affinePerm m₂ b₂ = affinePerm (m₁ * m₂) ((m₁ : R) * b₂ + b₁) := by
  simp [affinePerm_def, affineSemilinearPerm_mul]

/-- Inversion law for `PaperLib.SemilinearGroup.affinePerm`. -/
theorem affinePerm_inv (m : Rˣ) (b : R) :
    (affinePerm m b)⁻¹ = affinePerm m⁻¹ (-((m⁻¹ : Rˣ) * b)) := by
  simp [affinePerm_def, affineSemilinearPerm_inv]

/-- Two affine permutations agree if and only if their parameters coincide. -/
theorem affinePerm_eq_iff {m₁ m₂ : Rˣ} {b₁ b₂ : R} :
    affinePerm m₁ b₁ = affinePerm m₂ b₂ ↔ m₁ = m₂ ∧ b₁ = b₂ := by
  simp [affinePerm_def, affineSemilinearPerm_eq_iff]

variable (R) in
/-- The $1$-dimensional affine semilinear group $\mathrm{A\Gamma L}_1(R) \le \mathrm{Perm}(R)$. -/
def affineSemilinearSubgroup : Subgroup (Equiv.Perm R) where
  carrier := {π | ∃ (m : Rˣ) (σ : RingAut R) (b : R), affineSemilinearPerm m σ b = π}
  mul_mem' := by
    rintro _ _ ⟨m₁, σ₁, b₁, rfl⟩ ⟨m₂, σ₂, b₂, rfl⟩
    exact ⟨_, _, _, (affineSemilinearPerm_mul m₁ m₂ σ₁ σ₂ b₁ b₂).symm⟩
  one_mem' := ⟨1, 1, 0, affineSemilinearPerm_one⟩
  inv_mem' := by rintro _ ⟨m, σ, b, rfl⟩; exact ⟨_, _, _, (affineSemilinearPerm_inv m σ b).symm⟩

/-- Carrier equality unfolding `PaperLib.SemilinearGroup.affineSemilinearSubgroup`. -/
lemma affineSemilinearSubgroup_def :
    (affineSemilinearSubgroup R : Set (Equiv.Perm R)) =
      {π | ∃ (m : Rˣ) (σ : RingAut R) (b : R), affineSemilinearPerm m σ b = π} := by rfl

/-- Membership in `PaperLib.SemilinearGroup.affineSemilinearSubgroup` $R$. -/
theorem mem_affineSemilinearSubgroup_iff {π : Equiv.Perm R} :
    π ∈ affineSemilinearSubgroup R ↔
      ∃ (m : Rˣ) (σ : RingAut R) (b : R), affineSemilinearPerm m σ b = π := Iff.rfl

/-- Every `PaperLib.SemilinearGroup.affineSemilinearPerm` lies in `affineSemilinearSubgroup`. -/
theorem affineSemilinearPerm_mem_affineSemilinearSubgroup (m : Rˣ) (σ : RingAut R) (b : R) :
    affineSemilinearPerm m σ b ∈ affineSemilinearSubgroup R := ⟨m, σ, b, rfl⟩

/-- Every `PaperLib.SemilinearGroup.affinePerm` lies in `affineSemilinearSubgroup`. -/
theorem affinePerm_mem_affineSemilinearSubgroup (m : Rˣ) (b : R) :
    affinePerm m b ∈ affineSemilinearSubgroup R := ⟨m, 1, b, rfl⟩

end Ring

section Field

variable {F : Type*} [Field F]

variable (F) in
/-- The Paley affine semilinear subgroup $\tilde{G}(F) \le \mathrm{Perm}(F)$ of maps
$x \mapsto m \cdot \sigma(x) + b$ with $(m : F)$ a nonzero square. -/
def paleySemilinearSubgroup : Subgroup (Equiv.Perm F) where
  carrier := {π | ∃ (m : Fˣ) (σ : RingAut F) (b : F),
    IsSquare (m : F) ∧ affineSemilinearPerm m σ b = π}
  mul_mem' := by
    rintro _ _ ⟨m₁, σ₁, b₁, hm₁, rfl⟩ ⟨m₂, σ₂, b₂, hm₂, rfl⟩
    refine ⟨_, _, _, ?_, (affineSemilinearPerm_mul m₁ m₂ σ₁ σ₂ b₁ b₂).symm⟩
    rw [Units.val_mul, coe_ringAutToMulAut_apply]; exact hm₁.mul (hm₂.map σ₁)
  one_mem' := ⟨1, 1, 0, IsSquare.one, affineSemilinearPerm_one⟩
  inv_mem' := by
    rintro _ ⟨m, σ, b, hm, rfl⟩
    refine ⟨_, _, _, ?_, (affineSemilinearPerm_inv m σ b).symm⟩
    rw [coe_ringAutToMulAut_apply, Units.val_inv_eq_inv_val]; exact hm.inv.map σ⁻¹

/-- Carrier equality unfolding `PaperLib.SemilinearGroup.paleySemilinearSubgroup`. -/
lemma paleySemilinearSubgroup_def :
    (paleySemilinearSubgroup F : Set (Equiv.Perm F)) =
      {π | ∃ (m : Fˣ) (σ : RingAut F) (b : F),
        IsSquare (m : F) ∧ affineSemilinearPerm m σ b = π} := by rfl

/-- Membership characterization for `PaperLib.SemilinearGroup.paleySemilinearSubgroup` $F$. -/
theorem mem_paleySemilinearSubgroup_iff {π : Equiv.Perm F} :
    π ∈ paleySemilinearSubgroup F ↔
      ∃ (m : Fˣ) (σ : RingAut F) (b : F), IsSquare (m : F) ∧ affineSemilinearPerm m σ b = π :=
  Iff.rfl

/-- An affine semilinear map with square unit multiplier lies in `paleySemilinearSubgroup`. -/
theorem affineSemilinearPerm_mem_paleySemilinearSubgroup {m : Fˣ} (hm : IsSquare (m : F))
    (σ : RingAut F) (b : F) :
    affineSemilinearPerm m σ b ∈ paleySemilinearSubgroup F := ⟨m, σ, b, hm, rfl⟩

variable (F) in
/-- The Paley semilinear subgroup is contained in
`PaperLib.SemilinearGroup.affineSemilinearSubgroup`. -/
theorem paleySemilinearSubgroup_le_affineSemilinearSubgroup :
    paleySemilinearSubgroup F ≤ affineSemilinearSubgroup F := by
  rintro _ ⟨m, σ, b, _, rfl⟩; exact ⟨m, σ, b, rfl⟩

variable (F) in
/-- The Paley affine subgroup $\{x \mapsto m x + b \mid m \in F^\times,\, \mathrm{IsSquare}(m)\}$
inside $\mathrm{Perm}(F)$. -/
def paleyAffineSubgroup : Subgroup (Equiv.Perm F) where
  carrier := {π | ∃ (m : Fˣ) (b : F), IsSquare (m : F) ∧ affinePerm m b = π}
  mul_mem' := by
    rintro _ _ ⟨m₁, b₁, hm₁, rfl⟩ ⟨m₂, b₂, hm₂, rfl⟩
    exact ⟨_, _, Units.val_mul m₁ m₂ ▸ hm₁.mul hm₂, (affinePerm_mul m₁ m₂ b₁ b₂).symm⟩
  one_mem' := ⟨1, 0, IsSquare.one, affinePerm_one⟩
  inv_mem' := by
    rintro _ ⟨m, b, hm, rfl⟩
    exact ⟨_, _, Units.val_inv_eq_inv_val m ▸ hm.inv, (affinePerm_inv m b).symm⟩

/-- Carrier equality unfolding `PaperLib.SemilinearGroup.paleyAffineSubgroup`. -/
lemma paleyAffineSubgroup_def :
    (paleyAffineSubgroup F : Set (Equiv.Perm F)) =
      {π | ∃ (m : Fˣ) (b : F), IsSquare (m : F) ∧ affinePerm m b = π} := by rfl

/-- Membership characterization for `PaperLib.SemilinearGroup.paleyAffineSubgroup` $F$. -/
theorem mem_paleyAffineSubgroup_iff {π : Equiv.Perm F} :
    π ∈ paleyAffineSubgroup F ↔
      ∃ (m : Fˣ) (b : F), IsSquare (m : F) ∧ affinePerm m b = π := Iff.rfl

/-- An affine permutation with square unit multiplier belongs to `paleyAffineSubgroup`. -/
theorem affinePerm_mem_paleyAffineSubgroup {m : Fˣ} (hm : IsSquare (m : F)) (b : F) :
    affinePerm m b ∈ paleyAffineSubgroup F := ⟨m, b, hm, rfl⟩

variable (F) in
/-- The Paley affine subgroup is contained in
`PaperLib.SemilinearGroup.paleySemilinearSubgroup`. -/
theorem paleyAffineSubgroup_le_paleySemilinearSubgroup :
    paleyAffineSubgroup F ≤ paleySemilinearSubgroup F := by
  rintro _ ⟨m, b, hm, rfl⟩; exact ⟨m, 1, b, hm, rfl⟩

/-- Over a prime field $\mathbb{Z}/p\mathbb{Z}$, the Paley semilinear and affine subgroups agree. -/
theorem paleySemilinearSubgroup_zmod_eq_paleyAffineSubgroup (p : ℕ) [Fact p.Prime] :
    paleySemilinearSubgroup (ZMod p) = paleyAffineSubgroup (ZMod p) := by
  refine le_antisymm ?_ (paleyAffineSubgroup_le_paleySemilinearSubgroup (ZMod p))
  rintro _ ⟨m, σ, b, hm, rfl⟩; rw [Subsingleton.elim σ 1]; exact ⟨m, b, hm, rfl⟩

variable (F) in
/-- Explicit parameter bijection `(quadraticResiduesSubgroup F) × F ≃ paleyAffineSubgroup F`. -/
def paleyAffineParamEquiv :
    FiniteField.quadraticResiduesSubgroup F × F ≃ paleyAffineSubgroup F where
  toFun p := ⟨affinePerm p.1.1 p.2, p.1.1, p.2,
    FiniteField.mem_quadraticResiduesSubgroup_iff.mp p.1.2, rfl⟩
  invFun g :=
    ⟨⟨Units.mk0 (g.1 1 - g.1 0) (by obtain ⟨m, b, _, hg⟩ := g.2; rw [← hg]; simp [m.ne_zero]),
      FiniteField.mem_quadraticResiduesSubgroup_iff.mpr (by
        rw [Units.val_mk0]; obtain ⟨m, b, hm, hg⟩ := g.2; rw [← hg]; simpa using hm)⟩, g.1 0⟩
  left_inv p := by rcases p with ⟨⟨m, hm⟩, b⟩; ext <;> simp
  right_inv g := by
    obtain ⟨m, b, _, hg⟩ := g.2; refine Subtype.ext ?_; ext x
    simp only [affinePerm_apply, Units.val_mk0, ← hg, mul_one, mul_zero, zero_add,
      add_sub_cancel_right]

/-- Definitional forward evaluation of `PaperLib.SemilinearGroup.paleyAffineParamEquiv`. -/
lemma paleyAffineParamEquiv_def (p : FiniteField.quadraticResiduesSubgroup F × F) :
    (paleyAffineParamEquiv F p : Equiv.Perm F) = affinePerm p.1.1 p.2 := by rfl

/-- Coercing `PaperLib.SemilinearGroup.paleyAffineParamEquiv` $F\ p$ yields
`affinePerm p.1.1 p.2`. -/
@[simp, grind =] theorem coe_paleyAffineParamEquiv_apply
    (p : FiniteField.quadraticResiduesSubgroup F × F) :
    (paleyAffineParamEquiv F p : Equiv.Perm F) = affinePerm p.1.1 p.2 := by rfl

/-- Inverse of `PaperLib.SemilinearGroup.paleyAffineParamEquiv` extracts $g(1) - g(0)$. -/
@[simp, grind =] theorem paleyAffineParamEquiv_symm_fst (g : paleyAffineSubgroup F) :
    ((((paleyAffineParamEquiv F).symm g).1 : Fˣ) : F) = g.1 1 - g.1 0 := by rfl

/-- Inverse of `PaperLib.SemilinearGroup.paleyAffineParamEquiv` extracts $g(0)$. -/
@[simp, grind =] theorem paleyAffineParamEquiv_symm_snd (g : paleyAffineSubgroup F) :
    ((paleyAffineParamEquiv F).symm g).2 = g.1 0 := by rfl

variable (F) in
/-- Explicit parameter bijection
`(quadraticResiduesSubgroup F) × RingAut F × F ≃ paleySemilinearSubgroup F`. -/
def paleySemilinearParamEquiv :
    FiniteField.quadraticResiduesSubgroup F × RingAut F × F ≃ paleySemilinearSubgroup F where
  toFun p := ⟨affineSemilinearPerm p.1.1 p.2.1 p.2.2, p.1.1, p.2.1, p.2.2,
    FiniteField.mem_quadraticResiduesSubgroup_iff.mp p.1.2, rfl⟩
  invFun g :=
    ⟨⟨Units.mk0 (g.1 1 - g.1 0) (by obtain ⟨m, σ, b, _, hg⟩ := g.2; rw [← hg]; simp [m.ne_zero]),
      FiniteField.mem_quadraticResiduesSubgroup_iff.mpr (by
        rw [Units.val_mk0]; obtain ⟨m, σ, b, hm, hg⟩ := g.2; rw [← hg]; simpa using hm)⟩,
      { toFun := fun x ↦ (g.1 1 - g.1 0)⁻¹ * (g.1 x - g.1 0)
        invFun := fun y ↦ g.1.symm ((g.1 1 - g.1 0) * y + g.1 0)
        left_inv := fun x ↦ by obtain ⟨m, σ, b, _, hg⟩ := g.2; rw [← hg]; simp [m.ne_zero]
        right_inv := fun y ↦ by obtain ⟨m, σ, b, _, hg⟩ := g.2; rw [← hg]; simp [m.ne_zero]
        map_mul' := fun x y ↦ by obtain ⟨m, σ, b, _, hg⟩ := g.2; rw [← hg]; simp [m.ne_zero]
        map_add' := fun x y ↦ by
          obtain ⟨m, σ, b, _, hg⟩ := g.2; rw [← hg]; simp [m.ne_zero, mul_add] },
      g.1 0⟩
  left_inv p := by
    rcases p with ⟨⟨m, hm⟩, σ, b⟩
    refine Prod.ext (Subtype.ext (Units.ext (by simp))) (Prod.ext ?_ (by simp)); ext x
    change (affineSemilinearPerm m σ b 1 - affineSemilinearPerm m σ b 0)⁻¹ *
      (affineSemilinearPerm m σ b x - affineSemilinearPerm m σ b 0) = σ x
    simp [m.ne_zero]
  right_inv g := by
    obtain ⟨m, σ, b, _, hg⟩ := g.2; refine Subtype.ext ?_; ext x
    change (g.1 1 - g.1 0) * ((g.1 1 - g.1 0)⁻¹ * (g.1 x - g.1 0)) + g.1 0 = g.1 x
    simp only [← hg, affineSemilinearPerm_apply, map_one, mul_one, map_zero, mul_zero, zero_add,
      add_sub_cancel_right]
    rw [mul_inv_cancel_left₀ m.ne_zero]

/-- Definitional forward evaluation of `PaperLib.SemilinearGroup.paleySemilinearParamEquiv`. -/
lemma paleySemilinearParamEquiv_def
    (p : FiniteField.quadraticResiduesSubgroup F × RingAut F × F) :
    (paleySemilinearParamEquiv F p : Equiv.Perm F) =
      affineSemilinearPerm p.1.1 p.2.1 p.2.2 := by rfl

/-- Coercing `PaperLib.SemilinearGroup.paleySemilinearParamEquiv` $F\ p$ yields
`affineSemilinearPerm p.1.1 p.2.1 p.2.2`. -/
@[simp, grind =] theorem coe_paleySemilinearParamEquiv_apply
    (p : FiniteField.quadraticResiduesSubgroup F × RingAut F × F) :
    (paleySemilinearParamEquiv F p : Equiv.Perm F) =
      affineSemilinearPerm p.1.1 p.2.1 p.2.2 := by rfl

/-- Inverse of `PaperLib.SemilinearGroup.paleySemilinearParamEquiv` extracts $g(1) - g(0)$. -/
@[simp, grind =] theorem paleySemilinearParamEquiv_symm_fst (g : paleySemilinearSubgroup F) :
    ((((paleySemilinearParamEquiv F).symm g).1 : Fˣ) : F) = g.1 1 - g.1 0 := by rfl

/-- Inverse of `PaperLib.SemilinearGroup.paleySemilinearParamEquiv` extracts $g(0)$. -/
@[simp, grind =] theorem paleySemilinearParamEquiv_symm_snd_snd (g : paleySemilinearSubgroup F) :
    ((paleySemilinearParamEquiv F).symm g).2.2 = g.1 0 := by rfl

end Field

section Cardinality

variable {F : Type*} [Field F] [Fintype F]

private lemma card_quadraticResiduesSubgroup (hF : ringChar F ≠ 2) :
    Nat.card (FiniteField.quadraticResiduesSubgroup F) = (Fintype.card F - 1) / 2 := by
  classical
  rw [← FiniteField.card_quadraticResidues hF, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_of_bijective
    (f := fun u : FiniteField.quadraticResiduesSubgroup F ↦
      (⟨(u.1 : F), FiniteField.mem_quadraticResiduesSubgroup_iff_mem_quadraticResidues.mp u.2⟩ :
        FiniteField.quadraticResidues F))
    ⟨fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)), fun ⟨x, hx⟩ ↦
      ⟨⟨Units.mk0 x (FiniteField.mem_quadraticResidues_iff.mp hx).1,
        FiniteField.mem_quadraticResiduesSubgroup_iff_mem_quadraticResidues.mpr hx⟩, rfl⟩⟩

/-- For $\mathrm{char}(F) \ne 2$, `paleyAffineSubgroup` $F$ has order $|F|(|F|-1)/2$. -/
theorem card_paleyAffineSubgroup (hF : ringChar F ≠ 2) :
    Nat.card (paleyAffineSubgroup F) = Fintype.card F * ((Fintype.card F - 1) / 2) := by
  rw [← Nat.card_congr (paleyAffineParamEquiv F), Nat.card_prod,
    card_quadraticResiduesSubgroup hF, Nat.card_eq_fintype_card, mul_comm]

/-- For $\mathrm{char}(F) \ne 2$, `paleySemilinearSubgroup` $F$ has order
$|F|(|F|-1)/2 \cdot |\mathrm{RingAut}(F)|$. -/
theorem card_paleySemilinearSubgroup (hF : ringChar F ≠ 2) :
    Nat.card (paleySemilinearSubgroup F) =
      Fintype.card F * ((Fintype.card F - 1) / 2) * Nat.card (RingAut F) := by
  rw [← Nat.card_congr (paleySemilinearParamEquiv F), Nat.card_prod, Nat.card_prod,
    card_quadraticResiduesSubgroup hF, Nat.card_eq_fintype_card (α := F)]; ring

/-- When $|F| \equiv 3 \pmod 4$, `Nat.card (paleySemilinearSubgroup F)` is odd. -/
theorem odd_card_paleySemilinearSubgroup (hq : Fintype.card F % 4 = 3) :
    Odd (Nat.card (paleySemilinearSubgroup F)) := by
  rw [card_paleySemilinearSubgroup (FiniteField.ringChar_ne_two_of_card_mod_four_eq_three hq)]
  obtain ⟨p, _, ⟨s, _⟩, hp, hcard⟩ := FiniteField.card' F; change Fintype.card F = p ^ s at hcard
  have : Fact p.Prime := ⟨hp⟩; let : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  have hcard_aut : Nat.card (RingAut F) = s := by
    rw [card_ringAut p]
    exact Nat.pow_right_injective hp.two_le (by
      simpa [Nat.card_eq_fintype_card, hcard] using FiniteField.pow_finrank_eq_natCard p F)
  have hodd_s : Odd s := by
    by_contra heven; rw [Nat.not_odd_iff_even] at heven; obtain ⟨k, hk⟩ := heven
    have hmod := congrArg (· % 4) (show Fintype.card F = p ^ k * p ^ k by rw [hcard, hk, pow_add])
    rw [hq, Nat.mul_mod] at hmod
    have : p ^ k % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases (p ^ k % 4) <;> simp at hmod
  exact ((Nat.odd_iff.mpr (by omega)).mul (Nat.odd_iff.mpr (by omega))).mul (hcard_aut ▸ hodd_s)
end Cardinality

section SemidirectProduct
variable (F : Type*) [Field F]

/-- Left-multiplication action of `FiniteField.quadraticResiduesSubgroup F` on
`Multiplicative F` sending $(m, b)$ to $m \cdot b$. -/
def paleyQRMulAut : FiniteField.quadraticResiduesSubgroup F →* MulAut (Multiplicative F) where
  toFun m :=
    { toFun := fun b ↦ Multiplicative.ofAdd ((m.1 : F) * b.toAdd),
      invFun := fun b ↦ Multiplicative.ofAdd ((m.1⁻¹ : Fˣ) * b.toAdd),
      left_inv := fun b ↦ by simp, right_inv := fun b ↦ by simp,
      map_mul' := fun b₁ b₂ ↦ congrArg Multiplicative.ofAdd (mul_add (m.1 : F) b₁.toAdd b₂.toAdd) }
  map_one' := by ext b; simp
  map_mul' m₁ m₂ := by ext b; simp [mul_assoc]
@[simp, grind =] theorem paleyQRMulAut_apply (m b) :
    paleyQRMulAut F m b = Multiplicative.ofAdd ((m.1 : F) * b.toAdd) := by rfl
@[simp, grind =] theorem paleyQRMulAut_symm_apply (m b) :
    (paleyQRMulAut F m).symm b = Multiplicative.ofAdd ((m.1⁻¹ : Fˣ) * b.toAdd) := by rfl

/-- Componentwise action of `RingAut F` on the inner semidirect product
`Multiplicative F ⋊[paleyQRMulAut F] FiniteField.quadraticResiduesSubgroup F` sending
$\sigma$ to $(b, m) \mapsto (\sigma(b), \sigma(m))$. -/
def paleyRingAutAction :
    RingAut F →* MulAut (Multiplicative F ⋊[paleyQRMulAut F]
      FiniteField.quadraticResiduesSubgroup F) where
  toFun σ :=
    let qrMap (τ : RingAut F) (m : FiniteField.quadraticResiduesSubgroup F) :
        FiniteField.quadraticResiduesSubgroup F :=
      ⟨ringAutToMulAut F τ m.1, FiniteField.mem_quadraticResiduesSubgroup_iff.mpr <|
        (coe_ringAutToMulAut_apply τ m.1).symm ▸
          (FiniteField.mem_quadraticResiduesSubgroup_iff.mp m.2).map τ⟩
    let eQR : FiniteField.quadraticResiduesSubgroup F ≃*
        FiniteField.quadraticResiduesSubgroup F :=
      { toFun := qrMap σ, invFun := qrMap σ⁻¹,
        left_inv := fun m ↦ Subtype.ext <| Units.ext <| by simp [qrMap],
        right_inv := fun m ↦ Subtype.ext <| Units.ext <| by simp [qrMap],
        map_mul' := fun m₁ m₂ ↦ Subtype.ext <| map_mul (ringAutToMulAut F σ) m₁.1 m₂.1 }
    SemidirectProduct.congr (AddEquiv.toMultiplicative σ.toAddEquiv) eQR fun m ↦ by
      ext b; simp [qrMap, eQR, map_mul]
  map_one' := by
    ext x <;> [exact congrArg Multiplicative.ofAdd rfl; exact coe_ringAutToMulAut_apply 1 x.right.1]
  map_mul' _ _ := by ext x <;> [rfl; simp [coe_ringAutToMulAut_apply]]
@[simp, grind =] theorem paleyRingAutAction_apply_left (σ : RingAut F) (x) :
    (paleyRingAutAction F σ x).left = Multiplicative.ofAdd (σ x.left.toAdd) := by rfl
@[simp, grind =] theorem paleyRingAutAction_apply_right_coe (σ : RingAut F) (x) :
    ((paleyRingAutAction F σ x).right : Fˣ) = ringAutToMulAut F σ x.right.1 := by rfl

/-- Canonical iterated semidirect product isomorphism
`((Multiplicative F ⋊[paleyQRMulAut F] quadraticResiduesSubgroup F) ⋊[paleyRingAutAction F]
RingAut F) ≃* paleySemilinearSubgroup F` sending $((b, m), \sigma)$ to
`affineSemilinearPerm m.1 σ b.toAdd`. -/
def paleySemilinearMulEquivSemidirect :
    ((Multiplicative F ⋊[paleyQRMulAut F] FiniteField.quadraticResiduesSubgroup F)
      ⋊[paleyRingAutAction F] RingAut F) ≃* paleySemilinearSubgroup F where
  toFun x := paleySemilinearParamEquiv F (x.left.right, x.right, x.left.left.toAdd)
  invFun g :=
    let p := (paleySemilinearParamEquiv F).symm g; ⟨⟨Multiplicative.ofAdd p.2.2, p.1⟩, p.2.1⟩
  left_inv x := by
    have h := (paleySemilinearParamEquiv F).left_inv (x.left.right, x.right, x.left.left.toAdd)
    exact SemidirectProduct.ext (SemidirectProduct.ext
      (congrArg (fun q ↦ Multiplicative.ofAdd q.2.2) h) (congrArg Prod.fst h))
      (congrArg (fun q ↦ q.2.1) h)
  right_inv g := (paleySemilinearParamEquiv F).right_inv g
  map_mul' x y := Subtype.ext <| by
    change affineSemilinearPerm (x.left.right.1 * ringAutToMulAut F x.right y.left.right.1)
      (x.right * y.right) (x.left.left.toAdd + (x.left.right.1 : F) * x.right y.left.left.toAdd) =
      affineSemilinearPerm x.left.right.1 x.right x.left.left.toAdd *
        affineSemilinearPerm y.left.right.1 y.right y.left.left.toAdd
    rw [affineSemilinearPerm_mul, add_comm]
lemma paleySemilinearMulEquivSemidirect_def (x) :
    (paleySemilinearMulEquivSemidirect F x : Equiv.Perm F) =
      affineSemilinearPerm x.left.right.1 x.right x.left.left.toAdd := by rfl
@[simp, grind =] theorem coe_paleySemilinearMulEquivSemidirect_apply (x) :
    (paleySemilinearMulEquivSemidirect F x : Equiv.Perm F) =
      affineSemilinearPerm x.left.right.1 x.right x.left.left.toAdd := by rfl

/-- Over any odd-characteristic finite field $F$ of degree $s = \dim_{\mathbb{F}_p}(F)$ over
$\mathrm{ZMod}\ p$, `paleySemilinearSubgroup F` is isomorphic to an iterated semidirect product
of `(Fin s → ZMod p)` by cyclic groups of orders $(|F| - 1)/2$ and $s$. -/
theorem exists_mulEquiv_iterated_semidirect_zmod [Fintype F]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (hchar : ringChar F ≠ 2) :
    let s := Module.finrank (ZMod p) F
    let d := (Fintype.card F - 1) / 2
    ∃ (φ₁ : Multiplicative (ZMod d) →* MulAut (Multiplicative (Fin s → ZMod p)))
      (φ₂ : Multiplicative (ZMod s) →*
        MulAut (Multiplicative (Fin s → ZMod p) ⋊[φ₁] Multiplicative (ZMod d))),
      Nonempty (paleySemilinearSubgroup F ≃*
        ((Multiplicative (Fin s → ZMod p) ⋊[φ₁] Multiplicative (ZMod d)) ⋊[φ₂]
          Multiplicative (ZMod s))) := by
  intro s d
  let eV : Multiplicative F ≃* Multiplicative (Fin s → ZMod p) :=
    AddEquiv.toMultiplicative (Module.finBasis (ZMod p) F).equivFun.toAddEquiv
  let eQR : FiniteField.quadraticResiduesSubgroup F ≃* Multiplicative (ZMod d) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic _)).symm.trans
      (AddEquiv.toMultiplicative
        (ZMod.ringEquivCongr (card_quadraticResiduesSubgroup hchar)).toAddEquiv)
  have hcycAut : IsCyclic (RingAut F) :=
    isCyclic_of_surjective (ringAutEquivGalZMod p F).symm (ringAutEquivGalZMod p F).symm.surjective
  let eAut : RingAut F ≃* Multiplicative (ZMod s) :=
    (zmodCyclicMulEquiv hcycAut).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr (card_ringAut p (F := F))).toAddEquiv)
  exact ⟨_, _, ⟨(paleySemilinearMulEquivSemidirect F).symm.trans
    (SemidirectProduct.congr' (φ₁ := paleyRingAutAction F)
      (SemidirectProduct.congr' (φ₁ := paleyQRMulAut F) eV eQR) eAut)⟩⟩
end SemidirectProduct

end AffineSemilinear

section ActionProperties

open MulAction
open scoped Pointwise

/-- `PaperLib.SemilinearGroup.paleyAffineSubgroup` $F$ acts transitively on any field $F$. -/
theorem isPretransitive_paleyAffineSubgroup (F : Type*) [Field F] :
    IsPretransitive (paleyAffineSubgroup F) F where
  exists_smul_eq a b :=
    ⟨⟨affinePerm 1 (b - a), affinePerm_mem_paleyAffineSubgroup IsSquare.one (b - a)⟩, by
      change (1 : F) * a + (b - a) = b; ring⟩

/-- `PaperLib.SemilinearGroup.paleySemilinearSubgroup` $F$ acts transitively on any field $F$. -/
theorem isPretransitive_paleySemilinearSubgroup (F : Type*) [Field F] :
    IsPretransitive (paleySemilinearSubgroup F) F where
  exists_smul_eq a b :=
    ⟨⟨affineSemilinearPerm 1 1 (b - a),
      affineSemilinearPerm_mem_paleySemilinearSubgroup IsSquare.one 1 (b - a)⟩, by
      simp [Subgroup.smul_def]⟩

private lemma exists_paleyAffineSubgroup_smul_eq_of_isSquare {F : Type*} [Field F]
    {a b c d : F} (hab : a ≠ b) (hcd : c ≠ d) (hsq : IsSquare ((d - c) * (b - a)⁻¹)) :
    ∃ g : paleyAffineSubgroup F, g • a = c ∧ g • b = d := by
  let m : Fˣ := Units.mk0 ((d - c) * (b - a)⁻¹)
    (mul_ne_zero (sub_ne_zero.mpr hcd.symm) (inv_ne_zero (sub_ne_zero.mpr hab.symm)))
  refine ⟨⟨affinePerm m (c - (m : F) * a),
    affinePerm_mem_paleyAffineSubgroup (by simpa [m] using hsq) _⟩,
    by change (m : F) * a + (c - (m : F) * a) = c; ring, ?_⟩
  change (m : F) * b + (c - (m : F) * a) = d
  calc (m : F) * b + (c - (m : F) * a) = ((d - c) * (b - a)⁻¹) * (b - a) + c := by
        change (m : F) * b + (c - (m : F) * a) = (m : F) * (b - a) + c; ring
    _ = d := by rw [inv_mul_cancel_right₀ (sub_ne_zero.mpr hab.symm), sub_add_cancel]

private lemma smul_pair_finset {F : Type*} [DecidableEq F] {a b : F} (g : Equiv.Perm F) :
    g • ({a, b} : Finset F) = {g a, g b} := by
  ext z; simp only [Finset.mem_smul_finset, Finset.mem_insert, Finset.mem_singleton,
    Equiv.Perm.smul_def]; aesop

/-- For $|F| \equiv 3 \pmod 4$, `paleyAffineSubgroup` $F$ is $2$-homogeneous. -/
theorem isPretransitive_powersetCard_two_paleyAffineSubgroup {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 3) :
    IsPretransitive (paleyAffineSubgroup F) (Set.powersetCard F 2) := by
  let p01 : Set.powersetCard F 2 :=
    Set.powersetCard.ofCard (Finset.card_pair (zero_ne_one (α := F)))
  have from_pair : ∀ s : Set.powersetCard F 2, ∃ g : paleyAffineSubgroup F, g • p01 = s := by
    rintro ⟨s, hs⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp hs)
    by_cases hsq : IsSquare (b - a)
    · obtain ⟨g, hg0, hg1⟩ := exists_paleyAffineSubgroup_smul_eq_of_isSquare zero_ne_one hab
        (by simpa using hsq)
      refine ⟨g, Subtype.ext ?_⟩; change (g.1 : Equiv.Perm F) • ({0, 1} : Finset F) = {a, b}
      rw [smul_pair_finset, show g.1 0 = a from hg0, show g.1 1 = b from hg1]
    · have hsq' : IsSquare (a - b) := neg_sub b a ▸
        (FiniteField.isSquare_neg_iff_not_isSquare hq (sub_ne_zero.mpr hab.symm)).mpr hsq
      obtain ⟨g, hg0, hg1⟩ := exists_paleyAffineSubgroup_smul_eq_of_isSquare zero_ne_one hab.symm
        (by simpa using hsq')
      refine ⟨g, Subtype.ext ?_⟩; change (g.1 : Equiv.Perm F) • ({0, 1} : Finset F) = {a, b}
      rw [smul_pair_finset, show g.1 0 = b from hg0, show g.1 1 = a from hg1, Finset.pair_comm]
  refine ⟨fun s₁ s₂ ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := from_pair s₁; obtain ⟨g₂, hg₂⟩ := from_pair s₂
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩

/-- For $|F| \equiv 3 \pmod 4$, `paleySemilinearSubgroup` $F$ is $2$-homogeneous. -/
theorem isPretransitive_powersetCard_two_paleySemilinearSubgroup {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 3) :
    IsPretransitive (paleySemilinearSubgroup F) (Set.powersetCard F 2) := by
  have := isPretransitive_powersetCard_two_paleyAffineSubgroup hq
  refine ⟨fun s₁ s₂ ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, hgs⟩ := exists_smul_eq (paleyAffineSubgroup F) s₁ s₂
  refine ⟨⟨g, paleyAffineSubgroup_le_paleySemilinearSubgroup F hg⟩, Subtype.ext ?_⟩
  have hval : (⟨g, hg⟩ : paleyAffineSubgroup F) • (s₁ : Finset F) = (s₂ : Finset F) := by
    simpa [Set.powersetCard.coe_smul] using congrArg Subtype.val hgs
  simpa [Set.powersetCard.coe_smul, Subgroup.smul_def] using hval

/-- When $-1$ is not a square in $F$, `paleySemilinearSubgroup` $F$ is not $2$-transitive. -/
theorem not_isMultiplyPretransitive_two_paleySemilinearSubgroup_of_not_isSquare {F : Type*}
    [Field F] (hnsq : ¬ IsSquare (-1 : F)) :
    ¬ IsMultiplyPretransitive (paleySemilinearSubgroup F) F 2 := by
  rw [is_two_pretransitive_iff]; intro h2
  obtain ⟨⟨g, m, σ, b, hm, rfl⟩, hg0, hg1⟩ := h2 (zero_ne_one : (0 : F) ≠ 1) one_ne_zero
  have hb : b = 1 := by simpa [Subgroup.smul_def] using hg0
  have hm1 : (m : F) + 1 = 0 := by simpa [Subgroup.smul_def, hb] using hg1
  exact hnsq ((eq_neg_of_add_eq_zero_left hm1) ▸ hm)

/-- For $|F| \equiv 3 \pmod 4$, `paleySemilinearSubgroup` $F$ is not $2$-transitive. -/
theorem not_isMultiplyPretransitive_two_paleySemilinearSubgroup {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    ¬ IsMultiplyPretransitive (paleySemilinearSubgroup F) F 2 :=
  not_isMultiplyPretransitive_two_paleySemilinearSubgroup_of_not_isSquare
    (FiniteField.not_isSquare_neg_one_of_card_mod_four_eq_three hq)

/-- Over any field $F$, the affine semilinear group $\mathrm{A\Gamma L}_1(F)$ is $2$-transitive. -/
theorem isMultiplyPretransitive_two_affineSemilinearSubgroup (F : Type*) [Field F] :
    IsMultiplyPretransitive (affineSemilinearSubgroup F) F 2 := by
  rw [is_two_pretransitive_iff]; intro a b c d hab hcd
  let m : Fˣ := Units.mk0 ((d - c) / (b - a))
    (div_ne_zero (sub_ne_zero.mpr hcd.symm) (sub_ne_zero.mpr hab.symm))
  refine ⟨⟨affinePerm m (c - (m : F) * a), affinePerm_mem_affineSemilinearSubgroup m _⟩,
    by change (m : F) * a + (c - (m : F) * a) = c; ring, ?_⟩
  change (m : F) * b + (c - (m : F) * a) = d
  calc (m : F) * b + (c - (m : F) * a) = (m : F) * (b - a) + c := by ring
    _ = d := by rw [show (m : F) * (b - a) = d - c from
        div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm), sub_add_cancel]

end ActionProperties

section PaleyTournamentAndCarlitz

/-- A permutation $\pi$ of $F$ preserves the Paley tournament if
$\mathrm{IsSquare}(\pi(x) - \pi(y)) \leftrightarrow \mathrm{IsSquare}(x - y)$ for all $x \ne y$. -/
def PreservesPaleyTournament (F : Type*) [Field F] (π : Equiv.Perm F) : Prop :=
  ∀ x y : F, x ≠ y → (IsSquare (π x - π y) ↔ IsSquare (x - y))

/-- Propositional equality unfolding `PaperLib.SemilinearGroup.PreservesPaleyTournament`. -/
lemma preservesPaleyTournament_def (F : Type*) [Field F] (π : Equiv.Perm F) :
    PreservesPaleyTournament F π =
      (∀ x y : F, x ≠ y → (IsSquare (π x - π y) ↔ IsSquare (x - y))) := by rfl

/-- Characterization of `PaperLib.SemilinearGroup.PreservesPaleyTournament`. -/
theorem preservesPaleyTournament_iff {F : Type*} [Field F] {π : Equiv.Perm F} :
    PreservesPaleyTournament F π ↔
      ∀ x y : F, x ≠ y → (IsSquare (π x - π y) ↔ IsSquare (x - y)) := Iff.rfl

/-- A Paley tournament automorphism preserves squareness of differences unconditionally. -/
theorem PreservesPaleyTournament.isSquare_sub_iff {F : Type*} [Field F] {π : Equiv.Perm F}
    (hπ : PreservesPaleyTournament F π) (x y : F) :
    IsSquare (π x - π y) ↔ IsSquare (x - y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · exact hπ x y hxy

variable (F : Type*) [Field F] in
/-- The Paley tournament automorphism group of a field $F$. -/
def paleyTournamentAutSubgroup : Subgroup (Equiv.Perm F) where
  carrier := {π | PreservesPaleyTournament F π}
  mul_mem' {π₁ π₂} h₁ h₂ x y hxy := (h₁.isSquare_sub_iff (π₂ x) (π₂ y)).trans (h₂ x y hxy)
  one_mem' _ _ _ := Iff.rfl
  inv_mem' {π} h x y _ := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      (h.isSquare_sub_iff (π.symm x) (π.symm y)).symm

/-- Carrier equality unfolding `PaperLib.SemilinearGroup.paleyTournamentAutSubgroup`. -/
lemma paleyTournamentAutSubgroup_def (F : Type*) [Field F] :
    (paleyTournamentAutSubgroup F : Set (Equiv.Perm F)) =
      {π | PreservesPaleyTournament F π} := by rfl

/-- Membership characterization for `PaperLib.SemilinearGroup.paleyTournamentAutSubgroup` $F$. -/
@[simp, grind =] theorem mem_paleyTournamentAutSubgroup_iff {F : Type*} [Field F]
    {π : Equiv.Perm F} :
    π ∈ paleyTournamentAutSubgroup F ↔ PreservesPaleyTournament F π := Iff.rfl

/-- Every element of `paleySemilinearSubgroup` $F$ preserves the Paley tournament. -/
theorem paleySemilinearSubgroup_le_paleyTournamentAutSubgroup (F : Type*) [Field F] :
    paleySemilinearSubgroup F ≤ paleyTournamentAutSubgroup F := by
  rintro _ ⟨m, σ, b, hm, rfl⟩ x y _
  rw [show affineSemilinearPerm m σ b x - affineSemilinearPerm m σ b y = (m : F) * σ (x - y) by
    simp only [affineSemilinearPerm_apply, map_sub]; ring]
  refine ⟨fun hsq ↦ ?_, fun hsq ↦ hm.mul (hsq.map σ)⟩
  have hsq' : IsSquare ((m⁻¹ : Fˣ) * ((m : F) * σ (x - y))) :=
    (Units.val_inv_eq_inv_val m ▸ hm.inv).mul hsq
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hsq'
  simpa using hsq'.map σ.symm

/-! ### Base-$p$ digit helpers and Carlitz's (1960) polynomial argument -/
private def basePDigitSum (p s : ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, a i * p ^ i
private lemma basePDigitSum_succ (p s : ℕ) (a : ℕ → ℕ) :
    basePDigitSum p (s + 1) a = a 0 + p * basePDigitSum p s (fun i ↦ a (i + 1)) := by
  simp only [basePDigitSum, Finset.sum_range_succ', pow_zero, mul_one, pow_succ', mul_left_comm,
    ← Finset.mul_sum]; ring
private lemma basePDigitSum_lt {p s : ℕ} (a : ℕ → ℕ) (ha : ∀ i < s, a i < p) :
    basePDigitSum p s a < p ^ s := by
  induction s generalizing a with
  | zero => simp [basePDigitSum]
  | succ s ih =>
    rw [basePDigitSum_succ, pow_succ']
    have := ha 0 (Nat.zero_lt_succ s)
    have := ih (fun i ↦ a (i + 1)) fun i hi ↦ ha (i + 1) (Nat.succ_lt_succ hi); nlinarith
private lemma basePDigitSum_div_pow_mod {p s : ℕ} (hp : 0 < p) (a : ℕ → ℕ)
    (ha : ∀ i < s, a i < p) {i : ℕ} (hi : i < s) :
    basePDigitSum p s a / p ^ i % p = a i := by
  induction s generalizing i a with
  | zero => omega
  | succ s ih =>
    rw [basePDigitSum_succ]; have ha0 := ha 0 (Nat.zero_lt_succ s)
    rcases i with _ | i
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt ha0, zero_add]
      exact ih (fun j ↦ a (j + 1)) (fun j hj ↦ ha (j + 1) (Nat.succ_lt_succ hj))
        (Nat.lt_of_succ_lt_succ hi)
private lemma eq_basePDigitSum_digits {p s n : ℕ} (hp : 0 < p) (hn : n < p ^ s) :
    n = basePDigitSum p s (fun i ↦ n / p ^ i % p) := by
  induction s generalizing n with
  | zero => simp [basePDigitSum, Nat.lt_one_iff.mp (pow_zero p ▸ hn)]
  | succ s ih =>
    rw [basePDigitSum_succ, pow_zero, Nat.div_one]
    have ih' := ih ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using hn))
    simp_rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ih'; rw [← ih', Nat.mod_add_div]
private lemma basePDigitSum_half_eq {p s : ℕ} (hp : Odd p) :
    basePDigitSum p s (fun _ ↦ (p - 1) / 2) = (p ^ s - 1) / 2 := by
  induction s with
  | zero => simp [basePDigitSum]
  | succ s ih =>
    rw [basePDigitSum_succ, ih]
    obtain ⟨d, rfl⟩ := hp; obtain ⟨m, hm⟩ : Odd ((2 * d + 1) ^ s) := Odd.pow ⟨d, rfl⟩
    have h3 : (2 * d + 1) ^ (s + 1) - 1 = 2 * (d + (2 * d + 1) * m) := by
      rw [pow_succ', hm]; ring_nf; omega
    rw [show ((2 * d + 1) ^ s - 1) / 2 = m by omega, h3, Nat.mul_div_right _ (by decide)]; omega
private lemma not_dvd_choose_half_pow_sub_one_iff {p s r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hr : r < p ^ s) :
    ¬ p ∣ ((p ^ s - 1) / 2).choose r ↔ ∀ i < s, r / p ^ i % p ≤ (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt_t : (p ^ s - 1) / 2 < p ^ s := by have := Nat.one_le_pow s p hp.pos; omega
  have hmod := Choose.choose_modEq_prod_range_choose_nat (p := p) hlt_t hr
  rw [hmod.dvd_iff dvd_rfl, Prime.dvd_finsetProd_iff hp.prime]
  simp only [not_exists, not_and, Finset.mem_range]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [show ((p ^ s - 1) / 2) / p ^ i % p = (p - 1) / 2 by
    rw [← basePDigitSum_half_eq hodd,
      basePDigitSum_div_pow_mod hp.pos _ (fun _ _ ↦ by have := hp.two_le; omega) hi]]
  refine ⟨fun h ↦ by by_contra! hgt; exact h (Nat.choose_eq_zero_of_lt hgt ▸ dvd_zero p),
    fun hle hdvd ↦ ?_⟩
  have hfac : p ∣ ((p - 1) / 2).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hle]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hfac_ndvd : ∀ m < p, ¬ p ∣ m.factorial := fun m ↦ by
    induction m with
    | zero => intro _ h; exact hp.not_dvd_one h
    | succ m ih =>
      intro hlt hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
      · exact ih (by omega) h2
  exact hfac_ndvd ((p - 1) / 2) (by have := hp.two_le; omega) hfac
private def cycShift (p s r j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, (j / p ^ i % p) * p ^ ((i + r) % s)
private lemma mod_shift_cancel {s r i : ℕ} (hs : 0 < s) (hi : i < s) :
    ((i + r) % s + (s - r % s)) % s = i := by
  have hrlt : r % s < s := Nat.mod_lt _ hs
  rw [show (i + r) % s = (i + r % s) % s by rw [Nat.add_mod, Nat.add_mod i (r % s), Nat.mod_mod],
    Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' hrlt.le, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
private lemma cycShift_eq_basePDigitSum {p s : ℕ} (hs : 0 < s) (r j : ℕ) :
    cycShift p s r j = basePDigitSum p s (fun k ↦ j / p ^ ((k + (s - r % s)) % s) % p) := by
  rw [cycShift, basePDigitSum]
  refine Finset.sum_bij (fun i _ ↦ (i + r) % s)
    (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hs))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h' := congrArg (fun x ↦ (x + (s - r % s)) % s) h
      rwa [mod_shift_cancel hs (Finset.mem_range.mp hi₁),
        mod_shift_cancel hs (Finset.mem_range.mp hi₂)] at h')
    (fun k hk ↦ ⟨(k + (s - r % s)) % s, Finset.mem_range.mpr (Nat.mod_lt _ hs), by
      have hrlt : r % s < s := Nat.mod_lt _ hs; have hklt : k < s := Finset.mem_range.mp hk
      calc ((k + (s - r % s)) % s + r) % s = (k + (s - r % s) + r) % s := Nat.mod_add_mod _ _ _
        _ = ((k + (s - r % s)) % s + r % s) % s := Nat.add_mod _ _ _
        _ = (k + (s - r % s) + r % s) % s := Nat.mod_add_mod _ _ _
        _ = (k + s) % s := by rw [add_assoc, Nat.sub_add_cancel hrlt.le]
        _ = k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hklt]⟩)
    (fun i hi ↦ by rw [mod_shift_cancel hs (Finset.mem_range.mp hi)])
private lemma cycShift_injOn {p s : ℕ} (hp : 0 < p) (hs : 0 < s) (r : ℕ) :
    Set.InjOn (cycShift p s r) (Finset.range (p ^ s) : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  rw [eq_basePDigitSum_digits hp hj₁, eq_basePDigitSum_digits hp hj₂]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h0 := congrArg (fun n ↦ n / p ^ ((i + r) % s) % p) heq
  rw [cycShift_eq_basePDigitSum hs, cycShift_eq_basePDigitSum hs,
    basePDigitSum_div_pow_mod hp _ (fun _ _ ↦ Nat.mod_lt _ hp) (Nat.mod_lt _ hs),
    basePDigitSum_div_pow_mod hp _ (fun _ _ ↦ Nat.mod_lt _ hp) (Nat.mod_lt _ hs),
    mod_shift_cancel hs (Finset.mem_range.mp hi)] at h0
  dsimp only; rw [h0]
private lemma cycShift_pow {p s r a : ℕ} (hp : 1 < p) (ha : a < s) :
    cycShift p s r (p ^ a) = p ^ ((a + r) % s) := by
  rw [cycShift, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ha)]
  have hzero : ∑ i ∈ (Finset.range s).erase a, (p ^ a / p ^ i % p) * p ^ ((i + r) % s) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_range] at hi
      rcases lt_or_gt_of_ne hi.1 with hlt | hgt
      · rw [Nat.pow_div hlt.le (by omega), Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega)),
          zero_mul]
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp hgt), Nat.zero_mod, zero_mul]
  rw [hzero, add_zero, Nat.div_self (pow_pos (by omega) a), Nat.mod_eq_of_lt hp, one_mul]
private lemma pow_cycShift_eq_of_lt {F : Type*} [Field F] [Fintype F] {p s : ℕ}
    (hp : 0 < p) (hcard : Fintype.card F = p ^ s) {r j : ℕ} (hj : j < p ^ s) (x : F) :
    x ^ cycShift p s r j = (x ^ j) ^ p ^ r := by
  conv_rhs => rw [eq_basePDigitSum_digits hp hj]
  rw [cycShift, basePDigitSum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : p ^ (i + r) = p ^ ((i + r) % s) * (p ^ s) ^ ((i + r) / s) := by
    conv_lhs => rw [← Nat.div_add_mod (i + r) s]; rw [add_comm (s * _), pow_add, pow_mul]
  have hpow : x ^ p ^ (i + r) = x ^ p ^ ((i + r) % s) := by
    rw [hexp, pow_mul, ← hcard, FiniteField.pow_card_pow]
  rw [← pow_mul, mul_assoc, ← pow_add, mul_comm (j / p ^ i % p), mul_comm (j / p ^ i % p),
    pow_mul, pow_mul, hpow]
private noncomputable def reducedPoly {F : Type*} [Field F] [Fintype F] (g : F → F) :
    Polynomial F :=
  ∑ a : F, Polynomial.C (g a) * (1 - (Polynomial.X - Polynomial.C a) ^ (Fintype.card F - 1))
private lemma eval_reducedPoly {F : Type*} [Field F] [Fintype F] (g : F → F) (x : F) :
    (reducedPoly g).eval x = g x := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [reducedPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single x]
  · simp [Nat.sub_ne_zero_of_lt hq]
  · intro a _ hax
    simp [FiniteField.pow_card_sub_one_eq_one (x - a) (sub_ne_zero.mpr hax.symm)]
  · exact fun hx ↦ (hx (Finset.mem_univ x)).elim
private lemma natDegree_reducedPoly_lt {F : Type*} [Field F] [Fintype F] (g : F → F) :
    (reducedPoly g).natDegree < Fintype.card F := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact (Polynomial.natDegree_sum_le_of_forall_le (n := Fintype.card F - 1) _ _ fun _ _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_pow_le).trans (by simp))))).trans_lt (by omega)
private lemma eq_reducedPoly_of_natDegree_lt {F : Type*} [Field F] [Fintype F]
    {P : Polynomial F} {g : F → F} (hdeg : P.natDegree < Fintype.card F)
    (heval : ∀ x : F, P.eval x = g x) : P = reducedPoly g :=
  sub_eq_zero.mp <| Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - reducedPoly g)
    Function.injective_id (fun x ↦ by simp [heval x, eval_reducedPoly])
    ((Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg (natDegree_reducedPoly_lt g)))
private lemma preservesPaleyTournament_pow_eq {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {π : Equiv.Perm F} (hπ : PreservesPaleyTournament F π) (x y : F) :
    (π x - π y) ^ ((Fintype.card F - 1) / 2) = (x - y) ^ ((Fintype.card F - 1) / 2) := by
  have hodd : Odd (Fintype.card F) :=
    Nat.odd_iff.mpr (by exact_mod_cast FiniteField.odd_card_of_char_ne_two hF)
  obtain ⟨k, hk⟩ := hodd; have := Fintype.one_lt_card (α := F)
  by_cases hxy : x = y
  · subst hxy; simp [zero_pow (by omega : (Fintype.card F - 1) / 2 ≠ 0)]
  · rw [show (Fintype.card F - 1) / 2 = Fintype.card F / 2 by omega]
    by_cases hsq : IsSquare (x - y)
    · rw [(FiniteField.isSquare_iff hF (sub_ne_zero.mpr hxy)).mp hsq,
        (FiniteField.isSquare_iff hF (sub_ne_zero.mpr (π.injective.ne hxy))).mp
          ((hπ x y hxy).mpr hsq)]
    · rw [← Nat.card_eq_fintype_card, TauCeti.FiniteField.pow_card_div_two_eq_neg_one hsq,
        TauCeti.FiniteField.pow_card_div_two_eq_neg_one (fun h ↦ hsq ((hπ x y hxy).mp h))]
private def carlitzIndexSet (p s : ℕ) : Finset ℕ :=
  (Finset.range ((p ^ s - 1) / 2 + 1)).filter
    fun j ↦ ∀ i ∈ Finset.range s, j / p ^ i % p ≤ (p - 1) / 2
private lemma mem_carlitzIndexSet_of_digits_le {p s m : ℕ} (hp : Odd p) (hp0 : 0 < p)
    (hm : m < p ^ s) (hdig : ∀ i < s, m / p ^ i % p ≤ (p - 1) / 2) :
    m ∈ carlitzIndexSet p s := by
  rw [carlitzIndexSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_succ_of_le ?_, fun i hi ↦ hdig i (Finset.mem_range.mp hi)⟩
  calc m = basePDigitSum p s (fun i ↦ m / p ^ i % p) := eq_basePDigitSum_digits hp0 hm
    _ ≤ basePDigitSum p s (fun _ ↦ (p - 1) / 2) :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _ (hdig i (Finset.mem_range.mp hi))
    _ = (p ^ s - 1) / 2 := basePDigitSum_half_eq hp
private lemma mem_carlitzIndexSet_of_le_half {p s k : ℕ} (hp : Odd p) (hp3 : 3 ≤ p)
    (hs : 0 < s) (hk : k ≤ (p - 1) / 2) : k ∈ carlitzIndexSet p s := by
  refine mem_carlitzIndexSet_of_digits_le hp (by omega)
    (by have : p ≤ p ^ s := Nat.le_self_pow hs.ne' p; omega) fun j _ ↦ ?_
  rcases j with _ | j
  · rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]; exact hk
  · rw [Nat.div_eq_of_lt (by
      have : p ≤ p ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) p; omega), Nat.zero_mod]
    exact Nat.zero_le _
private lemma mem_carlitzIndexSet_half_add_pow {p s d : ℕ} (hp : Odd p) (hp3 : 3 ≤ p)
    (hd0 : 0 < d) (hds : d < s) : (p - 1) / 2 + p ^ d ∈ carlitzIndexSet p s := by
  let a : ℕ → ℕ := fun i ↦ if i = 0 then (p - 1) / 2 else if i = d then 1 else 0
  have ha : ∀ i < s, a i < p := fun i _ ↦ by dsimp [a]; split_ifs <;> omega
  have hsum : basePDigitSum p s a = (p - 1) / 2 + p ^ d := by
    rw [basePDigitSum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < s)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hd0.ne', Finset.mem_range.mpr hds⟩),
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_erase, Finset.mem_range] at hx; simp [a, hx.1, hx.2.1],
      add_zero]; simp [a, hd0.ne']
  refine mem_carlitzIndexSet_of_digits_le hp (by omega) (hsum ▸ basePDigitSum_lt a ha) fun i hi ↦ ?_
  rw [← hsum, basePDigitSum_div_pow_mod (by omega) a ha hi]; dsimp [a]; split_ifs <;> omega
private lemma exists_shift_gt_top_pow {p s m : ℕ} (hp : 1 < p) (hs : 0 < s)
    (hm : m < p ^ s) (hdig : ∀ i < s, m / p ^ i % p ≤ 1)
    (hne : ∀ a < s, m ≠ p ^ a) (hm0 : 0 < m) :
    ∃ r < s, p ^ (s - 1) < cycShift p s r m := by
  have hcard : 2 ≤ ((Finset.range s).filter fun i ↦ m / p ^ i % p = 1).card := by
    by_contra! hlt
    interval_cases h : ((Finset.range s).filter fun i ↦ m / p ^ i % p = 1).card
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      have : m = 0 := by
        rw [eq_basePDigitSum_digits (by omega : 0 < p) hm, basePDigitSum]
        exact Finset.sum_eq_zero fun i hi ↦ by
          have := hdig i (Finset.mem_range.mp hi); have := h hi
          simp [show m / p ^ i % p = 0 by omega]
      omega
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      have ham := ha.symm ▸ Finset.mem_singleton_self a
      rw [Finset.mem_filter, Finset.mem_range] at ham
      refine hne a ham.1 ?_
      rw [eq_basePDigitSum_digits (by omega : 0 < p) hm, basePDigitSum,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ham.1), Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_erase, Finset.mem_range] at hi
          have h1 : m / p ^ i % p ≠ 1 := fun h1 ↦ hi.1 (Finset.mem_singleton.mp
            (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.2, h1⟩))
          have := hdig i hi.2; simp [show m / p ^ i % p = 0 by omega],
        add_zero, ham.2, one_mul]
  obtain ⟨b₁, hb₁, b₂, hb₂, hne_b⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
  refine ⟨s - 1 - b₁, by omega, ?_⟩
  have hge : p ^ (s - 1) + p ^ ((b₂ + (s - 1 - b₁)) % s) ≤ cycShift p s (s - 1 - b₁) m := by
    rw [cycShift, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb₁.1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_b.symm, Finset.mem_range.mpr hb₂.1⟩),
      hb₁.2, hb₂.2, show (b₁ + (s - 1 - b₁)) % s = s - 1 by
        rw [show b₁ + (s - 1 - b₁) = s - 1 by omega, Nat.mod_eq_of_lt (by omega)],
      one_mul, one_mul, ← add_assoc]
    exact Nat.le_add_right _ _
  have := pow_pos (by omega : 0 < p) ((b₂ + (s - 1 - b₁)) % s); omega
private lemma carlitz_pow_eq_sum_diff {F : Type*} [Field F] [Fintype F] {t j₀ : ℕ}
    (h2t : 2 * t = Fintype.card F - 1) (hj₀ : j₀ ≤ t) (hc0 : ((t.choose j₀ : ℕ) : F) ≠ 0) (x : F) :
    x ^ j₀ = ∑ y : F, (-((t.choose j₀ : F))⁻¹ * (-y) ^ (t + j₀)) * (x - y) ^ t := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hterm : ∀ y : F, (-((t.choose j₀ : F))⁻¹ * (-y) ^ (t + j₀)) * (x - y) ^ t =
      ∑ j ∈ Finset.range (t + 1),
        (-((t.choose j₀ : F))⁻¹ * (t.choose j : F) * x ^ j) * (-y) ^ (2 * t + j₀ - j) := by
    intro y; rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (-((t.choose j₀ : F))⁻¹ * (-y) ^ (t + j₀)) * (x ^ j * (-y) ^ (t - j) * (t.choose j : F))
        = (-((t.choose j₀ : F))⁻¹ * (t.choose j : F) * x ^ j) *
            ((-y) ^ (t + j₀) * (-y) ^ (t - j)) := by ring
      _ = _ := by rw [← pow_add, show t + j₀ + (t - j) = 2 * t + j₀ - j by omega]
  simp_rw [hterm]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, show ∀ m : ℕ, ∑ y : F, (-y) ^ m = ∑ z : F, z ^ m from
    fun m ↦ Equiv.sum_comp (Equiv.neg F) (fun z : F ↦ z ^ m)]
  rw [Finset.sum_eq_single j₀]
  · rw [show 2 * t + j₀ - j₀ = Fintype.card F - 1 by omega,
      TauCeti.FiniteField.sum_pow_of_lt (by omega), ite_eq_left rfl]; simp [hc0]
  · intro j hj hjne; have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [TauCeti.FiniteField.sum_pow_of_lt (by omega), ite_eq_right (by omega), mul_zero]
  · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀))).elim

private lemma carlitz_support_subset {F : Type*} [Field F] [Fintype F] {p s : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hchar : CharP F p) (hcard : Fintype.card F = p ^ s)
    (hF : ringChar F ≠ 2) {π : Equiv.Perm F} (hπ : PreservesPaleyTournament F π)
    {k : ℕ} (hk : k ∈ carlitzIndexSet p s) :
    (reducedPoly (fun x : F ↦ (π x) ^ k)).support ⊆ carlitzIndexSet p s := by
  classical
  have : CharP F p := hchar
  set q := Fintype.card F; set t := (q - 1) / 2
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have h2t : 2 * t = q - 1 := by obtain ⟨m, hm⟩ := hcard ▸ hp_odd.pow; omega
  have ht_eq : t = (p ^ s - 1) / 2 := by rw [← hcard]
  have hI_choose : ∀ j ∈ Finset.range (t + 1),
      ((t.choose j : ℕ) : F) ≠ 0 ↔ j ∈ carlitzIndexSet p s := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rw [ne_eq, CharP.cast_eq_zero_iff F p, ht_eq,
      not_dvd_choose_half_pow_sub_one_iff hp hp_odd (by rw [← hcard]; omega), carlitzIndexSet,
      Finset.mem_filter, Finset.mem_range, ← ht_eq]
    exact ⟨fun h ↦ ⟨hj, fun i hi ↦ h i (Finset.mem_range.mp hi)⟩,
      fun h i hi ↦ h.2 i (Finset.mem_range.mpr hi)⟩
  have hk_r : k ∈ Finset.range (t + 1) := by
    simpa [carlitzIndexSet, ← ht_eq] using (Finset.mem_filter.mp hk).1
  have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_r)
  have hc0 : ((t.choose k : ℕ) : F) ≠ 0 := (hI_choose k hk_r).mpr hk
  let coeff_j : ℕ → F := fun j ↦
    ∑ y : F, (-((t.choose k : F))⁻¹ * (-y) ^ (t + k)) * ((t.choose j : F) * (-π.symm y) ^ (t - j))
  let P : Polynomial F := ∑ j ∈ carlitzIndexSet p s, Polynomial.C (coeff_j j) * Polynomial.X ^ j
  have hP_deg : P.natDegree < q :=
    (Polynomial.natDegree_sum_le_of_forall_le (n := t) _ _ fun j hj ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le j).trans (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega))).trans_lt (by omega)
  have hP_eval : ∀ x : F, P.eval x = (π x) ^ k := fun x ↦ by
    rw [carlitz_pow_eq_sum_diff h2t hk_le hc0 (π x)]
    have hsub : carlitzIndexSet p s ⊆ Finset.range (t + 1) := by simp [carlitzIndexSet, ← ht_eq]
    have hdiff : ∀ y : F, (π x - y) ^ t =
        ∑ j ∈ carlitzIndexSet p s, ((t.choose j : F) * (-π.symm y) ^ (t - j)) * x ^ j := fun y ↦ by
      have heq : (π x - y) ^ t = (x - π.symm y) ^ t := by
        simpa [t, q] using preservesPaleyTournament_pow_eq hF hπ x (π.symm y)
      rw [heq, sub_eq_add_neg, add_pow, ← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · intro j hj hnI
        have hz : ((t.choose j : ℕ) : F) = 0 := by
          by_contra hnz; exact hnI ((hI_choose j hj).mp hnz)
        simp [hz]
    simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, coeff_j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← eq_reducedPoly_of_natDegree_lt hP_deg hP_eval]
  intro m hm; rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff] at hm
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.coeff_C_mul_X_pow] at hjne
  exact (show m = j by by_contra h; exact hjne (ite_eq_right h)) ▸ hj

private lemma carlitz_exists_frobenius_degree_le_one {F : Type*} [Field F] [Fintype F] {p s : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hspos : 0 < s) (hchar : CharP F p)
    (hcard : Fintype.card F = p ^ s) (hF : ringChar F ≠ 2) (hq_gt3 : 3 < Fintype.card F)
    {π' : Equiv.Perm F} (hπ' : PreservesPaleyTournament F π') (hπ'0 : π' 0 = 0) (hπ'1 : π' 1 = 1) :
    ∃ r : ℕ, (reducedPoly (fun x : F ↦ (π' x) ^ p ^ r)).natDegree ≤ 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : CharP F p := hchar; have : ExpChar F p := .prime hp
  have : PerfectRing F p := inferInstance
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m, hm⟩ := hp_odd; omega
  set q := Fintype.card F; set t := (q - 1) / 2
  have h2t : 2 * t = q - 1 := by obtain ⟨m, hm⟩ := hcard ▸ hp_odd.pow; omega
  let πr : ℕ → Equiv.Perm F := fun r ↦ affineSemilinearPerm 1 (iterateFrobeniusEquiv F p r) 0 * π'
  have hπr_mem : ∀ r, PreservesPaleyTournament F (πr r) := fun r ↦
    (paleyTournamentAutSubgroup F).mul_mem (paleySemilinearSubgroup_le_paleyTournamentAutSubgroup F
      (affineSemilinearPerm_mem_paleySemilinearSubgroup IsSquare.one _ 0)) hπ'
  have hπr_apply : ∀ r x, πr r x = (π' x) ^ p ^ r := fun r x ↦ by
    change (1 : Fˣ) * iterateFrobeniusEquiv F p r (π' x) + 0 = (π' x) ^ p ^ r
    rw [Units.val_one, one_mul, add_zero, iterateFrobeniusEquiv_def]
  have hπr_zero : ∀ r, πr r 0 = 0 := fun r ↦ by
    rw [hπr_apply, hπ'0, zero_pow (pow_ne_zero r hp.ne_zero)]
  have hπr_one : ∀ r, πr r 1 = 1 := fun r ↦ by rw [hπr_apply, hπ'1, one_pow]
  let f : ℕ → Polynomial F := fun r ↦ reducedPoly (πr r)
  have hf_eval : ∀ r x, (f r).eval x = πr r x := fun r x ↦ eval_reducedPoly _ x
  have hf_ne0 : ∀ r, f r ≠ 0 := fun r h ↦ by
    have h1 := hf_eval r 1; rw [h, Polynomial.eval_zero, hπr_one] at h1; exact zero_ne_one h1
  have hf_deg_mem : ∀ r, (f r).natDegree ∈ (f r).support := fun r ↦
    Polynomial.natDegree_mem_support_of_ne_zero (hf_ne0 r)
  have hpow_I : ∀ r k, k ∈ carlitzIndexSet p s → ∀ P : Polynomial F, P.natDegree < q →
      (∀ x : F, P.eval x = (πr r x) ^ k) → P.support ⊆ carlitzIndexSet p s :=
    fun r k hk P hd he ↦ eq_reducedPoly_of_natDegree_lt hd he ▸
      carlitz_support_subset hp hp_odd hchar hcard hF (hπr_mem r) hk
  have hf_supp_I : ∀ r, (f r).support ⊆ carlitzIndexSet p s := fun r ↦
    hpow_I r 1 (mem_carlitzIndexSet_of_le_half hp_odd hp3 hspos (by omega)) (f r)
      (natDegree_reducedPoly_lt _) (fun x ↦ by rw [pow_one, hf_eval])
  have hf_deg_pos : ∀ r, 1 ≤ (f r).natDegree := fun r ↦ by
    by_contra! h0
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : (f r).natDegree = 0)
    have h0' := hf_eval r 0; have h1' := hf_eval r 1
    rw [← hc, Polynomial.eval_C, hπr_zero] at h0'; rw [← hc, Polynomial.eval_C, hπr_one] at h1'
    exact zero_ne_one (h0'.symm.trans h1')
  have hf_deg_lt_t : ∀ r, (f r).natDegree < t := fun r ↦ by
    have hle_t : (f r).natDegree ≤ t := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (hf_supp_I r (hf_deg_mem r))).1; omega
    have hct : (f r).coeff t = 0 := by
      have hL : ∑ x : F, x ^ t * πr r x = 0 := by
        have hsub : ∀ x : F, x ^ t * πr r x = (πr r x) ^ (t + 1) := fun x ↦ by
          have heq := preservesPaleyTournament_pow_eq hF (hπr_mem r) x 0
          simp only [sub_zero, hπr_zero] at heq; rw [← heq, pow_succ]
        simp_rw [hsub, Equiv.sum_comp (πr r) (fun y : F ↦ y ^ (t + 1))]
        exact FiniteField.sum_pow_lt_card_sub_one F (t + 1) (by omega)
      have hR : ∑ x : F, x ^ t * πr r x = -((f r).coeff t) := by
        simp_rw [fun x : F ↦ (hf_eval r x).symm.trans
          (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hle_t) x), Finset.mul_sum]
        have hterm : ∀ k ∈ Finset.range (t + 1),
            ∑ x : F, x ^ t * ((f r).coeff k * x ^ k) = (f r).coeff k * ∑ x : F, x ^ (t + k) :=
          fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_add]; ring
        rw [Finset.sum_comm, Finset.sum_congr rfl hterm, Finset.sum_eq_single t]
        · rw [← two_mul, show 2 * t = q - 1 by omega,
            TauCeti.FiniteField.sum_pow_of_lt (by omega), ite_eq_left rfl, mul_neg_one]
        · intro k hk hne_t; rw [Finset.mem_range] at hk
          rw [TauCeti.FiniteField.sum_pow_of_lt (by omega), ite_eq_right (by omega), mul_zero]
        · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self t))).elim
      exact neg_eq_zero.mp (hR.symm.trans hL)
    exact lt_of_le_of_ne hle_t fun heq ↦
      (Polynomial.mem_support_iff.mp (heq ▸ hf_deg_mem r)) hct
  have hf_deg_lt_ps : ∀ r, (f r).natDegree < p ^ s := fun r ↦ by
    have := hf_deg_lt_t r; rw [← hcard]; omega
  have hf_shift : ∀ r d, ∀ j ∈ (f r).support, cycShift p s d j ∈ (f (r + d)).support := by
    intro r d j hj
    let P : Polynomial F := ∑ k ∈ (f r).support,
      Polynomial.C (((f r).coeff k) ^ p ^ d) * Polynomial.X ^ cycShift p s d k
    have hP_deg : P.natDegree < q :=
      (Polynomial.natDegree_sum_le_of_forall_le (n := q - 1) _ _ fun k _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
          (Nat.le_sub_one_of_lt (hcard ▸ cycShift_eq_basePDigitSum hspos d k ▸
            basePDigitSum_lt _ fun _ _ ↦ Nat.mod_lt _ hp.pos)))).trans_lt (by omega)
    have hP_eval : ∀ x : F, P.eval x = πr (r + d) x := fun x ↦ by
      rw [hπr_apply, pow_add, pow_mul, ← hπr_apply, ← hf_eval r x]
      have hFrob : ((f r).eval x) ^ p ^ d =
          ∑ e ∈ (f r).support, ((f r).coeff e * x ^ e) ^ p ^ d := by
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        simpa only [iterateFrobeniusEquiv_def] using
          map_sum (iterateFrobeniusEquiv F p d) (fun e ↦ (f r).coeff e * x ^ e) (f r).support
      rw [hFrob]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mul_pow, pow_cycShift_eq_of_lt hp.pos hcard
        ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt (hf_deg_lt_ps r)) x]
    have hP_eq : P = f (r + d) := eq_reducedPoly_of_natDegree_lt hP_deg hP_eval
    rw [← hP_eq, Polynomial.mem_support_iff]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; exact pow_ne_zero _ (Polynomial.mem_support_iff.mp hj)
    · intro k hk hkne; refine ite_eq_right fun heq ↦ hkne ?_
      have hlt_s : ∀ u ∈ (f r).support, u ∈ (Finset.range (p ^ s) : Set ℕ) := fun u hu ↦
        Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp u hu).trans_lt (hf_deg_lt_ps r))
      exact cycShift_injOn hp.pos hspos d (hlt_s k hk) (hlt_s j hj) heq.symm
    · exact fun h ↦ (h hj).elim
  have hdeg_le_one : ∀ r, ∀ i < s, (f r).natDegree / p ^ i % p ≤ 1 := by
    intro r i hi; by_contra! hgt
    let d_fn := fun j ↦ (f r).natDegree / p ^ j % p
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.range s) d_fn
      ⟨i, Finset.mem_range.mpr hi⟩
    let M := d_fn i₀; have hi₀_lt : i₀ < s := Finset.mem_range.mp hi₀_mem
    have hM_ge2 : 2 ≤ M := lt_of_lt_of_le hgt (hi₀_max i (Finset.mem_range.mpr hi))
    have hM_le : M ≤ (p - 1) / 2 := (Finset.mem_filter.mp (hf_supp_I r (hf_deg_mem r))).2 i₀ hi₀_mem
    let k := (p - 1) / (2 * M) + 1
    have hk_le : k ≤ (p - 1) / 2 := by
      have := Nat.div_le_div_left (a := p - 1) (by omega : 4 ≤ 2 * M) (by omega); omega
    have hkm_dig : ∀ j < s, k * d_fn j < p := fun j hj ↦ by
      have h1 : k * d_fn j ≤ k * M := Nat.mul_le_mul_left k (hi₀_max j (Finset.mem_range.mpr hj))
      have h2 : M * ((p - 1) / (2 * M)) ≤ (p - 1) / 2 := by
        have : 2 * (M * ((p - 1) / (2 * M))) ≤ p - 1 := by
          rw [← mul_assoc]; exact Nat.mul_div_le (p - 1) (2 * M)
        omega
      have h3 : k * M ≤ p - 1 := by
        calc k * M = M * ((p - 1) / (2 * M)) + M := by simp [k]; ring
          _ ≤ (p - 1) / 2 + (p - 1) / 2 := add_le_add h2 hM_le
          _ ≤ p - 1 := by omega
      omega
    have hkm_eq : k * (f r).natDegree = basePDigitSum p s (fun j ↦ k * d_fn j) := by
      rw [eq_basePDigitSum_digits hp.pos (hf_deg_lt_ps r)]
      simp [basePDigitSum, Finset.mul_sum, mul_assoc, d_fn]
    have hfk_deg : ((f r) ^ k).natDegree = k * (f r).natDegree := by
      rw [Polynomial.natDegree_pow'
        (pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr (hf_ne0 r))), mul_comm]
    have hfk_mem := hpow_I r k (mem_carlitzIndexSet_of_le_half hp_odd hp3 hspos hk_le) ((f r) ^ k)
      (by rw [hfk_deg, hcard, hkm_eq]; exact basePDigitSum_lt _ hkm_dig)
      (fun x ↦ by simp [hf_eval r x])
      (hfk_deg ▸ Polynomial.natDegree_mem_support_of_ne_zero (pow_ne_zero k (hf_ne0 r)))
    have hbig : (p - 1) / 2 < (k * (f r).natDegree) / p ^ i₀ % p := by
      rw [hkm_eq, basePDigitSum_div_pow_mod hp.pos _ hkm_dig hi₀_lt]
      have hrem := Nat.mod_lt (p - 1) (by omega : 0 < 2 * M)
      have hdiv := Nat.div_add_mod (p - 1) (2 * M)
      have h2mk : p - 1 < 2 * M * k := by
        calc p - 1 = 2 * M * ((p - 1) / (2 * M)) + (p - 1) % (2 * M) := hdiv.symm
          _ < 2 * M * ((p - 1) / (2 * M)) + 2 * M := by omega
          _ = 2 * M * k := by simp [k]; ring
      have : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨d, hd⟩ := hp_odd; omega
      nlinarith
    exact hbig.not_ge ((Finset.mem_filter.mp hfk_mem).2 i₀ hi₀_mem)
  have top_digit_one : ∀ r, p ^ (s - 1) ≤ (f r).natDegree →
      (f r).natDegree / p ^ (s - 1) % p = 1 := fun r hge ↦ by
    have hle := hdeg_le_one r (s - 1) (by omega)
    have hdiv_lt : (f r).natDegree / p ^ (s - 1) < p :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
        (by simpa [← pow_succ', Nat.sub_add_cancel hspos] using hf_deg_lt_ps r)
    have := Nat.div_pos hge (pow_pos hp.pos _); rw [Nat.mod_eq_of_lt hdiv_lt] at hle ⊢; omega
  have hno_two_top : ∀ r₁ d, 0 < d → d < s → p ^ (s - 1) ≤ (f r₁).natDegree →
      p ^ (s - 1) ≤ (f (r₁ + d)).natDegree → False := by
    intro r₁ d hd0 hds hge1 hge2
    let P : Polynomial F := (f r₁) ^ ((p - 1) / 2) * f (r₁ + d)
    have hP_deg : P.natDegree = (p - 1) / 2 * (f r₁).natDegree + (f (r₁ + d)).natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ (hf_ne0 r₁)) (hf_ne0 (r₁ + d)),
        Polynomial.natDegree_pow'
          (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr (hf_ne0 r₁))), mul_comm]
    let dig : ℕ → ℕ := fun i ↦
      (p - 1) / 2 * ((f r₁).natDegree / p ^ i % p) + ((f (r₁ + d)).natDegree / p ^ i % p)
    have hdig_lt : ∀ i < s, dig i < p := fun i hi ↦ by
      have h1 : (p - 1) / 2 * ((f r₁).natDegree / p ^ i % p) ≤ (p - 1) / 2 :=
        (Nat.mul_le_mul_left _ (hdeg_le_one r₁ i hi)).trans (mul_one _).le
      have h2 := hdeg_le_one (r₁ + d) i hi; dsimp [dig]; omega
    have hP_deg_eq : P.natDegree = basePDigitSum p s dig := by
      rw [hP_deg, eq_basePDigitSum_digits hp.pos (hf_deg_lt_ps r₁),
        eq_basePDigitSum_digits hp.pos (hf_deg_lt_ps (r₁ + d))]
      simp only [basePDigitSum, dig, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
    have hP_mem := hpow_I r₁ ((p - 1) / 2 + p ^ d)
      (mem_carlitzIndexSet_half_add_pow hp_odd hp3 hd0 hds) P
      (by rw [hcard, hP_deg_eq]; exact basePDigitSum_lt dig hdig_lt)
      (fun x ↦ by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, hf_eval, pow_add]
        congr 1; rw [hπr_apply, hπr_apply, pow_add, pow_mul])
      (Polynomial.natDegree_mem_support_of_ne_zero
        (mul_ne_zero (pow_ne_zero _ (hf_ne0 r₁)) (hf_ne0 (r₁ + d))))
    have htop := (Finset.mem_filter.mp hP_mem).2 (s - 1) (Finset.mem_range.mpr (by omega))
    rw [hP_deg_eq, basePDigitSum_div_pow_mod hp.pos dig hdig_lt (by omega)] at htop
    simp only [dig, top_digit_one r₁ hge1, top_digit_one (r₁ + d) hge2, mul_one] at htop; omega
  have hdeg_is_pow : ∀ r, ∃ a < s, (f r).natDegree = p ^ a := by
    intro r; by_contra! hnot_pow
    obtain ⟨r₀, _, hr₀_gt⟩ := exists_shift_gt_top_pow hp.one_lt hspos (hf_deg_lt_ps r)
      (hdeg_le_one r) hnot_pow (hf_deg_pos r)
    let r' := r + r₀
    have hm'_gt : p ^ (s - 1) < (f r').natDegree :=
      lt_of_lt_of_le hr₀_gt (Polynomial.le_natDegree_of_mem_supp _ (hf_shift r r₀ _ (hf_deg_mem r)))
    have ha_exists : ∃ a < s - 1, (f r').natDegree / p ^ a % p = 1 := by
      by_contra! hno
      have heq : (f r').natDegree = p ^ (s - 1) := by
        rw [eq_basePDigitSum_digits hp.pos (hf_deg_lt_ps r'), basePDigitSum,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : s - 1 < s)),
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_erase, Finset.mem_range] at hi
            have := hdeg_le_one r' i hi.2; have := hno i (by omega)
            simp [show (f r').natDegree / p ^ i % p = 0 by omega],
          add_zero, top_digit_one r' hm'_gt.le, one_mul]
      omega
    obtain ⟨a, ha_lt, ha_eq⟩ := ha_exists
    have hcyc_ge : p ^ (s - 1) ≤ cycShift p s (s - 1 - a) (f r').natDegree := by
      rw [cycShift, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : a < s)),
        show (a + (s - 1 - a)) % s = s - 1 by
          rw [show a + (s - 1 - a) = s - 1 by omega, Nat.mod_eq_of_lt (by omega)],
        ha_eq, one_mul]
      exact Nat.le_add_right _ _
    exact hno_two_top r' (s - 1 - a) (by omega) (by omega) hm'_gt.le
      (hcyc_ge.trans (Polynomial.le_natDegree_of_mem_supp _ (hf_shift r' _ _ (hf_deg_mem r'))))
  obtain ⟨a, ha_lt, ha_eq⟩ := hdeg_is_pow 0
  let r₀ := s - 1 - a
  have hr₀_ge : p ^ (s - 1) ≤ (f r₀).natDegree := by
    have hmem := hf_shift 0 r₀ _ (hf_deg_mem 0)
    rw [zero_add, ha_eq, cycShift_pow hp.one_lt ha_lt,
      show (a + r₀) % s = s - 1 by rw [show a + r₀ = s - 1 by omega, Nat.mod_eq_of_lt (by omega)]]
      at hmem
    exact Polynomial.le_natDegree_of_mem_supp _ hmem
  obtain ⟨b, hb_lt, hb_eq⟩ := hdeg_is_pow (r₀ + 1)
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hmem := hf_shift (r₀ + 1) (s - 1 - b) _ (hf_deg_mem (r₀ + 1))
    rw [hb_eq, cycShift_pow hp.one_lt hb_lt, show (b + (s - 1 - b)) % s = s - 1 by
      rw [show b + (s - 1 - b) = s - 1 by omega, Nat.mod_eq_of_lt (by omega)],
      show r₀ + 1 + (s - 1 - b) = r₀ + (s - b) by omega] at hmem
    exact hno_two_top r₀ (s - b) (by omega) (by omega) hr₀_ge
      (Polynomial.le_natDegree_of_mem_supp _ hmem)
  exact ⟨r₀ + 1, (funext (hπr_apply (r₀ + 1)) : (⇑(πr (r₀ + 1)) : F → F) = _) ▸
    by rw [hb_eq, hb0, pow_zero]⟩

/-- **Carlitz's theorem (1960)**: for every finite field $F$ of odd cardinality, the Paley
tournament automorphism group equals `PaperLib.SemilinearGroup.paleySemilinearSubgroup` $F$. -/
theorem paleyTournamentAutSubgroup_eq_paleySemilinearSubgroup {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) :
    paleyTournamentAutSubgroup F = paleySemilinearSubgroup F := by
  classical
  refine le_antisymm ?_ (paleySemilinearSubgroup_le_paleyTournamentAutSubgroup F)
  intro π hπ
  have hF : ringChar F ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card (Nat.card_eq_fintype_card (α := F) ▸ hodd)
  let u : Fˣ := Units.mk0 (π 1 - π 0) (sub_ne_zero.mpr (π.injective.ne one_ne_zero))
  let a : Equiv.Perm F := affinePerm u⁻¹ (-((u⁻¹ : Fˣ) * π 0))
  have ha_mem : a ∈ paleySemilinearSubgroup F :=
    paleyAffineSubgroup_le_paleySemilinearSubgroup F (affinePerm_mem_paleyAffineSubgroup
      (Units.val_inv_eq_inv_val u ▸ ((hπ 1 0 one_ne_zero).mpr (by simp)).inv) _)
  let π' : Equiv.Perm F := a * π
  have hπ'_mem : PreservesPaleyTournament F π' :=
    (paleyTournamentAutSubgroup F).mul_mem
      (paleySemilinearSubgroup_le_paleyTournamentAutSubgroup F ha_mem) hπ
  have hπ'0 : π' 0 = 0 := by change (u⁻¹ : Fˣ) * π 0 + -((u⁻¹ : Fˣ) * π 0) = 0; ring
  have hπ'1 : π' 1 = 1 := by
    change (u⁻¹ : Fˣ) * π 1 + -((u⁻¹ : Fˣ) * π 0) = 1
    calc (u⁻¹ : Fˣ) * π 1 + -((u⁻¹ : Fˣ) * π 0) = (u⁻¹ : Fˣ) * (u : Fˣ) := by
          change _ = (u⁻¹ : Fˣ) * (π 1 - π 0); ring
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  suffices hmem : π' ∈ paleySemilinearSubgroup F by
    rw [show π = a⁻¹ * π' by simp [π']]
    exact (paleySemilinearSubgroup F).mul_mem ((paleySemilinearSubgroup F).inv_mem ha_mem) hmem
  obtain ⟨p, hchar, ⟨s, hspos⟩, hp, hcard⟩ := FiniteField.card' F
  change Fintype.card F = p ^ s at hcard
  have : Fact p.Prime := ⟨hp⟩; have : CharP F p := hchar; have : ExpChar F p := .prime hp
  have : PerfectRing F p := inferInstance
  have hp_odd : Odd p := by
    by_contra heven; rw [Nat.not_odd_iff_even] at heven
    have hpe : p = 2 := (Nat.Prime.even_iff hp).mp heven; subst hpe
    exact (Nat.not_odd_iff_even.mpr (hcard ▸ Even.pow_of_ne_zero even_two hspos.ne')) hodd
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m, hm⟩ := hp_odd; omega
  have hq3 : 3 ≤ Fintype.card F :=
    (show 3 ≤ p ^ 1 by simpa using hp3).trans ((Nat.pow_le_pow_right hp.pos hspos).trans hcard.ge)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (reducedPoly (fun x : F ↦ (π' x) ^ p ^ r)).natDegree ≤ 1 := by
    by_cases hq_eq3 : Fintype.card F = 3
    · refine ⟨0, ?_⟩
      have hfun : (fun x : F ↦ (π' x) ^ p ^ 0) = fun x : F ↦ (π' x) ^ 1 := by
        funext x; rw [pow_zero]
      have hne0 : reducedPoly (fun x : F ↦ (π' x) ^ 1) ≠ 0 := fun h ↦ by
        have := eval_reducedPoly (fun x : F ↦ (π' x) ^ 1) 1
        rw [h, Polynomial.eval_zero, hπ'1, one_pow] at this; exact zero_ne_one this
      have hmem := carlitz_support_subset hp hp_odd hchar hcard hF hπ'_mem
        (mem_carlitzIndexSet_of_le_half hp_odd hp3 hspos (by omega : 1 ≤ (p - 1) / 2))
        (Polynomial.natDegree_mem_support_of_ne_zero hne0)
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      rw [← hcard, hq_eq3] at hlt; rw [hfun]; omega
    · exact carlitz_exists_frobenius_degree_le_one hp hp_odd hspos hchar hcard hF (by omega)
        hπ'_mem hπ'0 hπ'1
  let P := reducedPoly (fun x : F ↦ (π' x) ^ p ^ r)
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_reducedPoly, hπ'0,
      zero_pow (pow_ne_zero r hp.ne_zero)]
  have hPX : P = Polynomial.X := by
    have hX : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hr
    have hP1 : P.coeff 1 = 1 := by
      have h1 := congrArg (Polynomial.eval 1) hX
      rw [eval_reducedPoly, hπ'1, one_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, hP0, mul_one, add_zero] at h1
      exact h1.symm
    rw [hX, hP0, hP1, map_zero, map_one, one_mul, add_zero]
  have hπ'_eq : π' = affineSemilinearPerm 1 (iterateFrobeniusEquiv F p r).symm 0 := by
    ext x
    have hx : iterateFrobeniusEquiv F p r (π' x) = x := by
      rw [iterateFrobeniusEquiv_def]
      have := eval_reducedPoly (fun x : F ↦ (π' x) ^ p ^ r) x
      rw [show reducedPoly _ = Polynomial.X from hPX, Polynomial.eval_X] at this; exact this.symm
    simpa [hx] using ((iterateFrobeniusEquiv F p r).symm_apply_apply (π' x)).symm
  exact hπ'_eq ▸ affineSemilinearPerm_mem_paleySemilinearSubgroup IsSquare.one _ 0

end PaleyTournamentAndCarlitz

section Characterization

open MulAction

/-- **Characterization of $\tilde{G}(F)$**: for $|F| \equiv 3 \pmod 4$, an overgroup
$G \ge \tilde{G}(F)$ in $\mathrm{Perm}(F)$ equals $\tilde{G}(F)$ iff $G$ is $2$-homogeneous and
not $2$-transitive. -/
theorem eq_paleySemilinearSubgroup_iff_two_homogeneous_not_two_transitive {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 3)
    {G : Subgroup (Equiv.Perm F)} (hG : paleySemilinearSubgroup F ≤ G) :
    G = paleySemilinearSubgroup F ↔
      IsPretransitive G (Set.powersetCard F 2) ∧ ¬ IsMultiplyPretransitive G F 2 := by
  constructor
  · rintro rfl
    exact ⟨isPretransitive_powersetCard_two_paleySemilinearSubgroup hq,
      not_isMultiplyPretransitive_two_paleySemilinearSubgroup hq⟩
  · rintro ⟨_, hn2⟩
    refine le_antisymm ?_ hG
    rw [← paleyTournamentAutSubgroup_eq_paleySemilinearSubgroup (Nat.odd_iff.mpr (by omega))]
    intro g hg; by_contra hnot
    rw [mem_paleyTournamentAutSubgroup_iff, preservesPaleyTournament_iff] at hnot
    push Not at hnot; obtain ⟨x, y, hxy, hflip⟩ := hnot
    have hex_flip : ∃ (g' : Equiv.Perm F) (x' y' : F),
        g' ∈ G ∧ x' ≠ y' ∧ IsSquare (x' - y') ∧ ¬ IsSquare (g' x' - g' y') := by
      rcases hflip with ⟨hgx, hnx⟩ | ⟨hngx, hx⟩
      · exact ⟨g⁻¹, g x, g y, G.inv_mem hg, g.injective.ne hxy, hgx, by
          simpa [Equiv.Perm.inv_def] using hnx⟩
      · exact ⟨g, x, y, hg, hxy, hx, hngx⟩
    obtain ⟨g', x', y', hg', hx'y', hx'_sq, hgx'_nsq⟩ := hex_flip
    have hneg_sq : ∀ {u v : F}, u ≠ v → (IsSquare (u - v) ↔ ¬ IsSquare (v - u)) := fun {u v} huv ↦
      neg_sub v u ▸ FiniteField.isSquare_neg_iff_not_isSquare hq (sub_ne_zero.mpr huv.symm)
    apply hn2; rw [is_two_pretransitive_iff]; intro a b c d hab hcd
    have flip_sq_to_nsq : ∀ {a₁ b₁ c₁ d₁ : F}, a₁ ≠ b₁ → c₁ ≠ d₁ →
        IsSquare (b₁ - a₁) → ¬ IsSquare (d₁ - c₁) → ∃ h : G, h • a₁ = c₁ ∧ h • b₁ = d₁ := by
      intro a₁ b₁ c₁ d₁ ha₁b₁ hc₁d₁ hba_sq hdc_nsq
      obtain ⟨h₁, hh₁a, hh₁b⟩ := exists_paleyAffineSubgroup_smul_eq_of_isSquare ha₁b₁ hx'y'.symm
        (hx'_sq.mul hba_sq.inv)
      have hsq2 : IsSquare ((d₁ - c₁) * (g' x' - g' y')⁻¹) := by
        rw [show (d₁ - c₁) * (g' x' - g' y')⁻¹ = (c₁ - d₁) * (g' y' - g' x')⁻¹ by
          rw [← neg_sub c₁ d₁, ← neg_sub (g' y') (g' x'), inv_neg, mul_neg, neg_mul, neg_neg]]
        exact ((hneg_sq hc₁d₁).mpr hdc_nsq).mul
          ((hneg_sq (g'.injective.ne hx'y'.symm)).mpr hgx'_nsq).inv
      obtain ⟨h₂, hh₂a, hh₂b⟩ := exists_paleyAffineSubgroup_smul_eq_of_isSquare
        (g'.injective.ne hx'y'.symm) hc₁d₁ hsq2
      refine ⟨⟨h₂.1, hG (paleyAffineSubgroup_le_paleySemilinearSubgroup F h₂.2)⟩ * ⟨g', hg'⟩ *
        ⟨h₁.1, hG (paleyAffineSubgroup_le_paleySemilinearSubgroup F h₁.2)⟩,
        by change h₂.1 (g' (h₁.1 a₁)) = c₁; rw [show h₁.1 a₁ = y' from hh₁a]; exact hh₂a,
        by change h₂.1 (g' (h₁.1 b₁)) = d₁; rw [show h₁.1 b₁ = x' from hh₁b]; exact hh₂b⟩
    by_cases hba : IsSquare (b - a) <;> by_cases hdc : IsSquare (d - c)
    · obtain ⟨h, ha, hb⟩ := exists_paleyAffineSubgroup_smul_eq_of_isSquare hab hcd (hdc.mul hba.inv)
      exact ⟨⟨h.1, hG (paleyAffineSubgroup_le_paleySemilinearSubgroup F h.2)⟩, ha, hb⟩
    · exact flip_sq_to_nsq hab hcd hba hdc
    · obtain ⟨h, hb, ha⟩ := flip_sq_to_nsq hab.symm hcd.symm
        ((hneg_sq hab).mpr hba) ((hneg_sq hcd).not.mpr (not_not.mpr hdc))
      exact ⟨h, ha, hb⟩
    · obtain ⟨h, hb, ha⟩ := exists_paleyAffineSubgroup_smul_eq_of_isSquare hab.symm hcd.symm
        (((hneg_sq hcd).mpr hdc).mul ((hneg_sq hab).mpr hba).inv)
      exact ⟨⟨h.1, hG (paleyAffineSubgroup_le_paleySemilinearSubgroup F h.2)⟩, ha, hb⟩

/-- Transported form of `eq_paleySemilinearSubgroup_iff_two_homogeneous_not_two_transitive`
along a bijection $e : X \simeq F$. -/
theorem eq_map_paleySemilinearSubgroup_iff {X F : Type*} [DecidableEq X] [Field F] [Fintype F]
    (e : X ≃ F) (hq : Fintype.card F % 4 = 3) {G : Subgroup (Equiv.Perm X)}
    (hG : (paleySemilinearSubgroup F).map e.symm.permCongrHom.toMonoidHom ≤ G) :
    G = (paleySemilinearSubgroup F).map e.symm.permCongrHom.toMonoidHom ↔
      IsPretransitive G (Set.powersetCard X 2) ∧ ¬ IsMultiplyPretransitive G X 2 := by
  classical
  let G' : Subgroup (Equiv.Perm F) := G.map e.permCongrHom.toMonoidHom
  have hcongr_inv : G = (paleySemilinearSubgroup F).map e.symm.permCongrHom.toMonoidHom ↔
      G' = paleySemilinearSubgroup F := by
    have h1 : e.permCongrHom.toMonoidHom.comp e.symm.permCongrHom.toMonoidHom =
        MonoidHom.id (Equiv.Perm F) := by ext π x; simp
    have h2 : e.symm.permCongrHom.toMonoidHom.comp e.permCongrHom.toMonoidHom =
        MonoidHom.id (Equiv.Perm X) := by ext π x; simp
    refine ⟨fun h ↦ by rw [show G' = G.map e.permCongrHom.toMonoidHom from rfl, h,
      Subgroup.map_map, h1, Subgroup.map_id], fun h ↦ ?_⟩
    have hm := congrArg (Subgroup.map e.symm.permCongrHom.toMonoidHom) h
    dsimp only [G'] at hm; rwa [Subgroup.map_map, h2, Subgroup.map_id] at hm
  have hle' : paleySemilinearSubgroup F ≤ G' := fun g hg ↦
    ⟨e.symm.permCongrHom g, hG (Subgroup.mem_map_of_mem _ hg), by ext x; simp⟩
  let σ : G →* G' :=
    { toFun := fun g ↦ ⟨e.permCongrHom g.1, Subgroup.mem_map_of_mem _ g.2⟩
      map_one' := Subtype.ext (map_one e.permCongrHom)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul e.permCongrHom g₁.1 g₂.1) }
  have hσ_surj : Function.Surjective σ := by rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  let φ : X →ₑ[σ] F :=
    { toFun := e
      map_smul' := fun g x ↦ by change e (g.1 x) = e.permCongr g.1 (e x); simp }
  have h2tr : IsMultiplyPretransitive G X 2 ↔ IsMultiplyPretransitive G' F 2 :=
    IsPretransitive.of_embedding_congr (f := φ) hσ_surj e.bijective
  let ψ : Set.powersetCard X 2 →ₑ[σ] Set.powersetCard F 2 :=
    { toFun := Set.powersetCard.map 2 e.toEmbedding
      map_smul' := fun g s ↦ Subtype.ext <| by
        ext y
        simp only [Set.powersetCard.val_map, Finset.mem_map, Equiv.coe_toEmbedding,
          Set.powersetCard.coe_smul, Subgroup.smul_def, Finset.mem_smul_finset, Equiv.Perm.smul_def]
        exact ⟨by rintro ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩; exact ⟨e x₀, ⟨x₀, hx₀, rfl⟩, by simp [σ]⟩,
          by rintro ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩; exact ⟨g.1 x₀, ⟨x₀, hx₀, rfl⟩, by simp [σ]⟩⟩ }
  have hψ_bij : Function.Bijective ψ :=
    Function.bijective_iff_has_inverse.mpr ⟨Set.powersetCard.map 2 e.symm.toEmbedding,
      fun s ↦ Subtype.ext <| by
        ext x; change x ∈ (s.1.map e.toEmbedding).map e.symm.toEmbedding ↔ _; simp,
      fun t ↦ Subtype.ext <| by
        ext y; change y ∈ (t.1.map e.symm.toEmbedding).map e.toEmbedding ↔ _; simp⟩
  rw [hcongr_inv, isPretransitive_congr hσ_surj hψ_bij, h2tr]
  exact eq_paleySemilinearSubgroup_iff_two_homogeneous_not_two_transitive hq hle'

end Characterization

section ConcreteWitnesses

/-- Over $\mathbb{Z}/3\mathbb{Z}$, the Paley semilinear subgroup has cardinality $3$. -/
theorem card_paleySemilinearSubgroup_zmod_three :
    Nat.card (paleySemilinearSubgroup (ZMod 3)) = 3 := by
  have hring : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [card_paleySemilinearSubgroup hring, ZMod.card 3, card_ringAut 3, Module.finrank_self]

/-- Over $\mathbb{Z}/3\mathbb{Z}$, `paleyTournamentAutSubgroup` equals `paleySemilinearSubgroup`. -/
theorem paleyTournamentAutSubgroup_zmod_three :
    paleyTournamentAutSubgroup (ZMod 3) = paleySemilinearSubgroup (ZMod 3) :=
  paleyTournamentAutSubgroup_eq_paleySemilinearSubgroup (by rw [ZMod.card]; decide)

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over $\mathbb{Z}/7\mathbb{Z}$, the Paley semilinear subgroup has cardinality $21$. -/
theorem card_paleySemilinearSubgroup_zmod_seven :
    Nat.card (paleySemilinearSubgroup (ZMod 7)) = 21 := by
  have hring : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [card_paleySemilinearSubgroup hring, ZMod.card 7, card_ringAut 7, Module.finrank_self]

/-- Negation $x \mapsto -x$ on $\mathbb{Z}/7\mathbb{Z}$ belongs to `affineSemilinearSubgroup`. -/
theorem neg_affinePerm_mem_affineSemilinearSubgroup_zmod_seven :
    affinePerm (-1 : (ZMod 7)ˣ) 0 ∈ affineSemilinearSubgroup (ZMod 7) :=
  affinePerm_mem_affineSemilinearSubgroup (-1) 0

/-- Negation $x \mapsto -x$ on $\mathbb{Z}/7\mathbb{Z}$ is not in `paleySemilinearSubgroup`. -/
theorem neg_affinePerm_notMem_paleySemilinearSubgroup_zmod_seven :
    affinePerm (-1 : (ZMod 7)ˣ) 0 ∉ paleySemilinearSubgroup (ZMod 7) := by
  rintro ⟨m, σ, b, hm, h⟩
  have h1 := DFunLike.congr_fun h 1; have h0 := DFunLike.congr_fun h 0
  simp only [affineSemilinearPerm_apply, map_one, mul_one, map_zero, mul_zero, zero_add,
    affinePerm_apply, Units.val_neg, Units.val_one, add_zero] at h1 h0
  rw [h0, add_zero] at h1; rw [show (m : ZMod 7) = -1 by simpa using h1] at hm
  exact FiniteField.not_isSquare_neg_one_of_card_mod_four_eq_three (by rw [ZMod.card]) hm

/-- Over $\mathbb{Z}/7\mathbb{Z}$, `paleySemilinearSubgroup < affineSemilinearSubgroup`. -/
theorem paleySemilinearSubgroup_lt_affineSemilinearSubgroup_zmod_seven :
    paleySemilinearSubgroup (ZMod 7) < affineSemilinearSubgroup (ZMod 7) :=
  lt_of_le_of_ne (paleySemilinearSubgroup_le_affineSemilinearSubgroup (ZMod 7)) fun heq ↦
    neg_affinePerm_notMem_paleySemilinearSubgroup_zmod_seven
      (heq ▸ neg_affinePerm_mem_affineSemilinearSubgroup_zmod_seven)

/-- Over $\mathrm{GF}(27)$, `paleyAffineSubgroup` ($351$) is strictly contained in
`paleySemilinearSubgroup` ($1053$). -/
theorem paleyAffineSubgroup_lt_paleySemilinearSubgroup_galoisField_three_three :
    paleyAffineSubgroup (GaloisField 3 3) < paleySemilinearSubgroup (GaloisField 3 3) := by
  have : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  refine lt_of_le_of_ne (paleyAffineSubgroup_le_paleySemilinearSubgroup _) fun heq ↦ ?_
  have hq : Fintype.card (GaloisField 3 3) = 27 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 3 (by decide)]; decide
  have hchar : ringChar (GaloisField 3 3) ≠ 2 :=
    FiniteField.ringChar_ne_two_of_card_mod_four_eq_three (by rw [hq])
  have haff : Nat.card (paleyAffineSubgroup (GaloisField 3 3)) = 351 := by
    rw [card_paleyAffineSubgroup hchar, hq]
  have hsemi : Nat.card (paleySemilinearSubgroup (GaloisField 3 3)) = 1053 := by
    rw [card_paleySemilinearSubgroup hchar, hq, card_ringAut 3, GaloisField.finrank 3 (by decide)]
  rw [heq, hsemi] at haff; omega

end ConcreteWitnesses

end PaperLib.SemilinearGroup
