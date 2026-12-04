module

public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module

/-!
# Conditional Expectation, Frobenius Lifts, and Maschke's Theorem for Crossed Products

For a normalized crossed system `c : CrossedSystem k D G` over a commutative semiring `k` with
(possibly noncommutative) coefficient `k`-algebra `D`, this module develops:

1. **Identity-coordinate conditional expectation and Frobenius lifts**: the `(D, D)`-bimodule map
   `PaperLib.CrossedSystem.Algebra.expectation : Algebra c →ₗ[D] D` (`a ↦ (basis c).repr a 1`),
   its group-conjugation equivariance, and
   `PaperLib.CrossedSystem.Algebra.frobeniusLift c φ : Algebra c →ₗ[k] k`, with `iff` criteria for
   `IsFrobeniusFunctional` and `IsSymmetricFrobeniusFunctional` over groups.
2. **Twisted Reynolds averaging and Maschke's theorem**: when `G` is finite and
   `hu : IsUnit (Nat.card G : D)`, centrality and `c.action`-invariance of `(↑hu.unit⁻¹ : D)` yield
   the Reynolds averaging operator `PaperLib.CrossedSystem.Algebra.reynolds c hu`, relative Maschke
   complementation, `IsSemisimpleModule (Algebra c) M` and `IsSemisimpleRing (Algebra c)` over
   `[IsSemisimpleRing D]`, division-ring specializations under `(Nat.card G : D) ≠ 0`, and bridges
   in `PaperLib.CrossedSystem.SemilinearAction` for `TauCeti.CrossedSystem.SemilinearAction`.
3. **Modular counterexample**: failure of `IsSemisimpleRing` on the nontrivial untwisted crossed
   product over `k = D = ZMod 2` and `G = Multiplicative (ZMod 2)` where `(Nat.card G : D) = 0`.

## Main declarations

* `PaperLib.CrossedSystem.Algebra.expectation`,
  `PaperLib.CrossedSystem.Algebra.expectation_basis_mul_mul_inv`: identity-coordinate conditional
  expectation and its group-conjugation equivariance.
* `PaperLib.CrossedSystem.Algebra.frobeniusLift`,
  `PaperLib.CrossedSystem.Algebra.isFrobeniusFunctional_frobeniusLift_iff`,
  `PaperLib.CrossedSystem.Algebra.isSymmetricFrobeniusFunctional_frobeniusLift_iff`:
  Frobenius lift along `expectation` and its Frobenius and symmetric Frobenius characterizations.
* `PaperLib.CrossedSystem.commute_inv_natCard_unit`,
  `PaperLib.CrossedSystem.action_inv_natCard_unit`,
  `PaperLib.CrossedSystem.Algebra.commute_inc_inv_natCard_unit`: centrality and `c.action`-
  invariance of `(↑hu.unit⁻¹ : D)`.
* `PaperLib.CrossedSystem.Algebra.reynolds`,
  `PaperLib.CrossedSystem.SemilinearAction.reynolds`,
  `PaperLib.CrossedSystem.Algebra.exists_isCompl_of_retraction`,
  `PaperLib.CrossedSystem.Algebra.exists_isCompl_of_restrictScalars`: twisted Reynolds averaging
  and relative Maschke complementation.
* `PaperLib.CrossedSystem.Algebra.isSemisimpleModule`,
  `PaperLib.CrossedSystem.Algebra.isSemisimpleRing`,
  `PaperLib.CrossedSystem.Algebra.isSemisimpleModule_of_ne_zero`,
  `PaperLib.CrossedSystem.Algebra.isSemisimpleRing_of_ne_zero`,
  `PaperLib.CrossedSystem.SemilinearAction.isSemisimpleModule`: Maschke semisimplicity theorems.
* `PaperLib.CrossedSystem.Algebra.not_isSemisimpleRing_zmod2`,
  `PaperLib.CrossedSystem.Algebra.exists_not_isSemisimpleRing_zmod2`: modular non-semisimple
  counterexample on `ZMod 2` and `Multiplicative (ZMod 2)`.
-/

public section

namespace PaperLib.CrossedSystem

open _root_.TauCeti (CrossedSystem)
open _root_.TauCeti.CrossedSystem (Algebra SemilinearAction factor_one_right)

/-! ### Group cocycle identities for inverse basis elements -/

section GroupCocycleHelpers

variable {k D G : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G]
  (c : CrossedSystem k D G)

private theorem action_factor_inv_left (g : G) :
    c.action g (c.factor g⁻¹ g : D) = (c.factor g g⁻¹ : D) := by
  have h := c.factor_assoc g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, c.factor_one_left, c.factor_one_right,
    Units.val_one, mul_one, mul_one] at h
  exact h.symm

private theorem action_factor_inv_right (g : G) :
    c.action g⁻¹ (c.factor g g⁻¹ : D) = (c.factor g⁻¹ g : D) := by
  simpa using action_factor_inv_left c g⁻¹

private theorem action_inv_factor_inv_left (g : G) :
    c.action g (↑(c.factor g⁻¹ g)⁻¹ : D) = (↑(c.factor g g⁻¹)⁻¹ : D) := by
  have h : Units.map (c.action g).toMonoidHom (c.factor g⁻¹ g) = c.factor g g⁻¹ :=
    Units.ext (action_factor_inv_left c g)
  exact congrArg (fun u : Dˣ ↦ (↑u⁻¹ : D)) h

private theorem action_inv_apply (g : G) (d : D) :
    c.action g⁻¹ (c.action g d) =
      (c.factor g⁻¹ g : D) * d * (↑(c.factor g⁻¹ g)⁻¹ : D) := by
  have h := c.action_mul g⁻¹ g d
  rw [inv_mul_cancel, c.action_one, AlgEquiv.one_apply] at h
  calc
    c.action g⁻¹ (c.action g d)
      = (c.action g⁻¹ (c.action g d) * c.factor g⁻¹ g) * (↑(c.factor g⁻¹ g)⁻¹ : D) := by
          simp [mul_assoc]
    _ = (c.factor g⁻¹ g : D) * d * (↑(c.factor g⁻¹ g)⁻¹ : D) := by rw [h]

end GroupCocycleHelpers

namespace Algebra

open _root_.TauCeti.CrossedSystem.Algebra

/-! ### 1. Identity-coordinate conditional expectation and Frobenius functional lifts -/

section ExpectationMonoid

variable {k D G : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]
  (c : CrossedSystem k D G)

/-- The identity-coordinate conditional expectation `Algebra c →ₗ[D] D` sending `a` to its
coefficient `(basis c).repr a 1` at `1 : G`. -/
noncomputable def expectation : Algebra c →ₗ[D] D :=
  Finsupp.lapply (1 : G) ∘ₗ (basis c).repr.toLinearMap

/-- Definitional unfolding of `PaperLib.CrossedSystem.Algebra.expectation`. -/
theorem expectation_def (a : Algebra c) : expectation c a = (basis c).repr a 1 := (rfl)

/-- The conditional expectation maps `1` to `1`. -/
@[simp, grind =]
theorem expectation_one : expectation c 1 = 1 := by
  rw [expectation_def, one_def, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The conditional expectation retracts the coefficient embedding `inc c`. -/
@[simp, grind =]
theorem expectation_inc (d : D) : expectation c (inc c d) = d := by
  rw [inc_apply, basis_one, map_smul, expectation_one, smul_eq_mul, mul_one]

/-- Evaluating `expectation` on a scalar multiple of the identity basis element `basis c 1`
recovers the scalar. (Untagged because `basis_one` simplifies `basis c 1` to `1`.) -/
theorem expectation_smul_basis_one (d : D) :
    expectation c (d • basis c 1) = d := by
  rw [basis_one, map_smul, expectation_one, smul_eq_mul, mul_one]

/-- Evaluating `expectation` on `d • basis c g` vanishes whenever `g ≠ 1`. -/
theorem expectation_smul_basis_of_ne_one {g : G} (hg : g ≠ 1) (d : D) :
    expectation c (d • basis c g) = 0 := by
  simp [expectation_def, hg]

/-- Evaluating `expectation` on `basis c g` vanishes whenever `g ≠ 1`. -/
theorem expectation_basis_of_ne_one {g : G} (hg : g ≠ 1) :
    expectation c (basis c g) = 0 := by
  simpa using expectation_smul_basis_of_ne_one c hg 1

/-- Closed-form value of `expectation c (d • basis c g)` using `[DecidableEq G]`. -/
theorem expectation_smul_basis [DecidableEq G] (g : G) (d : D) :
    expectation c (d • basis c g) = if g = 1 then d else 0 := by
  split_ifs with hg
  · subst hg
    exact expectation_smul_basis_one c d
  · exact expectation_smul_basis_of_ne_one c hg d

/-- Left `D`-linearity of `expectation` with respect to `inc c`. -/
@[simp, grind =]
theorem expectation_inc_mul (d : D) (a : Algebra c) :
    expectation c (inc c d * a) = d * expectation c a := by
  rw [← smul_def, map_smul, smul_eq_mul]

/-- Right `D`-linearity of `expectation` with respect to `inc c`, making `expectation` a
`(D, D)`-bimodule retraction of `inc c`. -/
@[simp, grind =]
theorem expectation_mul_inc (a : Algebra c) (d : D) :
    expectation c (a * inc c d) = expectation c a * d := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | smul_basis g e =>
    rw [inc_apply, smul_basis_mul_smul_basis, mul_one, factor_one_right, Units.val_one, mul_one]
    by_cases hg : g = 1
    · subst hg
      simp
    · rw [expectation_smul_basis_of_ne_one c hg, expectation_smul_basis_of_ne_one c hg, zero_mul]

/-- Identity-coordinate product formula for `(d • basis c g) * (e • basis c h)`. -/
theorem expectation_smul_basis_mul_smul_basis [DecidableEq G] (g h : G) (d e : D) :
    expectation c ((d • basis c g) * (e • basis c h)) =
      if g * h = 1 then d * c.action g e * c.factor g h else 0 := by
  rw [smul_basis_mul_smul_basis, expectation_smul_basis]

/-- Vanishing of `expectation` on homogeneous products `(d • basis c g) * (e • basis c h)` when
`g * h ≠ 1`. -/
theorem expectation_smul_basis_mul_smul_basis_of_mul_ne_one {g h : G} (hgh : g * h ≠ 1) (d e : D) :
    expectation c ((d • basis c g) * (e • basis c h)) = 0 := by
  rw [smul_basis_mul_smul_basis, expectation_smul_basis_of_ne_one c hgh]

/-- Lift of a `k`-linear functional `φ : D →ₗ[k] k` to `Algebra c →ₗ[k] k` along the identity-
coordinate conditional expectation `expectation c`. -/
noncomputable def frobeniusLift (φ : D →ₗ[k] k) : Algebra c →ₗ[k] k :=
  φ ∘ₗ (expectation c).restrictScalars k

/-- Definitional unfolding of `PaperLib.CrossedSystem.Algebra.frobeniusLift`. -/
theorem frobeniusLift_def (φ : D →ₗ[k] k) (a : Algebra c) :
    frobeniusLift c φ a = φ (expectation c a) := (rfl)

/-- Evaluating `frobeniusLift c φ` at `1` yields `φ 1`. -/
@[simp, grind =]
theorem frobeniusLift_one (φ : D →ₗ[k] k) :
    frobeniusLift c φ 1 = φ 1 := by
  rw [frobeniusLift_def, expectation_one]

/-- Evaluating `frobeniusLift c φ` on `inc c d` yields `φ d`. -/
@[simp, grind =]
theorem frobeniusLift_inc (φ : D →ₗ[k] k) (d : D) :
    frobeniusLift c φ (inc c d) = φ d := by
  rw [frobeniusLift_def, expectation_inc]

/-- Value of `frobeniusLift c φ` on a scalar multiple of `basis c 1`. (Untagged because `basis_one`
rewrites `basis c 1` to `1`, handled by `frobeniusLift_inc` / `frobeniusLift_one`.) -/
theorem frobeniusLift_smul_basis_one (φ : D →ₗ[k] k) (d : D) :
    frobeniusLift c φ (d • basis c 1) = φ d := by
  rw [frobeniusLift_def, expectation_smul_basis_one]

/-- `frobeniusLift c φ` vanishes on `d • basis c g` whenever `g ≠ 1`. -/
theorem frobeniusLift_smul_basis_of_ne_one (φ : D →ₗ[k] k) {g : G} (hg : g ≠ 1) (d : D) :
    frobeniusLift c φ (d • basis c g) = 0 := by
  rw [frobeniusLift_def, expectation_smul_basis_of_ne_one c hg, map_zero]

end ExpectationMonoid

section ExpectationGroup

variable {k D G : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G]
  (c : CrossedSystem k D G)

/-- Product formula for `expectation` on opposite-index homogeneous elements `(d • basis c g)` and
`(e • basis c g⁻¹)`. -/
@[grind =]
theorem expectation_smul_basis_mul_smul_basis_inv (g : G) (d e : D) :
    expectation c ((d • basis c g) * (e • basis c g⁻¹)) =
      d * c.action g e * c.factor g g⁻¹ := by
  rw [smul_basis_mul_smul_basis, mul_inv_cancel, expectation_smul_basis_one]

/-- Group-conjugation equivariance of `expectation`: conjugating `a : Algebra c` by `basis c g` and
its two-sided inverse `(↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹` applies `c.action g` to
`expectation c a`. -/
@[simp, grind =]
theorem expectation_basis_mul_mul_inv (g : G) (a : Algebra c) :
    expectation c (basis c g * a * ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹)) =
      c.action g (expectation c a) := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]
  | smul_basis h d =>
    rw [← one_smul D (basis c g), smul_basis_mul_smul_basis, smul_basis_mul_smul_basis, one_mul]
    by_cases h1 : h = 1
    · subst h1
      rw [mul_one, mul_inv_cancel, factor_one_right, Units.val_one, mul_one,
        expectation_smul_basis_one, expectation_smul_basis_one,
        action_inv_factor_inv_left, mul_assoc, Units.inv_mul, mul_one]
    · have hgh : g * h * g⁻¹ ≠ 1 := by
        intro heq
        apply h1
        calc
          h = g⁻¹ * (g * h * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [heq]
          _ = 1 := by group
      rw [expectation_smul_basis_of_ne_one c hgh, expectation_smul_basis_of_ne_one c h1, map_zero]

private theorem expectation_mul_smul_basis_inv (a : Algebra c) (g : G) (x : D) :
    expectation c (a * ((c.action g).symm (x * (↑(c.factor g g⁻¹)⁻¹ : D)) • basis c g⁻¹)) =
      (basis c).repr a g * x := by
  induction a using induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    rw [add_mul, map_add, map_add, Finsupp.add_apply, add_mul, ha₁, ha₂]
  | smul_basis h d =>
    rw [smul_basis_mul_smul_basis]
    by_cases hhg : h = g
    · subst hhg
      rw [mul_inv_cancel, AlgEquiv.apply_symm_apply, expectation_smul_basis_one]
      simp [mul_assoc]
    · have hne : h * g⁻¹ ≠ 1 := fun heq ↦ hhg (mul_inv_eq_one.mp heq)
      rw [expectation_smul_basis_of_ne_one c hne, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne (Ne.symm hhg),
        zero_mul]

/-- Coordinate extraction via `expectation`: every basis coordinate `(basis c).repr a g` is
recovered from `expectation` by right multiplication against the twisted inverse basis element. -/
theorem repr_apply_eq_expectation_mul (a : Algebra c) (g : G) :
    (basis c).repr a g =
      expectation c (a * ((c.action g).symm (↑(c.factor g g⁻¹)⁻¹ : D) • basis c g⁻¹)) := by
  simpa using (expectation_mul_smul_basis_inv c a g 1).symm

private theorem expectation_smul_basis_inv_mul (b : Algebra c) (g : G) (x : D) :
    expectation c ((x • basis c g⁻¹) * b) =
      x * c.action g⁻¹ ((basis c).repr b g) * (c.factor g⁻¹ g : D) := by
  induction b using induction_on with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ =>
    rw [mul_add, map_add, map_add, Finsupp.add_apply, map_add, mul_add, add_mul, hb₁, hb₂]
  | smul_basis h d =>
    rw [smul_basis_mul_smul_basis]
    by_cases hhg : h = g
    · subst hhg
      rw [inv_mul_cancel, expectation_smul_basis_one]
      simp
    · have hne : g⁻¹ * h ≠ 1 := fun heq ↦ hhg (inv_mul_eq_one.mp heq).symm
      rw [expectation_smul_basis_of_ne_one c hne, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne (Ne.symm hhg),
        map_zero, mul_zero, zero_mul]

/-- Characterization of Frobenius functional lifts on crossed products over groups: for any
`φ : D →ₗ[k] k`, `frobeniusLift c φ` is a Frobenius functional on `Algebra c` if and only if `φ` is
a Frobenius functional on `D`. -/
@[simp, grind =]
theorem isFrobeniusFunctional_frobeniusLift_iff (φ : D →ₗ[k] k) :
    (frobeniusLift c φ).IsFrobeniusFunctional ↔ φ.IsFrobeniusFunctional := by
  rw [LinearMap.isFrobeniusFunctional_iff, LinearMap.isFrobeniusFunctional_iff]
  constructor
  · rintro ⟨hleft, hright⟩
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · apply inc_injective (c := c)
      rw [map_zero]
      refine hleft (inc c x) fun b ↦ ?_
      rw [frobeniusLift_def, expectation_inc_mul]
      exact hx (expectation c b)
    · apply inc_injective (c := c)
      rw [map_zero]
      refine hright (inc c y) fun a ↦ ?_
      rw [frobeniusLift_def, expectation_mul_inc]
      exact hy (expectation c a)
  · rintro ⟨hleft, hright⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · apply (basis c).repr.injective
      rw [map_zero]
      ext g
      rw [Finsupp.zero_apply]
      refine hleft ((basis c).repr a g) fun x ↦ ?_
      have hval := ha ((c.action g).symm (x * (↑(c.factor g g⁻¹)⁻¹ : D)) • basis c g⁻¹)
      rwa [frobeniusLift_def, expectation_mul_smul_basis_inv] at hval
    · apply (basis c).repr.injective
      rw [map_zero]
      ext g
      rw [Finsupp.zero_apply]
      apply (c.action g⁻¹).injective
      rw [map_zero]
      have hcf : c.action g⁻¹ ((basis c).repr b g) * (c.factor g⁻¹ g : D) = 0 := by
        refine hright (c.action g⁻¹ ((basis c).repr b g) * (c.factor g⁻¹ g : D)) fun x ↦ ?_
        have hval := hb (x • basis c g⁻¹)
        rwa [frobeniusLift_def, expectation_smul_basis_inv_mul, mul_assoc] at hval
      simpa [mul_assoc] using congrArg (· * (↑(c.factor g⁻¹ g)⁻¹ : D)) hcf

/-- Characterization of symmetric Frobenius functional lifts on crossed products over groups:
`frobeniusLift c φ` is a symmetric Frobenius functional on `Algebra c` if and only if `φ` is a
symmetric Frobenius functional on `D` and `φ` is invariant under every `c.action g`. -/
@[grind =]
theorem isSymmetricFrobeniusFunctional_frobeniusLift_iff (φ : D →ₗ[k] k) :
    (frobeniusLift c φ).IsSymmetricFrobeniusFunctional ↔
      φ.IsSymmetricFrobeniusFunctional ∧ ∀ g d, φ (c.action g d) = φ d := by
  constructor
  · rintro ⟨hfrob, hsymm⟩
    have hφ_frob : φ.IsFrobeniusFunctional :=
      (isFrobeniusFunctional_frobeniusLift_iff c φ).mp hfrob
    have hφ_symm : φ.IsSymmetricFrobeniusFunctional :=
      ⟨hφ_frob, fun x y ↦ by
        simpa only [← map_mul, frobeniusLift_inc] using hsymm (inc c x) (inc c y)⟩
    refine ⟨hφ_symm, fun g d ↦ ?_⟩
    have h1 := hsymm (basis c g) ((d * (↑(c.factor g⁻¹ g)⁻¹ : D)) • basis c g⁻¹)
    rw [frobeniusLift_def, frobeniusLift_def] at h1
    have lhs : expectation c (basis c g * ((d * (↑(c.factor g⁻¹ g)⁻¹ : D)) • basis c g⁻¹)) =
        c.action g d := by
      rw [← one_smul D (basis c g), expectation_smul_basis_mul_smul_basis_inv,
        one_mul, map_mul, action_inv_factor_inv_left, mul_assoc, Units.inv_mul, mul_one]
    have rhs : expectation c (((d * (↑(c.factor g⁻¹ g)⁻¹ : D)) • basis c g⁻¹) * basis c g) =
        d := by
      rw [← one_smul D (basis c g), smul_basis_mul_smul_basis, inv_mul_cancel,
        expectation_smul_basis_one, map_one, mul_one, mul_assoc, Units.inv_mul, mul_one]
    rwa [lhs, rhs] at h1
  · rintro ⟨⟨hφ_frob, hφ_comm⟩, hinv⟩
    refine ⟨(isFrobeniusFunctional_frobeniusLift_iff c φ).mpr hφ_frob, fun a b ↦ ?_⟩
    induction a using induction_on with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ => simp [add_mul, mul_add, ha₁, ha₂]
    | smul_basis g d =>
      induction b using induction_on with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ => simp [mul_add, add_mul, hb₁, hb₂]
      | smul_basis h e =>
        rw [smul_basis_mul_smul_basis, smul_basis_mul_smul_basis]
        by_cases hgh : g * h = 1
        · have heq : h = g⁻¹ := eq_inv_of_mul_eq_one_right hgh
          subst heq
          rw [mul_inv_cancel, inv_mul_cancel, frobeniusLift_smul_basis_one,
            frobeniusLift_smul_basis_one]
          calc
            φ (d * c.action g e * (c.factor g g⁻¹ : D))
              = φ (c.action g e * (c.factor g g⁻¹ : D) * d) := by
                  rw [mul_assoc d, hφ_comm d _, mul_assoc]
            _ = φ (c.action g⁻¹ (c.action g e * (c.factor g g⁻¹ : D) * d)) :=
                  (hinv g⁻¹ _).symm
            _ = φ (c.action g⁻¹ (c.action g e) * c.action g⁻¹ (c.factor g g⁻¹ : D) *
                  c.action g⁻¹ d) := by simp [map_mul, mul_assoc]
            _ = φ ((c.factor g⁻¹ g : D) * e * (↑(c.factor g⁻¹ g)⁻¹ : D) *
                  (c.factor g⁻¹ g : D) * c.action g⁻¹ d) := by
                  rw [action_inv_apply, action_factor_inv_right]
            _ = φ ((c.factor g⁻¹ g : D) * (e * c.action g⁻¹ d)) := by simp [mul_assoc]
            _ = φ (e * c.action g⁻¹ d * (c.factor g⁻¹ g : D)) := by
                  rw [hφ_comm (c.factor g⁻¹ g : D) _, mul_assoc]
        · have hhg : h * g ≠ 1 := fun heq ↦ by
            have hh : h = g⁻¹ := eq_inv_of_mul_eq_one_left heq
            exact hgh (hh ▸ mul_inv_cancel g)
          rw [frobeniusLift_smul_basis_of_ne_one c φ hgh,
            frobeniusLift_smul_basis_of_ne_one c φ hhg]

end ExpectationGroup

end Algebra

/-! ### 2. Twisted Reynolds averaging and Maschke's theorem for crossed products -/

section UnitCardCentral

variable {G D : Type*} [Semiring D]

/-- If `(Nat.card G : D)` is a two-sided unit `hu` in a (possibly noncommutative) semiring `D`,
then its inverse `(↑hu.unit⁻¹ : D)` commutes with every element of `D`. -/
theorem commute_inv_natCard_unit (hu : IsUnit (Nat.card G : D)) (d : D) :
    Commute (↑hu.unit⁻¹ : D) d :=
  (Nat.cast_commute (Nat.card G) d).units_inv_left

end UnitCardCentral

section UnitCardAction

variable {k D G : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]
  (c : CrossedSystem k D G)

/-- If `(Nat.card G : D)` is a two-sided unit `hu` in `D`, then `(↑hu.unit⁻¹ : D)` is fixed by
every automorphism `c.action g`. -/
theorem action_inv_natCard_unit (hu : IsUnit (Nat.card G : D)) (g : G) :
    c.action g (↑hu.unit⁻¹ : D) = (↑hu.unit⁻¹ : D) := by
  have hcast : c.action g (hu.unit : D) = (hu.unit : D) := by
    rw [IsUnit.unit_spec]
    exact map_natCast (c.action g) (Nat.card G)
  have hmul : (hu.unit : D) * c.action g (↑hu.unit⁻¹ : D) = 1 :=
    calc
      (hu.unit : D) * c.action g (↑hu.unit⁻¹ : D)
        = c.action g (hu.unit : D) * c.action g (↑hu.unit⁻¹ : D) := by rw [hcast]
      _ = c.action g ((hu.unit : D) * (↑hu.unit⁻¹ : D)) := (map_mul (c.action g) _ _).symm
      _ = 1 := by simp
  calc
    c.action g (↑hu.unit⁻¹ : D)
      = ((↑hu.unit⁻¹ : D) * (hu.unit : D)) * c.action g (↑hu.unit⁻¹ : D) := by simp
    _ = (↑hu.unit⁻¹ : D) * ((hu.unit : D) * c.action g (↑hu.unit⁻¹ : D)) := mul_assoc _ _ _
    _ = (↑hu.unit⁻¹ : D) := by rw [hmul, mul_one]

end UnitCardAction

namespace Algebra

open _root_.TauCeti.CrossedSystem.Algebra

section BasisInvHelpers

variable {k D G : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Group G]
  (c : CrossedSystem k D G)

private noncomputable def basisInvElem (g : G) : Algebra c :=
  (↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹

private theorem basisInvElem_mul_basis (g : G) :
    basisInvElem c g * basis c g = 1 := by
  rw [basisInvElem, ← one_smul D (basis c g), smul_basis_mul_smul_basis,
    inv_mul_cancel, map_one, mul_one, Units.inv_mul, one_smul, basis_one]

private theorem basis_mul_basisInvElem (g : G) :
    basis c g * basisInvElem c g = 1 := by
  rw [basisInvElem, ← one_smul D (basis c g), smul_basis_mul_smul_basis,
    mul_inv_cancel, one_mul, action_inv_factor_inv_left, Units.inv_mul, one_smul, basis_one]

private theorem basisInvElem_mul_factor_eq (g h : G) :
    basisInvElem c g * inc c (c.factor g h) = basis c h * basisInvElem c (g * h) := by
  calc
    basisInvElem c g * inc c (c.factor g h)
      = basisInvElem c g * inc c (c.factor g h) *
          (basis c (g * h) * basisInvElem c (g * h)) := by
            rw [basis_mul_basisInvElem, mul_one]
    _ = basisInvElem c g * (inc c (c.factor g h) * basis c (g * h)) *
          basisInvElem c (g * h) := by simp [mul_assoc]
    _ = basisInvElem c g * (basis c g * basis c h) * basisInvElem c (g * h) := by
          rw [← basis_mul_basis]
    _ = (basisInvElem c g * basis c g) * basis c h * basisInvElem c (g * h) := by
          simp [mul_assoc]
    _ = basis c h * basisInvElem c (g * h) := by
          rw [basisInvElem_mul_basis, one_mul]

private theorem basisInvElem_mul_inc (g : G) (d : D) :
    basisInvElem c g * inc c (c.action g d) = inc c d * basisInvElem c g := by
  have hcomm : inc c (c.action g d) * basis c g = basis c g * inc c d :=
    (basis_mul_inc g d).symm
  calc
    basisInvElem c g * inc c (c.action g d)
      = basisInvElem c g * inc c (c.action g d) * (basis c g * basisInvElem c g) := by
          rw [basis_mul_basisInvElem, mul_one]
    _ = basisInvElem c g * (inc c (c.action g d) * basis c g) * basisInvElem c g := by
          simp only [mul_assoc]
    _ = basisInvElem c g * (basis c g * inc c d) * basisInvElem c g := by
          rw [hcomm]
    _ = (basisInvElem c g * basis c g) * (inc c d * basisInvElem c g) := by
          simp only [mul_assoc]
    _ = inc c d * basisInvElem c g := by
          rw [basisInvElem_mul_basis, one_mul]

end BasisInvHelpers

section IncSmulAndCentrality

variable {k D G : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D] [Monoid G]
  (c : CrossedSystem k D G)

/-- In any `(D, Algebra c)`-scalar-tower module `P`, scalar multiplication by `inc c d` agrees with
scalar multiplication by `d : D`. -/
@[simp, grind =]
theorem inc_smul_eq_smul {P : Type*} [AddCommMonoid P] [Module D P]
    [Module (Algebra c) P] [IsScalarTower D (Algebra c) P] (d : D) (p : P) :
    inc c d • p = d • p := by
  have h1 : d • (1 : Algebra c) = inc c d := by
    rw [smul_def, mul_one]
  rw [← h1, smul_assoc, one_smul]

/-- If `(Nat.card G : D)` is a two-sided unit `hu` in `D`, then `inc c (↑hu.unit⁻¹ : D)` lies in the
center of `Algebra c` (commutes with every `a : Algebra c`). -/
theorem commute_inc_inv_natCard_unit (hu : IsUnit (Nat.card G : D)) (a : Algebra c) :
    Commute (inc c (↑hu.unit⁻¹ : D)) a := by
  rw [Commute, SemiconjBy]
  induction a using induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul_basis g d =>
    calc
      inc c (↑hu.unit⁻¹ : D) * (d • basis c g)
        = (inc c (↑hu.unit⁻¹ : D) * inc c d) * basis c g := by rw [smul_def, mul_assoc]
      _ = (inc c d * inc c (↑hu.unit⁻¹ : D)) * basis c g := by
            rw [← map_mul, (commute_inv_natCard_unit hu d).eq, map_mul]
      _ = inc c d * (inc c (c.action g (↑hu.unit⁻¹ : D)) * basis c g) := by
            rw [mul_assoc, action_inv_natCard_unit c hu g]
      _ = inc c d * (basis c g * inc c (↑hu.unit⁻¹ : D)) := by rw [basis_mul_inc]
      _ = (d • basis c g) * inc c (↑hu.unit⁻¹ : D) := by rw [← mul_assoc, ← smul_def]

end IncSmulAndCentrality

section Reynolds

variable {k D G M N : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D]
  [Group G] (c : CrossedSystem k D G)
  [AddCommMonoid M] [Module D M] [Module (Algebra c) M] [IsScalarTower D (Algebra c) M]
  [AddCommMonoid N] [Module D N] [Module (Algebra c) N] [IsScalarTower D (Algebra c) N]

/-- The twisted Reynolds averaging operator for a crossed system `c` over a finite group `G` with
`hu : IsUnit (Nat.card G : D)`, averaging any `D`-linear map `f : M →ₗ[D] N` between
`(D, Algebra c)`-scalar-tower modules into the `Algebra c`-linear map sending `m` to
`inc c (↑hu.unit⁻¹ : D) • ∑ g, ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • m)`. -/
noncomputable def reynolds [Finite G] (hu : IsUnit (Nat.card G : D)) (f : M →ₗ[D] N) :
    M →ₗ[Algebra c] N :=
  let _ := Fintype.ofFinite G
  { toFun := fun m ↦
      inc c (↑hu.unit⁻¹ : D) • ∑ g : G,
        ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • m)
    map_add' := fun m₁ m₂ ↦ by
      simp only [smul_add, map_add, Finset.sum_add_distrib]
    map_smul' := fun a m ↦ by
      dsimp only [RingHom.id_apply]
      induction a using induction_on with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [add_smul, map_add, Finset.sum_add_distrib, smul_add]
        rw [ha₁, ha₂]
      | smul_basis h d =>
        have hstep : ∀ g : G,
            ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • ((d • basis c h) • m)) =
              (d • basis c h) • (((↑(c.factor (g * h)⁻¹ (g * h))⁻¹ : D) • basis c (g * h)⁻¹) •
                f (basis c (g * h) • m)) := fun g ↦ by
          change basisInvElem c g • f (basis c g • ((d • basis c h) • m)) =
            (d • basis c h) • (basisInvElem c (g * h) • f (basis c (g * h) • m))
          have h1 : basis c g • ((d • basis c h) • m) =
              c.action g d • ((c.factor g h : D) • (basis c (g * h) • m)) := by
            calc
              basis c g • ((d • basis c h) • m)
                = (basis c g * (d • basis c h)) • m := (mul_smul _ _ _).symm
              _ = ((basis c g * inc c d) * basis c h) • m := by rw [smul_def, mul_assoc]
              _ = (inc c (c.action g d) * (basis c g * basis c h)) • m := by
                    rw [basis_mul_inc, mul_assoc]
              _ = (inc c (c.action g d) * (inc c (c.factor g h) * basis c (g * h))) • m := by
                    rw [basis_mul_basis]
              _ = inc c (c.action g d) • (inc c (c.factor g h) • (basis c (g * h) • m)) := by
                    rw [mul_smul, mul_smul]
              _ = c.action g d • ((c.factor g h : D) • (basis c (g * h) • m)) := by
                    rw [inc_smul_eq_smul, inc_smul_eq_smul]
          have hmul_eq :
              basisInvElem c g * inc c (c.action g d) * inc c (c.factor g h) =
                (d • basis c h) * basisInvElem c (g * h) := by
            calc
              basisInvElem c g * inc c (c.action g d) * inc c (c.factor g h)
                = inc c d * (basisInvElem c g * inc c (c.factor g h)) := by
                    rw [basisInvElem_mul_inc, mul_assoc]
              _ = inc c d * (basis c h * basisInvElem c (g * h)) := by
                    rw [basisInvElem_mul_factor_eq]
              _ = (d • basis c h) * basisInvElem c (g * h) := by
                    rw [← mul_assoc, ← smul_def]
          rw [h1, f.map_smul, f.map_smul, ← inc_smul_eq_smul c (c.action g d),
            ← inc_smul_eq_smul c (c.factor g h : D), ← mul_smul, ← mul_smul,
            hmul_eq, mul_smul]
        have hsum :
            (∑ g : G,
              ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • ((d • basis c h) • m))) =
            (d • basis c h) • ∑ g : G,
              ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • m) := by
          simp_rw [hstep, ← Finset.smul_sum]
          congr 1
          exact Fintype.sum_bijective (· * h) (Group.mulRight_bijective h) _ _ fun _ ↦ rfl
        rw [hsum, ← mul_smul, (commute_inc_inv_natCard_unit c hu (d • basis c h)).eq, mul_smul] }

/-- Definitional unfolding of `PaperLib.CrossedSystem.Algebra.reynolds`. -/
theorem reynolds_def [Finite G] (hu : IsUnit (Nat.card G : D)) (f : M →ₗ[D] N) (m : M) :
    let _ := Fintype.ofFinite G
    reynolds c hu f m =
      inc c (↑hu.unit⁻¹ : D) • ∑ g : G,
        ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • m) := (rfl)

/-- Pointwise formula for `reynolds c hu f m` under any `[Fintype G]` instance. -/
@[simp, grind =]
theorem reynolds_apply [Fintype G] (hu : IsUnit (Nat.card G : D)) (f : M →ₗ[D] N) (m : M) :
    reynolds c hu f m =
      inc c (↑hu.unit⁻¹ : D) • ∑ g : G,
        ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • f (basis c g • m) := by
  change inc c (↑hu.unit⁻¹ : D) •
      @Finset.sum G N _ (@Finset.univ G (Fintype.ofFinite G)) _ = _
  congr 2
  exact Subsingleton.elim (α := Fintype G) (Fintype.ofFinite G) ‹Fintype G› ▸ rfl

private theorem sum_basisInv_smul_eq [Fintype G] {P : Type*} [AddCommMonoid P] [Module D P]
    [Module (Algebra c) P] (p : P) :
    (∑ g : G, ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • (basis c g • p)) =
      (Nat.card G : D) • p := by
  have hterm : ∀ g : G,
      ((↑(c.factor g⁻¹ g)⁻¹ : D) • basis c g⁻¹) • (basis c g • p) = p := fun g ↦ by
    rw [← mul_smul]
    change (basisInvElem c g * basis c g) • p = p
    rw [basisInvElem_mul_basis, one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Nat.cast_smul_eq_nsmul]

/-- The twisted Reynolds operator fixes every map that is already `Algebra c`-linear. -/
@[simp, grind =]
theorem reynolds_eq_self [Finite G] (hu : IsUnit (Nat.card G : D)) (F : M →ₗ[Algebra c] N) :
    reynolds c hu (F.restrictScalars D) = F := by
  let _ := Fintype.ofFinite G
  ext m
  rw [reynolds_apply]
  simp only [LinearMap.restrictScalars_apply, F.map_smul]
  rw [sum_basisInv_smul_eq, inc_smul_eq_smul, ← mul_smul, hu.val_inv_mul, one_smul]

/-- Idempotence of the twisted Reynolds operator on `D`-linear maps. -/
@[grind =]
theorem reynolds_idem [Finite G] (hu : IsUnit (Nat.card G : D)) (f : M →ₗ[D] N) :
    reynolds c hu ((reynolds c hu f).restrictScalars D) = reynolds c hu f :=
  reynolds_eq_self c hu (reynolds c hu f)

/-- Averaging a `D`-linear right inverse (section) `s : N →ₗ[D] M` of an `Algebra c`-linear map
`p : M →ₗ[Algebra c] N` produces an `Algebra c`-linear right inverse `reynolds c hu s` of `p`. -/
theorem comp_reynolds_of_comp_eq_id [Finite G] (hu : IsUnit (Nat.card G : D))
    (p : M →ₗ[Algebra c] N) (s : N →ₗ[D] M)
    (hps : (p.restrictScalars D).comp s = LinearMap.id) :
    p.comp (reynolds c hu s) = LinearMap.id := by
  let _ := Fintype.ofFinite G
  ext n
  have hps_apply : ∀ x : N, p (s x) = x := fun x ↦ DFunLike.congr_fun hps x
  rw [LinearMap.comp_apply, LinearMap.id_apply, reynolds_apply, p.map_smul, map_sum]
  simp only [p.map_smul, hps_apply]
  rw [sum_basisInv_smul_eq, inc_smul_eq_smul, ← mul_smul, hu.val_inv_mul, one_smul]

/-- Averaging a `D`-linear left inverse (retraction) `r : M →ₗ[D] N` of an `Algebra c`-linear map
`i : N →ₗ[Algebra c] M` produces an `Algebra c`-linear left inverse `reynolds c hu r` of `i`. -/
theorem reynolds_comp_of_comp_eq_id [Finite G] (hu : IsUnit (Nat.card G : D))
    (i : N →ₗ[Algebra c] M) (r : M →ₗ[D] N)
    (hri : r.comp (i.restrictScalars D) = LinearMap.id) :
    (reynolds c hu r).comp i = LinearMap.id := by
  let _ := Fintype.ofFinite G
  ext n
  have hri_apply : ∀ x : N, r (i x) = x := fun x ↦ DFunLike.congr_fun hri x
  rw [LinearMap.comp_apply, LinearMap.id_apply, reynolds_apply]
  simp only [← i.map_smul, hri_apply]
  rw [sum_basisInv_smul_eq, inc_smul_eq_smul, ← mul_smul, hu.val_inv_mul, one_smul]

end Reynolds

section Maschke

variable {k D G M : Type*} [CommSemiring k] [Ring D] [_root_.Algebra k D]
  [Group G] [Finite G] (c : CrossedSystem k D G)
  [AddCommGroup M] [Module (Algebra c) M]

/-- **Relative Maschke theorem (retraction form)** for noncommutative crossed products: if
`hu : IsUnit (Nat.card G : D)` and an `Algebra c`-submodule `W` admits a `D`-linear retraction,
then `W` is complemented in `Submodule (Algebra c) M`. -/
theorem exists_isCompl_of_retraction [Module D M] [IsScalarTower D (Algebra c) M]
    (hu : IsUnit (Nat.card G : D)) (W : Submodule (Algebra c) M)
    (hr : ∃ r : M →ₗ[D] W, r.comp (W.subtype.restrictScalars D) = LinearMap.id) :
    ∃ W' : Submodule (Algebra c) M, IsCompl W W' := by
  rcases hr with ⟨r, hr⟩
  have hret := reynolds_comp_of_comp_eq_id c hu W.subtype r hr
  exact ⟨LinearMap.ker (reynolds c hu r),
    LinearMap.isCompl_of_proj fun w ↦ DFunLike.congr_fun hret w⟩

/-- **Relative Maschke theorem (complemented-submodule form)** for noncommutative crossed products:
if `hu : IsUnit (Nat.card G : D)` and `W : Submodule (Algebra c) M` has a `D`-submodule complement
after restricting scalars to `D`, then `W` has an `Algebra c`-submodule complement. -/
theorem exists_isCompl_of_restrictScalars [Module D M] [IsScalarTower D (Algebra c) M]
    (hu : IsUnit (Nat.card G : D)) (W : Submodule (Algebra c) M)
    (hW : IsComplemented (W.restrictScalars D)) :
    ∃ W' : Submodule (Algebra c) M, IsCompl W W' := by
  rcases hW with ⟨U', hUU'⟩
  let e : ↥(W.restrictScalars D) ≃ₗ[D] ↥W := LinearEquiv.refl D ↥W
  refine exists_isCompl_of_retraction c hu W
    ⟨e.toLinearMap.comp ((W.restrictScalars D).projectionOnto U' hUU'), ?_⟩
  refine LinearMap.ext fun w ↦ Subtype.ext ?_
  exact congrArg Subtype.val
    (DFunLike.congr_fun (Submodule.projectionOnto_comp_subtype hUU') ⟨w.1, w.2⟩)

/-- **Maschke's theorem for crossed-product modules**: if `D` is a semisimple ring and `G` is a
finite group whose order `Nat.card G` maps to a unit in `D`, then every left module `M` over
`Algebra c` is semisimple. -/
theorem isSemisimpleModule [IsSemisimpleRing D] (hu : IsUnit (Nat.card G : D)) :
    IsSemisimpleModule (Algebra c) M := by
  let _ : Module D M := Module.compHom M (inc c).toRingHom
  have _ : IsScalarTower D (Algebra c) M :=
    ⟨fun d a m ↦ by
      change (d • a) • m = inc c d • (a • m)
      rw [smul_def, mul_smul]⟩
  rw [isSemisimpleModule_iff]
  refine ⟨fun W ↦ ?_⟩
  exact exists_isCompl_of_restrictScalars c hu W (exists_isCompl (W.restrictScalars D))

/-- **Maschke's theorem for noncommutative crossed products**: if `D` is a semisimple ring and `G`
is a finite group with `IsUnit (Nat.card G : D)`, then the crossed product `Algebra c` is a
semisimple ring. -/
theorem isSemisimpleRing [IsSemisimpleRing D] (hu : IsUnit (Nat.card G : D)) :
    IsSemisimpleRing (Algebra c) :=
  isSemisimpleModule c hu

end Maschke

section DivisionRingMaschke

variable {k D G M : Type*} [CommSemiring k] [DivisionRing D] [_root_.Algebra k D]
  [Group G] [Finite G] (c : CrossedSystem k D G)
  [AddCommGroup M] [Module (Algebra c) M]

/-- Over a division ring `D` in which `(Nat.card G : D) ≠ 0`, every left `Algebra c`-module `M` is
semisimple. -/
theorem isSemisimpleModule_of_ne_zero (hcard : (Nat.card G : D) ≠ 0) :
    IsSemisimpleModule (Algebra c) M :=
  isSemisimpleModule c (IsUnit.mk0 (Nat.card G : D) hcard)

/-- Over a division ring `D` in which `(Nat.card G : D) ≠ 0`, the crossed product `Algebra c` is a
semisimple ring. -/
theorem isSemisimpleRing_of_ne_zero (hcard : (Nat.card G : D) ≠ 0) :
    IsSemisimpleRing (Algebra c) :=
  isSemisimpleRing c (IsUnit.mk0 (Nat.card G : D) hcard)

/-- Typeclass form of `isSemisimpleModule_of_ne_zero` under `[NeZero (Nat.card G : D)]`. -/
instance instIsSemisimpleModuleOfNeZero [NeZero (Nat.card G : D)] :
    IsSemisimpleModule (Algebra c) M :=
  isSemisimpleModule_of_ne_zero c (NeZero.ne (Nat.card G : D))

/-- Typeclass form of `isSemisimpleRing_of_ne_zero` under `[NeZero (Nat.card G : D)]`. -/
instance instIsSemisimpleRingOfNeZero [NeZero (Nat.card G : D)] :
    IsSemisimpleRing (Algebra c) :=
  isSemisimpleRing_of_ne_zero c (NeZero.ne (Nat.card G : D))

end DivisionRingMaschke

end Algebra

/-! ### Semilinear-action bridge for Reynolds averaging and Maschke semisimplicity -/

namespace SemilinearAction

open _root_.TauCeti.CrossedSystem.Algebra (basis)
open _root_.TauCeti.CrossedSystem.SemilinearAction (module_basis_smul)

section ReynoldsSemilinear

variable {k D G M N : Type*} [CommSemiring k] [Semiring D] [_root_.Algebra k D]
  [Group G] (c : CrossedSystem k D G)
  [AddCommMonoid M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommMonoid N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- Twisted Reynolds averaging operator on `D`-linear maps `f : M →ₗ[D] N` between modules carrying
semilinear actions `s : SemilinearAction c M` and `t : SemilinearAction c N`, producing a linear map
over `Algebra c` with respect to `s.module` and `t.module`. -/
noncomputable def reynolds [Finite G] (hu : IsUnit (Nat.card G : D))
    (s : SemilinearAction c M) (t : SemilinearAction c N) (f : M →ₗ[D] N) :
    let _ := s.module
    let _ := t.module
    M →ₗ[Algebra c] N :=
  let _ := s.module
  let _ := t.module
  have := s.coefficientIsScalarTower
  have := t.coefficientIsScalarTower
  Algebra.reynolds c hu f

/-- Definitional unfolding of `PaperLib.CrossedSystem.SemilinearAction.reynolds`. -/
theorem reynolds_def [Finite G] (hu : IsUnit (Nat.card G : D))
    (s : SemilinearAction c M) (t : SemilinearAction c N) (f : M →ₗ[D] N) :
    let _ := s.module
    let _ := t.module
    have := s.coefficientIsScalarTower
    have := t.coefficientIsScalarTower
    reynolds c hu s t f = Algebra.reynolds c hu f := (rfl)

/-- Explicit operator formula for `SemilinearAction.reynolds`: it sends `m : M` to
`(↑hu.unit⁻¹ : D) • ∑ g : G, (↑(c.factor g⁻¹ g)⁻¹ : D) • t.operator g⁻¹ (f (s.operator g m))`. -/
@[simp, grind =]
theorem reynolds_apply [Fintype G] (hu : IsUnit (Nat.card G : D))
    (s : SemilinearAction c M) (t : SemilinearAction c N) (f : M →ₗ[D] N) (m : M) :
    reynolds c hu s t f m =
      (↑hu.unit⁻¹ : D) • ∑ g : G,
        (↑(c.factor g⁻¹ g)⁻¹ : D) • t.operator g⁻¹ (f (s.operator g m)) := by
  let _ := s.module
  let _ := t.module
  have := s.coefficientIsScalarTower
  have := t.coefficientIsScalarTower
  change @Algebra.reynolds k D G M N _ _ _ _ c _ _ s.module _ _ _ t.module _ _ hu f m = _
  rw [Algebra.reynolds_apply, Algebra.inc_smul_eq_smul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change t.toAlgHom ((↑(c.factor g⁻¹ g)⁻¹ : D) • Algebra.basis c g⁻¹)
      (f (s.toAlgHom (Algebra.basis c g) m)) =
    (↑(c.factor g⁻¹ g)⁻¹ : D) • t.operator g⁻¹ (f (s.operator g m))
  rw [t.toAlgHom_smul_basis, s.toAlgHom_basis]

/-- Underlying `D`-linear intertwiner produced by `SemilinearAction.reynolds`: for every `g : G` and
`m : M`, `reynolds c hu s t f` intertwines `s.operator g` with `t.operator g`. -/
theorem reynolds_operator [Finite G] (hu : IsUnit (Nat.card G : D))
    (s : SemilinearAction c M) (t : SemilinearAction c N) (f : M →ₗ[D] N) (g : G) (m : M) :
    reynolds c hu s t f (s.operator g m) = t.operator g (reynolds c hu s t f m) := by
  let _ := s.module
  let _ := t.module
  simpa only [module_basis_smul] using (reynolds c hu s t f).map_smul (Algebra.basis c g) m

end ReynoldsSemilinear

section SemisimpleSemilinear

variable {k D G M : Type*} [CommSemiring k] [Ring D] [_root_.Algebra k D]
  [Group G] [Finite G] (c : CrossedSystem k D G)
  [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]

/-- **Maschke's theorem for semilinear crossed-system actions**: if `D` is a semisimple ring and
`IsUnit (Nat.card G : D)`, then `M` equipped with `s.module` is a semisimple `Algebra c`-module. -/
theorem isSemisimpleModule [IsSemisimpleRing D] (hu : IsUnit (Nat.card G : D))
    (s : SemilinearAction c M) :
    let _ := s.module
    IsSemisimpleModule (Algebra c) M := by
  let _ := s.module
  exact Algebra.isSemisimpleModule c hu

end SemisimpleSemilinear

section DivisionRingSemisimpleSemilinear

variable {k D G M : Type*} [CommSemiring k] [DivisionRing D] [_root_.Algebra k D]
  [Group G] [Finite G] (c : CrossedSystem k D G)
  [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]

/-- Division-ring specialization of `SemilinearAction.isSemisimpleModule`: when `D` is a division
ring with `(Nat.card G : D) ≠ 0`, every `SemilinearAction c M` yields a semisimple `Algebra c`-
module. -/
theorem isSemisimpleModule_of_ne_zero (hcard : (Nat.card G : D) ≠ 0)
    (s : SemilinearAction c M) :
    let _ := s.module
    IsSemisimpleModule (Algebra c) M := by
  let _ := s.module
  exact Algebra.isSemisimpleModule_of_ne_zero c hcard

end DivisionRingSemisimpleSemilinear

end SemilinearAction

/-! ### 3. Modular non-semisimple counterexample when `(Nat.card G : D) = 0` -/

section ModularCounterexample

private def zmod2TrivialSystem : CrossedSystem (ZMod 2) (ZMod 2) (Multiplicative (ZMod 2)) where
  action _ := AlgEquiv.refl
  factor _ _ := 1
  factor_one_left _ := rfl
  action_mul _ _ _ := by simp
  factor_assoc _ _ _ := by simp

namespace Algebra

open _root_.TauCeti.CrossedSystem.Algebra

private theorem natCard_multiplicative_zmod2_eq_zero :
    (Nat.card (Multiplicative (ZMod 2)) : ZMod 2) = 0 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ZMod.natCast_self 2

/-- **Modular failure of Maschke's theorem for crossed products**: over the field `D = ZMod 2`
(with `k = ZMod 2`) and the nontrivial finite group `G = Multiplicative (ZMod 2)` where
`(Nat.card G : ZMod 2) = 0`, any crossed system `c` with trivial action (`c.action g = 1`) and
unit factor (`c.factor g h = 1`) has a non-semisimple crossed product `Algebra c`, because the
nonzero augmentation element `1 + basis c g` squares to `0` and generates a non-complemented
ideal. -/
theorem not_isSemisimpleRing_zmod2
    (c : CrossedSystem (ZMod 2) (ZMod 2) (Multiplicative (ZMod 2)))
    (hact : ∀ g d, c.action g d = d)
    (hfac : ∀ g h, c.factor g h = 1) :
    ¬ IsSemisimpleRing (Algebra c) := by
  intro hss
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let ε : Algebra c := 1 + basis c g
  have hg_ne_one : g ≠ 1 := by decide
  have hg_sq : g * g = 1 := by decide
  have h2_zero : (1 + 1 : Algebra c) = 0 := by
    rw [← map_one (inc c), ← map_add]
    have h2z : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2z, map_zero]
  have hε_ne_zero : ε ≠ 0 := by
    intro h0
    have hrepr := congrArg (fun a ↦ (basis c).repr a g) h0
    have hval : (basis c).repr ε g = 1 := by
      change (basis c).repr (basis c 1 + basis c g) g = 1
      rw [map_add, Finsupp.add_apply, Module.Basis.repr_self, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hg_ne_one, Finsupp.single_eq_same, zero_add]
    rw [hval, map_zero, Finsupp.zero_apply] at hrepr
    exact one_ne_zero hrepr
  have hε_sq : ε * ε = 0 := by
    have hgg : basis c g * basis c g = 1 := by
      rw [basis_mul_basis, hfac, hg_sq, basis_one, Units.val_one, map_one, mul_one]
    calc
      ε * ε = (1 + basis c g) * (1 + basis c g) := rfl
      _ = 1 + basis c g + (basis c g + basis c g * basis c g) := by
            rw [add_mul, one_mul, mul_add, mul_one]
      _ = (1 + 1) + (1 + 1 : Algebra c) * basis c g := by
            rw [hgg, add_mul, one_mul]
            abel
      _ = 0 := by rw [h2_zero, zero_mul, add_zero]
  have hcomm : ∀ a : Algebra c, a * ε = ε * a := by
    intro a
    induction a using induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul x y ε, mul_add ε x y, hx, hy]
    | smul_basis h d =>
      have hd : inc c d * basis c g = basis c g * inc c d := by
        rw [basis_mul_inc, hact]
      have hbg : basis c h * basis c g = basis c g * basis c h := by
        rw [basis_mul_basis, basis_mul_basis, hfac, hfac, mul_comm h g]
      change (d • basis c h) * (1 + basis c g) = (1 + basis c g) * (d • basis c h)
      rw [smul_def]
      calc
        (inc c d * basis c h) * (1 + basis c g)
          = inc c d * basis c h + inc c d * (basis c h * basis c g) := by
              rw [mul_add, mul_one, mul_assoc]
        _ = inc c d * basis c h + inc c d * (basis c g * basis c h) := by rw [hbg]
        _ = inc c d * basis c h + (inc c d * basis c g) * basis c h := by rw [← mul_assoc]
        _ = inc c d * basis c h + (basis c g * inc c d) * basis c h := by rw [hd]
        _ = (1 + basis c g) * (inc c d * basis c h) := by
              rw [add_mul, one_mul, mul_assoc]
  rcases @exists_isCompl (Submodule (Algebra c) (Algebra c)) _ _
    (@IsSemisimpleModule.toComplementedLattice (Algebra c) _ (Algebra c) _ _ hss)
    (Submodule.span (Algebra c) {ε}) with ⟨W, hCompl⟩
  have htop : (1 : Algebra c) ∈ Submodule.span (Algebra c) {ε} ⊔ W := by
    rw [hCompl.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, huw⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
  have hεu : ε * (r * ε) = 0 := by
    rw [← mul_assoc, ← hcomm r, mul_assoc, hε_sq, mul_zero]
  have hε1 : ε = ε * w := by
    have hmul := congrArg (ε * ·) huw
    dsimp at hmul
    rw [mul_add, hεu, zero_add, mul_one] at hmul
    exact hmul.symm
  have hε_in_W : ε ∈ W := by
    rw [hε1]
    exact W.smul_mem ε hw
  have hε_in_bot : ε ∈ (⊥ : Submodule (Algebra c) (Algebra c)) :=
    hCompl.disjoint.le_bot ⟨Submodule.mem_span_singleton_self ε, hε_in_W⟩
  rw [Submodule.mem_bot] at hε_in_bot
  exact hε_ne_zero hε_in_bot

/-- Concrete modular witness over `k = D = ZMod 2` and `G = Multiplicative (ZMod 2)`: `D` is a
semisimple ring, `G` is nontrivial and finite with `(Nat.card G : ZMod 2) = 0`, and the untwisted
crossed product `Algebra c` (with trivial action and unit factor `1`) is nontrivial yet not
semisimple. -/
theorem exists_not_isSemisimpleRing_zmod2 :
    IsSemisimpleRing (ZMod 2) ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      (Nat.card (Multiplicative (ZMod 2)) : ZMod 2) = 0 ∧
      ∃ c : CrossedSystem (ZMod 2) (ZMod 2) (Multiplicative (ZMod 2)),
        (∀ g, c.action g = AlgEquiv.refl) ∧
        (∀ g h, c.factor g h = 1) ∧
        Nontrivial (Algebra c) ∧
        ¬ IsSemisimpleRing (Algebra c) :=
  have : IsSimpleModule (ZMod 2) (ZMod 2) :=
    isSimpleModule_self_iff_isUnit.mpr ⟨inferInstance, by decide⟩
  ⟨inferInstance,
    ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩,
    natCard_multiplicative_zmod2_eq_zero,
    zmod2TrivialSystem,
    fun _ ↦ rfl,
    fun _ _ ↦ rfl,
    inferInstance,
    not_isSemisimpleRing_zmod2 zmod2TrivialSystem (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

end Algebra

end ModularCounterexample

end PaperLib.CrossedSystem
