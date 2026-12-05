module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.Restricted.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Extension.Basic

import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Characteristic-Two Restricted Lie Cohomology Complex

This module constructs the characteristic-`2` restricted Lie algebra cohomology complex
`RestrictedLieAlgebra.CharTwoCohomology` over a commutative ring `R` with `[CharP R 2]` for a
restricted Lie algebra `L` and a restricted `L`-module `M`:

* **Restricted cochains (`CochainGeTwo`, `Cochain`)**: alternating maps `L [⋀^Fin n]→ₗ[R] M` in
  degrees `0, 1`, and pairs `(φ, ω)` with `φ : L [⋀^Fin (m + 2)]→ₗ[R] M` and `2`-semilinear
  twisted-additive `ω : L → (L [⋀^Fin m]→ₗ[R] M)` in degree `m + 2`, with `CochainGeTwo.twoEquiv`,
  `cochainZeroEquiv`, `cochainOneEquiv`, and `cochainGeTwoEquiv`.
* **Cartan-form differential and complex (`delta`, `d`, `cochainComplex`, `cohomology`)**:
  `delta` acts via `d_CE` on `φ` and
  `x ↦ ⁅x, φ.curryLeft x⁆ + φ.curryLeft (pMap x) + d_CE m (ω x)` on `ω` (matching the explicit
  five-sum formula `delta_apply`), squares to zero (`d_d`, `d_comp_d`), and defines
  `cochainComplex` with `cohomologyIsoHomology`, `cocycle_two_iff`, and `mem_coboundary_two_iff`.
* **Low-degree interpretations (`IsRestrictedDerivation`, `CentralExtension`)**: restricted
  `1`-cocycles and `1`-coboundaries match restricted and inner derivations; for
  `[LieModule.IsTrivial L M]`, `isRestricted_centralExtension_iff` characterizes restricted
  `2`-cocycles via `LieAlgebra.ofTwoCocycle` central extensions (`CentralExtension`,
  `scalarCentralExtension`).
* **Non-vacuity and separation witnesses**: explicit `ZMod 2` witnesses
  `d_two_d_one_nontrivial_witness`, `nonSplit_scalarCentralExtension_witness`, and
  `ceCocycle_not_restricted_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `RestrictedLieAlgebra.CharTwoCohomology.CochainGeTwo`, `CochainGeTwo.twoEquiv`, `Cochain`,
  `cochainZeroEquiv`, `cochainOneEquiv`, `cochainGeTwoEquiv`.
* `RestrictedLieAlgebra.CharTwoCohomology.delta`, `delta_apply`, `d`, `d_d`, `d_comp_d`,
  `cochainComplex`, `cocycle`, `coboundary`, `cohomology`, `cohomologyIsoHomology`,
  `cocycle_two_iff`, `mem_coboundary_two_iff`.
* `RestrictedLieAlgebra.CharTwoCohomology.IsRestrictedDerivation`, `mem_cocycle_one_self_iff`,
  `mem_coboundary_one_self_iff`, `CentralExtension`, `isRestricted_centralExtension_iff`,
  `scalarCentralExtension`.
-/

public section

universe u v w

namespace RestrictedLieAlgebra.CharTwoCohomology

open TauCeti.LieModule.Cohomology hiding d d_d d_comp_d cochainComplex cohomology

/-! ### Internal Characteristic-Two Helpers -/

private lemma neg_eq_self_charTwo {R : Type u} {N : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup N] [Module R N] (z : N) : -z = z :=
  (neg_eq_iff_add_eq_zero).mpr (TauCeti.add_self_eq_zero_of_charTwo R z)

private lemma sub_eq_add_charTwo {R : Type u} {N : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup N] [Module R N] (x y : N) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_charTwo (R := R) y]

private lemma neg_one_pow_zsmul_charTwo {R : Type u} {N : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup N] [Module R N] (k : ℕ) (z : N) : (-1 : ℤ) ^ k • z = z := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_smul]
  · rw [hk.neg_one_pow, neg_one_zsmul, neg_eq_self_charTwo (R := R) z]

private lemma curryLeft_d_succ_charTwo {R : Type u} {L : Type v} {M : Type w}
    [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) :
    (TauCeti.LieModule.Cohomology.d R L M (n + 1) ω).curryLeft x =
      ⁅x, ω⁆ + TauCeti.LieModule.Cohomology.d R L M n (ω.curryLeft x) := by
  rw [curryLeft_d_succ, sub_eq_add_charTwo (R := R)]

private lemma curryLeft_lie_charTwo {R : Type u} {L : Type v} {M : Type w}
    [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {n : ℕ} (x : L) (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (y : L) :
    ⁅x, ω⁆.curryLeft y = ⁅x, ω.curryLeft y⁆ + ω.curryLeft ⁅x, y⁆ := by
  rw [AlternatingMap.curryLeft_lie, sub_eq_add_charTwo (R := R)]

private lemma alternating_swap_charTwo {R : Type u} {L : Type v} {M : Type w}
    [CommRing R] [CharP R 2] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) : φ ![y, x] = φ ![x, y] := by
  have hs := φ.map_swap ![y, x] (zero_ne_one' (Fin 2))
  rw [show ![y, x] ∘ Equiv.swap 0 1 = ![x, y] from funext fun i ↦ by fin_cases i <;> rfl,
    neg_eq_self_charTwo (R := R)] at hs; exact hs.symm

private lemma d_one_apply_pair_charTwo {R : Type u} {L : Type v} {M : Type w}
    [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (φ : L [⋀^Fin 1]→ₗ[R] M) (u v : L) :
    TauCeti.LieModule.Cohomology.d R L M 1 φ ![u, v] =
      ⁅u, φ ![v]⁆ + ⁅v, φ ![u]⁆ + φ ![⁅u, v⁆] := by
  have hxy := congrArg (fun t : _root_.LieModule.Cohomology.twoCochain R L M ↦ t u v)
    (twoCochainEquiv_d_one φ)
  simpa only [twoCochainEquiv_apply, _root_.LieModule.Cohomology.d₁₂_apply_apply,
    oneCochainEquiv_apply, sub_eq_add_charTwo (R := R)] using hxy

/-! ### Degree `≥ 2` Restricted Cochains (`CochainGeTwo`) -/

section CochainGeTwo

/-- A restricted Lie algebra cochain of degree `m + 2` in characteristic `2`, consisting of an
alternating `(m + 2)`-linear map `phi : L [⋀^Fin (m + 2)]→ₗ[R] M` and a secondary map
`omega : L → (L [⋀^Fin m]→ₗ[R] M)` satisfying quadratic scaling `omega (c • x) = c ^ 2 • omega x`
and twisted additivity `omega (x + y) = omega x + omega y + (phi.curryLeft x).curryLeft y`. -/
@[ext]
structure CochainGeTwo (R : Type u) (L : Type v) (M : Type w)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] (m : ℕ) where
  /-- The underlying `(m + 2)`-cochain. -/
  phi : L [⋀^Fin (m + 2)]→ₗ[R] M
  /-- The secondary `2`-semilinear map taking values in alternating `m`-maps. -/
  omega : L → (L [⋀^Fin m]→ₗ[R] M)
  /-- Quadratic scaling of `omega`. -/
  omega_smul' : ∀ (c : R) (x : L), omega (c • x) = c ^ 2 • omega x
  /-- Twisted additivity of `omega` governed by `phi`. -/
  omega_add' : ∀ x y : L, omega (x + y) = omega x + omega y + (phi.curryLeft x).curryLeft y

namespace CochainGeTwo

section
variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] {m : ℕ}

instance instAddCommGroup : AddCommGroup (CochainGeTwo R L M m) :=
  let _ : Zero (CochainGeTwo R L M m) := ⟨⟨0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  let _ : Add (CochainGeTwo R L M m) := ⟨fun c₁ c₂ ↦ ⟨c₁.phi + c₂.phi, c₁.omega + c₂.omega,
    fun r x ↦ by simp only [Pi.add_apply, c₁.omega_smul', c₂.omega_smul', smul_add],
    fun x y ↦ by ext v; simp [c₁.omega_add', c₂.omega_add']; abel⟩⟩
  let _ : Neg (CochainGeTwo R L M m) := ⟨fun c ↦ ⟨-c.phi, -c.omega,
    fun r x ↦ by simp only [Pi.neg_apply, c.omega_smul', smul_neg],
    fun x y ↦ by ext v; simp [c.omega_add']; abel⟩⟩
  let _ : Sub (CochainGeTwo R L M m) := ⟨fun c₁ c₂ ↦ ⟨c₁.phi - c₂.phi, c₁.omega - c₂.omega,
    fun r x ↦ by simp only [Pi.sub_apply, c₁.omega_smul', c₂.omega_smul', smul_sub],
    fun x y ↦ by ext v; simp [c₁.omega_add', c₂.omega_add']; abel⟩⟩
  let _ : SMul ℕ (CochainGeTwo R L M m) := ⟨fun n c ↦ ⟨n • c.phi, fun x ↦ n • c.omega x,
    fun r x ↦ by rw [c.omega_smul', smul_comm n],
    fun x y ↦ by ext v; simp [c.omega_add', smul_add]⟩⟩
  let _ : SMul ℤ (CochainGeTwo R L M m) := ⟨fun k c ↦ ⟨k • c.phi, fun x ↦ k • c.omega x,
    fun r x ↦ by rw [c.omega_smul', smul_comm k],
    fun x y ↦ by ext v; simp [c.omega_add', smul_add]⟩⟩
  Function.Injective.addCommGroup (fun c : CochainGeTwo R L M m ↦ (c.phi, c.omega))
    (fun _ _ h ↦ CochainGeTwo.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (CochainGeTwo R L M m) :=
  let _ : SMul R (CochainGeTwo R L M m) := ⟨fun a c ↦ ⟨a • c.phi, fun x ↦ a • c.omega x,
    fun r x ↦ by rw [c.omega_smul', smul_comm a],
    fun x y ↦ by ext v; simp [c.omega_add', smul_add]⟩⟩
  Function.Injective.module R
    { toFun := fun c : CochainGeTwo R L M m ↦ (c.phi, c.omega)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CochainGeTwo.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

@[simp] theorem phi_zero : (0 : CochainGeTwo R L M m).phi = 0 := by rfl

@[simp] theorem phi_add (c₁ c₂ : CochainGeTwo R L M m) : (c₁ + c₂).phi = c₁.phi + c₂.phi := by rfl

@[simp] theorem phi_neg (c : CochainGeTwo R L M m) : (-c).phi = -c.phi := by rfl

@[simp] theorem phi_sub (c₁ c₂ : CochainGeTwo R L M m) : (c₁ - c₂).phi = c₁.phi - c₂.phi := by rfl

@[simp] theorem phi_smul (a : R) (c : CochainGeTwo R L M m) : (a • c).phi = a • c.phi := by rfl

@[simp] theorem zero_omega (x : L) : (0 : CochainGeTwo R L M m).omega x = 0 := by rfl

@[simp] theorem add_omega (c₁ c₂ : CochainGeTwo R L M m) (x : L) :
    (c₁ + c₂).omega x = c₁.omega x + c₂.omega x := by rfl

@[simp] theorem neg_omega (c : CochainGeTwo R L M m) (x : L) : (-c).omega x = -c.omega x := by rfl

@[simp] theorem sub_omega (c₁ c₂ : CochainGeTwo R L M m) (x : L) :
    (c₁ - c₂).omega x = c₁.omega x - c₂.omega x := by rfl

@[simp] theorem smul_omega (a : R) (c : CochainGeTwo R L M m) (x : L) :
    (a • c).omega x = a • c.omega x := by rfl

/-- Evaluation of `c.omega` at `0 : L` vanishes. -/
@[simp] theorem omega_zero (c : CochainGeTwo R L M m) : c.omega 0 = 0 := by
  have h := c.omega_smul' 0 0; rwa [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_smul] at h

/-- Quadratic scaling of `c.omega`. -/
@[simp] theorem omega_smul (c : CochainGeTwo R L M m) (r : R) (x : L) :
    c.omega (r • x) = r ^ 2 • c.omega x := c.omega_smul' r x

/-- `c.omega (-x) = c.omega x` for every `c : CochainGeTwo R L M m`. -/
@[simp] theorem omega_neg (c : CochainGeTwo R L M m) (x : L) : c.omega (-x) = c.omega x := by
  simpa using c.omega_smul' (-1) x

/-- Twisted additivity of `c.omega`. -/
@[simp] theorem omega_add (c : CochainGeTwo R L M m) (x y : L) :
    c.omega (x + y) = c.omega x + c.omega y + (c.phi.curryLeft x).curryLeft y := c.omega_add' x y
end

/-- The `R`-linear projection extracting `c.phi` from `c : CochainGeTwo R L M m`. -/
def phiHom (R : Type u) (L : Type v) (M : Type w) [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (m : ℕ) :
    CochainGeTwo R L M m →ₗ[R] L [⋀^Fin (m + 2)]→ₗ[R] M where
  toFun c := c.phi; map_add' _ _ := rfl; map_smul' _ _ := rfl

section
variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] {m : ℕ}

/-- Definitional unfolding of `CochainGeTwo.phiHom`. -/
theorem phiHom_def :
    phiHom R L M m = ⟨⟨CochainGeTwo.phi, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := by rfl

/-- Evaluation of `CochainGeTwo.phiHom`. -/
@[simp] theorem coe_phi (c : CochainGeTwo R L M m) : phiHom R L M m c = c.phi := by rfl

/-- Extensionality for degree-`2` cochains `CochainGeTwo R L M 0` via `phi` and `omega x ![]`. -/
theorem ext_zero {c₁ c₂ : CochainGeTwo R L M 0}
    (hphi : c₁.phi = c₂.phi) (homega : ∀ x : L, c₁.omega x ![] = c₂.omega x ![]) : c₁ = c₂ := by
  refine CochainGeTwo.ext hphi (funext fun x ↦ ?_); ext v; rw [Subsingleton.elim v ![], homega x]

/-- Twisted additivity of `c.omega x ![]` at `m = 0`. -/
theorem omega_add_empty (c : CochainGeTwo R L M 0) (x y : L) :
    c.omega (x + y) ![] = c.omega x ![] + c.omega y ![] + c.phi ![x, y] := by
  rw [omega_add, add_apply, add_apply, AlternatingMap.curryLeft_apply_apply,
    AlternatingMap.curryLeft_apply_apply]

/-- Quadratic scaling of `c.omega x ![]` at `m = 0`. -/
theorem omega_smul_empty (c : CochainGeTwo R L M 0) (r : R) (x : L) :
    c.omega (r • x) ![] = r ^ 2 • c.omega x ![] := by rw [omega_smul, smul_apply]
end

/-- Equivalence identifying `CochainGeTwo R L M 0` with pairs `(φ, ω₀)` of an alternating
bilinear map `φ` and a quadratic-twisted map `ω₀ : L → M`. -/
def twoEquiv (R : Type u) (L : Type v) (M : Type w) [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] :
    CochainGeTwo R L M 0 ≃
      { p : (L [⋀^Fin 2]→ₗ[R] M) × (L → M) //
        (∀ (c : R) (x : L), p.2 (c • x) = c ^ 2 • p.2 x) ∧
          (∀ x y : L, p.2 (x + y) = p.2 x + p.2 y + p.1 ![x, y]) } where
  toFun c := ⟨(c.phi, fun x ↦ c.omega x ![]),
    fun r x ↦ c.omega_smul_empty r x, fun x y ↦ c.omega_add_empty x y⟩
  invFun p :=
    { phi := p.1.1, omega := fun x ↦ AlternatingMap.constOfIsEmpty R L (Fin 0) (p.1.2 x)
      omega_smul' := fun r x ↦ by ext v; simp [p.2.1 r x]
      omega_add' := fun x y ↦ by
        ext v; rw [Subsingleton.elim v ![]]
        simpa [AlternatingMap.curryLeft_apply_apply] using p.2.2 x y }
  left_inv _ := ext_zero rfl (fun _ ↦ rfl)
  right_inv _ := Subtype.ext (Prod.ext rfl (funext fun _ ↦ rfl))

section
variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]

/-- Definitional unfolding of `CochainGeTwo.twoEquiv`. -/
theorem twoEquiv_def (c : CochainGeTwo R L M 0) :
    (twoEquiv R L M c).1 = (c.phi, fun x ↦ c.omega x ![]) := by rfl

@[simp] theorem twoEquiv_apply_fst (c : CochainGeTwo R L M 0) :
    (twoEquiv R L M c).1.1 = c.phi := by rfl

@[simp] theorem twoEquiv_apply_snd (c : CochainGeTwo R L M 0) (x : L) :
    (twoEquiv R L M c).1.2 x = c.omega x ![] := by rfl

@[simp] theorem twoEquiv_symm_phi
    (p : { p : (L [⋀^Fin 2]→ₗ[R] M) × (L → M) //
      (∀ (c : R) (x : L), p.2 (c • x) = c ^ 2 • p.2 x) ∧
        (∀ x y : L, p.2 (x + y) = p.2 x + p.2 y + p.1 ![x, y]) }) :
    ((twoEquiv R L M).symm p).phi = p.1.1 := by rfl

@[simp] theorem twoEquiv_symm_omega_empty
    (p : { p : (L [⋀^Fin 2]→ₗ[R] M) × (L → M) //
      (∀ (c : R) (x : L), p.2 (c • x) = c ^ 2 • p.2 x) ∧
        (∀ x y : L, p.2 (x + y) = p.2 x + p.2 y + p.1 ![x, y]) }) (x : L) :
    ((twoEquiv R L M).symm p).omega x ![] = p.1.2 x := by rfl
end

end CochainGeTwo

end CochainGeTwo

/-! ### Degree-Indexed Cochain Spaces (`Cochain`) -/

section Cochain

variable (R : Type u) (L : Type v) (M : Type w)
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]

/-- The degree-`n` cochain module of the characteristic-`2` restricted cohomology complex:
`L [⋀^Fin 0]→ₗ[R] M` in degree `0`, `L [⋀^Fin 1]→ₗ[R] M` in degree `1`, and
`CochainGeTwo R L M m` in degree `m + 2`. -/
@[expose] def Cochain : ℕ → Type (max v w)
  | 0 => L [⋀^Fin 0]→ₗ[R] M
  | 1 => L [⋀^Fin 1]→ₗ[R] M
  | m + 2 => CochainGeTwo R L M m

instance instAddCommGroupCochain : (n : ℕ) → AddCommGroup (Cochain R L M n)
  | 0 => inferInstanceAs (AddCommGroup (L [⋀^Fin 0]→ₗ[R] M))
  | 1 => inferInstanceAs (AddCommGroup (L [⋀^Fin 1]→ₗ[R] M))
  | m + 2 => inferInstanceAs (AddCommGroup (CochainGeTwo R L M m))

instance instModuleCochain : (n : ℕ) → Module R (Cochain R L M n)
  | 0 => inferInstanceAs (Module R (L [⋀^Fin 0]→ₗ[R] M))
  | 1 => inferInstanceAs (Module R (L [⋀^Fin 1]→ₗ[R] M))
  | m + 2 => inferInstanceAs (Module R (CochainGeTwo R L M m))

/-- Linear equivalence identifying `Cochain R L M 0` with `L [⋀^Fin 0]→ₗ[R] M`. -/
def cochainZeroEquiv : Cochain R L M 0 ≃ₗ[R] (L [⋀^Fin 0]→ₗ[R] M) :=
  LinearEquiv.refl R (L [⋀^Fin 0]→ₗ[R] M)

/-- Definitional unfolding of `cochainZeroEquiv`. -/
theorem cochainZeroEquiv_def :
    cochainZeroEquiv R L M = LinearEquiv.refl R (L [⋀^Fin 0]→ₗ[R] M) := by rfl

/-- Linear equivalence identifying `Cochain R L M 1` with `L [⋀^Fin 1]→ₗ[R] M`. -/
def cochainOneEquiv : Cochain R L M 1 ≃ₗ[R] (L [⋀^Fin 1]→ₗ[R] M) :=
  LinearEquiv.refl R (L [⋀^Fin 1]→ₗ[R] M)

/-- Definitional unfolding of `cochainOneEquiv`. -/
theorem cochainOneEquiv_def :
    cochainOneEquiv R L M = LinearEquiv.refl R (L [⋀^Fin 1]→ₗ[R] M) := by rfl

/-- Linear equivalence identifying `Cochain R L M (m + 2)` with `CochainGeTwo R L M m`. -/
def cochainGeTwoEquiv (m : ℕ) : Cochain R L M (m + 2) ≃ₗ[R] CochainGeTwo R L M m :=
  LinearEquiv.refl R (CochainGeTwo R L M m)

/-- Definitional unfolding of `cochainGeTwoEquiv`. -/
theorem cochainGeTwoEquiv_def (m : ℕ) :
    cochainGeTwoEquiv R L M m = LinearEquiv.refl R (CochainGeTwo R L M m) := by rfl

end Cochain

/-! ### Cartan-Form Restricted Differential `delta` and `d` -/

section Differential

variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

omit [RestrictedLieAlgebra R 2 L] [LieRingModule L M] [LieModule R L M] in
private lemma alternatingDerivation_sq_charTwo {k : ℕ} (D : L →ₗ[R] L)
    (ψ : L [⋀^Fin k]→ₗ[R] M) :
    D.alternatingDerivation (D.alternatingDerivation ψ) = (D ∘ₗ D).alternatingDerivation ψ := by
  ext v; simp only [LinearMap.alternatingDerivation_apply, LinearMap.comp_apply]
  let F : Fin k → Fin k → M := fun i j ↦
    ψ (Function.update (Function.update v i (D (v i))) j (D (v j)))
  have hsplit (i : Fin k) :
      ∑ j : Fin k, ψ (Function.update (Function.update v i (D (v i))) j
        (D (Function.update v i (D (v i)) j))) =
        ψ (Function.update v i (D (D (v i)))) + ∑ j : Fin k, if i = j then 0 else F i j := by
    simp_rw [show ∀ j : Fin k, ψ (Function.update (Function.update v i (D (v i))) j
        (D (Function.update v i (D (v i)) j))) =
        (if i = j then ψ (Function.update v i (D (D (v i)))) else 0) +
          if i = j then 0 else F i j from fun j ↦ by
      rcases eq_or_ne i j with rfl | hij <;> [simp; simp [F, hij, hij.symm]],
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hlt : (∑ i : Fin k, ∑ j : Fin k, if i < j then F i j else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if j < i then F i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij; exacts [congrArg ψ (Function.update_comm hij.ne _ _ v), rfl]
  have hoff : (∑ i : Fin k, ∑ j : Fin k, if i = j then (0 : M) else F i j) = 0 := by
    rw [show (∑ i : Fin k, ∑ j : Fin k, if i = j then (0 : M) else F i j) =
        (∑ i : Fin k, ∑ j : Fin k, if i < j then F i j else 0) +
          ∑ i : Fin k, ∑ j : Fin k, if j < i then F i j else 0 from by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji <;>
        first | simp | simp [hij.ne, hij, hij.not_gt] | simp [hji.ne', hji, hji.not_gt],
      hlt]; exact TauCeti.add_self_eq_zero_of_charTwo R _
  rw [hoff, add_zero]

private lemma lie_pMap_alternatingMap [IsRestrictedLieModule R 2 L M] {k : ℕ}
    (x : L) (ψ : L [⋀^Fin k]→ₗ[R] M) :
    ⁅RestrictedLieAlgebra.pMap (R := R) (p := 2) x, ψ⁆ = ⁅x, ⁅x, ψ⁆⁆ := by
  let TL : (L [⋀^Fin k]→ₗ[R] M) →ₗ[R] (L [⋀^Fin k]→ₗ[R] M) :=
    LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L M x)
  let D := LieModule.toEnd R L L x
  let TR : (L [⋀^Fin k]→ₗ[R] M) →ₗ[R] (L [⋀^Fin k]→ₗ[R] M) := D.alternatingDerivation
  have hTL2 : LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L M
      (RestrictedLieAlgebra.pMap (R := R) (p := 2) x)) ψ = TL (TL ψ) := by
    ext v; have hp := IsRestrictedLieModule.pMap_lie (R := R) (p := 2) x (ψ v)
    simp only [LinearMap.compAlternatingMapₗ_apply, LinearMap.coe_compAlternatingMap,
      Function.comp_apply, LieModule.toEnd_apply_apply, TL]
    rw [hp, sq, mul_apply_eq_comp, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply]
  have hTR2 : (LieModule.toEnd R L L
      (RestrictedLieAlgebra.pMap (R := R) (p := 2) x)).alternatingDerivation ψ = TR (TR ψ) := by
    have hD2 :
        LieModule.toEnd R L L (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) = D ∘ₗ D := by
      ext z; simp [D, sq, mul_apply_eq_comp, RestrictedLieAlgebra.pMap_lie (R := R) (p := 2) x z]
    rw [hD2, ← alternatingDerivation_sq_charTwo (R := R) D ψ]
  have hlie_x (φ : L [⋀^Fin k]→ₗ[R] M) : ⁅x, φ⁆ = TL φ + TR φ := by
    rw [AlternatingMap.lie_def, sub_eq_add_charTwo (R := R)]
  have hcomm : TR (TL ψ) = TL (TR ψ) := by
    simpa only [TL, TR, LinearMap.compAlternatingMapₗ_apply] using
      D.alternatingDerivation_compAlternatingMap (LieModule.toEnd R L M x) ψ
  rw [AlternatingMap.lie_def, sub_eq_add_charTwo (R := R), hTL2, hTR2, hlie_x, hlie_x,
    map_add TL, map_add TR, hcomm]
  have hcancel : TL (TR ψ) + TL (TR ψ) = 0 := TauCeti.add_self_eq_zero_of_charTwo R _
  calc TL (TL ψ) + TR (TR ψ)
      = TL (TL ψ) + (TL (TR ψ) + TL (TR ψ)) + TR (TR ψ) := by rw [hcancel, add_zero]
    _ = TL (TL ψ) + TL (TR ψ) + (TL (TR ψ) + TR (TR ψ)) := by abel

variable (R L M)

/-- The restricted differential `delta R L M m` from degree `m + 2` to degree `m + 3`, given in
Cartan form by `(φ, ω) ↦ (d_CE (m + 2) φ, x ↦ ⁅x, φ.curryLeft x⁆ + φ.curryLeft (pMap x) +
d_CE m (ω x))`. -/
def delta (m : ℕ) : CochainGeTwo R L M m →ₗ[R] CochainGeTwo R L M (m + 1) where
  toFun c :=
    { phi := TauCeti.LieModule.Cohomology.d R L M (m + 2) c.phi
      omega x := ⁅x, c.phi.curryLeft x⁆ +
        c.phi.curryLeft (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) +
        TauCeti.LieModule.Cohomology.d R L M m (c.omega x)
      omega_smul' r x := by
        simp only [map_smul, smul_lie, lie_smul, RestrictedLieAlgebra.pMap_smul,
          CochainGeTwo.omega_smul, ← smul_assoc, smul_eq_mul, ← sq, smul_add]
      omega_add' x y := by
        simp only [map_add, add_lie, lie_add, RestrictedLieAlgebra.pMap_add_charTwo (R := R),
          CochainGeTwo.omega_add]
        rw [curryLeft_d_succ_charTwo (R := R), AlternatingMap.curryLeft_add, LinearMap.add_apply,
          curryLeft_lie_charTwo (R := R), curryLeft_d_succ_charTwo (R := R)]; abel }
  map_add' _ _ := CochainGeTwo.ext (by dsimp only; simp)
    (funext fun _ ↦ by dsimp only; simp [lie_add]; abel)
  map_smul' _ _ := CochainGeTwo.ext (by dsimp only; simp)
    (funext fun _ ↦ by dsimp only; simp [lie_smul, smul_add])

variable {R L M}

@[simp] theorem delta_phi (m : ℕ) (c : CochainGeTwo R L M m) :
    (delta R L M m c).phi = TauCeti.LieModule.Cohomology.d R L M (m + 2) c.phi := by rfl

@[simp] theorem delta_omega (m : ℕ) (c : CochainGeTwo R L M m) (x : L) :
    (delta R L M m c).omega x =
      ⁅x, c.phi.curryLeft x⁆ + c.phi.curryLeft (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) +
        TauCeti.LieModule.Cohomology.d R L M m (c.omega x) := by rfl

/-- Definitional unfolding of `delta`. -/
theorem delta_def (m : ℕ) (c : CochainGeTwo R L M m) :
    delta R L M m c =
      { phi := TauCeti.LieModule.Cohomology.d R L M (m + 2) c.phi
        omega x := ⁅x, c.phi.curryLeft x⁆ +
          c.phi.curryLeft (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) +
          TauCeti.LieModule.Cohomology.d R L M m (c.omega x)
        omega_smul' := by simpa only [delta_omega] using (delta R L M m c).omega_smul'
        omega_add' := by
          simpa only [delta_phi, delta_omega] using (delta R L M m c).omega_add' } :=
  CochainGeTwo.ext rfl rfl

omit [RestrictedLieAlgebra R 2 L] [LieRingModule L M] [LieModule R L M] in
private lemma alternating_vecCons_update_charTwo {m : ℕ} (φ : L [⋀^Fin (m + 2)]→ₗ[R] M)
    (x y : L) (z : Fin (m + 1) → L) (i : Fin (m + 1)) :
    φ (Matrix.vecCons x (Function.update z i y)) =
      φ (Matrix.vecCons y (Matrix.vecCons x (i.removeNth z))) := by
  have hvec : Matrix.vecCons x (Function.update z i y) =
      i.succ.insertNth y (Matrix.vecCons x (i.removeNth z)) := by
    ext k; cases k using Fin.cases with
    | zero => simp [Fin.insertNth_apply_below (Fin.succ_pos i)]
    | succ k =>
      simp only [Matrix.cons_val_succ]
      rcases eq_or_ne k i with rfl | hki
      · simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        rw [Function.update_of_ne hki, ← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove]
        simp [Fin.removeNth_apply]
  rw [hvec, AlternatingMap.map_insertNth, neg_one_pow_zsmul_charTwo (R := R)]

/-- Explicit degree-`2` boundary formula (`m = 0`) for `delta`. -/
theorem delta_zero_apply (c : CochainGeTwo R L M 0) (x : L) (z : Fin 1 → L) :
    (delta R L M 0 c).omega x z =
      ⁅x, c.phi (Matrix.vecCons x z)⁆ + ⁅z 0, (c.omega x) ![]⁆ +
        c.phi (Matrix.vecCons (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) z) +
        c.phi (Matrix.vecCons ⁅x, z 0⁆ (Matrix.vecCons x ![])) := by
  rw [delta_omega, add_apply, add_apply, AlternatingMap.lie_apply, sub_eq_add_charTwo (R := R),
    AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_apply_apply, d_zero_apply,
    Fin.sum_univ_one, AlternatingMap.curryLeft_apply_apply,
    alternating_vecCons_update_charTwo (R := R),
    show (0 : Fin 1).removeNth z = ![] from Subsingleton.elim _ _]; abel

/-- Explicit positive-degree boundary formula (`m = k + 1`) for `delta`. -/
theorem delta_succ_apply {k : ℕ} (c : CochainGeTwo R L M (k + 1)) (x : L)
    (z : Fin (k + 2) → L) :
    (delta R L M (k + 1) c).omega x z =
      ⁅x, c.phi (Matrix.vecCons x z)⁆ +
        (∑ i : Fin (k + 2), ⁅z i, (c.omega x) (i.removeNth z)⁆) +
        c.phi (Matrix.vecCons (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) z) +
        (∑ i : Fin (k + 2),
          c.phi (Matrix.vecCons ⁅x, z i⁆ (Matrix.vecCons x (i.removeNth z)))) +
        ∑ i : Fin (k + 1), ∑ j ≥ i,
          (c.omega x) (Matrix.vecCons ⁅z i.castSucc, z j.succ⁆
            (j.removeNth (i.castSucc.removeNth z))) := by
  rw [delta_omega, add_apply, add_apply, AlternatingMap.lie_apply, sub_eq_add_charTwo (R := R),
    AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_apply_apply, d_succ_apply]
  simp_rw [neg_one_pow_zsmul_charTwo (R := R), AlternatingMap.curryLeft_apply_apply,
    alternating_vecCons_update_charTwo (R := R)]; abel

/-- Explicit five-sum formula for `(delta m c).omega x z` in every degree `m : ℕ`. -/
theorem delta_apply {m : ℕ} (c : CochainGeTwo R L M m) (x : L) (z : Fin (m + 1) → L) :
    (delta R L M m c).omega x z =
      ⁅x, c.phi (Matrix.vecCons x z)⁆ +
        (∑ i : Fin (m + 1), ⁅z i, (c.omega x) (i.removeNth z)⁆) +
        c.phi (Matrix.vecCons (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) z) +
        (∑ i : Fin (m + 1),
          c.phi (Matrix.vecCons ⁅x, z i⁆ (Matrix.vecCons x (i.removeNth z)))) +
        if h : 0 < m then
          let z' : Fin (m - 1 + 2) → L := z ∘ Fin.cast (by omega)
          ∑ i : Fin (m - 1 + 1), ∑ j ≥ i,
            (c.omega x) ((Matrix.vecCons ⁅z' i.castSucc, z' j.succ⁆
              (j.removeNth (i.castSucc.removeNth z'))) ∘ Fin.cast (by omega))
        else 0 := by
  cases m with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceDIte, add_zero, delta_zero_apply]
    rw [Fin.sum_univ_one, Fin.sum_univ_one,
      show (0 : Fin 1).removeNth z = ![] from Subsingleton.elim _ _]
  | succ k => simp only [Nat.succ_pos, ↓reduceDIte]; exact delta_succ_apply c x z

variable (R L M)

private def dOne : (L [⋀^Fin 1]→ₗ[R] M) →ₗ[R] CochainGeTwo R L M 0 where
  toFun φ :=
    { phi := TauCeti.LieModule.Cohomology.d R L M 1 φ
      omega x := AlternatingMap.constOfIsEmpty R L (Fin 0)
        (φ ![RestrictedLieAlgebra.pMap (R := R) (p := 2) x] + ⁅x, φ ![x]⁆)
      omega_smul' r x := by
        ext v
        have hlin (a : R) (u : L) : φ ![a • u] = a • φ ![u] := by
          simpa only [oneCochainEquiv_apply] using (oneCochainEquiv R L M φ).map_smul a u
        simp only [AlternatingMap.constOfIsEmpty_apply, Function.const_apply, smul_apply,
          RestrictedLieAlgebra.pMap_smul, hlin, smul_lie, lie_smul, ← smul_assoc, smul_eq_mul,
          ← sq, smul_add]
      omega_add' x y := by
        ext v; rw [Subsingleton.elim v ![]]
        have hadd (u w : L) : φ ![u + w] = φ ![u] + φ ![w] := by
          simpa only [oneCochainEquiv_apply] using (oneCochainEquiv R L M φ).map_add u w
        simp only [add_apply, AlternatingMap.constOfIsEmpty_apply, Function.const_apply,
          RestrictedLieAlgebra.pMap_add_charTwo (R := R), hadd, add_lie, lie_add]
        rw [AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_apply_apply,
          d_one_apply_pair_charTwo φ x y]; abel }
  map_add' _ _ := CochainGeTwo.ext (by dsimp only; simp)
    (funext fun _ ↦ by ext v; simp [lie_add]; abel)
  map_smul' _ _ := CochainGeTwo.ext (by dsimp only; simp)
    (funext fun _ ↦ by ext v; simp [lie_smul, smul_add])

/-- The differential `d R L M n : Cochain R L M n →ₗ[R] Cochain R L M (n + 1)` of the
characteristic-`2` restricted cohomology complex. -/
def d : (n : ℕ) → Cochain R L M n →ₗ[R] Cochain R L M (n + 1)
  | 0 => TauCeti.LieModule.Cohomology.d R L M 0
  | 1 => dOne R L M
  | m + 2 => delta R L M m

/-- Definitional unfolding of `d` in degree `0`. -/
theorem d_zero_def : d R L M 0 = TauCeti.LieModule.Cohomology.d R L M 0 := by rfl

/-- Definitional unfolding of `d` in degrees `m + 2`. -/
theorem d_add_two_def (m : ℕ) : d R L M (m + 2) = delta R L M m := by rfl

variable {R L M}

@[simp] theorem cochainOneEquiv_d_zero (c : Cochain R L M 0) :
    cochainOneEquiv R L M (d R L M 0 c) =
      TauCeti.LieModule.Cohomology.d R L M 0 (cochainZeroEquiv R L M c) := by rfl

@[simp] theorem d_zero_cochainZeroEquiv_symm (φ : L [⋀^Fin 0]→ₗ[R] M) :
    d R L M 0 ((cochainZeroEquiv R L M).symm φ) =
      (cochainOneEquiv R L M).symm (TauCeti.LieModule.Cohomology.d R L M 0 φ) := by rfl

@[simp] theorem cochainGeTwoEquiv_d_one_phi (c : Cochain R L M 1) :
    (cochainGeTwoEquiv R L M 0 (d R L M 1 c)).phi =
      TauCeti.LieModule.Cohomology.d R L M 1 (cochainOneEquiv R L M c) := by rfl

@[simp] theorem cochainGeTwoEquiv_d_one_omega (c : Cochain R L M 1) (x : L) :
    (cochainGeTwoEquiv R L M 0 (d R L M 1 c)).omega x =
      AlternatingMap.constOfIsEmpty R L (Fin 0)
        ((cochainOneEquiv R L M c) ![RestrictedLieAlgebra.pMap (R := R) (p := 2) x] +
          ⁅x, (cochainOneEquiv R L M c) ![x]⁆) := by rfl

@[simp] theorem cochainGeTwoEquiv_d_add_two (m : ℕ) (c : Cochain R L M (m + 2)) :
    cochainGeTwoEquiv R L M (m + 1) (d R L M (m + 2) c) =
      delta R L M m (cochainGeTwoEquiv R L M m c) := by rfl

@[simp] theorem d_add_two_cochainGeTwoEquiv_symm (m : ℕ) (c : CochainGeTwo R L M m) :
    d R L M (m + 2) ((cochainGeTwoEquiv R L M m).symm c) =
      (cochainGeTwoEquiv R L M (m + 1)).symm (delta R L M m c) := by rfl

variable (R L M)

/-- The characteristic-`2` restricted differential squares to zero: `d (n + 1) (d n c) = 0`. -/
@[simp]
theorem d_d [IsRestrictedLieModule R 2 L M] (n : ℕ) (c : Cochain R L M n) :
    d R L M (n + 1) (d R L M n c) = 0 := by
  rcases n with _ | _ | m
  · apply (cochainGeTwoEquiv R L M 0).injective; rw [map_zero]; apply CochainGeTwo.ext_zero
    · rw [cochainGeTwoEquiv_d_one_phi, cochainOneEquiv_d_zero, CochainGeTwo.phi_zero]
      exact TauCeti.LieModule.Cohomology.d_d 0 (cochainZeroEquiv R L M c)
    · intro x
      rw [cochainGeTwoEquiv_d_one_omega, AlternatingMap.constOfIsEmpty_apply,
        Function.const_apply, cochainOneEquiv_d_zero, CochainGeTwo.zero_omega, zero_apply]
      simp only [d_zero_apply, Matrix.cons_val_zero]
      have hp := IsRestrictedLieModule.pMap_lie (R := R) (p := 2) x
        ((cochainZeroEquiv R L M c) ![])
      rw [sq, mul_apply_eq_comp, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply] at hp
      rw [hp]; exact TauCeti.add_self_eq_zero_of_charTwo R _
  · apply (cochainGeTwoEquiv R L M 1).injective; rw [map_zero, cochainGeTwoEquiv_d_add_two]
    apply CochainGeTwo.ext
    · rw [delta_phi, cochainGeTwoEquiv_d_one_phi, CochainGeTwo.phi_zero]
      exact TauCeti.LieModule.Cohomology.d_d 1 (cochainOneEquiv R L M c)
    · funext x; ext z
      set φ : L [⋀^Fin 1]→ₗ[R] M := cochainOneEquiv R L M c; set y := z 0
      have hz : z = ![y] := funext fun i ↦ by fin_cases i; rfl
      rw [hz, CochainGeTwo.zero_omega, zero_apply, delta_zero_apply, cochainGeTwoEquiv_d_one_phi,
        cochainGeTwoEquiv_d_one_omega, AlternatingMap.constOfIsEmpty_apply, Function.const_apply,
        Matrix.cons_val_fin_one]
      have hvc (a b : L) : Matrix.vecCons a ![b] = ![a, b] := by ext i; fin_cases i <;> rfl
      have hp1 : ⁅RestrictedLieAlgebra.pMap (R := R) (p := 2) x, φ ![y]⁆ = ⁅x, ⁅x, φ ![y]⁆⁆ := by
        simpa only [sq, mul_apply_eq_comp, LieModule.toEnd_apply_apply] using
          IsRestrictedLieModule.pMap_lie (R := R) (p := 2) x (φ ![y])
      have hp2 : ⁅RestrictedLieAlgebra.pMap (R := R) (p := 2) x, y⁆ = ⁅⁅x, y⁆, x⁆ := by
        have h := RestrictedLieAlgebra.pMap_lie (R := R) (p := 2) x y
        rwa [sq, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
          ← lie_skew x ⁅x, y⁆, neg_eq_self_charTwo (R := R)] at h
      have hjac : ⁅x, ⁅y, φ ![x]⁆⁆ + ⁅y, ⁅x, φ ![x]⁆⁆ + ⁅⁅x, y⁆, φ ![x]⁆ = 0 := by
        have h := leibniz_lie x y (φ ![x])
        rw [← sub_eq_zero, sub_eq_add_charTwo (R := R)] at h; rw [← h]; abel
      have hgrp (a b c d e f g : M) : (a + b + c) + (d + e) + (a + d + f) + (g + c + f) =
          (a + a) + (c + c) + (d + d) + (f + f) + (b + e + g) := by abel
      rw [hvc, hvc, hvc, d_one_apply_pair_charTwo, d_one_apply_pair_charTwo,
        d_one_apply_pair_charTwo, lie_add, lie_add, lie_add, hp1, hp2, hgrp]
      simp only [TauCeti.add_self_eq_zero_of_charTwo R, zero_add]; exact hjac
  · apply (cochainGeTwoEquiv R L M (m + 2)).injective
    rw [map_zero, cochainGeTwoEquiv_d_add_two, cochainGeTwoEquiv_d_add_two]
    apply CochainGeTwo.ext
    · rw [delta_phi, delta_phi, CochainGeTwo.phi_zero]
      exact TauCeti.LieModule.Cohomology.d_d (m + 2) (cochainGeTwoEquiv R L M m c).phi
    · funext x; rw [CochainGeTwo.zero_omega]
      simp only [delta_omega, delta_phi, curryLeft_d_succ_charTwo (R := R), lie_add, lie_d,
        map_add, TauCeti.LieModule.Cohomology.d_d, add_zero]
      rw [lie_pMap_alternatingMap, show ∀ a b d : L [⋀^Fin (m + 1 + 1)]→ₗ[R] M,
          (a + b) + (a + d) + (b + d) = (a + a) + (b + b) + (d + d) from fun _ _ _ ↦ by abel]
      simp only [TauCeti.add_self_eq_zero_of_charTwo R]

/-- Composition of consecutive restricted differentials vanishes: `d (n + 1) ∘ₗ d n = 0`. -/
theorem d_comp_d [IsRestrictedLieModule R 2 L M] (n : ℕ) :
    d R L M (n + 1) ∘ₗ d R L M n = 0 := LinearMap.ext (d_d R L M n)

end Differential

/-! ### The Restricted Cochain Complex, Cocycles, Coboundaries, and Cohomology -/

section Complex

variable (R : Type u) (L : Type v) (M : Type w)
  [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The `R`-submodule of restricted `n`-cocycles `LinearMap.ker (d R L M n)`. -/
noncomputable def cocycle (n : ℕ) : Submodule R (Cochain R L M n) := LinearMap.ker (d R L M n)

/-- Definitional unfolding of `cocycle`. -/
theorem cocycle_def (n : ℕ) : cocycle R L M n = LinearMap.ker (d R L M n) := by rfl

variable {R L M} in
@[simp] theorem mem_cocycle_iff {n : ℕ} (c : Cochain R L M n) :
    c ∈ cocycle R L M n ↔ d R L M n c = 0 := LinearMap.mem_ker

variable {R L M} in
private lemma delta_zero_omega_pair (g : CochainGeTwo R L M 0) (x y : L) :
    (delta R L M 0 g).omega y ![x] =
      g.phi ![x, RestrictedLieAlgebra.pMap (R := R) (p := 2) y] +
        g.phi ![⁅x, y⁆, y] + ⁅x, g.omega y ![]⁆ + ⁅y, g.phi ![x, y]⁆ := by
  rw [delta_zero_apply]; simp only [Matrix.cons_val_fin_one]
  have hc (a b : L) : Matrix.vecCons a ![b] = ![a, b] := by ext i; fin_cases i <;> rfl
  have h1 := alternating_swap_charTwo g.phi x (RestrictedLieAlgebra.pMap (R := R) (p := 2) y)
  have h2 := alternating_swap_charTwo g.phi x y
  have h3 : ⁅y, x⁆ = ⁅x, y⁆ := by rw [← lie_skew, neg_eq_self_charTwo (R := R)]
  rw [hc, hc, show Matrix.vecCons ⁅y, x⁆ (Matrix.vecCons y ![]) = ![⁅y, x⁆, y] from
    funext fun i ↦ by fin_cases i <;> rfl, h1, h2, h3]; abel

variable {R L M} in
/-- Explicit characterization of restricted `2`-cocycles in characteristic `2`. -/
theorem cocycle_two_iff (c : Cochain R L M 2) :
    c ∈ cocycle R L M 2 ↔
      TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0 ∧
        ∀ x y : L,
          (cochainGeTwoEquiv R L M 0 c).phi
              ![x, RestrictedLieAlgebra.pMap (R := R) (p := 2) y] +
            (cochainGeTwoEquiv R L M 0 c).phi ![⁅x, y⁆, y] +
            ⁅x, (cochainGeTwoEquiv R L M 0 c).omega y ![]⁆ +
            ⁅y, (cochainGeTwoEquiv R L M 0 c).phi ![x, y]⁆ = 0 := by
  let g : CochainGeTwo R L M 0 := cochainGeTwoEquiv R L M 0 c
  rw [mem_cocycle_iff, show d R L M 2 c = (cochainGeTwoEquiv R L M 1).symm (delta R L M 0 g) by
    rfl, LinearEquiv.map_eq_zero_iff, CochainGeTwo.ext_iff]
  simp only [CochainGeTwo.phi_zero, delta_phi]
  refine and_congr Iff.rfl ⟨fun h x y ↦ ?_, fun h ↦ funext fun y ↦ ?_⟩
  · have hy := DFunLike.congr_fun (congrFun h y) ![x]
    rwa [CochainGeTwo.zero_omega, zero_apply, delta_zero_omega_pair] at hy
  · ext z; rw [CochainGeTwo.zero_omega, zero_apply,
      show z = ![z 0] from funext fun i ↦ by fin_cases i; rfl, delta_zero_omega_pair]
    exact h (z 0) y

variable [IsRestrictedLieModule R 2 L M]

/-- The characteristic-`2` restricted Lie algebra cochain complex of `L` with coefficients in `M`
in `CochainComplex (ModuleCat R) ℕ`. -/
@[expose] noncomputable def cochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (Cochain R L M n))
    (fun n ↦ ModuleCat.ofHom (d R L M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero]

/-- Definitional unfolding of `cochainComplex`. -/
theorem cochainComplex_def :
    cochainComplex R L M = CochainComplex.of (fun n ↦ ModuleCat.of R (Cochain R L M n))
      (fun n ↦ ModuleCat.ofHom (d R L M n)) fun n ↦ by
        rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero] := by rfl

@[simp] theorem cochainComplex_X (n : ℕ) :
    (cochainComplex R L M).X n = ModuleCat.of R (Cochain R L M n) := by rfl

@[simp] theorem cochainComplex_d_succ (n : ℕ) :
    (cochainComplex R L M).d n (n + 1) = ModuleCat.ofHom (d R L M n) := by simp [cochainComplex]

/-- The differential `d R L M n` restricted in codomain to `cocycle R L M (n + 1)`. -/
noncomputable def dCocycle (n : ℕ) : Cochain R L M n →ₗ[R] cocycle R L M (n + 1) :=
  (d R L M n).codRestrict (cocycle R L M (n + 1)) fun c ↦ by rw [mem_cocycle_iff, d_d]

/-- Definitional unfolding of `dCocycle`. -/
theorem dCocycle_def (n : ℕ) :
    dCocycle R L M n = (d R L M n).codRestrict (cocycle R L M (n + 1)) fun c ↦ by
      rw [mem_cocycle_iff, d_d] := by rfl

@[simp] theorem coe_dCocycle {n : ℕ} (c : Cochain R L M n) :
    (dCocycle R L M n c : Cochain R L M (n + 1)) = d R L M n c := by rfl

/-- The `R`-submodule of restricted `n`-coboundaries inside `cocycle R L M n`. -/
noncomputable def coboundary : (n : ℕ) → Submodule R (cocycle R L M n)
  | 0 => ⊥
  | k + 1 => LinearMap.range (dCocycle R L M k)

/-- Definitional unfolding of `coboundary` in degree `0`. -/
theorem coboundary_zero_def : coboundary R L M 0 = ⊥ := by rfl

/-- Definitional unfolding of `coboundary` in degree `k + 1`. -/
theorem coboundary_succ_def (k : ℕ) :
    coboundary R L M (k + 1) = LinearMap.range (dCocycle R L M k) := by rfl

variable {R L M} in
@[simp] theorem mem_coboundary_zero_iff {c : cocycle R L M 0} :
    c ∈ coboundary R L M 0 ↔ c = 0 := Submodule.mem_bot R

variable {R L M} in
@[simp] theorem mem_coboundary_succ_iff {k : ℕ} {c : cocycle R L M (k + 1)} :
    c ∈ coboundary R L M (k + 1) ↔ ∃ b : Cochain R L M k, d R L M k b = c.1 := by
  simp only [coboundary, LinearMap.mem_range, Subtype.ext_iff, coe_dCocycle]

/-- The degree-`n` characteristic-`2` restricted Lie cohomology
`cocycle R L M n ⧸ coboundary R L M n`. -/
abbrev cohomology (n : ℕ) := cocycle R L M n ⧸ coboundary R L M n

/-- Canonical quotient map from restricted `n`-cocycles to `cohomology R L M n`. -/
noncomputable def cohomologyMk (n : ℕ) : cocycle R L M n →ₗ[R] cohomology R L M n :=
  (coboundary R L M n).mkQ

/-- Definitional unfolding of `cohomologyMk`. -/
theorem cohomologyMk_def (n : ℕ) : cohomologyMk R L M n = (coboundary R L M n).mkQ := by rfl

/-- Every cohomology class is represented by a restricted cocycle. -/
theorem cohomologyMk_surjective (n : ℕ) : Function.Surjective (cohomologyMk R L M n) :=
  (coboundary R L M n).mkQ_surjective

variable {R L M} in
/-- A restricted `n`-cocycle vanishes in `cohomology R L M n` iff it is a coboundary. -/
@[simp] theorem cohomologyMk_eq_zero_iff {n : ℕ} (c : cocycle R L M n) :
    cohomologyMk R L M n c = 0 ↔ c ∈ coboundary R L M n :=
  Submodule.Quotient.mk_eq_zero _

variable {R L M} in
/-- A restricted `0`-cocycle vanishes in `cohomology R L M 0` iff it is zero. -/
theorem cohomologyMk_zero_eq_zero_iff (c : cocycle R L M 0) :
    cohomologyMk R L M 0 c = 0 ↔ c = 0 :=
  (cohomologyMk_eq_zero_iff c).trans mem_coboundary_zero_iff

variable {R L M} in
/-- A restricted `(k + 1)`-cocycle vanishes in `cohomology R L M (k + 1)` iff it is `d k b`. -/
theorem cohomologyMk_succ_eq_zero_iff {k : ℕ} (c : cocycle R L M (k + 1)) :
    cohomologyMk R L M (k + 1) c = 0 ↔ ∃ b : Cochain R L M k, d R L M k b = c.1 :=
  (cohomologyMk_eq_zero_iff c).trans mem_coboundary_succ_iff

/-- Every `(k + 1)`-coboundary vanishes in `cohomology R L M (k + 1)`. -/
@[simp] theorem cohomologyMk_d (k : ℕ) (b : Cochain R L M k) :
    cohomologyMk R L M (k + 1) (dCocycle R L M k b) = 0 :=
  (cohomologyMk_eq_zero_iff _).mpr (by rw [mem_coboundary_succ_iff]; exact ⟨b, rfl⟩)

variable {R L M} in
/-- Extensionality for `R`-linear maps out of `cohomology R L M n`. -/
theorem cohomology_hom_ext {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    {g₁ g₂ : cohomology R L M n →ₗ[R] N}
    (h : ∀ c : cocycle R L M n, g₁ (cohomologyMk R L M n c) = g₂ (cohomologyMk R L M n c)) :
    g₁ = g₂ :=
  LinearMap.ext fun q ↦ let ⟨c, hc⟩ := cohomologyMk_surjective R L M n q; hc ▸ h c

/-- Universal descent of an `R`-linear map on `cocycle R L M n` vanishing on `coboundary`. -/
noncomputable def cohomologyLift {N : Type*} [AddCommGroup N] [Module R N] (n : ℕ)
    (f : cocycle R L M n →ₗ[R] N) (hf : ∀ c ∈ coboundary R L M n, f c = 0) :
    cohomology R L M n →ₗ[R] N :=
  (coboundary R L M n).liftQ f fun c hc ↦ LinearMap.mem_ker.mpr (hf c hc)

@[simp] theorem cohomologyLift_mk {N : Type*} [AddCommGroup N] [Module R N] (n : ℕ)
    (f : cocycle R L M n →ₗ[R] N) (hf : ∀ c ∈ coboundary R L M n, f c = 0)
    (c : cocycle R L M n) : cohomologyLift R L M n f hf (cohomologyMk R L M n c) = f c := by rfl

section HomologyIso
open CategoryTheory
private noncomputable def ambientCoboundary (n : ℕ) : Submodule R (Cochain R L M n) :=
  (coboundary R L M n).map (cocycle R L M n).subtype

private lemma ambientCoboundary_succ (k : ℕ) :
    ambientCoboundary R L M (k + 1) = LinearMap.range (d R L M k) := by
  ext z; simp only [ambientCoboundary, Submodule.mem_map, Submodule.coe_subtype,
    mem_coboundary_succ_iff, LinearMap.mem_range]
  exact ⟨fun ⟨_, ⟨b, hb⟩, hc⟩ ↦ ⟨b, hc ▸ hb⟩, fun ⟨b, hb⟩ ↦ ⟨dCocycle R L M k b, ⟨b, rfl⟩, hb⟩⟩

private noncomputable def cochainComplexXIso (n : ℕ) :
    (cochainComplex R L M).X n ≅ ModuleCat.of R (Cochain R L M n) := Iso.refl _

private lemma complex_d_delta (i : ℕ) :
    (cochainComplex R L M).d i (i + 1) ≫ (cochainComplexXIso R L M (i + 1)).hom =
      (cochainComplexXIso R L M i).hom ≫ ModuleCat.ofHom (d R L M i) := by
  simp [cochainComplex, cochainComplexXIso]

private lemma complex_d_inv_eq_zero_iff (k : ℕ) (z : Cochain R L M k) :
    z ∈ cocycle R L M k ↔
      (cochainComplex R L M).d k (k + 1) ((cochainComplexXIso R L M k).inv z) = 0 :=
  (mem_cocycle_iff z).trans
    ((cochainComplex R L M).moduleCat_d_inv_eq_zero_iff (d R L M) (complex_d_delta R L M) z).symm

private noncomputable def cohomologyClassMap (n : ℕ) :
    cocycle R L M n →ₗ[R] (cochainComplex R L M).homology n :=
  (cochainComplex R L M).moduleCatCohomologyClassOfIso (Cochain R L M) (cocycle R L M)
    (cochainComplexXIso R L M) (complex_d_inv_eq_zero_iff R L M) n

private lemma cohomologyClassMap_eq_zero_iff (n : ℕ) (c : cocycle R L M n) :
    cohomologyClassMap R L M n c = 0 ↔ c ∈ coboundary R L M n := by
  refine ((cochainComplex R L M).moduleCatCohomologyClassOfIso_eq_zero_iff (Cochain R L M)
    (cocycle R L M) (ambientCoboundary R L M) (cochainComplexXIso R L M)
    (complex_d_inv_eq_zero_iff R L M) ((cochainComplex R L M).moduleCat_mem_iff_exists_d_eq_inv
      (ambientCoboundary R L M) (d R L M) (complex_d_delta R L M)
      (by simp [ambientCoboundary, coboundary_zero_def])
      (ambientCoboundary_succ R L M)) n c).trans ?_
  simp only [ambientCoboundary, Submodule.mem_map, Submodule.coe_subtype, Subtype.coe_inj,
    exists_eq_right]

private noncomputable def cohomologyLinearEquiv (n : ℕ) :
    cohomology R L M n ≃ₗ[R] (cochainComplex R L M).homology n :=
  LinearEquiv.ofBijective (cohomologyLift R L M n (cohomologyClassMap R L M n)
      fun c hc ↦ (cohomologyClassMap_eq_zero_iff R L M n c).mpr hc)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨c, rfl⟩ := cohomologyMk_surjective R L M n q
        exact (cohomologyMk_eq_zero_iff c).mpr ((cohomologyClassMap_eq_zero_iff R L M n c).mp hq),
     fun q ↦ by
       obtain ⟨c, rfl⟩ := (cochainComplex R L M).moduleCatCohomologyClassOfIso_surjective
         (Cochain R L M) (cocycle R L M) (cochainComplexXIso R L M)
         (complex_d_inv_eq_zero_iff R L M) n q
       exact ⟨cohomologyMk R L M n c, rfl⟩⟩

/-- Canonical isomorphism between `cohomology R L M n` and `(cochainComplex R L M).homology n`. -/
noncomputable def cohomologyIsoHomology (n : ℕ) :
    ModuleCat.of R (cohomology R L M n) ≅ (cochainComplex R L M).homology n :=
  (cohomologyLinearEquiv R L M n).toModuleIso

/-- Compatibility of `cohomologyIsoHomology` with `cohomologyMk` and `homologyπ`. -/
theorem cohomologyIsoHomology_hom_mk (n : ℕ) (c : cocycle R L M n)
    (z : (cochainComplex R L M).cycles n) (hz : (cochainComplex R L M).iCycles n z = c.1) :
    (cohomologyIsoHomology R L M n).hom (cohomologyMk R L M n c) =
      (cochainComplex R L M).homologyπ n z := by
  rw [cohomologyIsoHomology, LinearEquiv.toModuleIso_hom, ModuleCat.ofHom_apply,
    LinearEquiv.coe_coe]
  exact (cochainComplex R L M).moduleCatCohomologyClassOfIso_eq_homologyπ (Cochain R L M)
    (cocycle R L M) (cochainComplexXIso R L M) (complex_d_inv_eq_zero_iff R L M) c z hz
end HomologyIso

variable {R L M}

/-- Explicit characterization of restricted `2`-coboundaries in characteristic `2`. -/
theorem mem_coboundary_two_iff (c : cocycle R L M 2) :
    c ∈ coboundary R L M 2 ↔
      ∃ f : L →ₗ[R] M,
        (∀ x y : L,
          (cochainGeTwoEquiv R L M 0 c.1).phi ![x, y] = ⁅x, f y⁆ + ⁅y, f x⁆ + f ⁅x, y⁆) ∧
        ∀ x : L,
          (cochainGeTwoEquiv R L M 0 c.1).omega x ![] =
            f (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) + ⁅x, f x⁆ := by
  rw [mem_coboundary_succ_iff]; constructor
  · rintro ⟨b, hb⟩
    refine ⟨oneCochainEquiv R L M (cochainOneEquiv R L M b), fun x y ↦ ?_, fun x ↦ ?_⟩
    · have hphi := congrArg (fun g : CochainGeTwo R L M 0 ↦ g.phi ![x, y])
        (congrArg (cochainGeTwoEquiv R L M 0) hb)
      simpa only [← hphi, cochainGeTwoEquiv_d_one_phi, oneCochainEquiv_apply] using
        d_one_apply_pair_charTwo (cochainOneEquiv R L M b) x y
    · have homega := congrArg (fun g : CochainGeTwo R L M 0 ↦ g.omega x ![])
        (congrArg (cochainGeTwoEquiv R L M 0) hb)
      simpa only [cochainGeTwoEquiv_d_one_omega, AlternatingMap.constOfIsEmpty_apply,
        Function.const_apply, oneCochainEquiv_apply] using homega.symm
  · rintro ⟨f, hphi, homega⟩
    refine ⟨(cochainOneEquiv R L M).symm ((oneCochainEquiv R L M).symm f), ?_⟩
    apply (cochainGeTwoEquiv R L M 0).injective; apply CochainGeTwo.ext_zero
    · ext v; have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hv, cochainGeTwoEquiv_d_one_phi, LinearEquiv.apply_symm_apply, hphi (v 0) (v 1),
        d_one_apply_pair_charTwo]; simp [oneCochainEquiv_symm_apply]
    · intro x; simp [oneCochainEquiv_symm_apply, homega x]

end Complex

/-! ### Degree-One Cohomology and Restricted Derivations -/

section RestrictedDerivations

variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- In characteristic `2`, a Lie derivation `D : LieDerivation R L M` is **restricted** if
`D (pMap x) = ⁅x, D x⁆` for all `x : L`. -/
def IsRestrictedDerivation (D : LieDerivation R L M) : Prop :=
  ∀ x : L, D (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) = ⁅x, D x⁆

/-- Definitional unfolding of `IsRestrictedDerivation`. -/
theorem isRestrictedDerivation_def (D : LieDerivation R L M) :
    IsRestrictedDerivation D ↔
      ∀ x : L, D (RestrictedLieAlgebra.pMap (R := R) (p := 2) x) = ⁅x, D x⁆ := Iff.rfl

/-- Every inner derivation `LieDerivation.inner R L M m` into a restricted module is
restricted. -/
theorem isRestrictedDerivation_inner [IsRestrictedLieModule R 2 L M] (m : M) :
    IsRestrictedDerivation (LieDerivation.inner R L M m) := fun x ↦ by
  simp only [LieDerivation.inner_apply_apply]
  have hp := IsRestrictedLieModule.pMap_lie (R := R) (p := 2) x m
  rwa [sq, mul_apply_eq_comp, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply] at hp

/-- Restricted `1`-cocycles with coefficients in `M` coincide with restricted derivations. -/
theorem mem_cocycle_one_iff (c : Cochain R L M 1) :
    c ∈ cocycle R L M 1 ↔
      ∃ D : LieDerivation R L M, IsRestrictedDerivation D ∧
        (D : L →ₗ[R] M) = oneCochainEquiv R L M (cochainOneEquiv R L M c) := by
  let f : L →ₗ[R] M := oneCochainEquiv R L M (cochainOneEquiv R L M c)
  rw [mem_cocycle_iff, ← (cochainGeTwoEquiv R L M 0).map_eq_zero_iff]; constructor
  · intro h0
    have hphi : TauCeti.LieModule.Cohomology.d R L M 1 (cochainOneEquiv R L M c) = 0 := by
      simpa only [cochainGeTwoEquiv_d_one_phi, CochainGeTwo.phi_zero] using
        congrArg CochainGeTwo.phi h0
    have hleib : ∀ x y : L, f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆ := fun x y ↦ by
      have hd : ⁅x, f y⁆ + ⁅y, f x⁆ + f ⁅x, y⁆ = 0 := by
        have h := (d_one_apply_pair_charTwo (cochainOneEquiv R L M c) x y).symm
        rwa [hphi, zero_apply, ← oneCochainEquiv_apply, ← oneCochainEquiv_apply,
          ← oneCochainEquiv_apply] at h
      rw [← sub_eq_add_charTwo (R := R), ← sub_eq_add_charTwo (R := R), sub_eq_zero] at hd
      exact hd.symm
    refine ⟨{ toLinearMap := f, leibniz' := hleib }, fun x ↦ ?_, rfl⟩
    have hom := congrArg (fun g : CochainGeTwo R L M 0 ↦ g.omega x ![]) h0
    simp only [cochainGeTwoEquiv_d_one_omega, AlternatingMap.constOfIsEmpty_apply,
      Function.const_apply, CochainGeTwo.zero_omega, zero_apply, ← oneCochainEquiv_apply] at hom
    exact (TauCeti.add_eq_zero_iff_eq_of_charTwo R).mp hom
  · rintro ⟨D, hrest, hD⟩
    have hfD (u : L) : (cochainOneEquiv R L M c) ![u] = D u :=
      (oneCochainEquiv_apply _ u).symm.trans (congrArg (fun g : L →ₗ[R] M ↦ g u) hD.symm)
    apply CochainGeTwo.ext_zero
    · ext v; have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hv, cochainGeTwoEquiv_d_one_phi, d_one_apply_pair_charTwo, CochainGeTwo.phi_zero,
        zero_apply, hfD, hfD, hfD, LieDerivation.apply_lie_eq_sub, sub_eq_add_charTwo (R := R)]
      exact TauCeti.add_self_eq_zero_of_charTwo R _
    · intro x
      rw [cochainGeTwoEquiv_d_one_omega, AlternatingMap.constOfIsEmpty_apply,
        Function.const_apply, CochainGeTwo.zero_omega, zero_apply, hfD, hfD, hrest x]
      exact TauCeti.add_self_eq_zero_of_charTwo R _

/-- Restricted `1`-cocycles with adjoint coefficients coincide with restricted derivations. -/
theorem mem_cocycle_one_self_iff (c : Cochain R L L 1) :
    c ∈ cocycle R L L 1 ↔
      ∃ D : LieDerivation R L L, IsRestrictedDerivation D ∧
        (D : L →ₗ[R] L) = oneCochainEquiv R L L (cochainOneEquiv R L L c) :=
  mem_cocycle_one_iff c

/-- Restricted `1`-coboundaries with coefficients in `M` are inner derivations `x ↦ ⁅x, m⁆`. -/
theorem mem_coboundary_one_iff [IsRestrictedLieModule R 2 L M] (c : cocycle R L M 1) :
    c ∈ coboundary R L M 1 ↔
      ∃ m : M, oneCochainEquiv R L M (cochainOneEquiv R L M c.1) =
        (LieDerivation.inner R L M m : L →ₗ[R] M) := by
  rw [mem_coboundary_succ_iff]; constructor
  · rintro ⟨b, hb⟩; refine ⟨(cochainZeroEquiv R L M b) ![], ?_⟩; ext x
    have hx := DFunLike.congr_fun (congrArg (cochainOneEquiv R L M) hb) ![x]
    rw [cochainOneEquiv_d_zero, d_zero_apply] at hx; simpa [oneCochainEquiv_apply] using hx.symm
  · rintro ⟨m, hm⟩
    refine ⟨(cochainZeroEquiv R L M).symm (AlternatingMap.constOfIsEmpty R L (Fin 0) m), ?_⟩
    apply (cochainOneEquiv R L M).injective; apply (oneCochainEquiv R L M).injective
    rw [cochainOneEquiv_d_zero, LinearEquiv.apply_symm_apply, hm]
    ext x; simp [oneCochainEquiv_apply, d_zero_apply]

/-- Restricted `1`-coboundaries with adjoint coefficients are inner derivations `L → L`. -/
theorem mem_coboundary_one_self_iff (c : cocycle R L L 1) :
    c ∈ coboundary R L L 1 ↔
      ∃ y : L, oneCochainEquiv R L L (cochainOneEquiv R L L c.1) =
        (LieDerivation.inner R L L y : L →ₗ[R] L) :=
  mem_coboundary_one_iff c

end RestrictedDerivations

/-! ### Degree-Two Cohomology and Restricted Central Extensions -/

section CentralExtensions

variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Convert a restricted `2`-cochain `c` whose alternating `2`-form `φ` is a Chevalley--Eilenberg
`2`-cocycle (`d_CE 2 φ = 0`) into a Mathlib `LieModule.Cohomology.twoCocycle R L M`. -/
@[expose] def toClassicalTwoCocycle (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0) :
    _root_.LieModule.Cohomology.twoCocycle R L M :=
  ⟨twoCochainEquiv R L M (cochainGeTwoEquiv R L M 0 c).phi, by
    rw [_root_.LieModule.Cohomology.mem_twoCocycle_iff]; ext x y z
    rw [d₂₃_twoCochainEquiv, hφ, zero_apply]; rfl⟩

/-- Definitional unfolding of `toClassicalTwoCocycle`. -/
theorem toClassicalTwoCocycle_def (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0) :
    (toClassicalTwoCocycle c hφ : _root_.LieModule.Cohomology.twoCochain R L M) =
      twoCochainEquiv R L M (cochainGeTwoEquiv R L M 0 c).phi := by rfl

@[simp] theorem toClassicalTwoCocycle_apply (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0)
    (x y : L) :
    (toClassicalTwoCocycle c hφ : _root_.LieModule.Cohomology.twoCochain R L M) x y =
      (cochainGeTwoEquiv R L M 0 c).phi ![x, y] :=
  twoCochainEquiv_apply _ x y

variable [CharP R 2] [RestrictedLieAlgebra R 2 L]

private def centralExtensionPMap (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0) :
    LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ) →
      LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ) := fun v ↦
  let p := (LieAlgebra.ofProd (toClassicalTwoCocycle c hφ)).symm v
  LieAlgebra.ofProd (toClassicalTwoCocycle c hφ)
    (RestrictedLieAlgebra.pMap (R := R) (p := 2) p.1, (cochainGeTwoEquiv R L M 0 c).omega p.1 ![])

private lemma centralExtensionPMap_smul (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0) (r : R)
    (v : LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ)) :
    centralExtensionPMap c hφ (r • v) = r ^ 2 • centralExtensionPMap c hφ v := by
  apply (LieAlgebra.ofProd (toClassicalTwoCocycle c hφ)).symm.injective
  simp [centralExtensionPMap, RestrictedLieAlgebra.pMap_smul]

variable [LieModule.IsTrivial L M]

private lemma centralExtensionPMap_add (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0)
    (u v : LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ)) :
    centralExtensionPMap c hφ (u + v) =
      centralExtensionPMap c hφ u + centralExtensionPMap c hφ v +
        LieAlgebra.jacobsonSum (LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ)) 2 u v := by
  have h2 : ∀ z : LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ), 2 • z = 0 := fun z ↦ by
    rw [two_nsmul, ← two_smul R, CharTwo.two_eq_zero, zero_smul]
  rw [LieAlgebra.jacobsonSum_two_eq_lie h2, LieAlgebra.bracket_ofTwoCocycle]
  apply (LieAlgebra.ofProd (toClassicalTwoCocycle c hφ)).symm.injective
  simp [centralExtensionPMap, RestrictedLieAlgebra.pMap_add_charTwo (R := R), trivial_lie_zero,
    toClassicalTwoCocycle_apply]

/-- Characterization of restricted `2`-cocycles via central extensions: given a `2`-cochain
`c = (φ, ω)` with `d_CE 2 φ = 0`, the `2`-map `(x, m) ↦ (pMap x, ω x ![])` defines a
`RestrictedLieAlgebra R 2` structure on `LieAlgebra.ofTwoCocycle` iff `c ∈ cocycle R L M 2`. -/
theorem isRestricted_centralExtension_iff (c : Cochain R L M 2)
    (hφ : TauCeti.LieModule.Cohomology.d R L M 2 (cochainGeTwoEquiv R L M 0 c).phi = 0) :
    c ∈ cocycle R L M 2 ↔
      ∃ inst : RestrictedLieAlgebra R 2 (LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ)),
        ∀ (x : L) (m : M),
          @RestrictedLieAlgebra.pMap R 2 (LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ))
              _ _ _ _ _ inst (LieAlgebra.ofProd (toClassicalTwoCocycle c hφ) (x, m)) =
            LieAlgebra.ofProd (toClassicalTwoCocycle c hφ)
              (RestrictedLieAlgebra.pMap (R := R) (p := 2) x,
                (cochainGeTwoEquiv R L M 0 c).omega x ![]) := by
  let c₂ := toClassicalTwoCocycle c hφ
  let E := LieAlgebra.ofTwoCocycle c₂; let g := cochainGeTwoEquiv R L M 0 c
  constructor
  · intro hc; have hcond := (cocycle_two_iff c).mp hc
    have hlie : ∀ u v : E, ⁅u, centralExtensionPMap c hφ v⁆ = (fun z ↦ ⁅z, v⁆)^[2] u := by
      intro u v
      set u₁ := ((LieAlgebra.ofProd c₂).symm u).1; set v₁ := ((LieAlgebra.ofProd c₂).symm v).1
      rw [Function.iterate_succ_apply', Function.iterate_one, LieAlgebra.bracket_ofTwoCocycle,
        LieAlgebra.bracket_ofTwoCocycle, LieAlgebra.bracket_ofTwoCocycle]
      apply (LieAlgebra.ofProd c₂).symm.injective
      simp only [centralExtensionPMap, Equiv.symm_apply_apply, trivial_lie_zero, sub_zero,
        add_zero, Prod.mk.injEq]
      refine ⟨RestrictedLieAlgebra.lie_pMap u₁ v₁, ?_⟩
      have hxy := hcond.2 u₁ v₁; simp only [trivial_lie_zero, add_zero] at hxy
      rw [← toClassicalTwoCocycle_apply c hφ u₁ (RestrictedLieAlgebra.pMap (R := R) (p := 2) v₁),
        ← toClassicalTwoCocycle_apply c hφ ⁅u₁, v₁⁆ v₁] at hxy
      exact (TauCeti.add_eq_zero_iff_eq_of_charTwo R).mp hxy
    exact ⟨{ pMap := centralExtensionPMap c hφ, pMap_smul' := centralExtensionPMap_smul c hφ
             lie_pMap' := hlie, pMap_add' := centralExtensionPMap_add c hφ }, fun _ _ ↦ rfl⟩
  · rintro ⟨inst, hinst⟩; rw [cocycle_two_iff]; refine ⟨hφ, fun x y ↦ ?_⟩
    have hlie := @RestrictedLieAlgebra.lie_pMap R 2 E _ _ _ _ _ inst
      (LieAlgebra.ofProd c₂ (x, 0)) (LieAlgebra.ofProd c₂ (y, 0))
    rw [hinst y 0, Function.iterate_succ_apply', Function.iterate_one,
      LieAlgebra.bracket_ofTwoCocycle, LieAlgebra.bracket_ofTwoCocycle,
      LieAlgebra.bracket_ofTwoCocycle] at hlie
    have hsnd := congrArg Prod.snd ((LieAlgebra.ofProd c₂).injective hlie)
    simp only [Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero] at hsnd
    have hxy : (c₂ : _root_.LieModule.Cohomology.twoCochain R L M) x
        (RestrictedLieAlgebra.pMap (R := R) (p := 2) y) =
      (c₂ : _root_.LieModule.Cohomology.twoCochain R L M) ⁅x, y⁆ y := hsnd
    rw [toClassicalTwoCocycle_apply, toClassicalTwoCocycle_apply] at hxy
    simp only [trivial_lie_zero, add_zero]; rw [hxy]
    exact TauCeti.add_self_eq_zero_of_charTwo R _

/-- The restricted central extension `LieAlgebra.ofTwoCocycle` attached to a restricted
`2`-cocycle `c : cocycle R L M 2` when `[LieModule.IsTrivial L M]`. -/
@[expose] def CentralExtension (c : cocycle R L M 2) : Type (max v w) :=
  LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c.1 ((cocycle_two_iff c.1).mp c.2).1)

namespace CentralExtension
variable (c : cocycle R L M 2)
noncomputable instance instAddCommGroup : AddCommGroup (CentralExtension c) :=
  inferInstanceAs (AddCommGroup (LieAlgebra.ofTwoCocycle _))

noncomputable instance instModule : Module R (CentralExtension c) :=
  inferInstanceAs (Module R (LieAlgebra.ofTwoCocycle _))

noncomputable instance instLieRing : LieRing (CentralExtension c) :=
  inferInstanceAs (LieRing (LieAlgebra.ofTwoCocycle _))

noncomputable instance instLieAlgebra : LieAlgebra R (CentralExtension c) :=
  inferInstanceAs (LieAlgebra R (LieAlgebra.ofTwoCocycle _))

/-- Canonical `RestrictedLieAlgebra R 2` structure on `CentralExtension c`. -/
noncomputable instance instRestrictedLieAlgebra : RestrictedLieAlgebra R 2 (CentralExtension c) :=
  Classical.choose
    ((isRestricted_centralExtension_iff c.1 ((cocycle_two_iff c.1).mp c.2).1).mp c.2)

/-- Product-coordinate equivalence `L × M ≃ CentralExtension c`. -/
def ofProd : (L × M) ≃ CentralExtension c :=
  LieAlgebra.ofProd (toClassicalTwoCocycle c.1 ((cocycle_two_iff c.1).mp c.2).1)

@[simp] theorem pMap_ofProd (x : L) (m : M) :
    RestrictedLieAlgebra.pMap (R := R) (p := 2) (ofProd c (x, m)) =
      ofProd c (RestrictedLieAlgebra.pMap (R := R) (p := 2) x,
        (cochainGeTwoEquiv R L M 0 c.1).omega x ![]) :=
  Classical.choose_spec
    ((isRestricted_centralExtension_iff c.1 ((cocycle_two_iff c.1).mp c.2).1).mp c.2) x m

/-- Canonical projection `CentralExtension c → L` as a restricted Lie homomorphism. -/
def proj : RestrictedLieHom R 2 (CentralExtension c) L where
  toLieHom := LieAlgebra.ofTwoCocycle.proj _
  map_pMap' v := by
    obtain ⟨⟨x, m⟩, rfl⟩ := (ofProd c).surjective v; rw [pMap_ofProd]
    have hp (a : L) (b : M) : LieAlgebra.ofTwoCocycle.proj _ (ofProd c (a, b)) = a :=
      LieAlgebra.ofTwoCocycle.proj_apply _ _
    exact (hp _ _).trans (congrArg _ (hp x m).symm)

@[simp] theorem proj_ofProd (x : L) (m : M) : proj c (ofProd c (x, m)) = x :=
  LieAlgebra.ofTwoCocycle.proj_apply _ _

/-- The projection `CentralExtension.proj c` is a central extension. -/
theorem isCentralExtension : (proj c : CentralExtension c →ₗ⁅R⁆ L).IsCentralExtension :=
  LieHom.isCentralExtension_ofTwoCocycle_proj _
end CentralExtension

/-- Specialization of `CentralExtension` to scalar coefficients `TrivialLieModule R L R`. -/
abbrev scalarCentralExtension (c : cocycle R L (TrivialLieModule R L R) 2) := CentralExtension c

namespace scalarCentralExtension
variable (c : cocycle R L (TrivialLieModule R L R) 2)
/-- The central element `K = (0, 1)` of `scalarCentralExtension c`. -/
def centralElement : scalarCentralExtension c := LieAlgebra.ofTwoCocycle.centralElement _

@[simp] theorem pMap_centralElement :
    RestrictedLieAlgebra.pMap (R := R) (p := 2) (centralElement c) = 0 := by
  have hce : centralElement c =
      CentralExtension.ofProd c (0, (TrivialLieModule.equiv R L R).symm 1) :=
    (LieAlgebra.ofProd _).symm.injective (LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement _)
  rw [hce, CentralExtension.pMap_ofProd, RestrictedLieAlgebra.pMap_zero, CochainGeTwo.omega_zero,
    zero_apply]; exact LieAlgebra.of_zero _

theorem centralElement_mem_center :
    centralElement c ∈ LieAlgebra.center R (scalarCentralExtension c) :=
  LieAlgebra.ofTwoCocycle.centralElement_mem_center _

theorem centralElement_ne_zero [Nontrivial R] : centralElement c ≠ 0 :=
  LieAlgebra.ofTwoCocycle.centralElement_ne_zero _
end scalarCentralExtension

end CentralExtensions

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma zmod2_sq (r : ZMod 2) : r ^ 2 = r := by fin_cases r <;> rfl

private lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

@[ext] private structure TwoVec (b : Bool) : Type where
  fst : ZMod 2
  snd : ZMod 2

namespace TwoVec

private def toProd {b : Bool} (u : TwoVec b) : ZMod 2 × ZMod 2 := (u.fst, u.snd)

private lemma toProd_inj {b : Bool} : Function.Injective (@toProd b) :=
  fun _ _ h ↦ TwoVec.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[instance_reducible] private def addCommGroup (b : Bool) : AddCommGroup (TwoVec b) :=
  let _ : Zero (TwoVec b) := ⟨⟨0, 0⟩⟩
  let _ : Add (TwoVec b) := ⟨fun a c ↦ ⟨a.fst + c.fst, a.snd + c.snd⟩⟩
  let _ : Neg (TwoVec b) := ⟨fun a ↦ ⟨-a.fst, -a.snd⟩⟩
  let _ : Sub (TwoVec b) := ⟨fun a c ↦ ⟨a.fst - c.fst, a.snd - c.snd⟩⟩
  let _ : SMul ℕ (TwoVec b) := ⟨fun n a ↦ ⟨n • a.fst, n • a.snd⟩⟩
  let _ : SMul ℤ (TwoVec b) := ⟨fun k a ↦ ⟨k • a.fst, k • a.snd⟩⟩
  toProd_inj.addCommGroup toProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[instance_reducible] private def bracket (b : Bool) : Bracket (TwoVec b) (TwoVec b) :=
  ⟨fun u v ↦ if b then ⟨0, u.fst * v.snd + u.snd * v.fst⟩ else ⟨0, 0⟩⟩

private instance instLieRing (b : Bool) : LieRing (TwoVec b) :=
  let _ := addCommGroup b; let _ := bracket b
  { toAddCommGroup := addCommGroup b, toBracket := bracket b
    add_lie x y z := by
      cases b <;> [rfl; exact ext rfl (by
        change (x.fst + y.fst) * z.snd + (x.snd + y.snd) * z.fst =
          (x.fst * z.snd + x.snd * z.fst) + (y.fst * z.snd + y.snd * z.fst); ring)]
    lie_add x y z := by
      cases b <;> [rfl; exact ext rfl (by
        change x.fst * (y.snd + z.snd) + x.snd * (y.fst + z.fst) =
          (x.fst * y.snd + x.snd * y.fst) + (x.fst * z.snd + x.snd * z.fst); ring)]
    lie_self x := by
      cases b <;> [rfl; exact ext rfl (by
        change x.fst * x.snd + x.snd * x.fst = 0; ring_nf; simp [zmod2_two])]
    leibniz_lie x y z := by
      cases b <;> [rfl; exact ext rfl (by
        change x.fst * (y.fst * z.snd + y.snd * z.fst) + x.snd * 0 =
          0 * z.snd + (x.fst * y.snd + x.snd * y.fst) * z.fst +
          (y.fst * (x.fst * z.snd + x.snd * z.fst) + y.snd * 0); ring_nf; simp [zmod2_two])] }

@[instance_reducible] private def module (b : Bool) : Module (ZMod 2) (TwoVec b) :=
  let _ : SMul (ZMod 2) (TwoVec b) := ⟨fun r a ↦ ⟨r * a.fst, r * a.snd⟩⟩
  toProd_inj.module (ZMod 2) { toFun := toProd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

private instance instLieAlgebra (b : Bool) : LieAlgebra (ZMod 2) (TwoVec b) :=
  let _ := module b
  { toModule := module b
    lie_smul r x y := by
      cases b <;> [rfl; exact ext rfl (by
        change x.fst * (r * y.snd) + x.snd * (r * y.fst) =
          r * (x.fst * y.snd + x.snd * y.fst); ring)] }

private lemma add_fst {b : Bool} (a c : TwoVec b) : (a + c).fst = a.fst + c.fst := rfl

private lemma add_snd {b : Bool} (a c : TwoVec b) : (a + c).snd = a.snd + c.snd := rfl

private lemma smul_fst {b : Bool} (r : ZMod 2) (a : TwoVec b) : (r • a).fst = r * a.fst := rfl

private lemma smul_snd {b : Bool} (r : ZMod 2) (a : TwoVec b) : (r • a).snd = r * a.snd := rfl

private lemma aff_bracket_fst (u v : TwoVec true) : ⁅u, v⁆.fst = 0 := rfl

private lemma aff_bracket_snd (u v : TwoVec true) :
    ⁅u, v⁆.snd = u.fst * v.snd + u.snd * v.fst := rfl

private instance instIsLieAbelian : IsLieAbelian (TwoVec false) := ⟨fun _ _ ↦ rfl⟩

private instance instRestrictedAff : RestrictedLieAlgebra (ZMod 2) 2 (TwoVec true) :=
  RestrictedLieAlgebra.ofPMap (ZMod 2) 2 (TwoVec true) (fun u ↦ ⟨u.fst, u.fst * u.snd⟩)
    (fun r u ↦ ext (by rw [smul_fst, smul_fst, zmod2_sq])
      (by rw [smul_snd, smul_fst, smul_snd]; ring))
    (fun u ↦ LinearMap.ext fun v ↦ ext rfl (by
      simp only [LieAlgebra.ad_apply, sq, mul_apply_eq_comp, aff_bracket_fst, aff_bracket_snd]
      have hs : u.fst * u.fst = u.fst := by rw [← sq, zmod2_sq]
      rw [mul_add, ← mul_assoc, hs]; ring))
    (fun u v ↦ by
      have h2 (z : TwoVec true) : 2 • z = 0 := by
        rw [two_nsmul]; exact ext (TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) _)
          (TauCeti.add_self_eq_zero_of_charTwo (ZMod 2) _)
      rw [LieAlgebra.jacobsonSum_two_eq_lie h2]
      exact ext (by simp [add_fst, aff_bracket_fst])
        (by simp [add_fst, add_snd, aff_bracket_snd]; ring))

private instance instRestrictedAb : RestrictedLieAlgebra (ZMod 2) 2 (TwoVec false) :=
  RestrictedLieAlgebra.ofSemilinear (ZMod 2) 2 (TwoVec false) (fun u ↦ ⟨u.snd, 0⟩)
    (fun _ _ ↦ ext rfl rfl) (fun r u ↦ ext (by rw [smul_fst, smul_snd, zmod2_sq]) rfl)

private lemma aff_pMap_eq (u : TwoVec true) :
    RestrictedLieAlgebra.pMap (R := ZMod 2) (p := 2) u = ⟨u.fst, u.fst * u.snd⟩ := rfl

private lemma ab_pMap_eq (u : TwoVec false) :
    RestrictedLieAlgebra.pMap (R := ZMod 2) (p := 2) u = ⟨u.snd, 0⟩ := rfl

private def H : TwoVec true := ⟨1, 0⟩

private def X : TwoVec true := ⟨0, 1⟩

private lemma lie_H_X : ⁅H, X⁆ = X := ext rfl (by decide)

private lemma X_ne_zero : X ≠ 0 := fun h ↦ absurd (congrArg TwoVec.snd h) (by decide)

private def p₁ (b : Bool) : TwoVec b →ₗ[ZMod 2] ZMod 2 := ⟨⟨TwoVec.fst, add_fst⟩, smul_fst⟩

private lemma p₁_apply {b : Bool} (u : TwoVec b) : p₁ b u = u.fst := rfl

private def p₂ (b : Bool) : TwoVec b →ₗ[ZMod 2] ZMod 2 := ⟨⟨TwoVec.snd, add_snd⟩, smul_snd⟩

private lemma p₂_apply {b : Bool} (u : TwoVec b) : p₂ b u = u.snd := rfl
end TwoVec

private noncomputable def sympDegTwo {L : Type} [LieRing L] [LieAlgebra (ZMod 2) L]
    (p₁ p₂ : L →ₗ[ZMod 2] ZMod 2) (ωf : L → ZMod 2)
    (hsm : ∀ (r : ZMod 2) (u : L), ωf (r • u) = r ^ 2 • ωf u)
    (hadd : ∀ u v : L, ωf (u + v) = ωf u + ωf v + (p₁ u * p₂ v + p₂ u * p₁ v)) :
    Cochain (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 2 :=
  let M := TrivialLieModule (ZMod 2) L (ZMod 2)
  let e := TrivialLieModule.equiv (ZMod 2) L (ZMod 2)
  let tc : _root_.LieModule.Cohomology.twoCochain (ZMod 2) L M :=
    ⟨{ toFun u := { toFun v := e.symm (p₁ u * p₂ v + p₂ u * p₁ v)
                    map_add' _ _ := by apply e.injective; simp; ring
                    map_smul' _ _ := by apply e.injective; simp; ring }
       map_add' _ _ := by ext v; apply e.injective; simp; ring
       map_smul' _ _ := by ext v; apply e.injective; simp; ring },
     fun u ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk]
                rw [mul_comm (p₂ u), TauCeti.add_self_eq_zero_of_charTwo (ZMod 2), map_zero]⟩
  let φ : L [⋀^Fin 2]→ₗ[ZMod 2] M := (twoCochainEquiv (ZMod 2) L M).symm tc
  (cochainGeTwoEquiv (ZMod 2) L M 0).symm ((CochainGeTwo.twoEquiv (ZMod 2) L M).symm
    ⟨(φ, fun u ↦ e.symm (ωf u)), fun r u ↦ by apply e.injective; simp [hsm], fun u v ↦ by
      apply e.injective
      have hphi : e (φ ![u, v]) = p₁ u * p₂ v + p₂ u * p₁ v := by
        rw [show φ ![u, v] = e.symm (p₁ u * p₂ v + p₂ u * p₁ v) from
          twoCochainEquiv_symm_apply _ ![u, v], e.apply_symm_apply]
      simp [hadd, hphi]⟩)

private lemma sympDegTwo_phi {L : Type} [LieRing L] [LieAlgebra (ZMod 2) L]
    {p₁ p₂ : L →ₗ[ZMod 2] ZMod 2} {ωf : L → ZMod 2}
    {hsm : ∀ (r : ZMod 2) (u : L), ωf (r • u) = r ^ 2 • ωf u}
    {hadd : ∀ u v : L, ωf (u + v) = ωf u + ωf v + (p₁ u * p₂ v + p₂ u * p₁ v)} (u v : L) :
    (TrivialLieModule.equiv (ZMod 2) L (ZMod 2))
        ((cochainGeTwoEquiv (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 0
          (sympDegTwo p₁ p₂ ωf hsm hadd)).phi ![u, v]) =
      p₁ u * p₂ v + p₂ u * p₁ v := by
  dsimp [sympDegTwo]
  rw [LinearEquiv.apply_symm_apply, CochainGeTwo.twoEquiv_symm_phi, twoCochainEquiv_symm_apply]
  exact (TrivialLieModule.equiv (ZMod 2) L (ZMod 2)).apply_symm_apply _

private lemma sympDegTwo_omega {L : Type} [LieRing L] [LieAlgebra (ZMod 2) L]
    {p₁ p₂ : L →ₗ[ZMod 2] ZMod 2} {ωf : L → ZMod 2}
    {hsm : ∀ (r : ZMod 2) (u : L), ωf (r • u) = r ^ 2 • ωf u}
    {hadd : ∀ u v : L, ωf (u + v) = ωf u + ωf v + (p₁ u * p₂ v + p₂ u * p₁ v)} (u : L) :
    (cochainGeTwoEquiv (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 0
      (sympDegTwo p₁ p₂ ωf hsm hadd)).omega u ![] =
      (TrivialLieModule.equiv (ZMod 2) L (ZMod 2)).symm (ωf u) := by
  dsimp [sympDegTwo]; rw [LinearEquiv.apply_symm_apply, CochainGeTwo.twoEquiv_symm_omega_empty]

/-- Non-vacuity witness on a `2`-dimensional non-abelian restricted Lie algebra over `ZMod 2`:
`d 1 f` is nonzero while `d 2 (d 1 f) = 0`. -/
theorem d_two_d_one_nontrivial_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra (ZMod 2) L)
      (_ : RestrictedLieAlgebra (ZMod 2) 2 L) (f : Cochain (ZMod 2) L L 1),
      (∃ u v : L, ⁅u, v⁆ ≠ 0) ∧
        d (ZMod 2) L L 1 f ≠ 0 ∧ d (ZMod 2) L L 2 (d (ZMod 2) L L 1 f) = 0 := by
  let fLM : TwoVec true →ₗ[ZMod 2] TwoVec true :=
    ⟨⟨fun u ↦ ⟨u.snd, 0⟩, fun _ _ ↦ TwoVec.ext rfl rfl⟩,
      fun _ _ ↦ TwoVec.ext rfl (by simp [TwoVec.smul_snd])⟩
  let f : Cochain (ZMod 2) (TwoVec true) (TwoVec true) 1 :=
    (cochainOneEquiv (ZMod 2) (TwoVec true) (TwoVec true)).symm
      ((oneCochainEquiv (ZMod 2) (TwoVec true) (TwoVec true)).symm fLM)
  refine ⟨TwoVec true, inferInstance, inferInstance, inferInstance, f,
    ⟨TwoVec.H, TwoVec.X, by rw [TwoVec.lie_H_X]; exact TwoVec.X_ne_zero⟩, fun h0 ↦ ?_,
    d_d (ZMod 2) (TwoVec true) (TwoVec true) 1 f⟩
  have hphi := congrArg (fun g : CochainGeTwo (ZMod 2) (TwoVec true) (TwoVec true) 0 ↦
      g.phi ![TwoVec.H, TwoVec.X]) (congrArg (cochainGeTwoEquiv _ _ _ 0) h0)
  simp only [cochainGeTwoEquiv_d_one_phi, map_zero, CochainGeTwo.phi_zero, zero_apply,
    d_one_apply_pair_charTwo, ← oneCochainEquiv_apply] at hphi
  have hf1 : oneCochainEquiv (ZMod 2) (TwoVec true) (TwoVec true)
      (cochainOneEquiv (ZMod 2) (TwoVec true) (TwoVec true) f) = fLM := by simp [f]
  rw [hf1, show fLM TwoVec.X = TwoVec.H from rfl, show fLM TwoVec.H = 0 from rfl,
    TwoVec.lie_H_X, lie_self, lie_zero, add_zero, zero_add] at hphi
  exact absurd (congrArg TwoVec.fst hphi) (by decide)

/-- Non-vacuity and separation witness constructing a non-split restricted central extension of a
`2`-dimensional non-abelian restricted Lie algebra over `ZMod 2` by `ZMod 2`. -/
theorem nonSplit_scalarCentralExtension_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra (ZMod 2) L)
      (_ : RestrictedLieAlgebra (ZMod 2) 2 L)
      (c : cocycle (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 2) (x : L),
      (∃ u v : L, ⁅u, v⁆ ≠ 0) ∧
        c ∉ coboundary (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 2 ∧
        scalarCentralExtension.centralElement c ≠ 0 ∧
        RestrictedLieAlgebra.pMap (R := ZMod 2) (p := 2) (CentralExtension.ofProd c (x, 0)) =
          scalarCentralExtension.centralElement c := by
  let M := TrivialLieModule (ZMod 2) (TwoVec true) (ZMod 2)
  let e : M ≃ₗ[ZMod 2] ZMod 2 := TrivialLieModule.equiv (ZMod 2) (TwoVec true) (ZMod 2)
  let ωf : TwoVec true → ZMod 2 := fun u ↦ u.snd + u.fst * u.snd
  have hsm (r : ZMod 2) (u : TwoVec true) : ωf (r • u) = r ^ 2 • ωf u := by
    simp only [ωf, TwoVec.smul_fst, TwoVec.smul_snd, smul_eq_mul]; ring_nf; simp [zmod2_sq]
  have hadd (u v : TwoVec true) : ωf (u + v) = ωf u + ωf v +
      (TwoVec.p₁ true u * TwoVec.p₂ true v + TwoVec.p₂ true u * TwoVec.p₁ true v) := by
    simp only [ωf, TwoVec.add_fst, TwoVec.add_snd, TwoVec.p₁_apply, TwoVec.p₂_apply]; ring
  let c₀ := sympDegTwo (TwoVec.p₁ true) (TwoVec.p₂ true) ωf hsm hadd
  have hφ_ce : TauCeti.LieModule.Cohomology.d (ZMod 2) (TwoVec true) M 2
      (cochainGeTwoEquiv (ZMod 2) (TwoVec true) M 0 c₀).phi = 0 := by
    ext v; rw [show v = ![v 0, v 1, v 2] from funext fun i ↦ by fin_cases i <;> rfl,
      ← d₂₃_twoCochainEquiv, zero_apply]
    simp only [_root_.LieModule.Cohomology.d₂₃_apply, trivial_lie_zero, sub_self, add_zero,
      zero_sub]
    apply e.injective; dsimp only [e, M, c₀]
    simp only [map_sub, map_add, map_neg, map_zero, twoCochainEquiv_apply, sympDegTwo_phi,
      TwoVec.p₁_apply, TwoVec.p₂_apply, TwoVec.aff_bracket_fst, TwoVec.aff_bracket_snd]
    ring_nf; simp [zmod2_two]
  have hc_coc : c₀ ∈ cocycle (ZMod 2) (TwoVec true) M 2 := by
    rw [cocycle_two_iff]; refine ⟨hφ_ce, fun u v ↦ ?_⟩; apply e.injective; dsimp only [e, M, c₀]
    simp only [trivial_lie_zero, add_zero, map_add, map_zero, sympDegTwo_phi, TwoVec.aff_pMap_eq,
      TwoVec.p₁_apply, TwoVec.p₂_apply, TwoVec.aff_bracket_fst, TwoVec.aff_bracket_snd]
    ring_nf; simp only [zmod2_sq]; ring_nf; simp [zmod2_two]
  have hpX : RestrictedLieAlgebra.pMap (R := ZMod 2) (p := 2) TwoVec.X = 0 := TwoVec.ext rfl rfl
  have hx : (cochainGeTwoEquiv (ZMod 2) (TwoVec true) M 0 c₀).omega TwoVec.X ![] = e.symm 1 := by
    rw [sympDegTwo_omega]; exact congrArg e.symm (by decide)
  refine ⟨TwoVec true, inferInstance, inferInstance, inferInstance, ⟨c₀, hc_coc⟩, TwoVec.X,
    ⟨TwoVec.H, TwoVec.X, by rw [TwoVec.lie_H_X]; exact TwoVec.X_ne_zero⟩, fun hcob ↦ ?_,
    scalarCentralExtension.centralElement_ne_zero _, ?_⟩
  · obtain ⟨b, hb⟩ := (mem_coboundary_two_iff ⟨c₀, hc_coc⟩).mp hcob
    have hbx := hb.2 TwoVec.X; rw [hx, hpX, map_zero, trivial_lie_zero, add_zero] at hbx
    have h1 := congrArg e hbx; simp at h1
  · rw [CentralExtension.pMap_ofProd, hpX, hx]
    exact (LieAlgebra.ofProd _).symm.injective
      (LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement _).symm

/-- Separation witness showing that a Chevalley--Eilenberg `2`-cocycle `φ` (`d_CE 2 φ = 0`)
need not extend to a restricted `2`-cocycle `(φ, ω) ∈ cocycle 2` and therefore fails to induce
the restricted `2`-map on `LieAlgebra.ofTwoCocycle`. -/
theorem ceCocycle_not_restricted_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra (ZMod 2) L)
      (_ : RestrictedLieAlgebra (ZMod 2) 2 L)
      (c : Cochain (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 2)
      (hφ : TauCeti.LieModule.Cohomology.d (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 2
        (cochainGeTwoEquiv (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 0 c).phi = 0),
      IsLieAbelian L ∧
        c ∉ cocycle (ZMod 2) L (TrivialLieModule (ZMod 2) L (ZMod 2)) 2 ∧
        ¬ ∃ inst : RestrictedLieAlgebra (ZMod 2) 2
            (LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ)),
          ∀ (x : L) (m : TrivialLieModule (ZMod 2) L (ZMod 2)),
            @RestrictedLieAlgebra.pMap (ZMod 2) 2
                (LieAlgebra.ofTwoCocycle (toClassicalTwoCocycle c hφ)) _ _ _ _ _ inst
                (LieAlgebra.ofProd (toClassicalTwoCocycle c hφ) (x, m)) =
              LieAlgebra.ofProd (toClassicalTwoCocycle c hφ)
                (RestrictedLieAlgebra.pMap (R := ZMod 2) (p := 2) x,
                  (cochainGeTwoEquiv (ZMod 2) L
                    (TrivialLieModule (ZMod 2) L (ZMod 2)) 0 c).omega x ![]) := by
  let M := TrivialLieModule (ZMod 2) (TwoVec false) (ZMod 2)
  let e : M ≃ₗ[ZMod 2] ZMod 2 := TrivialLieModule.equiv (ZMod 2) (TwoVec false) (ZMod 2)
  let ωf : TwoVec false → ZMod 2 := fun u ↦ u.fst * u.snd
  have hsm (r : ZMod 2) (u : TwoVec false) : ωf (r • u) = r ^ 2 • ωf u := by
    simp only [ωf, TwoVec.smul_fst, TwoVec.smul_snd, smul_eq_mul]; ring
  have hadd (u v : TwoVec false) : ωf (u + v) = ωf u + ωf v +
      (TwoVec.p₁ false u * TwoVec.p₂ false v + TwoVec.p₂ false u * TwoVec.p₁ false v) := by
    simp only [ωf, TwoVec.add_fst, TwoVec.add_snd, TwoVec.p₁_apply, TwoVec.p₂_apply]; ring
  let c := sympDegTwo (TwoVec.p₁ false) (TwoVec.p₂ false) ωf hsm hadd
  have hφ_ce : TauCeti.LieModule.Cohomology.d (ZMod 2) (TwoVec false) M 2
      (cochainGeTwoEquiv (ZMod 2) (TwoVec false) M 0 c).phi = 0 := by
    ext v; rw [show v = ![v 0, v 1, v 2] from funext fun i ↦ by fin_cases i <;> rfl,
      ← d₂₃_twoCochainEquiv, zero_apply]
    simp [_root_.LieModule.Cohomology.d₂₃_apply, trivial_lie_zero]
  have hnot : c ∉ cocycle (ZMod 2) (TwoVec false) M 2 := by
    intro hc; have hcond := ((cocycle_two_iff c).mp hc).2 (⟨0, 1⟩ : TwoVec false) ⟨0, 1⟩
    have h1 := congrArg e hcond; dsimp only [e, M, c] at h1
    simp only [TwoVec.ab_pMap_eq, lie_self, trivial_lie_zero, add_zero, map_add, map_zero,
      sympDegTwo_phi, TwoVec.p₁_apply, TwoVec.p₂_apply] at h1
    revert h1; decide
  refine ⟨TwoVec false, inferInstance, inferInstance, inferInstance, c, hφ_ce,
    TwoVec.instIsLieAbelian, hnot,
    fun hex ↦ hnot ((isRestricted_centralExtension_iff c hφ_ce).mpr hex)⟩

end Witnesses

end RestrictedLieAlgebra.CharTwoCohomology
