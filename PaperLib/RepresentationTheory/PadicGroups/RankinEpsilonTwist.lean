module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Nilpotent.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.NumberTheory.Padics.RingHoms
/-!
# All-Rank Local Rankin--Selberg Conductors, Epsilon Factors, and Isobaric Induction
Local Rankin--Selberg conductors, Euler $L$-factors, epsilon and gamma factors, and analytic
conductors on $\mathrm{GL}_n(\mathbb{Q}_p) \times \mathrm{GL}_m(\mathbb{Q}_p)$ across all ranks
$n, m \ge 1$ under standard Lean axioms, with closed higher-rank ground producers, nilpotent tensor
monodromy, parabolic induction, contragredient duality, and Bushnell--Henniart--Kutzko bounds.
-/
@[expose] public section
namespace RepresentationTheory.PadicGroups.RankinEpsilonTwist
open Finset
/-- Smooth quasi-character of $\mathbb{Q}_p^\times \simeq p^{\mathbb{Z}} \times. -/
structure SmoothQuasiChar (p : ℕ) where
  /-- Congruence level exponent $k \ge 0$ on $\mathbb{Z}_p^\times$. -/
  level : ℕ
  /-- Finite-quotient Dirichlet character modulo $p^{\mathrm{level}}$. -/
  dirChar : DirichletCharacter ℂ (p ^ level)
  /-- Value of the quasi-character at the uniformizer $p$. -/
  unifVal : ℂˣ
/-- Trivial unramified smooth quasi-character $1$. -/
noncomputable scoped instance instOneSmoothQuasiChar {p : ℕ} : One (SmoothQuasiChar p) :=
  ⟨⟨0, 1, 1⟩⟩
/-- Pointwise inverse smooth quasi-character $\chi^{-1}$. -/
noncomputable scoped instance instInvSmoothQuasiChar {p : ℕ} : Inv (SmoothQuasiChar p) :=
  ⟨fun χ ↦ ⟨χ.level, χ.dirChar⁻¹, χ.unifVal⁻¹⟩⟩
/-- Pointwise product of smooth quasi-characters on a common congruence level. -/
noncomputable scoped instance instMulSmoothQuasiChar {p : ℕ} : Mul (SmoothQuasiChar p) where
  mul χ₁ χ₂ := ⟨max χ₁.level χ₂.level,
    DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_left _ _)) χ₁.dirChar *
      DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_right _ _)) χ₂.dirChar,
    χ₁.unifVal * χ₂.unifVal⟩
/-- Natural-number power $\chi^d$ of a smooth quasi-character. -/
noncomputable scoped instance instPowSmoothQuasiChar {p : ℕ} : Pow (SmoothQuasiChar p) ℕ :=
  ⟨fun χ d ↦ ⟨χ.level, χ.dirChar ^ d, χ.unifVal ^ d⟩⟩
/-- Closed level-$2$ ramified smooth quasi-character at $p = 2$ induced by $\chi_4$ mod $4$. -/
noncomputable def SmoothQuasiChar.chiFourSmoothCharTwo : SmoothQuasiChar 2 :=
  ⟨2, DirichletCharacter.changeLevel (dvd_refl 4) (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)), 1⟩
/-- Closed level-$2$ smooth quasi-character at $p = 3$ lifted from mod-$9$ quadratic character. -/
noncomputable def SmoothQuasiChar.quadSmoothCharThree : SmoothQuasiChar 3 :=
  ⟨2, DirichletCharacter.changeLevel (by decide : 3 ∣ 3 ^ 2)
    ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)), -1⟩
/-- Closed unramified trivial smooth quasi-character at $p = 2$. -/
noncomputable def SmoothQuasiChar.trivialSmoothCharTwo : SmoothQuasiChar 2 := 1
/-- Closed unramified trivial smooth quasi-character at $p = 3$. -/
noncomputable def SmoothQuasiChar.trivialSmoothCharThree : SmoothQuasiChar 3 := 1
@[scoped simp] theorem SmoothQuasiChar.one_unifVal {p : ℕ} : (1 : SmoothQuasiChar p).unifVal =
  1 := rfl
@[scoped simp] theorem SmoothQuasiChar.mul_unifVal {p : ℕ} (χ₁ χ₂ : SmoothQuasiChar p) :
    (χ₁ * χ₂).unifVal = χ₁.unifVal * χ₂.unifVal := rfl
private theorem SmoothQuasiChar.inv_unifVal {p : ℕ} (χ : SmoothQuasiChar p) : (χ⁻¹).unifVal =
  χ.unifVal⁻¹ := rfl
@[scoped simp] theorem SmoothQuasiChar.pow_unifVal {p : ℕ} (χ : SmoothQuasiChar p) (d : ℕ) :
    (χ ^ d).unifVal = χ.unifVal ^ d := rfl
private theorem SmoothQuasiChar.inv_inv_eq {p : ℕ} (χ : SmoothQuasiChar p) : (χ⁻¹)⁻¹ = χ := by
  rcases χ with ⟨l, d, u⟩
  change SmoothQuasiChar.mk l (d⁻¹)⁻¹ (u⁻¹)⁻¹ = ⟨l, d, u⟩
  rw [inv_inv, inv_inv]
/-- Minimal congruence conductor exponent $a(\chi) = \log_p(\mathrm{cond}(\chi))$. -/
noncomputable def SmoothQuasiChar.conductorExp {p : ℕ} (χ : SmoothQuasiChar p) : ℕ :=
  Nat.log p χ.dirChar.conductor
/-- A smooth quasi-character is unramified when its conductor exponent vanishes. -/
def SmoothQuasiChar.IsUnramified {p : ℕ} (χ : SmoothQuasiChar p) : Prop := χ.conductorExp = 0
/-- A smooth quasi-character is unitary when its uniformizer value has complex modulus $1$. -/
def SmoothQuasiChar.IsUnitary {p : ℕ} (χ : SmoothQuasiChar p) : Prop := ‖(χ.unifVal : ℂ)‖ = 1
theorem SmoothQuasiChar.isUnitary_iff {p : ℕ} (χ : SmoothQuasiChar p) :
    χ.IsUnitary ↔ ‖(χ.unifVal : ℂ)‖ = 1 := Iff.rfl
/-- Unitarity of the closed ramified smooth quasi-character `chiFourSmoothCharTwo` at $p = 2$. -/
theorem SmoothQuasiChar.isUnitary_chiFourTwo : SmoothQuasiChar.chiFourSmoothCharTwo.IsUnitary :=
  norm_one
/-- Unitarity of the closed ramified smooth quasi-character `quadSmoothCharThree` at $p = 3$. -/
theorem SmoothQuasiChar.isUnitary_quadThree : SmoothQuasiChar.quadSmoothCharThree.IsUnitary := by
  rw [SmoothQuasiChar.IsUnitary, show (SmoothQuasiChar.quadSmoothCharThree.unifVal : ℂ) =
    -1 from rfl, norm_neg, norm_one]
@[scoped simp] theorem SmoothQuasiChar.conductorExp_inv {p : ℕ} (χ : SmoothQuasiChar p) :
    (χ⁻¹).conductorExp = χ.conductorExp := by
  change Nat.log p (χ.dirChar⁻¹).conductor = Nat.log p χ.dirChar.conductor
  rw [DirichletCharacter.conductor_inv]
section Prime
variable {p : ℕ} [Fact p.Prime]
/-- Restriction of a smooth quasi-character to the compact unit group $\mathbb{Z}_p^\times$. -/
noncomputable def SmoothQuasiChar.unitHom (χ : SmoothQuasiChar p) : ℤ_[p]ˣ →* ℂˣ :=
  χ.dirChar.toUnitHom.comp (PadicInt.unitsToZModPow χ.level).toMonoidHom
@[scoped simp] theorem SmoothQuasiChar.one_unitHom : (1 : SmoothQuasiChar p).unitHom = 1 := by
  ext u
  exact MulChar.one_apply_coe (PadicInt.unitsToZModPow 0 u)
private theorem SmoothQuasiChar.changeLevel_unitsToZModPow {a b : ℕ} (hab : a ≤ b)
    (φ : DirichletCharacter ℂ (p ^ a)) (u : ℤ_[p]ˣ) :
    DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hab) φ (PadicInt.unitsToZModPow b u) =
      φ (PadicInt.unitsToZModPow a u) := by
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (Nat.pow_dvd_pow p hab),
    ← ZMod.unitsMap_val (Nat.pow_dvd_pow p hab),
    PadicInt.unitsMap_unitsToZModPow (Nat.pow_dvd_pow p hab)]
@[scoped simp] theorem SmoothQuasiChar.mul_unitHom (χ₁ χ₂ : SmoothQuasiChar p) :
    (χ₁ * χ₂).unitHom = χ₁.unitHom * χ₂.unitHom := by
  ext u
  rw [MonoidHom.mul_apply, Units.val_mul]
  let φ : DirichletCharacter ℂ (p ^ max χ₁.level χ₂.level) :=
    DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_left _ _)) χ₁.dirChar *
      DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_right _ _)) χ₂.dirChar
  change φ (PadicInt.unitsToZModPow (max χ₁.level χ₂.level) u) = _
  rw [MulChar.mul_apply, SmoothQuasiChar.changeLevel_unitsToZModPow (le_max_left _ _),
    SmoothQuasiChar.changeLevel_unitsToZModPow (le_max_right _ _)]
  rfl
private theorem SmoothQuasiChar.inv_unitHom (χ : SmoothQuasiChar p) : (χ⁻¹).unitHom =
  χ.unitHom⁻¹ := by
  ext u
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  exact MulChar.inv_apply_eq_inv' χ.dirChar (PadicInt.unitsToZModPow χ.level u)
@[scoped simp] theorem SmoothQuasiChar.pow_unitHom (χ : SmoothQuasiChar p) (d : ℕ) :
    (χ ^ d).unitHom = χ.unitHom ^ d := by
  ext u
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  exact MulChar.pow_apply_coe χ.dirChar d (PadicInt.unitsToZModPow χ.level u)
/-- Exact prime-power relation $p^{a(\chi)} = \mathrm{cond}(\chi_{\mathrm{dir}})$. -/
theorem SmoothQuasiChar.pow_conductorExp_eq (χ : SmoothQuasiChar p) : p ^ χ.conductorExp =
  χ.dirChar.conductor := by
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime_pow hp).mp χ.dirChar.conductor_dvd_level with ⟨j, -, hj⟩
  rw [SmoothQuasiChar.conductorExp, hj, Nat.log_pow hp.one_lt]
private theorem SmoothQuasiChar.conductorExp_le_level (χ : SmoothQuasiChar p) : χ.conductorExp ≤
  χ.level :=
  (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp
    (χ.pow_conductorExp_eq.symm ▸ χ.dirChar.conductor_dvd_level)
/-- Smooth quasi-characters agreeing on $\mathbb{Z}_p^\times$ have equal conductor exponents. -/
theorem SmoothQuasiChar.condExp_of_unitHom_eq {χ₁ χ₂ : SmoothQuasiChar p} (h : χ₁.unitHom =
  χ₂.unitHom) : χ₁.conductorExp = χ₂.conductorExp := by
  let m := max χ₁.level χ₂.level
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  have heq : DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_left _ _)) χ₁.dirChar =
      DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_right _ _)) χ₂.dirChar := by
    ext v
    obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective (p := p) m v
    rw [SmoothQuasiChar.changeLevel_unitsToZModPow (le_max_left _ _),
      SmoothQuasiChar.changeLevel_unitsToZModPow (le_max_right _ _)]
    exact congrArg (fun (g : ℤ_[p]ˣ →* ℂˣ) ↦ ((g u : ℂˣ) : ℂ)) h
  have hcond := congrArg DirichletCharacter.conductor heq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at hcond
  rw [SmoothQuasiChar.conductorExp, SmoothQuasiChar.conductorExp, hcond]
@[scoped simp] theorem SmoothQuasiChar.conductorExp_one : (1 : SmoothQuasiChar p).conductorExp =
  0 := by
  have hne : NeZero (p ^ 0) := ⟨pow_ne_zero 0 (Fact.out : p.Prime).ne_zero⟩
  change Nat.log p (1 : DirichletCharacter ℂ (p ^ 0)).conductor = 0
  rw [DirichletCharacter.conductor_one, Nat.log_one_right]
/-- $a(\chi) = 0$ if and only if $\chi$ is trivial on $\mathbb{Z}_p^\times$. -/
theorem SmoothQuasiChar.conductorExp_eq_zero_iff (χ : SmoothQuasiChar p) : χ.conductorExp =
  0 ↔ χ.unitHom = 1 := by
  have hne : NeZero (p ^ χ.level) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hd1 : χ.dirChar = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
      (by rw [← χ.pow_conductorExp_eq, h0, pow_zero])
    ext u
    change χ.dirChar (PadicInt.unitsToZModPow χ.level u) = 1
    rw [hd1, MulChar.one_apply_coe]
  · rw [SmoothQuasiChar.condExp_of_unitHom_eq (h1.trans SmoothQuasiChar.one_unitHom.symm),
    SmoothQuasiChar.conductorExp_one]
private theorem SmoothQuasiChar.conductorExp_mul_one (χ : SmoothQuasiChar p) :
    (χ * 1).conductorExp = χ.conductorExp :=
  SmoothQuasiChar.condExp_of_unitHom_eq (MonoidHom.ext fun _ ↦ by simp [SmoothQuasiChar.mul_unitHom,
    SmoothQuasiChar.one_unitHom])
private theorem SmoothQuasiChar.conductorExp_mul_inv_self (χ : SmoothQuasiChar p) : (χ *
  χ⁻¹).conductorExp = 0 := by
  rw [SmoothQuasiChar.condExp_of_unitHom_eq (χ₂ := 1)
    (MonoidHom.ext fun _ ↦ by simp [SmoothQuasiChar.mul_unitHom, SmoothQuasiChar.inv_unitHom,
      SmoothQuasiChar.one_unitHom])]
  exact SmoothQuasiChar.conductorExp_one
@[scoped simp] theorem SmoothQuasiChar.conductorExp_inv_mul_self (χ : SmoothQuasiChar p) :
    (χ⁻¹ * χ).conductorExp = 0 := by
  rw [SmoothQuasiChar.condExp_of_unitHom_eq (χ₂ := 1)
    (MonoidHom.ext fun _ ↦ by simp [SmoothQuasiChar.mul_unitHom, SmoothQuasiChar.inv_unitHom,
      SmoothQuasiChar.one_unitHom])]
  exact SmoothQuasiChar.conductorExp_one
private theorem SmoothQuasiChar.conductorExp_mul_comm (χ₁ χ₂ : SmoothQuasiChar p) :
    (χ₁ * χ₂).conductorExp = (χ₂ * χ₁).conductorExp :=
  SmoothQuasiChar.condExp_of_unitHom_eq (MonoidHom.ext fun _ ↦ by simp [SmoothQuasiChar.mul_unitHom,
    mul_comm])
/-- Ultrametric conductor inequality $a(\chi_1 \chi_2) \le \max(a(\chi_1), a(\chi_2))$. -/
theorem SmoothQuasiChar.conductorExp_mul_le_max (χ₁ χ₂ : SmoothQuasiChar p) :
    (χ₁ * χ₂).conductorExp ≤ max χ₁.conductorExp χ₂.conductorExp := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ max χ₁.level χ₂.level) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd_lcm := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_left _ _)) χ₁.dirChar)
    (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p (le_max_right _ _)) χ₂.dirChar)
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    ← χ₁.pow_conductorExp_eq, ← χ₂.pow_conductorExp_eq] at hdvd_lcm
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((χ₁ * χ₂).pow_conductorExp_eq.symm ▸
    dvd_trans hdvd_lcm
      (Nat.lcm_dvd (Nat.pow_dvd_pow p (le_max_left _ _)) (Nat.pow_dvd_pow p (le_max_right _ _))))
/-- Strict ultrametric equality: if $a(\chi_1) < a(\chi_2)$, then $a(\chi_1 \chi_2) = a(\chi_2)$. -/
theorem SmoothQuasiChar.condExp_mul_of_lt {χ₁ χ₂ : SmoothQuasiChar p}
    (hlt : χ₁.conductorExp < χ₂.conductorExp) : (χ₁ * χ₂).conductorExp = χ₂.conductorExp := by
  have hle := (SmoothQuasiChar.conductorExp_mul_le_max χ₁ χ₂).trans_eq (max_eq_right (le_of_lt hlt))
  have hge : χ₂.conductorExp ≤ max (χ₁ * χ₂).conductorExp χ₁.conductorExp := by
    rw [SmoothQuasiChar.condExp_of_unitHom_eq (χ₂ := (χ₁ * χ₂) * χ₁⁻¹)
      (MonoidHom.ext fun u ↦ by
        symm
        rw [SmoothQuasiChar.mul_unitHom, SmoothQuasiChar.mul_unitHom, SmoothQuasiChar.inv_unitHom,
          MonoidHom.mul_apply, MonoidHom.mul_apply,
          MonoidHom.inv_apply, mul_comm (χ₁.unitHom u), mul_inv_cancel_right])]
    exact (SmoothQuasiChar.conductorExp_mul_le_max (χ₁ * χ₂) χ₁⁻¹).trans_eq (by rw
      [SmoothQuasiChar.conductorExp_inv])
  omega
/-- Canonical Dirichlet descent of $\chi$ modulo $p^k$ for any $k \ge a(\chi)$. -/
noncomputable def SmoothQuasiChar.atLevel (χ : SmoothQuasiChar p) (k : ℕ) (hk : χ.conductorExp ≤ k)
  : DirichletCharacter ℂ (p ^ k) :=
  DirichletCharacter.changeLevel (χ.pow_conductorExp_eq ▸ Nat.pow_dvd_pow p hk)
    χ.dirChar.primitiveCharacter
@[scoped simp] theorem SmoothQuasiChar.atLevel_unitsToZModPow (χ : SmoothQuasiChar p) {k : ℕ}
    (hk : χ.conductorExp ≤ k) (u : ℤ_[p]ˣ) :
    χ.atLevel k hk (PadicInt.unitsToZModPow k u) = (χ.unitHom u : ℂ) := by
  have heval : ∀ (n : ℕ) (hn : χ.conductorExp ≤ n),
      DirichletCharacter.changeLevel (χ.pow_conductorExp_eq ▸ Nat.pow_dvd_pow p hn)
        χ.dirChar.primitiveCharacter (PadicInt.unitsToZModPow n u) =
      DirichletCharacter.changeLevel (dvd_of_eq χ.pow_conductorExp_eq.symm)
        χ.dirChar.primitiveCharacter (PadicInt.unitsToZModPow χ.conductorExp u) := by
    intro n hn
    have hd1 : χ.dirChar.conductor ∣ p ^ n := χ.pow_conductorExp_eq ▸ Nat.pow_dvd_pow p hn
    have hd0 : χ.dirChar.conductor ∣ p ^ χ.conductorExp := dvd_of_eq χ.pow_conductorExp_eq.symm
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd1,
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ hd0,
      ← ZMod.unitsMap_val hd1, ← ZMod.unitsMap_val hd0,
      ← PadicInt.unitsMap_unitsToZModPow (p := p) (Nat.pow_dvd_pow p hn) u]
    have hcomp := congrArg (fun (f : (ZMod (p ^ n))ˣ →* (ZMod χ.dirChar.conductor)ˣ) ↦
        ((f (PadicInt.unitsToZModPow n u) : (ZMod χ.dirChar.conductor)ˣ) :
          ZMod χ.dirChar.conductor)) (ZMod.unitsMap_comp hd0 (Nat.pow_dvd_pow p hn))
    exact congrArg _ hcomp.symm
  rw [SmoothQuasiChar.atLevel, heval k hk]
  have hlhs := heval χ.level χ.conductorExp_le_level
  rw [DirichletCharacter.changeLevel_primitiveCharacter χ.dirChar] at hlhs
  exact hlhs.symm
private theorem SmoothQuasiChar.atLevel_inv (χ : SmoothQuasiChar p) {k : ℕ} (hk : χ.conductorExp ≤
  k) :
    (χ⁻¹).atLevel k (by rwa [SmoothQuasiChar.conductorExp_inv]) = (χ.atLevel k hk)⁻¹ := by
  ext v
  obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective (p := p) k v
  rw [SmoothQuasiChar.atLevel_unitsToZModPow, MulChar.inv_apply_eq_inv',
    SmoothQuasiChar.atLevel_unitsToZModPow,
    SmoothQuasiChar.inv_unitHom, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
/-- Canonical primitive Dirichlet character modulo $p^{a(\chi)}$ associated to $\chi$. -/
noncomputable def SmoothQuasiChar.primDirichlet (χ : SmoothQuasiChar p) :
    DirichletCharacter ℂ (p ^ χ.conductorExp) := χ.atLevel χ.conductorExp le_rfl
theorem SmoothQuasiChar.primDirichlet_def (χ : SmoothQuasiChar p) :
    χ.primDirichlet = χ.atLevel χ.conductorExp le_rfl := rfl
/-- The canonical level-$a(\chi)$ Dirichlet descent $\chi_{\mathrm{prim}}$ is always primitive. -/
theorem SmoothQuasiChar.isPrimitive_primDirichlet (χ : SmoothQuasiChar p) :
  χ.primDirichlet.IsPrimitive := by
  have hne : NeZero (p ^ χ.conductorExp) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def, SmoothQuasiChar.primDirichlet, SmoothQuasiChar.atLevel,
    DirichletCharacter.conductor_changeLevel,
    (DirichletCharacter.isPrimitive_def χ.dirChar.primitiveCharacter).mp
      χ.dirChar.primitiveCharacter_isPrimitive]
  exact χ.pow_conductorExp_eq.symm
end Prime
/-- Closed unramified realization `trivialSmoothCharTwo` at $p = 2$. -/
theorem SmoothQuasiChar.isUnramified_trivTwo : SmoothQuasiChar.trivialSmoothCharTwo.IsUnramified :=
  @SmoothQuasiChar.conductorExp_one 2 ⟨Nat.prime_two⟩
/-- Closed unramified realization `trivialSmoothCharThree` at $p = 3$. -/
theorem SmoothQuasiChar.isUnramified_trivThree : SmoothQuasiChar.trivialSmoothCharThree.IsUnramified
  := @SmoothQuasiChar.conductorExp_one 3 ⟨Nat.prime_three⟩
/-- Unramified-level congruence additive character family at prime $p$, parameterized at each. -/
structure AdditiveShiftChar (p : ℕ) where
  /-- Unit shift parameter in $(\mathbb{Z}/p^k\mathbb{Z})^\times$ at each congruence level $k$. -/
  shiftAtLevel : ∀ k : ℕ, (ZMod (p ^ k))ˣ
/-- Closed negated congruence additive character family at $p = 3$. -/
noncomputable def AdditiveShiftChar.negAdditiveCharThree : AdditiveShiftChar 3 := ⟨fun _ ↦ -1⟩
/-- Closed negated congruence additive character family at $p = 5$. -/
noncomputable def AdditiveShiftChar.negAdditiveCharFive : AdditiveShiftChar 5 := ⟨fun _ ↦ -1⟩
/-- Standard unshifted congruence additive character family ($u_k = 1$). -/
noncomputable def AdditiveShiftChar.std (p : ℕ) : AdditiveShiftChar p := ⟨fun _ ↦ 1⟩
/-- Inverse additive character family $\psi^{-1}(x) = \psi(-x)$. -/
noncomputable def AdditiveShiftChar.inv {p : ℕ} (ψ : AdditiveShiftChar p) : AdditiveShiftChar p :=
  ⟨fun k ↦ -(ψ.shiftAtLevel k)⟩
/-- Multiplicative shift $\psi_b(x) = \psi(b x)$ by $b \in \mathbb{Z}_p^\times$. -/
noncomputable def AdditiveShiftChar.unitShift {p : ℕ} [Fact p.Prime] (ψ : AdditiveShiftChar p) (b :
  ℤ_[p]ˣ) : AdditiveShiftChar p := ⟨fun k ↦ PadicInt.unitsToZModPow k b * ψ.shiftAtLevel k⟩
/-- Congruence additive character $\psi_{(k)}$ on $\mathbb{Z}/p^k\mathbb{Z}$ induced by $\psi$. -/
noncomputable def AdditiveShiftChar.atLevel {p : ℕ} [Fact p.Prime] (ψ : AdditiveShiftChar p) (k : ℕ)
  : AddChar (ZMod (p ^ k)) ℂ :=
  (@ZMod.stdAddChar (p ^ k) ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩).mulShift
    (ψ.shiftAtLevel k)
@[scoped simp] theorem AdditiveShiftChar.atLevel_unitShift {p : ℕ} [Fact p.Prime] (ψ :
  AdditiveShiftChar p) (b : ℤ_[p]ˣ) (k : ℕ) :
    (ψ.unitShift b).atLevel k = (ψ.atLevel k).mulShift (PadicInt.unitsToZModPow k b) := by
  ext x
  rw [AdditiveShiftChar.atLevel, AdditiveShiftChar.atLevel, AddChar.mulShift_apply,
    AddChar.mulShift_apply, AddChar.mulShift_apply]
  dsimp only [AdditiveShiftChar.unitShift]
  rw [Units.val_mul]
  exact congrArg (@ZMod.stdAddChar (p ^ k) ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩) (by ring)
private theorem AdditiveShiftChar.atLevel_inv {p : ℕ} [Fact p.Prime] (ψ : AdditiveShiftChar p) (k :
  ℕ) : ψ.inv.atLevel k = (ψ.atLevel k)⁻¹ := by
  ext x
  rw [AdditiveShiftChar.atLevel, AdditiveShiftChar.atLevel, AddChar.inv_apply,
    AddChar.mulShift_apply, AddChar.mulShift_apply]
  dsimp only [AdditiveShiftChar.inv]
  rw [Units.val_neg]
  exact congrArg (@ZMod.stdAddChar (p ^ k) ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩) (by ring)
/-- Inverse of the standard additive character at $p = 3$ and $p = 5$ realizes the negated. -/
theorem AdditiveShiftChar.inv_std_three_and_five :
    (AdditiveShiftChar.std 3).inv = AdditiveShiftChar.negAdditiveCharThree ∧
      (AdditiveShiftChar.std 5).inv = AdditiveShiftChar.negAdditiveCharFive := ⟨rfl, rfl⟩
/-- For every congruence level $k$, $\psi_{(k)}$ is primitive on $\mathbb{Z}/p^k\mathbb{Z}$. -/
theorem AdditiveShiftChar.isPrimitive_atLevel {p : ℕ} [Fact p.Prime] (ψ : AdditiveShiftChar p) (k :
  ℕ) : (ψ.atLevel k).IsPrimitive := by
  have hne : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero (p ^ k)
  intro a ha
  rw [AdditiveShiftChar.atLevel, AddChar.mulShift_apply] at ha
  exact (Units.mul_right_eq_zero (ψ.shiftAtLevel k)).mp
    ((AddChar.IsPrimitive.zmod_char_eq_one_iff (p ^ k) (ZMod.isPrimitive_stdAddChar (p ^ k)) _).mp
      ha)
/-- Nilpotent Jordan shift monodromy endomorphism $N_d$ on $\mathbb{C}^d$. -/
def jordanMonodromy (d : ℕ) : Module.End ℂ (Fin d → ℂ) where
  toFun v i := if h : i.val + 1 < d then v ⟨i.val + 1, h⟩ else 0
  map_add' v w := by
    ext i
    dsimp
    split_ifs with h
    · rfl
    · exact (add_zero 0).symm
  map_smul' c v := by
    ext i
    dsimp
    split_ifs with h
    · rfl
    · exact (mul_zero c).symm
private theorem jordanMonodromy_pow_apply (d k : ℕ) (v : Fin d → ℂ) (i : Fin d) :
    ((jordanMonodromy d ^ k) v) i = if h : i.val + k < d then v ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp only [pow_zero, one_apply_eq_self, Nat.add_zero, i.isLt, ↓reduceDIte, Fin.eta]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (if h : i.val + 1 < d then ((jordanMonodromy d ^ m) v) ⟨i.val + 1, h⟩ else 0) = _
    by_cases h1 : i.val + 1 < d
    · simp only [h1, ↓reduceDIte, ih ⟨i.val + 1, h1⟩]
      by_cases h2 : (i.val + 1) + m < d
      · have h3 : i.val + (m + 1) < d := by omega
        simp only [h2, h3, ↓reduceDIte]
        have hidx : (i.val + 1) + m = i.val + (m + 1) := by omega
        exact congrArg v (Fin.ext hidx)
      · have h3 : ¬ (i.val + (m + 1) < d) := by omega
        simp only [h2, h3, ↓reduceDIte]
    · have h3 : ¬ (i.val + (m + 1) < d) := by omega
      simp only [h1, h3, ↓reduceDIte]
/-- The Jordan monodromy operator $N_d$ satisfies $N_d^d = 0$ and is therefore nilpotent. -/
theorem isNilpotent_jordanMonodromy (d : ℕ) : IsNilpotent (jordanMonodromy d) := by
  refine ⟨d, LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  rw [jordanMonodromy_pow_apply]
  have hnot : ¬ (i.val + d < d) := by omega
  simp only [hnot, ↓reduceDIte, LinearMap.zero_apply, Pi.zero_apply]
/-- Tensor-product monodromy derivation $N_{d_1} \otimes I_{d_2} + I_{d_1} \otimes N_{d_2}$ on. -/
def tensorMonodromy (d₁ d₂ : ℕ) : Module.End ℂ (Matrix (Fin d₁) (Fin d₂) ℂ) where
  toFun M := Matrix.of fun i j ↦
    jordanMonodromy d₁ (fun r ↦ M r j) i + jordanMonodromy d₂ (M i) j
  map_add' M₁ M₂ := by
    ext i j
    have h₁ := congrFun (map_add (jordanMonodromy d₁) (fun r ↦ M₁ r j) (fun r ↦ M₂ r j)) i
    have h₂ := congrFun (map_add (jordanMonodromy d₂) (M₁ i) (M₂ i)) j
    dsimp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply] at h₁ h₂ ⊢
    change jordanMonodromy d₁ (fun r ↦ M₁ r j + M₂ r j) i +
      jordanMonodromy d₂ (M₁ i + M₂ i) j = _
    rw [show (fun r ↦ M₁ r j + M₂ r j) = (fun r ↦ M₁ r j) + (fun r ↦ M₂ r j) from rfl, h₁, h₂]
    ring
  map_smul' c M := by
    ext i j
    have h₁ := congrFun (map_smul (jordanMonodromy d₁) c (fun r ↦ M r j)) i
    have h₂ := congrFun (map_smul (jordanMonodromy d₂) c (M i)) j
    dsimp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul] at h₁ h₂ ⊢
    change jordanMonodromy d₁ (c • fun r ↦ M r j) i + jordanMonodromy d₂ (c • M i) j = _
    rw [h₁, h₂]
    ring
private theorem tensorMonodromy_apply (d₁ d₂ : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℂ)
    (i : Fin d₁) (j : Fin d₂) : tensorMonodromy d₁ d₂ M i j =
      (if h₁ : i.val + 1 < d₁ then M ⟨i.val + 1, h₁⟩ j else 0) +
        (if h₂ : j.val + 1 < d₂ then M i ⟨j.val + 1, h₂⟩ else 0) := rfl
/-- Alternating anti-diagonal extension of a top-row vector lies in $\ker(N_{d_1, d_2})$. -/
theorem tensorMonodromy_antidiag_mem_ker (d₁ d₂ : ℕ) (w : Fin (min d₁ d₂) → ℂ) :
    (Matrix.of fun (i : Fin d₁) (j : Fin d₂) ↦
        if h : i.val + j.val < min d₁ d₂ then (-1 : ℂ) ^ i.val * w ⟨i.val + j.val, h⟩ else 0) ∈
      LinearMap.ker (tensorMonodromy d₁ d₂) := by
  let A : Matrix (Fin d₁) (Fin d₂) ℂ := Matrix.of fun i j ↦
    if h : i.val + j.val < min d₁ d₂ then (-1 : ℂ) ^ i.val * w ⟨i.val + j.val, h⟩ else 0
  change tensorMonodromy d₁ d₂ A = 0
  ext i j
  rw [tensorMonodromy_apply, Matrix.zero_apply]
  by_cases hsum : i.val + j.val + 1 < min d₁ d₂
  · have hmin := Nat.lt_min.mp hsum
    have h₁ : i.val + 1 < d₁ := by omega
    have h₂ : j.val + 1 < d₂ := by omega
    have ha : (i.val + 1) + j.val < min d₁ d₂ := by omega
    have hb : i.val + (j.val + 1) < min d₁ d₂ := by omega
    simp only [A, h₁, h₂, Matrix.of_apply, ha, hb, ↓reduceDIte]
    have hidx : (i.val + 1) + j.val = i.val + (j.val + 1) := by omega
    rw [show (⟨(i.val + 1) + j.val, ha⟩ : Fin (min d₁ d₂)) = ⟨i.val + (j.val + 1), hb⟩ from
      Fin.ext hidx, pow_succ]
    ring
  · have ha : ¬ ((i.val + 1) + j.val < min d₁ d₂) := by omega
    have hb : ¬ (i.val + (j.val + 1) < min d₁ d₂) := by omega
    have hleft : (if h₁ : i.val + 1 < d₁ then A ⟨i.val + 1, h₁⟩ j else 0) = 0 := by
      split_ifs with h₁
      · simp only [A, Matrix.of_apply, ha, ↓reduceDIte]
      · rfl
    have hright : (if h₂ : j.val + 1 < d₂ then A i ⟨j.val + 1, h₂⟩ else 0) = 0 := by
      split_ifs with h₂
      · simp only [A, Matrix.of_apply, hb, ↓reduceDIte]
      · rfl
    rw [hleft, hright, add_zero]
private theorem ker_tensorMonodromy_antidiag {d₁ d₂ : ℕ} {M : Matrix (Fin d₁) (Fin d₂) ℂ}
    (hM : tensorMonodromy d₁ d₂ M = 0) :
    ∀ (r s : ℕ) (hr : r < d₁) (hs : s < d₂) (hsum : r + s < min d₁ d₂),
      M ⟨r, hr⟩ ⟨s, hs⟩ = (-1 : ℂ) ^ r *
        M ⟨0, Nat.zero_lt_of_lt (Nat.lt_min.mp hsum).1⟩ ⟨r + s, (Nat.lt_min.mp hsum).2⟩ := by
  intro r
  induction r with
  | zero => simp
  | succ r' ih =>
    intro s hr hs hsum
    have hmin := Nat.lt_min.mp hsum
    have hr' : r' < d₁ := by omega
    have hs1 : s + 1 < d₂ := by omega
    have hentry : tensorMonodromy d₁ d₂ M ⟨r', hr'⟩ ⟨s, hs⟩ = 0 := by rw [hM, Matrix.zero_apply]
    rw [tensorMonodromy_apply] at hentry
    simp only [hr, hs1, ↓reduceDIte] at hentry
    have hsum' : r' + (s + 1) < min d₁ d₂ := by omega
    have hidx : r' + (s + 1) = (r' + 1) + s := by omega
    rw [eq_neg_of_add_eq_zero_left hentry, ih (s + 1) hr' hs1 hsum',
      show (⟨r' + (s + 1), (Nat.lt_min.mp hsum').2⟩ : Fin d₂) = ⟨(r' + 1) + s, hmin.2⟩ from
        Fin.ext hidx, pow_succ]
    ring
private theorem ker_tensorMonodromy_zero_of_ge_left {d₁ d₂ : ℕ}
    {M : Matrix (Fin d₁) (Fin d₂) ℂ} (hM : tensorMonodromy d₁ d₂ M = 0) :
    ∀ (k r s : ℕ) (hr : r < d₁) (hs : s < d₂),
      d₁ - 1 - r = k → d₁ ≤ r + s → M ⟨r, hr⟩ ⟨s, hs⟩ = 0 := by
  intro k
  induction k with
  | zero =>
    intro r s hr hs hk hge
    have hs0 : s - 1 < d₂ := by omega
    have hs1 : (s - 1) + 1 < d₂ := by omega
    have hnr : ¬ (r + 1 < d₁) := by omega
    have hentry : tensorMonodromy d₁ d₂ M ⟨r, hr⟩ ⟨s - 1, hs0⟩ = 0 := by rw [hM, Matrix.zero_apply]
    rw [tensorMonodromy_apply] at hentry
    simp only [hnr, hs1, ↓reduceDIte, zero_add] at hentry
    have hidx : (s - 1) + 1 = s := by omega
    rwa [show (⟨(s - 1) + 1, hs1⟩ : Fin d₂) = ⟨s, hs⟩ from Fin.ext hidx] at hentry
  | succ k' ih =>
    intro r s hr hs hk hge
    have hr1 : r + 1 < d₁ := by omega
    have hs0 : s - 1 < d₂ := by omega
    have hs1 : (s - 1) + 1 < d₂ := by omega
    have hentry : tensorMonodromy d₁ d₂ M ⟨r, hr⟩ ⟨s - 1, hs0⟩ = 0 := by rw [hM, Matrix.zero_apply]
    rw [tensorMonodromy_apply] at hentry
    simp only [hr1, hs1, ↓reduceDIte] at hentry
    rw [ih (r + 1) (s - 1) hr1 hs0 (by omega) (by omega), zero_add] at hentry
    have hidx : (s - 1) + 1 = s := by omega
    rwa [show (⟨(s - 1) + 1, hs1⟩ : Fin d₂) = ⟨s, hs⟩ from Fin.ext hidx] at hentry
private theorem tensorMonodromy_transpose (d₁ d₂ : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    tensorMonodromy d₂ d₁ M.transpose = (tensorMonodromy d₁ d₂ M).transpose := by
  ext j i
  simp only [tensorMonodromy_apply, Matrix.transpose_apply, add_comm]
/-- Explicit $\mathbb{C}$-linear equivalence $\ker \simeq_{\mathbb{C}} \mathbb{C}^{\min}$. -/
def tensorMonodromyKerEquiv (d₁ d₂ : ℕ) :
    LinearMap.ker (tensorMonodromy d₁ d₂) ≃ₗ[ℂ] (Fin (min d₁ d₂) → ℂ) where
  toFun M s :=
    M.val ⟨0, Nat.zero_lt_of_lt (Nat.lt_min.mp s.isLt).1⟩ ⟨s.val, (Nat.lt_min.mp s.isLt).2⟩
  map_add' M₁ M₂ := funext fun s ↦ Matrix.add_apply M₁.val M₂.val _ _
  map_smul' c M := funext fun s ↦ Matrix.smul_apply c M.val _ _
  invFun w :=
    ⟨Matrix.of fun i j ↦
        if h : i.val + j.val < min d₁ d₂ then (-1 : ℂ) ^ i.val * w ⟨i.val + j.val, h⟩ else 0,
      tensorMonodromy_antidiag_mem_ker d₁ d₂ w⟩
  left_inv M := by
    ext i j
    have hM : tensorMonodromy d₁ d₂ M.val = 0 := LinearMap.mem_ker.mp M.property
    simp only [Matrix.of_apply]
    split_ifs with hlt
    · exact (ker_tensorMonodromy_antidiag hM i.val j.val i.isLt j.isLt hlt).symm
    · symm
      by_cases hd : d₁ ≤ d₂
      · rw [Nat.min_eq_left hd] at hlt
        exact ker_tensorMonodromy_zero_of_ge_left hM (d₁ - 1 - i.val)
          i.val j.val i.isLt j.isLt rfl (not_lt.mp hlt)
      · rw [Nat.min_eq_right (le_of_not_ge hd)] at hlt
        have hMt : tensorMonodromy d₂ d₁ M.val.transpose = 0 := by
          rw [tensorMonodromy_transpose, hM, Matrix.transpose_zero]
        exact ker_tensorMonodromy_zero_of_ge_left hMt (d₂ - 1 - j.val)
          j.val i.val j.isLt i.isLt rfl (by omega)
  right_inv w := by
    ext s
    have hs : 0 + s.val < min d₁ d₂ := by simpa using s.isLt
    simp only [Matrix.of_apply, hs, ↓reduceDIte, pow_zero, one_mul]
    exact congrArg w (Fin.ext (Nat.zero_add s.val))
/-- Exact dimension $\dim_{\mathbb{C}} \ker(N_{d_1, d_2}) = \min(d_1, d_2)$. -/
theorem finrank_ker_tensorMonodromy (d₁ d₂ : ℕ) :
    Module.finrank ℂ (LinearMap.ker (tensorMonodromy d₁ d₂)) = min d₁ d₂ := by
  rw [LinearEquiv.finrank_eq (tensorMonodromyKerEquiv d₁ d₂), Module.finrank_pi, Fintype.card_fin]
/-- Exact dimension $\dim_{\mathbb{C}} \mathrm{im}(N_{d_1, d_2}) = d_1 d_2 - \min(d_1, d_2)$. -/
theorem finrank_range_tensorMonodromy (d₁ d₂ : ℕ) :
    Module.finrank ℂ (LinearMap.range (tensorMonodromy d₁ d₂)) = d₁ * d₂ - min d₁ d₂ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (tensorMonodromy d₁ d₂)
  have htot : Module.finrank ℂ (Matrix (Fin d₁) (Fin d₂) ℂ) = d₁ * d₂ := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  rw [finrank_ker_tensorMonodromy, htot] at hrn
  omega
/-- Indecomposable generalized Steinberg constituent $\sigma = \mathrm{St}_d$ of positive. -/
structure IsobaricConstituent (p : ℕ) where
  /-- Nilpotent monodromy index $d - 1 \in \mathbb{N}$ of $\mathrm{Sp}(d)$. -/
  spDimPred : ℕ
  /-- Base smooth quasi-character $\mu$ of the constituent. -/
  twistChar : SmoothQuasiChar p
/-- Positive monodromy dimension $d = \mathrm{spDimPred} + 1 \ge 1$ of $\sigma$. -/
def IsobaricConstituent.spDim {p : ℕ} (σ : IsobaricConstituent p) : ℕ := σ.spDimPred + 1
theorem IsobaricConstituent.spDim_pos {p : ℕ} (σ : IsobaricConstituent p) : 0 < σ.spDim :=
  Nat.succ_pos σ.spDimPred
/-- Closed rank-$2$ ramified Steinberg constituent at $p = 2$. -/
noncomputable def IsobaricConstituent.rankTwoSteinbergTwo : IsobaricConstituent 2 :=
  ⟨1, SmoothQuasiChar.chiFourSmoothCharTwo⟩
/-- Closed rank-$3$ ramified Steinberg constituent at $p = 3$. -/
noncomputable def IsobaricConstituent.steinbergThree : IsobaricConstituent 3 :=
  ⟨2, SmoothQuasiChar.quadSmoothCharThree⟩
/-- Rank-$1$ constituent attached to a smooth quasi-character $\mu$. -/
def IsobaricConstituent.ofChar {p : ℕ} (μ : SmoothQuasiChar p) : IsobaricConstituent p := ⟨0, μ⟩
@[scoped simp] theorem IsobaricConstituent.ofChar_spDim {p : ℕ} (μ : SmoothQuasiChar p) :
  (IsobaricConstituent.ofChar μ).spDim = 1 := rfl
@[scoped simp] theorem IsobaricConstituent.ofChar_twistChar {p : ℕ} (μ : SmoothQuasiChar p) :
    (IsobaricConstituent.ofChar μ).twistChar = μ := rfl
/-- Contragredient constituent $\sigma^\vee = \mathrm{St}_d(\mu^{-1})$. -/
noncomputable def IsobaricConstituent.contragredient {p : ℕ} (σ : IsobaricConstituent p) :
  IsobaricConstituent p := ⟨σ.spDimPred, σ.twistChar⁻¹⟩
@[scoped simp] theorem IsobaricConstituent.contragredient_spDim {p : ℕ} (σ : IsobaricConstituent p)
  : σ.contragredient.spDim = σ.spDim := rfl
@[scoped simp] theorem IsobaricConstituent.dual_twistChar {p : ℕ} (σ : IsobaricConstituent p) :
    σ.contragredient.twistChar = σ.twistChar⁻¹ := rfl
private theorem IsobaricConstituent.contragredient_contragredient {p : ℕ} (σ : IsobaricConstituent
  p) : σ.contragredient.contragredient = σ := by
  cases σ
  simp [IsobaricConstituent.contragredient, SmoothQuasiChar.inv_inv_eq]
/-- Central character $\omega_\sigma = \mu^d$ of $\sigma = \mathrm{St}_d(\mu)$. -/
noncomputable def IsobaricConstituent.centralChar {p : ℕ} (σ : IsobaricConstituent p) :
  SmoothQuasiChar p := σ.twistChar ^ σ.spDim
theorem IsobaricConstituent.centralChar_def {p : ℕ} (σ : IsobaricConstituent p) :
    σ.centralChar = σ.twistChar ^ σ.spDim := rfl
/-- All-rank smooth representation $\pi = \sigma_1 \boxplus \cdots \boxplus \sigma_r$ of. -/
structure IsobaricRep (p : ℕ) where
  /-- Leading generalized Steinberg constituent $\sigma_1$. -/
  headConstituent : IsobaricConstituent p
  /-- Remaining generalized Steinberg constituents $[\sigma_2, \dots, \sigma_r]$. -/
  tailConstituents : List (IsobaricConstituent p)
/-- Nonempty list of all constituents of $\pi$. -/
def IsobaricRep.constituents {p : ℕ} (π : IsobaricRep p) : List (IsobaricConstituent p) :=
  π.headConstituent :: π.tailConstituents
/-- Closed rank-$2$ ramified Steinberg representation at $p = 2$. -/
noncomputable def IsobaricRep.rankTwoRamifiedSteinbergTwo : IsobaricRep 2 :=
  ⟨IsobaricConstituent.rankTwoSteinbergTwo, []⟩
/-- Closed rank-$4$ two-block ramified isobaric representation at $p = 3$. -/
noncomputable def IsobaricRep.rankFourRamifiedIsobaricThree : IsobaricRep 3 :=
  ⟨IsobaricConstituent.steinbergThree,
    [IsobaricConstituent.ofChar SmoothQuasiChar.trivialSmoothCharThree]⟩
/-- Closed rank-$2$ unramified principal-series representation at $p = 2$. -/
noncomputable def IsobaricRep.rankTwoUnramifiedPrincipalTwo : IsobaricRep 2 :=
  ⟨IsobaricConstituent.ofChar SmoothQuasiChar.trivialSmoothCharTwo,
    [IsobaricConstituent.ofChar SmoothQuasiChar.trivialSmoothCharTwo]⟩
/-- Closed rank-$3$ unramified principal-series representation at $p = 3$. -/
noncomputable def IsobaricRep.unramPrincipalThree : IsobaricRep 3 :=
  ⟨IsobaricConstituent.ofChar SmoothQuasiChar.trivialSmoothCharThree,
    [IsobaricConstituent.ofChar SmoothQuasiChar.trivialSmoothCharThree,
      IsobaricConstituent.ofChar SmoothQuasiChar.trivialSmoothCharThree]⟩
/-- Single-constituent isobaric representation. -/
def IsobaricRep.ofConstituent {p : ℕ} (σ : IsobaricConstituent p) : IsobaricRep p := ⟨σ, []⟩
@[scoped simp] theorem IsobaricRep.ofConstituent_constituents {p : ℕ} (σ : IsobaricConstituent p) :
    (IsobaricRep.ofConstituent σ).constituents = [σ] := rfl
/-- Rank-$1$ isobaric representation attached to a smooth quasi-character $\chi$. -/
def IsobaricRep.ofChar {p : ℕ} (χ : SmoothQuasiChar p) : IsobaricRep p :=
  IsobaricRep.ofConstituent (IsobaricConstituent.ofChar χ)
@[scoped simp] theorem IsobaricRep.ofChar_constituents {p : ℕ} (χ : SmoothQuasiChar p) :
    (IsobaricRep.ofChar χ).constituents = [IsobaricConstituent.ofChar χ] := rfl
/-- Total matrix rank $n = \sum_i d_i \ge 1$ of $\pi$. -/
def IsobaricRep.rank {p : ℕ} (π : IsobaricRep p) : ℕ :=
  (π.constituents.map IsobaricConstituent.spDim).sum
theorem IsobaricRep.rank_def {p : ℕ} (π : IsobaricRep p) :
    π.rank = (π.constituents.map IsobaricConstituent.spDim).sum := rfl
theorem IsobaricRep.rank_pos {p : ℕ} (π : IsobaricRep p) : 0 < π.rank := by
  rw [IsobaricRep.rank, IsobaricRep.constituents, List.map_cons, List.sum_cons]
  exact Nat.add_pos_left π.headConstituent.spDim_pos _
@[scoped simp] theorem IsobaricRep.rank_ofConstituent {p : ℕ} (σ : IsobaricConstituent p) :
    (IsobaricRep.ofConstituent σ).rank = σ.spDim := by
      simp [IsobaricRep.rank, IsobaricRep.ofConstituent_constituents]
@[scoped simp] theorem IsobaricRep.rank_ofChar {p : ℕ} (χ : SmoothQuasiChar p) : (IsobaricRep.ofChar
  χ).rank = 1 := by
  rw [IsobaricRep.ofChar, IsobaricRep.rank_ofConstituent, IsobaricConstituent.ofChar_spDim]
/-- Central character $\omega_\pi = \prod_i \mu_i^{d_i}$ of $\pi$. -/
noncomputable def IsobaricRep.centralChar {p : ℕ} (π : IsobaricRep p) : SmoothQuasiChar p :=
  (π.constituents.map IsobaricConstituent.centralChar).foldr (· * ·) 1
theorem IsobaricRep.centralChar_def {p : ℕ} (π : IsobaricRep p) :
    π.centralChar = (π.constituents.map IsobaricConstituent.centralChar).foldr (· * ·) 1 := rfl
/-- Contragredient representation $\pi^\vee = \boxplus_i \sigma_i^\vee$. -/
noncomputable def IsobaricRep.contragredient {p : ℕ} (π : IsobaricRep p) : IsobaricRep p :=
  ⟨π.headConstituent.contragredient, π.tailConstituents.map IsobaricConstituent.contragredient⟩
@[scoped simp] theorem IsobaricRep.contragredient_constituents {p : ℕ} (π : IsobaricRep p) :
    π.contragredient.constituents = π.constituents.map IsobaricConstituent.contragredient := rfl
@[scoped simp] theorem IsobaricRep.contragredient_ofChar {p : ℕ} (χ : SmoothQuasiChar p) :
    (IsobaricRep.ofChar χ).contragredient = IsobaricRep.ofChar χ⁻¹ := rfl
private theorem IsobaricRep.contragredient_contragredient {p : ℕ} (π : IsobaricRep p) :
    π.contragredient.contragredient = π := by
  cases π with
  | mk h t =>
    simp only [IsobaricRep.contragredient, IsobaricConstituent.contragredient_contragredient,
      List.map_map, IsobaricRep.mk.injEq, true_and]
    have hcomp : IsobaricConstituent.contragredient ∘ IsobaricConstituent.contragredient =
        (id : IsobaricConstituent p → IsobaricConstituent p) :=
      funext IsobaricConstituent.contragredient_contragredient
    rw [hcomp, List.map_id]
private theorem IsobaricRep.rank_contragredient {p : ℕ} (π : IsobaricRep p) :
    π.contragredient.rank = π.rank := by
  rw [IsobaricRep.rank, IsobaricRep.rank, IsobaricRep.contragredient_constituents, List.map_map]
  rfl
/-- Normalized binary parabolic isobaric sum $\pi_1 \boxplus \pi_2$ of rank $n_1 + n_2$. -/
def IsobaricRep.isobaricSum {p : ℕ} (π₁ π₂ : IsobaricRep p) : IsobaricRep p :=
  ⟨π₁.headConstituent, π₁.tailConstituents ++ π₂.constituents⟩
@[scoped simp] theorem IsobaricRep.isobaricSum_constituents {p : ℕ} (π₁ π₂ : IsobaricRep p) :
    (π₁.isobaricSum π₂).constituents = π₁.constituents ++ π₂.constituents := rfl
@[scoped simp] theorem IsobaricRep.rank_isobaricSum {p : ℕ} (π₁ π₂ : IsobaricRep p) :
    (π₁.isobaricSum π₂).rank = π₁.rank + π₂.rank := by
  rw [IsobaricRep.rank, IsobaricRep.rank, IsobaricRep.rank, IsobaricRep.isobaricSum_constituents,
    List.map_append, List.sum_append]
/-- Multi-block parabolic isobaric induction $\pi_0 \boxplus \rho_1 \boxplus \cdots \boxplus. -/
def IsobaricRep.isobaricSumList {p : ℕ} (π₀ : IsobaricRep p) : List (IsobaricRep p) → IsobaricRep p
  | [] => π₀
  | ρ :: rest => π₀.isobaricSum (IsobaricRep.isobaricSumList ρ rest)
@[scoped simp] theorem IsobaricRep.rank_isobaricSumList {p : ℕ} (π₀ : IsobaricRep p)
    (rest : List (IsobaricRep p)) :
    (IsobaricRep.isobaricSumList π₀ rest).rank = ((π₀ :: rest).map IsobaricRep.rank).sum := by
  induction rest generalizing π₀ with
  | nil => simp [IsobaricRep.isobaricSumList]
  | cons ρ rs ih => simp [IsobaricRep.isobaricSumList, IsobaricRep.rank_isobaricSum, ih ρ]
/-- An isobaric representation is unitary when each of its constituent characters is unitary. -/
def IsobaricRep.IsUnitary {p : ℕ} (π : IsobaricRep p) : Prop :=
  ∀ σ ∈ π.constituents, σ.twistChar.IsUnitary
/-- An isobaric representation is unramified when every constituent has $d = 1$ and unramified. -/
def IsobaricRep.IsUnramified {p : ℕ} (π : IsobaricRep p) : Prop :=
  ∀ σ ∈ π.constituents, σ.spDim = 1 ∧ σ.twistChar.IsUnramified
/-- Closed rank-$2$ unitary realization `rankTwoRamifiedSteinbergTwo` at $p = 2$. -/
theorem IsobaricRep.isUnitary_steinbergTwo : IsobaricRep.rankTwoRamifiedSteinbergTwo.IsUnitary := by
  intro σ hσ
  rcases List.mem_singleton.mp hσ with rfl
  exact SmoothQuasiChar.isUnitary_chiFourTwo
/-- Closed rank-$4$ unitary realization `rankFourRamifiedIsobaricThree` at $p = 3$. -/
theorem IsobaricRep.isUnitary_isobaricThree : IsobaricRep.rankFourRamifiedIsobaricThree.IsUnitary :=
  by
  intro σ hσ
  rcases List.mem_cons.mp hσ with rfl | htail
  · exact SmoothQuasiChar.isUnitary_quadThree
  · rcases List.mem_singleton.mp htail with rfl
    exact norm_one
/-- Closed rank-$2$ unramified realization `rankTwoUnramifiedPrincipalTwo` at $p = 2$. -/
theorem IsobaricRep.isUnramified_principalTwo :
    IsobaricRep.rankTwoUnramifiedPrincipalTwo.IsUnramified := by
  intro σ hσ
  rcases List.mem_cons.mp hσ with rfl | htail
  · exact ⟨rfl, SmoothQuasiChar.isUnramified_trivTwo⟩
  · rcases List.mem_singleton.mp htail with rfl
    exact ⟨rfl, SmoothQuasiChar.isUnramified_trivTwo⟩
/-- Closed rank-$3$ unramified realization `rankThreeUnramifiedPrincipalThree` at $p = 3$. -/
theorem IsobaricRep.isUnramified_principalThree : IsobaricRep.unramPrincipalThree.IsUnramified := by
  intro σ hσ
  simp only [IsobaricRep.unramPrincipalThree, IsobaricRep.constituents, List.mem_cons,
    List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl
  · exact ⟨rfl, SmoothQuasiChar.isUnramified_trivThree⟩
  · exact ⟨rfl, SmoothQuasiChar.isUnramified_trivThree⟩
  · exact ⟨rfl, SmoothQuasiChar.isUnramified_trivThree⟩
open scoped SmoothQuasiChar AdditiveShiftChar IsobaricConstituent IsobaricRep
/-- Pairwise local Rankin--Selberg conductor $f$ grounded in $\dim_{\mathbb{C}} \mathrm{im}$. -/
noncomputable def constituentPairConductor {p : ℕ} (σ₁ σ₂ : IsobaricConstituent p) : ℕ :=
  let η := σ₁.twistChar * σ₂.twistChar
  if η.conductorExp = 0 then
    Module.finrank ℂ (LinearMap.range (tensorMonodromy σ₁.spDim σ₂.spDim))
  else σ₁.spDim * σ₂.spDim * η.conductorExp
theorem constituentPairConductor_eq_ite {p : ℕ} (σ₁ σ₂ : IsobaricConstituent p) :
    constituentPairConductor σ₁ σ₂ = if (σ₁.twistChar * σ₂.twistChar).conductorExp = 0 then
        σ₁.spDim * σ₂.spDim - min σ₁.spDim σ₂.spDim
      else σ₁.spDim * σ₂.spDim * (σ₁.twistChar * σ₂.twistChar).conductorExp := by
  rw [constituentPairConductor, finrank_range_tensorMonodromy]
/-- All-rank local Rankin--Selberg conductor $f$ on $\mathrm{GL}_n \times \mathrm{GL}_m$. -/
noncomputable def rankinConductor {p : ℕ} (π₁ π₂ : IsobaricRep p) : ℕ :=
  (π₁.constituents.map fun σ₁ ↦
    (π₂.constituents.map fun σ₂ ↦ constituentPairConductor σ₁ σ₂).sum).sum
theorem rankinConductor_def {p : ℕ} (π₁ π₂ : IsobaricRep p) :
    rankinConductor π₁ π₂ = (π₁.constituents.map fun σ₁ ↦
      (π₂.constituents.map fun σ₂ ↦ constituentPairConductor σ₁ σ₂).sum).sum := rfl
/-- Standard local conductor $f(\pi) = f(\pi \times \mathbf{1}_1)$ of an all-rank representation. -/
noncomputable def conductor {p : ℕ} (π : IsobaricRep p) : ℕ :=
  rankinConductor π (IsobaricRep.ofChar 1)
/-- Constituent inverse Euler $L$-polynomial $P(s, \sigma_1 \times \sigma_2)$. -/
noncomputable def constituentPairInvLFactor {p : ℕ} (s : ℂ) (σ₁ σ₂ : IsobaricConstituent p) : ℂ :=
  let η := σ₁.twistChar * σ₂.twistChar
  if η.conductorExp = 0 then
    ∏ j : Fin (min σ₁.spDim σ₂.spDim),
      (1 - (η.unifVal : ℂ) *
        (p : ℂ) ^ (-(s + (((σ₁.spDim : ℂ) + (σ₂.spDim : ℂ) - 2 - 2 * (j.val : ℂ)) / 2))))
  else 1
theorem constituentPairInvLFactor_def {p : ℕ} (s : ℂ) (σ₁ σ₂ : IsobaricConstituent p) :
    constituentPairInvLFactor s σ₁ σ₂ = if (σ₁.twistChar * σ₂.twistChar).conductorExp = 0 then
      ∏ j : Fin (min σ₁.spDim σ₂.spDim), (1 - ((σ₁.twistChar * σ₂.twistChar).unifVal : ℂ) *
        (p : ℂ) ^ (-(s + (((σ₁.spDim : ℂ) + (σ₂.spDim : ℂ) - 2 - 2 * (j.val : ℂ)) / 2)))) else
      1 := rfl
/-- All-rank inverse Euler $L$-factor $P(s, \pi_1 \times \pi_2)$. -/
noncomputable def rankinInvLFactor {p : ℕ} (s : ℂ) (π₁ π₂ : IsobaricRep p) : ℂ :=
  (π₁.constituents.map fun σ₁ ↦
    (π₂.constituents.map fun σ₂ ↦ constituentPairInvLFactor s σ₁ σ₂).prod).prod
theorem rankinInvLFactor_def {p : ℕ} (s : ℂ) (π₁ π₂ : IsobaricRep p) :
    rankinInvLFactor s π₁ π₂ = (π₁.constituents.map fun σ₁ ↦
      (π₂.constituents.map fun σ₂ ↦ constituentPairInvLFactor s σ₁ σ₂).prod).prod := rfl
/-- All-rank local Rankin--Selberg Euler factor $L(s, \pi_1 \times \pi_2)$. -/
noncomputable def rankinLFactor {p : ℕ} (s : ℂ) (π₁ π₂ : IsobaricRep p) : ℂ :=
  (rankinInvLFactor s π₁ π₂)⁻¹
theorem rankinLFactor_def {p : ℕ} (s : ℂ) (π₁ π₂ : IsobaricRep p) :
    rankinLFactor s π₁ π₂ = (rankinInvLFactor s π₁ π₂)⁻¹ := rfl
/-- All-rank local analytic conductor $Q = p^{f}^{n m}$. -/
noncomputable def analyticConductor {p : ℕ} (π₁ π₂ : IsobaricRep p) (t : ℝ) : ℝ :=
  (p : ℝ) ^ (rankinConductor π₁ π₂) * (1 + |t|) ^ (π₁.rank * π₂.rank)
theorem analyticConductor_def {p : ℕ} (π₁ π₂ : IsobaricRep p) (t : ℝ) : analyticConductor π₁ π₂ t =
      (p : ℝ) ^ (rankinConductor π₁ π₂) * (1 + |t|) ^ (π₁.rank * π₂.rank) := rfl
section LocalFactors
variable {p : ℕ} [Fact p.Prime]
private theorem constituentPairConductor_one_right (σ : IsobaricConstituent p) :
    constituentPairConductor σ (IsobaricConstituent.ofChar 1) =
      if σ.twistChar.conductorExp = 0 then σ.spDim - 1 else σ.spDim * σ.twistChar.conductorExp := by
  rw [constituentPairConductor_eq_ite, IsobaricConstituent.ofChar_spDim,
    IsobaricConstituent.ofChar_twistChar, SmoothQuasiChar.conductorExp_mul_one, mul_one,
    Nat.min_eq_right σ.spDim_pos]
theorem conductor_eq_sum (π : IsobaricRep p) : conductor π = (π.constituents.map fun σ ↦
      if σ.twistChar.conductorExp = 0 then σ.spDim - 1
      else σ.spDim * σ.twistChar.conductorExp).sum := by
  rw [conductor, rankinConductor, IsobaricRep.ofChar_constituents]
  refine congrArg List.sum (List.map_congr_left fun σ _ ↦ ?_)
  simp [constituentPairConductor_one_right]
omit [Fact p.Prime] in
@[scoped simp] theorem conductor_isobaricSum (π₁ π₂ : IsobaricRep p) :
    conductor (π₁.isobaricSum π₂) = conductor π₁ + conductor π₂ := by
  rw [conductor, conductor, conductor, rankinConductor, rankinConductor, rankinConductor,
    IsobaricRep.isobaricSum_constituents, List.map_append, List.sum_append]
/-- Tate local epsilon factor $\varepsilon(s, \eta, \psi)$ via congruence Gauss sums. -/
noncomputable def tateCharEpsilon (s : ℂ) (η : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) : ℂ :=
  let k := η.conductorExp
  if k = 0 then 1
  else ((η.unifVal : ℂ))⁻¹ ^ k * gaussSum η.primDirichlet (ψ.atLevel k) * (p : ℂ) ^ (-(k : ℂ) * s)
theorem tateCharEpsilon_def (s : ℂ) (η : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) :
    tateCharEpsilon s η ψ = if η.conductorExp = 0 then 1 else ((η.unifVal : ℂ))⁻¹ ^ η.conductorExp *
        gaussSum η.primDirichlet (ψ.atLevel η.conductorExp) *
          (p : ℂ) ^ (-(η.conductorExp : ℂ) * s) := rfl
private theorem gaussSum_primDirichlet_eq_atLevel (η : SmoothQuasiChar p) {k : ℕ}
    (hk : η.conductorExp = k) (ψ : AdditiveShiftChar p) :
    gaussSum η.primDirichlet (ψ.atLevel η.conductorExp) =
      gaussSum (η.atLevel k hk.le) (ψ.atLevel k) := by
  subst hk
  rfl
private theorem gaussSum_primDirichlet_congr {η₁ η₂ : SmoothQuasiChar p}
    (hunit : η₁.unitHom = η₂.unitHom) (ψ : AdditiveShiftChar p) :
    gaussSum η₁.primDirichlet (ψ.atLevel η₁.conductorExp) =
      gaussSum η₂.primDirichlet (ψ.atLevel η₂.conductorExp) := by
  have hce := SmoothQuasiChar.condExp_of_unitHom_eq hunit
  rw [gaussSum_primDirichlet_eq_atLevel η₁ hce ψ, gaussSum_primDirichlet_eq_atLevel η₂ rfl ψ]
  congr 1
  ext v
  obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective (p := p) η₂.conductorExp v
  rw [SmoothQuasiChar.atLevel_unitsToZModPow, SmoothQuasiChar.atLevel_unitsToZModPow, hunit]
theorem tateCharEpsilon_congr (s : ℂ) {η₁ η₂ : SmoothQuasiChar p}
    (hunit : η₁.unitHom = η₂.unitHom) (hunif : η₁.unifVal = η₂.unifVal) (ψ : AdditiveShiftChar p) :
    tateCharEpsilon s η₁ ψ = tateCharEpsilon s η₂ ψ := by
  dsimp only [tateCharEpsilon]
  rw [gaussSum_primDirichlet_congr hunit ψ, hunif, SmoothQuasiChar.condExp_of_unitHom_eq hunit]
/-- Pairwise local Rankin--Selberg epsilon factor $\varepsilon$. -/
noncomputable def constituentPairEpsilon (s : ℂ) (σ₁ σ₂ : IsobaricConstituent p)
    (ψ : AdditiveShiftChar p) : ℂ :=
  let η := σ₁.twistChar * σ₂.twistChar
  let f := constituentPairConductor σ₁ σ₂
  if η.conductorExp = 0 then (-(η.unifVal : ℂ)) ^ f * (p : ℂ) ^ (-(f : ℂ) * (s - 1 / 2))
  else (tateCharEpsilon s η ψ) ^ (σ₁.spDim * σ₂.spDim)
theorem constituentPairEpsilon_def (s : ℂ) (σ₁ σ₂ : IsobaricConstituent p)
    (ψ : AdditiveShiftChar p) : constituentPairEpsilon s σ₁ σ₂ ψ =
      if (σ₁.twistChar * σ₂.twistChar).conductorExp = 0 then
        (-((σ₁.twistChar * σ₂.twistChar).unifVal : ℂ)) ^ (constituentPairConductor σ₁ σ₂) *
          (p : ℂ) ^ (-(constituentPairConductor σ₁ σ₂ : ℂ) * (s - 1 / 2))
      else (tateCharEpsilon s (σ₁.twistChar * σ₂.twistChar) ψ) ^ (σ₁.spDim * σ₂.spDim) := rfl
/-- All-rank local Rankin--Selberg epsilon factor $\varepsilon(s, \pi_1 \times \pi_2, \psi)$. -/
noncomputable def rankinEpsilon (s : ℂ) (π₁ π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p) : ℂ :=
  (π₁.constituents.map fun σ₁ ↦
    (π₂.constituents.map fun σ₂ ↦ constituentPairEpsilon s σ₁ σ₂ ψ).prod).prod
theorem rankinEpsilon_def (s : ℂ) (π₁ π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p) :
    rankinEpsilon s π₁ π₂ ψ = (π₁.constituents.map fun σ₁ ↦
      (π₂.constituents.map fun σ₂ ↦ constituentPairEpsilon s σ₁ σ₂ ψ).prod).prod := rfl
@[scoped simp] theorem rankinEpsilon_ofChar_one_right (s : ℂ) (χ : SmoothQuasiChar p)
    (ψ : AdditiveShiftChar p) :
    rankinEpsilon s (IsobaricRep.ofChar χ) (IsobaricRep.ofChar 1) ψ = tateCharEpsilon s χ ψ := by
  simp only [rankinEpsilon, IsobaricRep.ofChar_constituents, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, constituentPairEpsilon,
    IsobaricConstituent.ofChar_spDim, IsobaricConstituent.ofChar_twistChar,
    SmoothQuasiChar.conductorExp_mul_one, SmoothQuasiChar.mul_unifVal, SmoothQuasiChar.one_unifVal]
  by_cases h0 : χ.conductorExp = 0
  · simp only [h0, ↓reduceIte, tateCharEpsilon, constituentPairConductor_one_right,
      IsobaricConstituent.ofChar_twistChar, IsobaricConstituent.ofChar_spDim, Nat.sub_self,
      pow_zero, one_mul, CharP.cast_eq_zero, neg_zero, zero_mul, Complex.cpow_zero]
  · simp only [h0, ↓reduceIte, pow_one]
    exact tateCharEpsilon_congr s (MonoidHom.ext fun _ ↦ by simp) (by simp) ψ
/-- All-rank local Rankin--Selberg gamma factor $\gamma(s, \pi_1 \times \pi_2, \psi)$. -/
noncomputable def rankinGamma (s : ℂ) (π₁ π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p) : ℂ :=
  rankinEpsilon s π₁ π₂ ψ * rankinInvLFactor s π₁ π₂ /
    rankinInvLFactor (1 - s) π₁.contragredient π₂.contragredient
theorem rankinGamma_def (s : ℂ) (π₁ π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p) :
    rankinGamma s π₁ π₂ ψ = rankinEpsilon s π₁ π₂ ψ * rankinInvLFactor s π₁ π₂ /
      rankinInvLFactor (1 - s) π₁.contragredient π₂.contragredient := rfl
private theorem p_complex_ne_zero : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private theorem cpow_nat_mul_neg (a b : ℕ) (s : ℂ) :
    ((p : ℂ) ^ (-(b : ℂ) * s)) ^ a = (p : ℂ) ^ (-((a * b : ℕ) : ℂ) * s) := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← Complex.cpow_add _ _ p_complex_ne_zero]
    congr 1
    push_cast
    ring
private theorem constituentPairEpsilon_eq_zero_mul_cpow (s : ℂ)
    (σ₁ σ₂ : IsobaricConstituent p) (ψ : AdditiveShiftChar p) : constituentPairEpsilon s σ₁ σ₂ ψ =
      constituentPairEpsilon 0 σ₁ σ₂ ψ * (p : ℂ) ^ (-(constituentPairConductor σ₁ σ₂ : ℂ) * s) := by
  dsimp only [constituentPairEpsilon]
  set η : SmoothQuasiChar p := σ₁.twistChar * σ₂.twistChar
  by_cases h0 : η.conductorExp = 0
  · simp only [h0, ↓reduceIte, mul_assoc]
    rw [← Complex.cpow_add _ _ p_complex_ne_zero]
    exact congrArg _ (congrArg _ (by ring))
  · simp only [h0, ↓reduceIte, tateCharEpsilon, mul_zero, Complex.cpow_zero, mul_one, mul_pow]
    have hf : constituentPairConductor σ₁ σ₂ = σ₁.spDim * σ₂.spDim * η.conductorExp := by
      rw [constituentPairConductor_eq_ite]
      simp only [η, h0, ↓reduceIte]
    rw [hf, cpow_nat_mul_neg]
private theorem list_prod_cpow_neg {α : Type*} (xs : List α) (f : α → ℕ) (s : ℂ) :
    (xs.map fun x ↦ (p : ℂ) ^ (-(f x : ℂ) * s)).prod = (p : ℂ) ^ (-((xs.map f).sum : ℂ) * s) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      ← Complex.cpow_add _ _ p_complex_ne_zero]
    congr 1
    push_cast
    ring
/-- Exact monomial structure $\varepsilon = \varepsilon \, p^{-f s}$ across all ranks. -/
theorem rankinEpsilon_eq_zero_mul_cpow (s : ℂ) (π₁ π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p) :
    rankinEpsilon s π₁ π₂ ψ =
      rankinEpsilon 0 π₁ π₂ ψ * (p : ℂ) ^ (-(rankinConductor π₁ π₂ : ℂ) * s) := by
  rw [rankinEpsilon, rankinEpsilon, rankinConductor]
  have hrow : (fun σ₁ ↦ (π₂.constituents.map fun σ₂ ↦ constituentPairEpsilon s σ₁ σ₂ ψ).prod) =
      fun σ₁ ↦ (π₂.constituents.map fun σ₂ ↦ constituentPairEpsilon 0 σ₁ σ₂ ψ).prod *
        (p : ℂ) ^ (-((π₂.constituents.map fun σ₂ ↦ constituentPairConductor σ₁ σ₂).sum : ℂ) *
          s) := by
    funext σ₁
    simp only [constituentPairEpsilon_eq_zero_mul_cpow s σ₁ _ ψ, List.prod_map_mul,
      list_prod_cpow_neg]
  simp only [hrow, List.prod_map_mul, list_prod_cpow_neg]
private theorem tateCharEpsilon_unitShift (s : ℂ) (η : SmoothQuasiChar p)
    (ψ : AdditiveShiftChar p) (b : ℤ_[p]ˣ) :
    tateCharEpsilon s η (ψ.unitShift b) = ((η.unitHom b : ℂ))⁻¹ * tateCharEpsilon s η ψ := by
  dsimp only [tateCharEpsilon]
  by_cases h0 : η.conductorExp = 0
  · simp only [h0, ↓reduceIte, (SmoothQuasiChar.conductorExp_eq_zero_iff η).mp h0,
      MonoidHom.one_apply, Units.val_one, inv_one, one_mul]
  · simp only [h0, ↓reduceIte]
    rw [AdditiveShiftChar.atLevel_unitShift,
      gaussSum_mulShift_eq η.primDirichlet (ψ.atLevel η.conductorExp)
        (PadicInt.unitsToZModPow η.conductorExp b),
      MulChar.inv_apply_eq_inv', SmoothQuasiChar.primDirichlet,
      SmoothQuasiChar.atLevel_unitsToZModPow]
    ring
private theorem constituentPairEpsilon_unitShift (s : ℂ)
    (σ₁ σ₂ : IsobaricConstituent p) (ψ : AdditiveShiftChar p) (b : ℤ_[p]ˣ) :
    constituentPairEpsilon s σ₁ σ₂ (ψ.unitShift b) =
      (((σ₁.centralChar.unitHom b : ℂ))⁻¹ ^ σ₂.spDim *
        ((σ₂.centralChar.unitHom b : ℂ))⁻¹ ^ σ₁.spDim) * constituentPairEpsilon s σ₁ σ₂ ψ := by
  dsimp only [constituentPairEpsilon]
  set η : SmoothQuasiChar p := σ₁.twistChar * σ₂.twistChar
  have hfactor : ((η.unitHom b : ℂ))⁻¹ ^ (σ₁.spDim * σ₂.spDim) =
      ((σ₁.centralChar.unitHom b : ℂ))⁻¹ ^ σ₂.spDim *
        ((σ₂.centralChar.unitHom b : ℂ))⁻¹ ^ σ₁.spDim := by
    simp only [η, IsobaricConstituent.centralChar, SmoothQuasiChar.pow_unitHom,
      SmoothQuasiChar.mul_unitHom, MonoidHom.mul_apply, Units.val_mul, MonoidHom.pow_apply,
      Units.val_pow_eq_pow_val]
    rw [mul_inv, mul_pow, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm σ₂.spDim σ₁.spDim]
  by_cases h0 : η.conductorExp = 0
  · simp only [h0, ↓reduceIte, ← hfactor, (SmoothQuasiChar.conductorExp_eq_zero_iff η).mp h0,
      MonoidHom.one_apply, Units.val_one, inv_one, one_pow, one_mul]
  · simp only [h0, ↓reduceIte, tateCharEpsilon_unitShift, mul_pow, hfactor]
private theorem list_prod_const_pow {α : Type*} (xs : List α) (a : ℂ) (d : α → ℕ) :
    (xs.map fun x ↦ a ^ d x).prod = a ^ (xs.map d).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]
private theorem list_prod_pow_const {α : Type*} (xs : List α) (g : α → ℂ) (k : ℕ) :
    (xs.map fun x ↦ g x ^ k).prod = (xs.map g).prod ^ k := by
  induction xs with
  | nil => simp
  | cons x rest ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, mul_pow]
private theorem foldr_centralChar_inv_eval (cs : List (IsobaricConstituent p)) (b : ℤ_[p]ˣ) :
    (cs.map fun σ ↦ ((σ.centralChar.unitHom b : ℂ))⁻¹).prod =
      ((((cs.map IsobaricConstituent.centralChar).foldr (· * ·) 1).unitHom b : ℂ))⁻¹ := by
  induction cs with
  | nil => simp
  | cons σ rest ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.foldr_cons,
      SmoothQuasiChar.mul_unitHom, MonoidHom.mul_apply, Units.val_mul, mul_inv]
/-- Exact scaling of $\varepsilon$. -/
theorem rankinEpsilon_unitShift (s : ℂ) (π₁ π₂ : IsobaricRep p)
    (ψ : AdditiveShiftChar p) (b : ℤ_[p]ˣ) : rankinEpsilon s π₁ π₂ (ψ.unitShift b) =
      (((π₁.centralChar.unitHom b : ℂ))⁻¹ ^ π₂.rank *
        ((π₂.centralChar.unitHom b : ℂ))⁻¹ ^ π₁.rank) * rankinEpsilon s π₁ π₂ ψ := by
  rw [rankinEpsilon, rankinEpsilon]
  have hrow : (fun σ₁ ↦ (π₂.constituents.map fun σ₂ ↦
        constituentPairEpsilon s σ₁ σ₂ (ψ.unitShift b)).prod) =
      fun σ₁ ↦ (((σ₁.centralChar.unitHom b : ℂ))⁻¹ ^ π₂.rank *
          ((π₂.centralChar.unitHom b : ℂ))⁻¹ ^ σ₁.spDim) *
        (π₂.constituents.map fun σ₂ ↦ constituentPairEpsilon s σ₁ σ₂ ψ).prod := by
    funext σ₁
    simp only [constituentPairEpsilon_unitShift s σ₁ _ ψ b, List.prod_map_mul,
      list_prod_const_pow, list_prod_pow_const, foldr_centralChar_inv_eval]
    rfl
  simp only [hrow, List.prod_map_mul, list_prod_const_pow, list_prod_pow_const,
    foldr_centralChar_inv_eval]
  rfl
omit [Fact p.Prime] in
/-- Additivity of $f(\pi_1 \times \pi_2)$ on left binary isobaric induction. -/
@[scoped simp] theorem rankinConductor_isobaricSum_left (τ₁ τ₂ π₂ : IsobaricRep p) :
    rankinConductor (τ₁.isobaricSum τ₂) π₂ = rankinConductor τ₁ π₂ + rankinConductor τ₂ π₂ := by
  rw [rankinConductor, rankinConductor, rankinConductor,
    IsobaricRep.isobaricSum_constituents, List.map_append, List.sum_append]
omit [Fact p.Prime] in
/-- Additivity of $f(\pi_1 \times \pi_2)$ on right binary isobaric induction. -/
@[scoped simp] theorem rankinConductor_isobaricSum_right (π₁ τ₁ τ₂ : IsobaricRep p) :
    rankinConductor π₁ (τ₁.isobaricSum τ₂) = rankinConductor π₁ τ₁ + rankinConductor π₁ τ₂ := by
  simp only [rankinConductor, IsobaricRep.isobaricSum_constituents, List.map_append,
    List.sum_append, List.sum_map_add]
omit [Fact p.Prime] in
/-- Additivity of $f(\pi_1 \times \pi_2)$ across multi-block parabolic induction. -/
theorem rankinConductor_isobaricSumList_left (π₀ : IsobaricRep p)
    (rest : List (IsobaricRep p)) (π₂ : IsobaricRep p) :
    rankinConductor (IsobaricRep.isobaricSumList π₀ rest) π₂ =
      ((π₀ :: rest).map fun ρ ↦ rankinConductor ρ π₂).sum := by
  induction rest generalizing π₀ with
  | nil => simp [IsobaricRep.isobaricSumList]
  | cons ρ rs ih => simp [IsobaricRep.isobaricSumList, ih ρ]
/-- Multiplicativity of $\varepsilon(s, \pi_1 \times \pi_2, \psi)$ on left binary induction. -/
@[scoped simp] theorem rankinEpsilon_isobaricSum_left (s : ℂ) (τ₁ τ₂ π₂ : IsobaricRep p)
    (ψ : AdditiveShiftChar p) : rankinEpsilon s (τ₁.isobaricSum τ₂) π₂ ψ =
      rankinEpsilon s τ₁ π₂ ψ * rankinEpsilon s τ₂ π₂ ψ := by
  rw [rankinEpsilon, rankinEpsilon, rankinEpsilon,
    IsobaricRep.isobaricSum_constituents, List.map_append, List.prod_append]
/-- Multiplicativity of $\varepsilon(s, \pi_1 \times \pi_2, \psi)$ on right binary induction. -/
@[scoped simp] theorem rankinEpsilon_isobaricSum_right (s : ℂ) (π₁ τ₁ τ₂ : IsobaricRep p)
    (ψ : AdditiveShiftChar p) : rankinEpsilon s π₁ (τ₁.isobaricSum τ₂) ψ =
      rankinEpsilon s π₁ τ₁ ψ * rankinEpsilon s π₁ τ₂ ψ := by
  simp only [rankinEpsilon, IsobaricRep.isobaricSum_constituents, List.map_append,
    List.prod_append, List.prod_map_mul]
/-- Multiplicativity of $\varepsilon(s, \pi_1 \times \pi_2, \psi)$ across multi-block induction. -/
theorem rankinEpsilon_isobaricSumList_left (s : ℂ) (π₀ : IsobaricRep p)
    (rest : List (IsobaricRep p)) (π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p) :
    rankinEpsilon s (IsobaricRep.isobaricSumList π₀ rest) π₂ ψ =
      ((π₀ :: rest).map fun ρ ↦ rankinEpsilon s ρ π₂ ψ).prod := by
  induction rest generalizing π₀ with
  | nil => simp [IsobaricRep.isobaricSumList]
  | cons ρ rs ih => simp [IsobaricRep.isobaricSumList, ih ρ]
private theorem conductorExp_inv_mul_inv (μ₁ μ₂ : SmoothQuasiChar p) :
    (μ₁⁻¹ * μ₂⁻¹).conductorExp = (μ₁ * μ₂).conductorExp := by
  rw [← SmoothQuasiChar.conductorExp_inv (μ₁ * μ₂)]
  exact SmoothQuasiChar.condExp_of_unitHom_eq
    (MonoidHom.ext fun _ ↦ by simp [SmoothQuasiChar.inv_unitHom, mul_comm])
private theorem constituentPairConductor_contragredient (σ₁ σ₂ : IsobaricConstituent p) :
    constituentPairConductor σ₁.contragredient σ₂.contragredient =
      constituentPairConductor σ₁ σ₂ := by
  simp only [constituentPairConductor_eq_ite, IsobaricConstituent.contragredient_spDim,
    IsobaricConstituent.dual_twistChar, conductorExp_inv_mul_inv]
/-- Contragredient invariance $f(\pi_1^\vee \times \pi_2^\vee) = f(\pi_1 \times \pi_2)$. -/
@[scoped simp] theorem rankinConductor_contragredient (π₁ π₂ : IsobaricRep p) :
    rankinConductor π₁.contragredient π₂.contragredient = rankinConductor π₁ π₂ := by
  rw [rankinConductor, rankinConductor, IsobaricRep.contragredient_constituents,
    IsobaricRep.contragredient_constituents, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun σ₁ _ ↦ ?_)
  simp [Function.comp_def, List.map_map, constituentPairConductor_contragredient]
private theorem conductor_contragredient (π : IsobaricRep p) :
    conductor π.contragredient = conductor π := by
  simp only [conductor_eq_sum, IsobaricRep.contragredient_constituents, List.map_map,
    Function.comp_def, IsobaricConstituent.dual_twistChar,
    IsobaricConstituent.contragredient_spDim, SmoothQuasiChar.conductorExp_inv]
private theorem gaussSum_primDirichlet_mul_inv_char (η : SmoothQuasiChar p)
    (ψ : AdditiveShiftChar p) : gaussSum η.primDirichlet (ψ.atLevel η.conductorExp) *
      gaussSum (η⁻¹).primDirichlet (ψ.inv.atLevel (η⁻¹).conductorExp) =
        (p : ℂ) ^ η.conductorExp := by
  have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive
    η.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel η.conductorExp)
  rw [ZMod.card (p ^ η.conductorExp), Nat.cast_pow] at hprod
  rw [gaussSum_primDirichlet_eq_atLevel (η⁻¹) (SmoothQuasiChar.conductorExp_inv η) ψ.inv,
    SmoothQuasiChar.atLevel_inv η le_rfl, AdditiveShiftChar.atLevel_inv ψ η.conductorExp]
  exact hprod
private theorem tateCharEpsilon_mul_inv (s : ℂ) (η : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) :
    tateCharEpsilon s η ψ * tateCharEpsilon (1 - s) η⁻¹ ψ.inv = 1 := by
  dsimp only [tateCharEpsilon]
  have hce := SmoothQuasiChar.conductorExp_inv η
  by_cases h0 : η.conductorExp = 0
  · simp only [h0, hce.trans h0, ↓reduceIte, mul_one]
  · have h0_inv : (η⁻¹).conductorExp ≠ 0 := by omega
    simp only [h0, h0_inv, ↓reduceIte]
    set A₁ : ℂ := ((η.unifVal : ℂ))⁻¹ ^ η.conductorExp
    set A₂ : ℂ := (((η⁻¹).unifVal : ℂ))⁻¹ ^ (η⁻¹).conductorExp
    set P₁ : ℂ := (p : ℂ) ^ (-(η.conductorExp : ℂ) * s)
    set P₂ : ℂ := (p : ℂ) ^ (-((η⁻¹).conductorExp : ℂ) * (1 - s))
    have hunif : A₁ * A₂ = 1 := by
      simp only [A₁, A₂, hce, SmoothQuasiChar.inv_unifVal, Units.val_inv_eq_inv_val, inv_inv,
        ← mul_pow, inv_mul_cancel₀ (Units.ne_zero η.unifVal), one_pow]
    have hcpow : P₁ * P₂ = ((p : ℂ) ^ η.conductorExp)⁻¹ := by
      simp only [P₁, P₂, hce, ← Complex.cpow_add _ _ p_complex_ne_zero]
      rw [show -(η.conductorExp : ℂ) * s + -(η.conductorExp : ℂ) * (1 - s) =
          -((η.conductorExp : ℕ) : ℂ) by ring, Complex.cpow_neg, Complex.cpow_natCast]
    set G₁ := gaussSum η.primDirichlet (ψ.atLevel η.conductorExp)
    set G₂ := gaussSum (η⁻¹).primDirichlet (ψ.inv.atLevel (η⁻¹).conductorExp)
    rw [show A₁ * G₁ * P₁ * (A₂ * G₂ * P₂) = (A₁ * A₂) * (G₁ * G₂) * (P₁ * P₂) by ring,
      hunif, gaussSum_primDirichlet_mul_inv_char η ψ, hcpow, one_mul]
    exact mul_inv_cancel₀ (pow_ne_zero _ p_complex_ne_zero)
private theorem constituentPairEpsilon_mul_contragredient (s : ℂ)
    (σ₁ σ₂ : IsobaricConstituent p) (ψ : AdditiveShiftChar p) : constituentPairEpsilon s σ₁ σ₂ ψ *
      constituentPairEpsilon (1 - s) σ₁.contragredient σ₂.contragredient ψ.inv = 1 := by
  dsimp only [constituentPairEpsilon]
  rw [constituentPairConductor_contragredient, IsobaricConstituent.contragredient_spDim,
    IsobaricConstituent.contragredient_spDim, IsobaricConstituent.dual_twistChar,
    IsobaricConstituent.dual_twistChar, conductorExp_inv_mul_inv]
  set η : SmoothQuasiChar p := σ₁.twistChar * σ₂.twistChar
  set f := constituentPairConductor σ₁ σ₂
  by_cases h0 : η.conductorExp = 0
  · simp only [h0, ↓reduceIte]
    set U₁ : ℂ := (-(η.unifVal : ℂ)) ^ f
    set U₂ : ℂ := (-(((σ₁.twistChar⁻¹ * σ₂.twistChar⁻¹).unifVal : ℂ))) ^ f
    set Q₁ : ℂ := (p : ℂ) ^ (-(f : ℂ) * (s - 1 / 2))
    set Q₂ : ℂ := (p : ℂ) ^ (-(f : ℂ) * ((1 - s) - 1 / 2))
    have hunif : U₁ * U₂ = 1 := by
      simp only [U₁, U₂, η, SmoothQuasiChar.mul_unifVal, SmoothQuasiChar.inv_unifVal, Units.val_mul,
        Units.val_inv_eq_inv_val, ← mul_pow, neg_mul_neg]
      rw [show (σ₁.twistChar.unifVal : ℂ) * (σ₂.twistChar.unifVal : ℂ) *
          (((σ₁.twistChar.unifVal : ℂ))⁻¹ * ((σ₂.twistChar.unifVal : ℂ))⁻¹) =
          ((σ₁.twistChar.unifVal : ℂ) * ((σ₁.twistChar.unifVal : ℂ))⁻¹) *
            ((σ₂.twistChar.unifVal : ℂ) * ((σ₂.twistChar.unifVal : ℂ))⁻¹) by ring,
        mul_inv_cancel₀ (Units.ne_zero _), mul_inv_cancel₀ (Units.ne_zero _), mul_one, one_pow]
    have hcpow : Q₁ * Q₂ = 1 := by
      simp only [Q₁, Q₂, ← Complex.cpow_add _ _ p_complex_ne_zero]
      rw [show -(f : ℂ) * (s - 1 / 2) + -(f : ℂ) * ((1 - s) - 1 / 2) = 0 by ring, Complex.cpow_zero]
    rw [show U₁ * Q₁ * (U₂ * Q₂) = (U₁ * U₂) * (Q₁ * Q₂) by ring, hunif, hcpow, mul_one]
  · simp only [h0, ↓reduceIte, ← mul_pow]
    rw [tateCharEpsilon_congr (1 - s) (η₂ := η⁻¹)
      (MonoidHom.ext fun _ ↦ by simp [η, SmoothQuasiChar.inv_unitHom, mul_comm])
      (by simp [η, SmoothQuasiChar.inv_unifVal, mul_inv_rev, mul_comm]) ψ.inv,
      tateCharEpsilon_mul_inv, one_pow]
/-- All-rank contragredient functional-equation duality for local Rankin--Selberg epsilon. -/
theorem rankinEpsilon_mul_contragredient (s : ℂ) (π₁ π₂ : IsobaricRep p)
    (ψ : AdditiveShiftChar p) : rankinEpsilon s π₁ π₂ ψ *
      rankinEpsilon (1 - s) π₁.contragredient π₂.contragredient ψ.inv = 1 := by
  simp only [rankinEpsilon, IsobaricRep.contragredient_constituents, List.map_map,
    ← List.prod_map_mul, Function.comp_def, constituentPairEpsilon_mul_contragredient]
  simp
/-- All-rank functional-equation duality for local Rankin--Selberg gamma factors away from Euler. -/
theorem rankinGamma_mul_contragredient (s : ℂ) (π₁ π₂ : IsobaricRep p) (ψ : AdditiveShiftChar p)
    (hP₁ : rankinInvLFactor s π₁ π₂ ≠ 0)
    (hP₂ : rankinInvLFactor (1 - s) π₁.contragredient π₂.contragredient ≠ 0) :
    rankinGamma s π₁ π₂ ψ * rankinGamma (1 - s) π₁.contragredient π₂.contragredient ψ.inv = 1 := by
  rw [rankinGamma, rankinGamma, IsobaricRep.contragredient_contragredient,
    IsobaricRep.contragredient_contragredient, show 1 - (1 - s) = s by ring, div_mul_div_comm]
  set E₁ := rankinEpsilon s π₁ π₂ ψ
  set E₂ := rankinEpsilon (1 - s) π₁.contragredient π₂.contragredient ψ.inv
  set L₁ := rankinInvLFactor s π₁ π₂
  set L₂ := rankinInvLFactor (1 - s) π₁.contragredient π₂.contragredient
  rw [show E₁ * L₁ * (E₂ * L₂) = (E₁ * E₂) * (L₂ * L₁) by ring,
    rankinEpsilon_mul_contragredient, one_mul]
  exact div_self (mul_ne_zero hP₂ hP₁)
private theorem norm_tateCharEpsilon_half_eq_one {η : SmoothQuasiChar p}
    (hunit : η.IsUnitary) (ψ : AdditiveShiftChar p) : ‖tateCharEpsilon (1 / 2 : ℂ) η ψ‖ = 1 := by
  dsimp only [tateCharEpsilon]
  by_cases h0 : η.conductorExp = 0
  · simp only [h0, ↓reduceIte, norm_one]
  · simp only [h0, ↓reduceIte]
    set k := η.conductorExp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hnorm_unif : ‖((η.unifVal : ℂ))⁻¹ ^ k‖ = 1 := by
      rw [norm_pow, norm_inv, hunit, inv_one, one_pow]
    have hnorm_gauss := DirichletCharacter.IsPrimitive.norm_gaussSum
      η.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel k)
    have hnorm_cpow : ‖(p : ℂ) ^ (-(k : ℂ) * (1 / 2 : ℂ))‖ = (p : ℝ) ^ (-(k : ℝ) / 2) := by
      change ‖((p : ℝ) : ℂ) ^ (-(k : ℂ) * (1 / 2 : ℂ))‖ = _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      congr 1
      have hre : (-(k : ℂ) * (1 / 2 : ℂ)).re = -(k : ℝ) * (1 / 2 : ℝ) := by norm_num
      rw [hre]
      ring
    have hsqrt_eq : Real.sqrt ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le]
      exact congrArg _ (by ring)
    rw [norm_mul, norm_mul, hnorm_unif, one_mul, hnorm_gauss, hsqrt_eq, hnorm_cpow,
      ← Real.rpow_add hp_pos, show (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero]
private theorem norm_constituentPairEpsilon_half_eq_one {σ₁ σ₂ : IsobaricConstituent p}
    (h₁ : σ₁.twistChar.IsUnitary) (h₂ : σ₂.twistChar.IsUnitary) (ψ : AdditiveShiftChar p) :
    ‖constituentPairEpsilon (1 / 2 : ℂ) σ₁ σ₂ ψ‖ = 1 := by
  dsimp only [constituentPairEpsilon]
  have hη : (σ₁.twistChar * σ₂.twistChar).IsUnitary := by
    rw [SmoothQuasiChar.IsUnitary, SmoothQuasiChar.mul_unifVal, Units.val_mul, norm_mul,
      h₁, h₂, mul_one]
  by_cases h0 : (σ₁.twistChar * σ₂.twistChar).conductorExp = 0
  · simp only [h0, ↓reduceIte]
    rw [show -(constituentPairConductor σ₁ σ₂ : ℂ) * ((1 / 2 : ℂ) - 1 / 2) = 0 by ring,
      Complex.cpow_zero, mul_one, norm_pow, norm_neg, hη, one_pow]
  · simp only [h0, ↓reduceIte, norm_pow, norm_tateCharEpsilon_half_eq_one hη ψ, one_pow]
private theorem norm_list_prod_eq_one {α : Type*} (xs : List α) (f : α → ℂ)
    (h : ∀ x ∈ xs, ‖f x‖ = 1) : ‖(xs.map f).prod‖ = 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, h x List.mem_cons_self,
      ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)), mul_one]
/-- Unitary root-number theorem. -/
theorem norm_rankinEpsilon_half_eq_one {π₁ π₂ : IsobaricRep p}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary) (ψ : AdditiveShiftChar p) :
    ‖rankinEpsilon (1 / 2 : ℂ) π₁ π₂ ψ‖ = 1 :=
  norm_list_prod_eq_one _ _ fun σ₁ hσ₁ ↦
    norm_list_prod_eq_one _ _ fun σ₂ hσ₂ ↦
      norm_constituentPairEpsilon_half_eq_one (h₁ σ₁ hσ₁) (h₂ σ₂ hσ₂) ψ
/-- Self-contragredient unitary root number. -/
theorem norm_selfContragredient_rootNumber_eq_one {π : IsobaricRep p}
    (hπ : π.IsUnitary) (ψ : AdditiveShiftChar p) :
    ‖rankinEpsilon (1 / 2 : ℂ) π π.contragredient ψ‖ = 1 := by
  refine norm_rankinEpsilon_half_eq_one hπ (fun σ hσ ↦ ?_) ψ
  rw [IsobaricRep.contragredient_constituents] at hσ
  rcases List.mem_map.mp hσ with ⟨τ, hτ, rfl⟩
  rw [IsobaricConstituent.dual_twistChar, SmoothQuasiChar.IsUnitary,
    SmoothQuasiChar.inv_unifVal, Units.val_inv_eq_inv_val, norm_inv, hπ τ hτ, inv_one]
/-- A representation $\pi$ has conductor $f(\pi) = 0$ if and only if $\pi$ is unramified. -/
theorem conductor_eq_zero_iff_isUnramified (π : IsobaricRep p) :
    conductor π = 0 ↔ π.IsUnramified := by
  rw [conductor_eq_sum, List.sum_eq_zero_iff, IsobaricRep.IsUnramified]
  refine ⟨fun h σ hσ ↦ ?_, fun h x hx ↦ ?_⟩
  · have hzero := h _ (List.mem_map_of_mem hσ)
    by_cases h0 : σ.twistChar.conductorExp = 0
    · simp only [h0, ↓reduceIte] at hzero
      have hdpos := σ.spDim_pos
      exact ⟨by omega, h0⟩
    · simp only [h0, ↓reduceIte] at hzero
      exact absurd hzero (Nat.mul_pos σ.spDim_pos (Nat.pos_of_ne_zero h0)).ne'
  · rcases List.mem_map.mp hx with ⟨σ, hσ, rfl⟩
    rcases h σ hσ with ⟨hd1, h0⟩
    rw [SmoothQuasiChar.IsUnramified] at h0
    simp only [h0, ↓reduceIte, hd1, Nat.sub_self]
private theorem constituentPairConductor_le_bhk (σ₁ σ₂ : IsobaricConstituent p) :
    constituentPairConductor σ₁ σ₂ ≤
      σ₂.spDim * constituentPairConductor σ₁ (IsobaricConstituent.ofChar 1) +
        σ₁.spDim * constituentPairConductor σ₂ (IsobaricConstituent.ofChar 1) := by
  rw [constituentPairConductor_eq_ite, constituentPairConductor_one_right,
    constituentPairConductor_one_right]
  by_cases ha₁ : σ₁.twistChar.conductorExp = 0
  · by_cases ha₂ : σ₂.twistChar.conductorExp = 0
    · have ha₁₂ : (σ₁.twistChar * σ₂.twistChar).conductorExp = 0 := by
        have hle := SmoothQuasiChar.conductorExp_mul_le_max σ₁.twistChar σ₂.twistChar
        omega
      simp only [ha₁₂, ha₁, ha₂, ↓reduceIte]
      change (σ₁.spDimPred + 1) * (σ₂.spDimPred + 1) - min (σ₁.spDimPred + 1) (σ₂.spDimPred + 1) ≤
        (σ₂.spDimPred + 1) * σ₁.spDimPred + (σ₁.spDimPred + 1) * σ₂.spDimPred
      rw [Nat.succ_min_succ, show (σ₁.spDimPred + 1) * (σ₂.spDimPred + 1) =
        (σ₁.spDimPred * σ₂.spDimPred + σ₁.spDimPred + σ₂.spDimPred) + 1 by ring, Nat.succ_sub_succ]
      exact (Nat.sub_le _ _).trans (by nlinarith)
    · rw [SmoothQuasiChar.condExp_mul_of_lt (by omega)]
      simp only [ha₁, ha₂, ↓reduceIte]
      nlinarith
  · by_cases ha₂ : σ₂.twistChar.conductorExp = 0
    · have ha₁₂ : (σ₁.twistChar * σ₂.twistChar).conductorExp = σ₁.twistChar.conductorExp := by
        rw [SmoothQuasiChar.conductorExp_mul_comm]
        exact SmoothQuasiChar.condExp_mul_of_lt (by omega)
      simp only [ha₁₂, ha₁, ha₂, ↓reduceIte]
      nlinarith
    · simp only [ha₁, ha₂, ↓reduceIte]
      by_cases ha₁₂ : (σ₁.twistChar * σ₂.twistChar).conductorExp = 0
      · simp only [ha₁₂, ↓reduceIte]
        have hge1 : σ₁.spDim * σ₂.spDim ≤ σ₂.spDim * (σ₁.spDim * σ₁.twistChar.conductorExp) := by
          rw [mul_comm σ₂.spDim]
          exact Nat.mul_le_mul_right σ₂.spDim
            (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha₁))
        exact (Nat.sub_le _ _).trans (hge1.trans (Nat.le_add_right _ _))
      · simp only [ha₁₂, ↓reduceIte]
        have hmax := SmoothQuasiChar.conductorExp_mul_le_max σ₁.twistChar σ₂.twistChar
        exact (Nat.mul_le_mul_left _ (by omega : (σ₁.twistChar * σ₂.twistChar).conductorExp ≤
          σ₁.twistChar.conductorExp + σ₂.twistChar.conductorExp)).trans_eq (by ring)
private theorem list_sum_mul_right {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ) :
    (xs.map fun x ↦ f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x rest ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, add_mul]
private theorem list_sum_mul_left {α : Type*} (xs : List α) (c : ℕ) (f : α → ℕ) :
    (xs.map fun x ↦ c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, mul_add]
private theorem bhk_bilinear_sum_eq (π₁ π₂ : IsobaricRep p) : (π₁.constituents.map fun σ₁ ↦
        (π₂.constituents.map fun σ₂ ↦
          σ₂.spDim * constituentPairConductor σ₁ (IsobaricConstituent.ofChar 1) +
            σ₁.spDim * constituentPairConductor σ₂ (IsobaricConstituent.ofChar 1)).sum).sum =
      π₂.rank * conductor π₁ + π₁.rank * conductor π₂ := by
  have hc₁ : (π₁.constituents.map fun σ₁ ↦
      constituentPairConductor σ₁ (IsobaricConstituent.ofChar 1)).sum = conductor π₁ := by
    simp [conductor_eq_sum, constituentPairConductor_one_right]
  have hc₂ : (π₂.constituents.map fun σ₂ ↦
      constituentPairConductor σ₂ (IsobaricConstituent.ofChar 1)).sum = conductor π₂ := by
    simp [conductor_eq_sum, constituentPairConductor_one_right]
  simp only [List.sum_map_add, list_sum_mul_right, list_sum_mul_left, hc₁, hc₂]
  rfl
/-- Explicit Bushnell--Henniart--Kutzko conductor upper bound for all ranks $n, m \ge 1$. -/
theorem rankinConductor_le_bhk (π₁ π₂ : IsobaricRep p) :
    rankinConductor π₁ π₂ ≤ π₂.rank * conductor π₁ + π₁.rank * conductor π₂ := by
  rw [rankinConductor, ← bhk_bilinear_sum_eq π₁ π₂]
  exact List.sum_le_sum fun σ₁ _ ↦ List.sum_le_sum fun σ₂ _ ↦ constituentPairConductor_le_bhk σ₁ σ₂
/-- Exact conductor equality $f(\pi_1 \times \pi_2) = n f(\pi_2)$ when $\pi_1$ is unramified. -/
theorem rankinConductor_of_isUnramified_left {π₁ : IsobaricRep p}
    (h₁ : π₁.IsUnramified) (π₂ : IsobaricRep p) :
    rankinConductor π₁ π₂ = π₁.rank * conductor π₂ := by
  rw [rankinConductor]
  have hrow : ∀ σ₁ ∈ π₁.constituents,
      (π₂.constituents.map fun σ₂ ↦ constituentPairConductor σ₁ σ₂).sum =
        σ₁.spDim * conductor π₂ := by
    intro σ₁ hσ₁
    rcases h₁ σ₁ hσ₁ with ⟨hd₁, hunr⟩
    rw [SmoothQuasiChar.IsUnramified] at hunr
    rw [hd₁, one_mul, conductor_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun σ₂ _ ↦ ?_)
    rw [constituentPairConductor_eq_ite, hd₁, one_mul, Nat.min_eq_left σ₂.spDim_pos]
    have hce_eq : (σ₁.twistChar * σ₂.twistChar).conductorExp = σ₂.twistChar.conductorExp := by
      by_cases h₂ : σ₂.twistChar.conductorExp = 0
      · have hle := SmoothQuasiChar.conductorExp_mul_le_max σ₁.twistChar σ₂.twistChar
        omega
      · exact SmoothQuasiChar.condExp_mul_of_lt (by omega)
    rw [hce_eq]
  rw [List.map_congr_left hrow, list_sum_mul_right, ← IsobaricRep.rank]
/-- Disjoint-slope Bushnell--Henniart--Kutzko equality. -/
theorem rankinConductor_eq_mul_of_maxCharExp_lt (π₁ π₂ : IsobaricRep p)
    (hlt : ∀ σ₁ ∈ π₁.constituents, ∀ σ₂ ∈ π₂.constituents,
      σ₁.twistChar.conductorExp < σ₂.twistChar.conductorExp) :
    rankinConductor π₁ π₂ = π₁.rank * conductor π₂ := by
  rw [rankinConductor]
  have hrow : ∀ σ₁ ∈ π₁.constituents,
      (π₂.constituents.map fun σ₂ ↦ constituentPairConductor σ₁ σ₂).sum =
        σ₁.spDim * conductor π₂ := by
    intro σ₁ hσ₁
    rw [conductor_eq_sum, ← list_sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun σ₂ hσ₂ ↦ ?_)
    have hstrict := hlt σ₁ hσ₁ σ₂ hσ₂
    have hne : σ₂.twistChar.conductorExp ≠ 0 := by omega
    rw [constituentPairConductor_eq_ite, SmoothQuasiChar.condExp_mul_of_lt hstrict]
    simp only [hne, ↓reduceIte, mul_assoc]
  rw [List.map_congr_left hrow, list_sum_mul_right, ← IsobaricRep.rank]
private theorem constituentPairConductor_self_contragredient (σ : IsobaricConstituent p) :
    constituentPairConductor σ σ.contragredient = σ.spDim * (σ.spDim - 1) := by
  rw [constituentPairConductor_eq_ite, IsobaricConstituent.contragredient_spDim,
    IsobaricConstituent.dual_twistChar, SmoothQuasiChar.conductorExp_mul_inv_self]
  simp only [↓reduceIte, min_self]
  rw [Nat.mul_sub_left_distrib, mul_one]
/-- Exact self-contragredient conductor of a single Steinberg block: $f = n$. -/
theorem selfRankinConductor_steinberg_eq (σ : IsobaricConstituent p) :
    rankinConductor (IsobaricRep.ofConstituent σ)
        (IsobaricRep.ofConstituent σ).contragredient = σ.spDim * (σ.spDim - 1) := by
  simp [rankinConductor, constituentPairConductor_self_contragredient]
/-- General lower bound $f \ge \sum_{\sigma \in \pi} d_\sigma$ on self-contragredient. -/
theorem selfRankinConductor_lower_bound (π : IsobaricRep p) :
    (π.constituents.map fun σ ↦ σ.spDim * (σ.spDim - 1)).sum ≤
      rankinConductor π π.contragredient := by
  rw [rankinConductor, IsobaricRep.contragredient_constituents]
  refine List.sum_le_sum fun σ hσ ↦ ?_
  rw [← constituentPairConductor_self_contragredient σ, List.map_map]
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hσ)
private theorem list_row_sum_add_le {α : Type*} (xs : List α) (d : α → ℕ) (f : α → α → ℕ) (a : ℕ)
    (x : α) (hx : x ∈ xs) (hdiag : f x x + d x * a ≤ d x * d x * a)
    (hall : ∀ y ∈ xs, f x y ≤ d x * d y * a) :
    (xs.map (f x)).sum + d x * a ≤ d x * (xs.map d).sum * a := by
  induction xs with
  | nil => nomatch hx
  | cons y rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hrest := List.sum_le_sum (l := rest) (g := fun z ↦ d x * d z * a)
        fun z hz ↦ hall z (List.mem_cons_of_mem x hz)
      rw [list_sum_mul_right, list_sum_mul_left] at hrest
      exact (by omega : f x x + (rest.map (f x)).sum + d x * a =
        (f x x + d x * a) + (rest.map (f x)).sum).trans_le
        ((Nat.add_le_add hdiag hrest).trans_eq (by ring))
    · rw [add_assoc]
      exact (Nat.add_le_add (hall y List.mem_cons_self)
        (ih hmem fun z hz ↦ hall z (List.mem_cons_of_mem y hz))).trans_eq (by ring)
/-- Bushnell--Henniart--Kutzko $ f$ self-contragredient conductor upper bound for. -/
theorem selfRankinCond_le_of_uniformDepth (π : IsobaricRep p) {a : ℕ}
    (ha : 1 ≤ a) (hunif : ∀ σ ∈ π.constituents, σ.twistChar.conductorExp = a) :
    rankinConductor π π.contragredient ≤ (π.rank - 1) * conductor π := by
  have hcond : conductor π = π.rank * a := by
    rw [conductor_eq_sum, IsobaricRep.rank, ← list_sum_mul_right]
    refine congrArg List.sum (List.map_congr_left fun σ hσ ↦ ?_)
    have hne : a ≠ 0 := by omega
    rw [hunif σ hσ]
    simp only [hne, ↓reduceIte]
  refine Nat.le_of_add_le_add_right (b := π.rank * a) ?_
  have hrhs : (π.rank - 1) * conductor π + π.rank * a = π.rank * (π.rank * a) := by
    rw [hcond, show π.rank * (π.rank * a) = (π.rank - 1 + 1) * (π.rank * a) by
      rw [Nat.sub_add_cancel π.rank_pos]]
    ring
  have hlhs : rankinConductor π π.contragredient + π.rank * a =
      (π.constituents.map fun σ₁ ↦
        (π.constituents.map fun σ₂ ↦ constituentPairConductor σ₁ σ₂.contragredient).sum +
          σ₁.spDim * a).sum := by
    rw [rankinConductor, IsobaricRep.contragredient_constituents, IsobaricRep.rank,
      ← list_sum_mul_right, ← List.sum_map_add]
    simp only [List.map_map, Function.comp_def]
  rw [hlhs, hrhs, IsobaricRep.rank]
  refine (List.sum_le_sum fun σ₁ hσ₁ ↦ list_row_sum_add_le π.constituents IsobaricConstituent.spDim
    (fun u v ↦ constituentPairConductor u v.contragredient) a σ₁ hσ₁ ?_ fun σ₂ hσ₂ ↦ ?_).trans_eq
    (by rw [list_sum_mul_right, list_sum_mul_right, mul_assoc])
  · rw [constituentPairConductor_self_contragredient]
    calc
      σ₁.spDim * (σ₁.spDim - 1) + σ₁.spDim * a ≤ σ₁.spDim * (σ₁.spDim - 1) * a + σ₁.spDim * a :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ha) _
      _ = σ₁.spDim * (σ₁.spDim - 1 + 1) * a := by ring
      _ = σ₁.spDim * σ₁.spDim * a := by rw [Nat.sub_add_cancel σ₁.spDim_pos]
  · rw [constituentPairConductor_eq_ite, IsobaricConstituent.contragredient_spDim,
      IsobaricConstituent.dual_twistChar]
    by_cases h0 : (σ₁.twistChar * σ₂.twistChar⁻¹).conductorExp = 0
    · simp only [h0, ↓reduceIte]
      exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ ha)
    · simp only [h0, ↓reduceIte]
      have hmax := SmoothQuasiChar.conductorExp_mul_le_max σ₁.twistChar (σ₂.twistChar⁻¹)
      rw [SmoothQuasiChar.conductorExp_inv, hunif σ₁ hσ₁, hunif σ₂ hσ₂, max_self] at hmax
      exact Nat.mul_le_mul_left _ hmax
/-- Whenever $\pi$ contains a constituent with ramified character $a \ge 1$, diagonal. -/
theorem selfRankinCond_drop_of_ramified (π : IsobaricRep p)
    (hram : ∃ σ ∈ π.constituents, 0 < σ.twistChar.conductorExp) :
    rankinConductor π π.contragredient < 2 * π.rank * conductor π := by
  rcases hram with ⟨σ₀, hσ₀, hpos₀⟩
  have hrhs : (π.constituents.map fun σ₁ ↦ (π.constituents.map fun σ₂ ↦
        σ₂.contragredient.spDim * constituentPairConductor σ₁ (IsobaricConstituent.ofChar 1) +
          σ₁.spDim * constituentPairConductor σ₂.contragredient
            (IsobaricConstituent.ofChar 1)).sum).sum = 2 * π.rank * conductor π := by
    have hbhk := bhk_bilinear_sum_eq π π.contragredient
    simp only [IsobaricRep.contragredient_constituents, List.map_map, Function.comp_def,
      IsobaricRep.rank_contragredient, conductor_contragredient] at hbhk
    linarith
  rw [← hrhs, rankinConductor, IsobaricRep.contragredient_constituents]
  simp only [List.map_map, Function.comp_def]
  refine List.sum_lt_sum _ _
    (fun σ₁ _ ↦ List.sum_le_sum fun σ₂ _ ↦ constituentPairConductor_le_bhk σ₁ σ₂.contragredient)
    ⟨σ₀, hσ₀, List.sum_lt_sum _ _
      (fun σ₂ _ ↦ constituentPairConductor_le_bhk σ₀ σ₂.contragredient) ⟨σ₀, hσ₀, ?_⟩⟩
  rw [constituentPairConductor_self_contragredient, constituentPairConductor_one_right,
    constituentPairConductor_one_right, IsobaricConstituent.contragredient_spDim,
    IsobaricConstituent.dual_twistChar, SmoothQuasiChar.conductorExp_inv]
  simp only [hpos₀.ne', ↓reduceIte]
  have hd : 1 ≤ σ₀.spDim := σ₀.spDim_pos
  have hlt1 := (Nat.mul_lt_mul_left hd).mpr (Nat.sub_lt hd zero_lt_one)
  have hle2 : σ₀.spDim * σ₀.spDim ≤ σ₀.spDim * (σ₀.spDim * σ₀.twistChar.conductorExp) := by
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ hpos₀
  omega
/-- Strict positivity of the local analytic conductor $Q(\pi_1 \times \pi_2, t) > 0$. -/
theorem analyticConductor_pos (π₁ π₂ : IsobaricRep p) (t : ℝ) : 0 < analyticConductor π₁ π₂ t := by
  rw [analyticConductor]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _) (pow_pos (by positivity) _)
omit [Fact p.Prime] in
/-- Multiplicativity of the analytic conductor across isobaric parabolic induction. -/
@[scoped simp] theorem analyticConductor_isobaricSum_left (τ₁ τ₂ π₂ : IsobaricRep p) (t : ℝ) :
    analyticConductor (τ₁.isobaricSum τ₂) π₂ t =
      analyticConductor τ₁ π₂ t * analyticConductor τ₂ π₂ t := by
  rw [analyticConductor, analyticConductor, analyticConductor,
    rankinConductor_isobaricSum_left, IsobaricRep.rank_isobaricSum, pow_add, add_mul, pow_add]
  ring
/-- Bushnell--Henniart--Kutzko submultiplicativity of the local analytic conductor. -/
theorem analyticConductor_le_bhk_pow (π₁ π₂ : IsobaricRep p) (t : ℝ) : analyticConductor π₁ π₂ t ≤
      analyticConductor π₁ (IsobaricRep.ofChar 1) t ^ π₂.rank *
        analyticConductor π₂ (IsobaricRep.ofChar 1) t ^ π₁.rank := by
  rw [analyticConductor, analyticConductor, analyticConductor,
    IsobaricRep.rank_ofChar, mul_one, mul_one, ← conductor, ← conductor,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  have hrew : (p : ℝ) ^ (conductor π₁ * π₂.rank) * (1 + |t|) ^ (π₁.rank * π₂.rank) *
        ((p : ℝ) ^ (conductor π₂ * π₁.rank) * (1 + |t|) ^ (π₂.rank * π₁.rank)) =
      (p : ℝ) ^ (π₂.rank * conductor π₁ + π₁.rank * conductor π₂) *
        (1 + |t|) ^ (2 * (π₁.rank * π₂.rank)) := by
    rw [pow_add, two_mul, pow_add, mul_comm π₂.rank (conductor π₁), mul_comm π₁.rank (conductor π₂),
      mul_comm π₂.rank π₁.rank]
    ring
  rw [hrew]
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  exact mul_le_mul (pow_le_pow_right₀ hp1 (rankinConductor_le_bhk π₁ π₂))
    (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega)) (by positivity) (by positivity)
end LocalFactors
end RepresentationTheory.PadicGroups.RankinEpsilonTwist
