module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Polarized CM Character Twists and Endoscopic Rank-Three Unitary Packets

Following Clozel, Harris, and Taylor (Publ. Math. IHES 108 (2008), Section 4.1), Harris,
Shepherd-Barron, and Taylor (Ann. of Math. 171 (2010), Section 1), and Bellaiche and Chenevier
(Ann. Sci. Ec. Norm. Sup. 37 (2004) and Asterisque 324 (2009), Chapter 6), we formalize CM
conjugation `conjChar`, norms `normChar`, Hilbert-90 twists `antiCycRatio` and `antiCycTwist` on
`CmNormTarget`, local sign parity `IsCompatibleCmSign`, split characters `splitPlaceChar`,
contragredients `contragredientHom` and `conjContragredient`, symplectic shears `symplecticTwo` and
`upperShearGlTwo`, rank-two twist polarization `PolarizedTwistPair`, rank-three endoscopic assembly
`EndoscopicPacket` and `endoPacketRep`, weight chambers `HodgeWeightTriple`, ground realizations
over `ZMod 5`, `ZMod 7`, `ZMod 11`, and `ℤ`, and four sharpness theorems.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.PolarizedCmTwist

private theorem zmod_zero (n : ℕ) : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
private theorem zmod_natCast_ne {n a b : ℕ} (hab : a % n ≠ b % n) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact hab hv
private theorem char_mul_one {G R : Type*} [Group G] [CommRing R] (χ : G →* Rˣ) : χ * 1 = χ :=
  MonoidHom.ext fun g ↦ mul_one (χ g)
private theorem char_one_mul {G R : Type*} [Group G] [CommRing R] (χ : G →* Rˣ) : 1 * χ = χ :=
  MonoidHom.ext fun g ↦ one_mul (χ g)
private theorem char_mul_inv {G R : Type*} [Group G] [CommRing R] (χ : G →* Rˣ) : χ * χ⁻¹ = 1 :=
  MonoidHom.ext fun g ↦ mul_inv_cancel (χ g)
private theorem matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
private theorem matrix_fin3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22
private theorem dotProduct_mulVec_quad {n R : Type*} [Fintype n] [CommRing R]
    (A P B : Matrix n n R) (u v : n → R) :
    dotProduct (A.mulVec u) (P.mulVec (B.mulVec v)) =
      dotProduct u ((A.transpose * P * B).mulVec v) := by
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
/-! 1. CM Conjugation Involutions, Norm Constraints, and Anti-Cyclotomic Twists -/
/-- Specification of a CM norm equation `ψ · ψ^c = ε^w` for a group `G` and ring `R`. -/
@[scoped ext] structure CmNormTarget (G R : Type*) [Group G] [CommRing R] where
  /-- The CM conjugation group endomorphism `c : G →* G`. -/
  conj : G →* G
  /-- The base cyclotomic or multiplier character `ε : G →* Rˣ`. -/
  cycChar : G →* Rˣ
  /-- The prescribed integer norm weight `w : ℤ`. -/
  weight : ℤ
section CmNorm
variable {G R : Type*} [Group G] [CommRing R]
/-- Conjugate character `ψ^c(g) = ψ(c(g))` along a group endomorphism `c : G →* G`. -/
def conjChar (c : G →* G) (ψ : G →* Rˣ) : G →* Rˣ := ψ.comp c
private theorem conjChar_apply (c : G →* G) (ψ : G →* Rˣ) (g : G) : conjChar c ψ g = ψ (c g) := rfl
/-- Norm product character `N_c(ψ)(g) = ψ(g) · ψ(c(g))` valued in `Rˣ`. -/
def normChar (c : G →* G) (ψ : G →* Rˣ) : G →* Rˣ where
  toFun g := ψ g * ψ (c g)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    exact mul_mul_mul_comm (ψ g) (ψ h) (ψ (c g)) (ψ (c h))
/-- Pointwise evaluation of `normChar`. -/
@[scoped simp] theorem normChar_apply (c : G →* G) (ψ : G →* Rˣ) (g : G) :
    normChar c ψ g = ψ g * ψ (c g) := rfl
/-- Hilbert-90 anti-cyclotomic ratio character `(φ / φ^c)(g) = φ(g) · (φ(c(g)))⁻¹` in `Rˣ`. -/
def antiCycRatio (c : G →* G) (φ : G →* Rˣ) : G →* Rˣ where
  toFun g := φ g * (φ (c g))⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv]
    exact mul_mul_mul_comm (φ g) (φ h) (φ (c g))⁻¹ (φ (c h))⁻¹
/-- Pointwise evaluation of `antiCycRatio`. -/
@[scoped simp] theorem antiCycRatio_apply (c : G →* G) (φ : G →* Rˣ) (g : G) :
    antiCycRatio c φ g = φ g * (φ (c g))⁻¹ := rfl
/-- Anti-cyclotomic twist `ψ · (φ / φ^c)` of a character `ψ` by `φ / φ^c`. -/
def antiCycTwist (c : G →* G) (ψ φ : G →* Rˣ) : G →* Rˣ := ψ * antiCycRatio c φ
private theorem antiCycTwist_apply (c : G →* G) (ψ φ : G →* Rˣ) (g : G) :
    antiCycTwist c ψ φ g = ψ g * (φ g * (φ (c g))⁻¹) := rfl
/-- Integer power `χ^m` of a unit-valued character `χ : G →* Rˣ`. -/
def zpowChar (χ : G →* Rˣ) (m : ℤ) : G →* Rˣ where
  toFun g := χ g ^ m
  map_one' := by simp
  map_mul' g h := by rw [map_mul, mul_zpow]
/-- Pointwise evaluation of `zpowChar`. -/
@[scoped simp] theorem zpowChar_apply (χ : G →* Rˣ) (m : ℤ) (g : G) :
    zpowChar χ m g = χ g ^ m := rfl
/-- Target norm character `g ↦ ε(g)^w` prescribed by a `CmNormTarget`. -/
def targetNormChar (T : CmNormTarget G R) : G →* Rˣ := zpowChar T.cycChar T.weight
private theorem targetNormChar_apply (T : CmNormTarget G R) (g : G) :
    targetNormChar T g = T.cycChar g ^ T.weight := rfl
/-- Involution and conjugation-invariance laws `c(c(g)) = g` and `ε(c(g)) = ε(g)`. -/
def IsCmTarget (T : CmNormTarget G R) : Prop :=
  (∀ g : G, T.conj (T.conj g) = g) ∧ (∀ g : G, T.cycChar (T.conj g) = T.cycChar g)
/-- Anti-cyclotomic character condition `N_c(ν) = 1`. -/
def IsAntiCyclotomic (c : G →* G) (ν : G →* Rˣ) : Prop := normChar c ν = 1
/-- Norm equation `ψ · ψ^c = ε^w` attached to a `CmNormTarget`. -/
def SolvesCmNorm (T : CmNormTarget G R) (ψ : G →* Rˣ) : Prop :=
  normChar T.conj ψ = targetNormChar T
/-- Local fixed-point square-compatibility condition of Clozel--Harris--Taylor Lemma 4.1.4. -/
def IsCompatibleCmSign (T : CmNormTarget G R) (g₀ : G) : Prop :=
  T.conj g₀ = g₀ ∧ ∃ u : Rˣ, u ^ 2 = T.cycChar g₀ ^ T.weight
/-- Applying `conjChar` twice along an involutive endomorphism `c` recovers `ψ`. -/
theorem conjChar_conjChar {c : G →* G} (hc : ∀ g : G, c (c g) = g) (ψ : G →* Rˣ) :
    conjChar c (conjChar c ψ) = ψ := MonoidHom.ext fun g ↦ congrArg ψ (hc g)
/-- The norm character `normChar c ψ` is invariant under `conjChar c` when `c` is involutive. -/
theorem conjChar_normChar {c : G →* G} (hc : ∀ g : G, c (c g) = g) (ψ : G →* Rˣ) :
    conjChar c (normChar c ψ) = normChar c ψ := by
  ext g : 1
  simp only [conjChar_apply, normChar_apply, hc g]
  exact mul_comm (ψ (c g)) (ψ g)
/-- Under `IsCmTarget T`, `targetNormChar T` is invariant under `conjChar T.conj`. -/
theorem conjChar_targetNormChar {T : CmNormTarget G R} (hT : IsCmTarget T) :
    conjChar T.conj (targetNormChar T) = targetNormChar T := by
  ext g : 1
  simp only [conjChar_apply, targetNormChar_apply, hT.2 g]
/-- Multiplicativity of `normChar c` with respect to character multiplication. -/
theorem normChar_mul (c : G →* G) (ψ₁ ψ₂ : G →* Rˣ) :
    normChar c (ψ₁ * ψ₂) = normChar c ψ₁ * normChar c ψ₂ :=
  MonoidHom.ext fun g ↦ mul_mul_mul_comm (ψ₁ g) (ψ₂ g) (ψ₁ (c g)) (ψ₂ (c g))
/-- Every Hilbert-90 ratio `φ / φ^c` is anti-cyclotomic when `c` is an involution. -/
theorem isAntiCyclotomic_antiCycRatio {c : G →* G} (hc : ∀ g : G, c (c g) = g) (φ : G →* Rˣ) :
    IsAntiCyclotomic c (antiCycRatio c φ) := by
  rw [IsAntiCyclotomic]
  ext g : 1
  simp only [normChar_apply, antiCycRatio_apply, hc g, MonoidHom.one_apply]
  calc φ g * (φ (c g))⁻¹ * (φ (c g) * (φ g)⁻¹)
      = (φ g * (φ g)⁻¹) * ((φ (c g))⁻¹ * φ (c g)) := by
          rw [mul_comm (φ (c g)) (φ g)⁻¹]
          exact mul_mul_mul_comm (φ g) (φ (c g))⁻¹ (φ g)⁻¹ (φ (c g))
    _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
/-- Conjugating `antiCycRatio c φ` along an involution `c` inverts the character. -/
theorem conjChar_antiCycRatio {c : G →* G} (hc : ∀ g : G, c (c g) = g) (φ : G →* Rˣ) :
    conjChar c (antiCycRatio c φ) = (antiCycRatio c φ)⁻¹ := by
  ext g : 1
  simp only [conjChar_apply, antiCycRatio_apply, hc g, MonoidHom.inv_apply, mul_inv, inv_inv]
  exact mul_comm (φ (c g)) (φ g)⁻¹
/-- Twisting a solution `ψ` of `SolvesCmNorm T ψ` by `φ / φ^c` preserves `SolvesCmNorm T`. -/
theorem solvesCmNorm_antiCycTwist {T : CmNormTarget G R} {ψ : G →* Rˣ} (hT : IsCmTarget T)
    (hψ : SolvesCmNorm T ψ) (φ : G →* Rˣ) : SolvesCmNorm T (antiCycTwist T.conj ψ φ) := by
  rw [SolvesCmNorm, antiCycTwist, normChar_mul, hψ]
  have h1 : normChar T.conj (antiCycRatio T.conj φ) = 1 := isAntiCyclotomic_antiCycRatio hT.1 φ
  rw [h1, char_mul_one]
/-- Iterated anti-cyclotomic twisting composes multiplicatively in the auxiliary character `φ`. -/
theorem antiCycTwist_mul_comp (c : G →* G) (ψ φ₁ φ₂ : G →* Rˣ) :
    antiCycTwist c (antiCycTwist c ψ φ₁) φ₂ = antiCycTwist c ψ (φ₁ * φ₂) := by
  ext g : 1
  simp only [antiCycTwist_apply, MonoidHom.mul_apply, mul_inv]
  rw [mul_assoc (ψ g)]
  exact congrArg (ψ g * ·) (mul_mul_mul_comm (φ₁ g) (φ₁ (c g))⁻¹ (φ₂ g) (φ₂ (c g))⁻¹)
/-- Any two solutions `ψ₁, ψ₂` of `SolvesCmNorm T` differ by an anti-cyclotomic character. -/
theorem isAntiCyclotomic_div_of_solves {T : CmNormTarget G R} {ψ₁ ψ₂ : G →* Rˣ}
    (h₁ : SolvesCmNorm T ψ₁) (h₂ : SolvesCmNorm T ψ₂) :
    IsAntiCyclotomic T.conj (ψ₂ * ψ₁⁻¹) := by
  have hinv : normChar T.conj ψ₁⁻¹ = (normChar T.conj ψ₁)⁻¹ := by
    ext g : 1
    simp only [normChar_apply, MonoidHom.inv_apply, mul_inv]
  rw [IsAntiCyclotomic, normChar_mul, hinv, h₁, h₂, char_mul_inv]
/-- Given `SolvesCmNorm T ψ`, `ψ · ν` solves `SolvesCmNorm T` iff `ν` is anti-cyclotomic. -/
theorem solvesCmNorm_mul_antiCyc_iff {T : CmNormTarget G R} {ψ ν : G →* Rˣ}
    (hψ : SolvesCmNorm T ψ) : SolvesCmNorm T (ψ * ν) ↔ IsAntiCyclotomic T.conj ν := by
  rw [SolvesCmNorm, IsAntiCyclotomic, normChar_mul, hψ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, char_mul_one]⟩
  ext g : 1
  have hg : targetNormChar T g * normChar T.conj ν g = targetNormChar T g * 1 := by
    simpa [MonoidHom.mul_apply, MonoidHom.one_apply] using congrArg (fun f : G →* Rˣ ↦ f g) h
  exact mul_left_cancel hg
/-- Every solution `ψ` of `SolvesCmNorm T ψ` forces `IsCompatibleCmSign T g₀` on fixed points. -/
theorem compatibleCmSign_of_solves {T : CmNormTarget G R} {ψ : G →* Rˣ} (hψ : SolvesCmNorm T ψ)
    {g₀ : G} (hg₀ : T.conj g₀ = g₀) : IsCompatibleCmSign T g₀ := by
  refine ⟨hg₀, ψ g₀, ?_⟩
  have heval : normChar T.conj ψ g₀ = targetNormChar T g₀ := by rw [hψ]
  simpa only [normChar_apply, targetNormChar_apply, hg₀, ← sq] using heval
/-- Constructive solution in even weight `w = 2 * m`: `ε^m` solves `SolvesCmNorm T`. -/
theorem solvesCmNorm_even_weight {T : CmNormTarget G R} (hT : IsCmTarget T) (m : ℤ)
    (hw : T.weight = 2 * m) : SolvesCmNorm T (zpowChar T.cycChar m) := by
  rw [SolvesCmNorm]
  ext g : 1
  simp only [normChar_apply, zpowChar_apply, targetNormChar_apply, hT.2 g, hw, ← zpow_add, two_mul]
/-- Constructive odd-weight shift: `N_c(ψ₀) = ε` and `w = 2 * m + 1` solve `SolvesCmNorm T`. -/
theorem solvesCmNorm_odd_weight_shift {T : CmNormTarget G R} (hT : IsCmTarget T) {ψ₀ : G →* Rˣ}
    (hψ₀ : normChar T.conj ψ₀ = T.cycChar) (m : ℤ) (hw : T.weight = 2 * m + 1) :
    SolvesCmNorm T (ψ₀ * zpowChar T.cycChar m) := by
  rw [SolvesCmNorm, normChar_mul, hψ₀]
  ext g : 1
  simp only [MonoidHom.mul_apply, normChar_apply, zpowChar_apply, targetNormChar_apply, hT.2 g, hw]
  rw [← zpow_add, two_mul, zpow_add_one, mul_comm]
/-- Local parity criterion: `c(c₀) = c₀`, `ε(c₀) = -1`, `ψ(c₀) = 1`, `-1 ≠ 1` force even `w`. -/
theorem even_weight_of_neg_one_sign {T : CmNormTarget G R} {ψ : G →* Rˣ} (hψ : SolvesCmNorm T ψ)
    {c₀ : G} (hc₀ : T.conj c₀ = c₀) (hε : T.cycChar c₀ = -1)
    (hψc : ψ c₀ = 1) (hne : (-1 : Rˣ) ≠ 1) : Even T.weight := by
  have heval : normChar T.conj ψ c₀ = targetNormChar T c₀ := by rw [hψ]
  simp only [normChar_apply, targetNormChar_apply, hc₀, hψc, hε, mul_one] at heval
  rcases Int.even_or_odd T.weight with heven | ⟨k, hk⟩
  · exact heven
  · exfalso
    rw [hk, zpow_add, zpow_one, zpow_mul] at heval
    have hsq : ((-1 : Rˣ) ^ (2 : ℤ)) = 1 := neg_one_sq
    rw [hsq, one_zpow, one_mul] at heval
    exact hne heval.symm
end CmNorm

/-- Canonical `CmNormTarget` on a subgroup `H ≤ Γ` normalized by an order-two element `τ ∈ Γ`. -/
def galoisSubgroupCmTarget {Γ R : Type*} [Group Γ] [CommRing R] (H : Subgroup Γ) (τ : Γ)
    (hNorm : ∀ h ∈ H, τ * h * τ⁻¹ ∈ H) (ε : Γ →* Rˣ) (w : ℤ) : CmNormTarget H R where
  conj := ⟨⟨fun h ↦ ⟨τ * h.1 * τ⁻¹, hNorm h.1 h.2⟩, Subtype.ext (by simp)⟩,
    fun h₁ h₂ ↦ Subtype.ext (by
      dsimp
      group)⟩
  cycChar := ε.comp H.subtype
  weight := w
/-- For `τ ^ 2 = 1` normalizing `H ≤ Γ`, `galoisSubgroupCmTarget` satisfies `IsCmTarget`. -/
theorem isCmTarget_galoisSubgroupCmTarget {Γ R : Type*} [Group Γ] [CommRing R] (H : Subgroup Γ)
    {τ : Γ} (hτ : τ ^ 2 = 1) (hNorm : ∀ h ∈ H, τ * h * τ⁻¹ ∈ H) (ε : Γ →* Rˣ) (w : ℤ) :
    IsCmTarget (galoisSubgroupCmTarget H τ hNorm ε w) := by
  have hτ_inv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hτ)
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · change τ * (τ * h.1 * τ⁻¹) * τ⁻¹ = h.1
    rw [hτ_inv]
    calc τ * (τ * h.1 * τ) * τ = (τ * τ) * h.1 * (τ * τ) := by group
      _ = 1 * h.1 * 1 := by rw [← sq, hτ]
      _ = h.1 := by group
  · change ε (τ * h.1 * τ⁻¹) = ε h.1
    rw [map_mul, map_mul, map_inv, mul_comm (ε τ) (ε h.1), mul_assoc, mul_inv_cancel, mul_one]

/-- Swap involution `(u, v) ↦ (v, u)` on the split-place unit group `Rˣ × Rˣ`. -/
def swapInvolution (R : Type*) [CommRing R] : Rˣ × Rˣ →* Rˣ × Rˣ :=
  ⟨⟨fun p ↦ (p.2, p.1), rfl⟩, fun p q ↦ Prod.ext (Prod.snd_mul p q) (Prod.fst_mul p q)⟩
private theorem swapInvolution_apply (R : Type*) [CommRing R] (p : Rˣ × Rˣ) :
    swapInvolution R p = (p.2, p.1) := rfl
/-- Product character `(u, v) ↦ u · v` on `Rˣ × Rˣ`. -/
def splitProdChar (R : Type*) [CommRing R] : Rˣ × Rˣ →* Rˣ :=
  ⟨⟨fun p ↦ p.1 * p.2, by simp⟩, fun p q ↦ mul_mul_mul_comm p.1 q.1 p.2 q.2⟩
private theorem splitProdChar_apply (R : Type*) [CommRing R] (p : Rˣ × Rˣ) :
    splitProdChar R p = p.1 * p.2 := rfl
/-- Split-place algebraic character `(u, v) ↦ u^a · v^(w - a)` on `Rˣ × Rˣ`. -/
def splitPlaceChar (R : Type*) [CommRing R] (a w : ℤ) : Rˣ × Rˣ →* Rˣ where
  toFun p := p.1 ^ a * p.2 ^ (w - a)
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow]
    exact mul_mul_mul_comm (p.1 ^ a) (q.1 ^ a) (p.2 ^ (w - a)) (q.2 ^ (w - a))
private theorem splitPlaceChar_apply (R : Type*) [CommRing R] (a w : ℤ) (p : Rˣ × Rˣ) :
    splitPlaceChar R a w p = p.1 ^ a * p.2 ^ (w - a) := rfl
/-- Canonical split-place `CmNormTarget` `(swapInvolution R, splitProdChar R, w)` on `Rˣ × Rˣ`. -/
def splitCmTarget (R : Type*) [CommRing R] (w : ℤ) : CmNormTarget (Rˣ × Rˣ) R :=
  ⟨swapInvolution R, splitProdChar R, w⟩
/-- The split-place target `splitCmTarget R w` satisfies `IsCmTarget` for every `w : ℤ`. -/
theorem isCmTarget_splitCmTarget (R : Type*) [CommRing R] (w : ℤ) :
    IsCmTarget (splitCmTarget R w) :=
  ⟨fun p ↦ Prod.ext (congrArg Prod.fst (Eq.refl p)) (congrArg Prod.snd (Eq.refl p)),
   fun p ↦ mul_comm p.2 p.1⟩
/-- Conjugating `splitPlaceChar R a w` along `swapInvolution R` swaps `a` and `w - a`. -/
theorem conjChar_splitPlaceChar (R : Type*) [CommRing R] (a w : ℤ) :
    conjChar (swapInvolution R) (splitPlaceChar R a w) = splitPlaceChar R (w - a) w := by
  ext p : 1
  simp only [conjChar_apply, swapInvolution_apply, splitPlaceChar_apply, sub_sub_cancel]
  exact mul_comm (p.2 ^ a) (p.1 ^ (w - a))
/-- Norm identity `N_swap(splitPlaceChar R a w) = (splitProdChar R)^w` on `Rˣ × Rˣ`. -/
theorem normChar_splitPlaceChar (R : Type*) [CommRing R] (a w : ℤ) :
    normChar (swapInvolution R) (splitPlaceChar R a w) = zpowChar (splitProdChar R) w := by
  ext p : 1
  simp only [normChar_apply, swapInvolution_apply, splitPlaceChar_apply, zpowChar_apply,
    splitProdChar_apply]
  calc p.1 ^ a * p.2 ^ (w - a) * (p.2 ^ a * p.1 ^ (w - a))
      = (p.1 ^ a * p.1 ^ (w - a)) * (p.2 ^ (w - a) * p.2 ^ a) := by
          rw [mul_comm (p.2 ^ a) (p.1 ^ (w - a))]
          exact mul_mul_mul_comm (p.1 ^ a) (p.2 ^ (w - a)) (p.1 ^ (w - a)) (p.2 ^ a)
    _ = p.1 ^ (a + (w - a)) * p.2 ^ (w - a + a) := by rw [← zpow_add, ← zpow_add]
    _ = (p.1 * p.2) ^ w := by rw [add_sub_cancel, sub_add_cancel, mul_zpow]
/-- Every `splitPlaceChar R a w` constructively solves `SolvesCmNorm (splitCmTarget R w)`. -/
theorem solvesCmNorm_splitPlaceChar (R : Type*) [CommRing R] (a w : ℤ) :
    SolvesCmNorm (splitCmTarget R w) (splitPlaceChar R a w) := normChar_splitPlaceChar R a w
/-- Quotient of two split-place solutions equals an anti-cyclotomic ratio character. -/
theorem splitPlaceChar_div_eq_antiCyc (R : Type*) [CommRing R] (a b w : ℤ) :
    splitPlaceChar R a w * (splitPlaceChar R b w)⁻¹ =
      antiCycRatio (swapInvolution R) (splitPlaceChar R (a - b) (a - b)) := by
  ext p : 1
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, splitPlaceChar_apply, antiCycRatio_apply,
    swapInvolution_apply, sub_self, zpow_zero, mul_one, mul_inv]
  calc p.1 ^ a * p.2 ^ (w - a) * ((p.1 ^ b)⁻¹ * (p.2 ^ (w - b))⁻¹)
      = (p.1 ^ a * (p.1 ^ b)⁻¹) * (p.2 ^ (w - a) * (p.2 ^ (w - b))⁻¹) :=
          mul_mul_mul_comm (p.1 ^ a) (p.2 ^ (w - a)) (p.1 ^ b)⁻¹ (p.2 ^ (w - b))⁻¹
    _ = p.1 ^ (a - b) * p.2 ^ ((w - a) - (w - b)) := by rw [← zpow_sub, ← zpow_sub]
    _ = p.1 ^ (a - b) * (p.2 ^ (a - b))⁻¹ := by
          have hexp : (w - a) - (w - b) = -(a - b) := by ring
          rw [hexp, zpow_neg]
/-! 2. Conjugate-Dual Contragredient Representations and Self-Dual GL₂ Twist Polarization -/
/-- Canonical contragredient group automorphism `M ↦ (M⁻¹)ᵀ` on `Matrix.GeneralLinearGroup n R`. -/
def contragredientHom (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup n R →* Matrix.GeneralLinearGroup n R where
  toFun M := ⟨(M⁻¹).val.transpose, M.val.transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' M₁ M₂ := by
    have hinv : (M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹ := by group
    apply Units.ext
    change ((M₁ * M₂)⁻¹).val.transpose = (M₁⁻¹).val.transpose * (M₂⁻¹).val.transpose
    rw [hinv, Units.val_mul, Matrix.transpose_mul]
section PolarizedGl
variable {G n R : Type*} [Group G] [Fintype n] [DecidableEq n] [CommRing R]
/-- Applying `contragredientHom` twice is the identity on `GL_n(R)`. -/
theorem contragredientHom_involutive (M : Matrix.GeneralLinearGroup n R) :
    contragredientHom n R (contragredientHom n R M) = M :=
  Units.ext (Matrix.transpose_transpose M.val)
/-- Conjugate-contragredient representation `ρ^(⊥, J)(g) = J · (ρ(c(g))⁻¹)ᵀ · J⁻¹`. -/
def conjContragredient (c : G →* G) (J : Matrix.GeneralLinearGroup n R)
    (ρ : G →* Matrix.GeneralLinearGroup n R) : G →* Matrix.GeneralLinearGroup n R where
  toFun g := J * contragredientHom n R (ρ (c g)) * J⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    group
private theorem conjContragredient_val (c : G →* G) (J : Matrix.GeneralLinearGroup n R)
    (ρ : G →* Matrix.GeneralLinearGroup n R) (g : G) :
    (conjContragredient c J ρ g).val = J.val * (ρ (c g))⁻¹.val.transpose * (J⁻¹).val := rfl
/-- When `c` is involutive and `Jᵀ = ±J`, `conjContragredient c J` is an involution. -/
theorem conjContragredient_involutive {c : G →* G} (hc : ∀ g : G, c (c g) = g)
    {J : Matrix.GeneralLinearGroup n R} (hJ : J.val.transpose = J.val ∨ J.val.transpose = -J.val)
    (ρ : G →* Matrix.GeneralLinearGroup n R) :
    conjContragredient c J (conjContragredient c J ρ) = ρ := by
  ext g : 1
  apply Units.ext
  have hinv_inner : ((conjContragredient c J ρ (c g))⁻¹).val =
      J.val * (ρ (c (c g))).val.transpose * (J⁻¹).val := by
    have heq : (conjContragredient c J ρ (c g))⁻¹ =
        J * (contragredientHom n R (ρ (c (c g))))⁻¹ * J⁻¹ :=
      inv_eq_of_mul_eq_one_right (by
        change J * contragredientHom n R (ρ (c (c g))) * J⁻¹ * _ = 1
        group)
    rw [heq]
    rfl
  change J.val * ((conjContragredient c J ρ (c g))⁻¹).val.transpose * (J⁻¹).val = (ρ g).val
  rw [hinv_inner, hc g, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hJinv : (J⁻¹).val.transpose * J.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  obtain ⟨s, hs2, hJs⟩ : ∃ s : R, s * s = 1 ∧ J.val.transpose = s • J.val :=
    hJ.elim (fun h ↦ ⟨1, mul_one 1, by rw [h, one_smul]⟩)
      (fun h ↦ ⟨-1, by ring, by rw [h, neg_one_smul]⟩)
  have hJinv_s : (J⁻¹).val.transpose = s • (J⁻¹).val := by
    have h1 : s • ((J⁻¹).val.transpose * J.val) = 1 := by rwa [hJs, Matrix.mul_smul] at hJinv
    calc (J⁻¹).val.transpose = (s * s) • (((J⁻¹).val.transpose * J.val) * (J⁻¹).val) := by
            rw [hs2, one_smul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = s • ((s • ((J⁻¹).val.transpose * J.val)) * (J⁻¹).val) := by
            rw [Matrix.smul_mul, smul_smul]
      _ = s • (J⁻¹).val := by rw [h1, Matrix.one_mul]
  rw [hJs, hJinv_s]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
/-- Scalar twist `(ρ ⊗ ψ)(g) = ψ(g) • ρ(g)` of `ρ : G →* GL_n(R)` by `ψ : G →* Rˣ`. -/
def twistGlRep (ρ : G →* Matrix.GeneralLinearGroup n R) (ψ : G →* Rˣ) :
    G →* Matrix.GeneralLinearGroup n R where
  toFun g := ⟨(ψ g : R) • (ρ g).val, (((ψ g)⁻¹ : Rˣ) : R) • (ρ g)⁻¹.val,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_smul, Units.mul_inv],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul, Units.inv_mul]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := by
    apply Units.ext
    change (ψ (g * h) : R) • (ρ (g * h)).val = ((ψ g : R) • (ρ g).val) * ((ψ h : R) • (ρ h).val)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (ψ g : R) (ψ h : R)]
/-- Underlying matrix evaluation of `twistGlRep`. -/
@[scoped simp] theorem twistGlRep_val (ρ : G →* Matrix.GeneralLinearGroup n R) (ψ : G →* Rˣ)
    (g : G) : (twistGlRep ρ ψ g).val = (ψ g : R) • (ρ g).val := rfl
/-- Trace identity `tr((ρ ⊗ ψ)(g)) = ψ(g) · tr(ρ(g))` for `twistGlRep`. -/
theorem trace_twistGlRep (ρ : G →* Matrix.GeneralLinearGroup n R) (ψ : G →* Rˣ) (g : G) :
    ((twistGlRep ρ ψ g).val).trace = (ψ g : R) * ((ρ g).val).trace := by
  rw [twistGlRep_val, Matrix.trace_smul, smul_eq_mul]
/-- Determinant identity `det((ρ ⊗ ψ)(g)) = ψ(g)^|n| · det(ρ(g))` in `Rˣ`. -/
theorem det_twistGlRep (ρ : G →* Matrix.GeneralLinearGroup n R) (ψ : G →* Rˣ) (g : G) :
    Matrix.GeneralLinearGroup.det (twistGlRep ρ ψ g) =
      ψ g ^ Fintype.card n * Matrix.GeneralLinearGroup.det (ρ g) := by
  apply Units.ext
  change ((ψ g : R) • (ρ g).val).det = ((ψ g) ^ Fintype.card n : Rˣ) * ((ρ g).val).det
  rw [Matrix.det_smul, Units.val_pow_eq_pow_val]
end PolarizedGl
/-- Bilinear pairing `⟨u, v⟩_P = uᵀ P v` on `n → R` induced by `P : Matrix n n R`. -/
def bilinearPairing {n R : Type*} [Fintype n] [CommRing R] (P : Matrix n n R) (u v : n → R) : R :=
  dotProduct u (P.mulVec v)
private theorem bilinearPairing_apply {n R : Type*} [Fintype n] [CommRing R]
    (P : Matrix n n R) (u v : n → R) : bilinearPairing P u v = dotProduct u (P.mulVec v) := rfl
section PairingLaws
variable {G n R : Type*} [Group G] [Fintype n] [DecidableEq n] [CommRing R]
/-- Conjugate-dual polarization condition `⟨ρ(g) u, ρ(c(g)) v⟩_P = μ(g) ⟨u, v⟩_P`. -/
def IsPolarizedRep (c : G →* G) (P : Matrix n n R) (μ : G →* Rˣ)
    (ρ : G →* Matrix.GeneralLinearGroup n R) : Prop :=
  ∀ (g : G) (u v : n → R), bilinearPairing P ((ρ g).val.mulVec u) ((ρ (c g)).val.mulVec v) =
    (μ g : R) * bilinearPairing P u v
/-- Equivalence between `IsPolarizedRep c P μ ρ` and `ρ(g)ᵀ P ρ(c(g)) = μ(g) • P`. -/
theorem isPolarizedRep_iff_matrix (c : G →* G) (P : Matrix n n R) (μ : G →* Rˣ)
    (ρ : G →* Matrix.GeneralLinearGroup n R) :
    IsPolarizedRep c P μ ρ ↔ ∀ g : G, (ρ g).val.transpose * P * (ρ (c g)).val = (μ g : R) • P := by
  refine ⟨fun hpol g ↦ ?_, fun hmat g u v ↦ ?_⟩
  · ext i j
    have hij := hpol g (Pi.single i (1 : R)) (Pi.single j (1 : R))
    rw [bilinearPairing_apply, bilinearPairing_apply, dotProduct_mulVec_quad] at hij
    simpa [Matrix.mulVec_single, dotProduct_single] using hij
  · rw [bilinearPairing_apply, bilinearPairing_apply, dotProduct_mulVec_quad, hmat g,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- For `J · Jᵀ = 1` in `GL_n(R)`, `IsPolarizedRep c J.val μ ρ` iff `(ρ^(⊥, J) ⊗ μ) = ρ`. -/
theorem isPolarizedRep_iff_contragredient (c : G →* G) {J : Matrix.GeneralLinearGroup n R}
    (hJ : J.val * J.val.transpose = 1) (μ : G →* Rˣ) (ρ : G →* Matrix.GeneralLinearGroup n R) :
    IsPolarizedRep c J.val μ ρ ↔ twistGlRep (conjContragredient c J ρ) μ = ρ := by
  have hJT : J.val.transpose = (J⁻¹).val := by
    calc J.val.transpose = ((J⁻¹).val * J.val) * J.val.transpose := by
            rw [Units.inv_mul, Matrix.one_mul]
      _ = (J⁻¹).val * (J.val * J.val.transpose) := by rw [Matrix.mul_assoc]
      _ = (J⁻¹).val := by rw [hJ, Matrix.mul_one]
  have hJinvT : (J⁻¹).val.transpose = J.val := by rw [← hJT, Matrix.transpose_transpose]
  rw [isPolarizedRep_iff_matrix]
  refine ⟨fun hmat ↦ ?_, fun hrep g ↦ ?_⟩
  · ext g : 1
    apply Units.ext
    rw [twistGlRep_val, conjContragredient_val]
    have hg := congrArg Matrix.transpose (hmat g)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, hJT, ← Matrix.mul_assoc] at hg
    have hmul := congrArg ((ρ (c g))⁻¹.val.transpose * ·) hg
    have hcancel : (ρ (c g))⁻¹.val.transpose * (ρ (c g)).val.transpose = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcancel, Matrix.one_mul, Matrix.mul_smul] at hmul
    have hleft := congrArg (J.val * ·) hmul
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
      at hleft
    exact hleft.symm
  · have hg : (twistGlRep (conjContragredient c J ρ) μ g).val = (ρ g).val :=
      congrArg Units.val (congrFun (congrArg DFunLike.coe hrep) g)
    rw [twistGlRep_val, conjContragredient_val] at hg
    rw [← hg, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hJinvT, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    calc J.val * ((ρ (c g))⁻¹.val * J.val.transpose) * J.val * (ρ (c g)).val
        = J.val * (ρ (c g))⁻¹.val * (J.val.transpose * J.val) * (ρ (c g)).val := by
            simp only [Matrix.mul_assoc]
      _ = J.val * ((ρ (c g))⁻¹.val * (ρ (c g)).val) := by
            rw [hJT, Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = J.val := by rw [Units.inv_mul, Matrix.mul_one]
/-- Nondegeneracy uniqueness: for `J ∈ GL_n(R)`, equal left pairings imply `A = B`. -/
theorem unique_left_of_bilinearPairing_gl (J : Matrix.GeneralLinearGroup n R) {A B : Matrix n n R}
    (hAB : ∀ u v : n → R, bilinearPairing J.val (A.mulVec u) v =
      bilinearPairing J.val (B.mulVec u) v) : A = B := by
  have hAT : A.transpose * J.val = B.transpose * J.val := by
    ext i j
    have hij := hAB (Pi.single i (1 : R)) (Pi.single j (1 : R))
    have hqA := dotProduct_mulVec_quad A J.val 1 (Pi.single i (1 : R)) (Pi.single j (1 : R))
    have hqB := dotProduct_mulVec_quad B J.val 1 (Pi.single i (1 : R)) (Pi.single j (1 : R))
    rw [Matrix.one_mulVec, Matrix.mul_one] at hqA hqB
    rw [bilinearPairing_apply, bilinearPairing_apply, hqA, hqB] at hij
    simpa [Matrix.mulVec_single, dotProduct_single] using hij
  have hT : A.transpose = B.transpose := by
    calc A.transpose = (A.transpose * J.val) * (J⁻¹).val := by
            rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = (B.transpose * J.val) * (J⁻¹).val := by rw [hAT]
      _ = B.transpose := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← Matrix.transpose_transpose A, hT, Matrix.transpose_transpose]
/-- Scalar twisting shifts the polarization multiplier by `N_c(ψ)`. -/
theorem isPolarizedRep_twistGlRep {c : G →* G} {P : Matrix n n R} {η : G →* Rˣ}
    {ρ : G →* Matrix.GeneralLinearGroup n R} (hρ : IsPolarizedRep c P η ρ) (ψ : G →* Rˣ) :
    IsPolarizedRep c P (normChar c ψ * η) (twistGlRep ρ ψ) := by
  rw [isPolarizedRep_iff_matrix] at hρ ⊢
  intro g
  rw [twistGlRep_val, twistGlRep_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, hρ g, smul_smul, smul_smul, MonoidHom.mul_apply, normChar_apply,
    Units.val_mul, Units.val_mul, mul_assoc]
end PairingLaws

/-- Canonical rank-two symplectic matrix `J₂ = ![![0, 1], ![-1, 0]]` in `GL₂(R)`. -/
def symplecticTwo (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := by
    exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  inv_val := by
    exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
/-- Orthogonality `J₂ · J₂ᵀ = I₂` of `symplecticTwo R`. -/
theorem symplecticTwo_mul_transpose (R : Type*) [CommRing R] :
    (symplecticTwo R).val * (symplecticTwo R).val.transpose = 1 :=
  matrix_fin2_ext (by simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two])
/-- Universal rank-two symplectic determinant identity `Aᵀ J₂ A = det(A) • J₂`. -/
theorem transpose_mul_symplecticTwo_mul {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * (symplecticTwo R).val * A = A.det • (symplecticTwo R).val := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp [symplecticTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
/-- Explicit alternating formula `⟨A u, A v⟩_{J₂} = det(A) · (u₀ v₁ - u₁ v₀)`. -/
theorem bilinearPairing_symplecticTwo {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (u v : Fin 2 → R) : bilinearPairing (symplecticTwo R).val (A.mulVec u) (A.mulVec v) =
      A.det * (u 0 * v 1 - u 1 * v 0) := by
  rw [bilinearPairing_apply, dotProduct_mulVec_quad, transpose_mul_symplecticTwo_mul]
  simp [symplecticTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring
/-- Any `c`-invariant rank-two representation `π : G →* GL₂(R)` is `(c, J₂, det ∘ π)`-polarized. -/
theorem isPolarizedRep_of_conj_fixed_gl2 {G R : Type*} [Group G] [CommRing R] {c : G →* G}
    {π : G →* Matrix.GeneralLinearGroup (Fin 2) R} (hπ : ∀ g : G, π (c g) = π g) :
    IsPolarizedRep c (symplecticTwo R).val (Matrix.GeneralLinearGroup.det.comp π) π := by
  rw [isPolarizedRep_iff_matrix]
  intro g
  rw [hπ g]
  exact transpose_mul_symplecticTwo_mul (π g).val
private theorem upperShear_mul {R : Type*} [CommRing R] (a b : R) :
    Matrix.of ![![a, a - 1], ![0, 1]] * Matrix.of ![![b, b - 1], ![0, 1]] =
      Matrix.of ![![a * b, a * b - 1], ![0, 1]] := by
  refine matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two]) ?_
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring
/-- Non-scalar upper-triangular shear representation `g ↦ ![![α(g), α(g) - 1], ![0, 1]]`. -/
def upperShearGlTwo (R : Type*) [CommRing R] {G : Type*} [Group G]
    (α : G →* Rˣ) : G →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun g :=
    { val := Matrix.of ![![(α g : R), (α g : R) - 1], ![0, 1]]
      inv := Matrix.of ![![(((α g)⁻¹ : Rˣ) : R), (((α g)⁻¹ : Rˣ) : R) - 1], ![0, 1]]
      val_inv := by
        have hmul : (α g : R) * (((α g)⁻¹ : Rˣ) : R) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [upperShear_mul, hmul, sub_self]
        exact matrix_fin2_ext rfl rfl rfl rfl
      inv_val := by
        have hmul : (((α g)⁻¹ : Rˣ) : R) * (α g : R) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [upperShear_mul, hmul, sub_self]
        exact matrix_fin2_ext rfl rfl rfl rfl }
  map_one' := by exact Units.ext (matrix_fin2_ext (by simp) (by simp) (by simp) (by simp))
  map_mul' g h := by
    apply Units.ext
    change Matrix.of ![![(α (g * h) : R), (α (g * h) : R) - 1], ![0, 1]] = _
    rw [map_mul, Units.val_mul]
    exact (upperShear_mul (α g : R) (α h : R)).symm
/-- Determinant of `upperShearGlTwo R α g` equals `α g`. -/
@[scoped simp] theorem det_upperShearGlTwo (R : Type*) [CommRing R] {G : Type*} [Group G]
    (α : G →* Rˣ) (g : G) : Matrix.GeneralLinearGroup.det (upperShearGlTwo R α g) = α g := by
  apply Units.ext
  change (upperShearGlTwo R α g).val.det = (α g : R)
  simp [upperShearGlTwo, Matrix.det_fin_two]
/-- Trace of `upperShearGlTwo R α g` equals `α(g) + 1`. -/
@[scoped simp] theorem trace_upperShearGlTwo (R : Type*) [CommRing R] {G : Type*} [Group G]
    (α : G →* Rˣ) (g : G) : ((upperShearGlTwo R α g).val).trace = (α g : R) + 1 := by
  simp [upperShearGlTwo, Matrix.trace_fin_two]
/-- When `α(c(g)) = α(g)`, `upperShearGlTwo R α` is `(c, J₂, α)`-polarized. -/
theorem isPolarizedRep_upperShear_comp {G R : Type*} [Group G] [CommRing R] {c : G →* G}
    {α : G →* Rˣ} (hα : ∀ g : G, α (c g) = α g) :
    IsPolarizedRep c (symplecticTwo R).val α (upperShearGlTwo R α) := by
  have hdet : Matrix.GeneralLinearGroup.det.comp (upperShearGlTwo R α) = α :=
    MonoidHom.ext (det_upperShearGlTwo R α)
  have hpol : IsPolarizedRep c (symplecticTwo R).val
      (Matrix.GeneralLinearGroup.det.comp (upperShearGlTwo R α)) (upperShearGlTwo R α) := by
    refine isPolarizedRep_of_conj_fixed_gl2 fun g ↦ Units.ext ?_
    simp [upperShearGlTwo, hα g]
  rwa [hdet] at hpol

/-- Twist polarization data `(c, π, ψ, μ)` for a two-dimensional representation. -/
@[scoped ext] structure PolarizedTwistPair (G R : Type*) [Group G] [CommRing R] where
  /-- The CM conjugation group endomorphism `c : G →* G`. -/
  conj : G →* G
  /-- The untwisted two-dimensional representation `π : G →* GL₂(R)`. -/
  baseRep : G →* Matrix.GeneralLinearGroup (Fin 2) R
  /-- The polarizing CM character `ψ : G →* Rˣ`. -/
  twistChar : G →* Rˣ
  /-- The resulting conjugate-self-dual multiplier character `μ : G →* Rˣ`. -/
  multiplier : G →* Rˣ
/-- Twisted two-dimensional representation `π ⊗ ψ` associated to a `PolarizedTwistPair`. -/
def twistedPairRep {G R : Type*} [Group G] [CommRing R]
    (S : PolarizedTwistPair G R) : G →* Matrix.GeneralLinearGroup (Fin 2) R :=
  twistGlRep S.baseRep S.twistChar
/-- Compatibility laws for a `PolarizedTwistPair` (Harris--Shepherd-Barron--Taylor Lemma 1.2). -/
def IsPolarizedTwist {G R : Type*} [Group G] [CommRing R] (S : PolarizedTwistPair G R) : Prop :=
  (∀ g : G, S.conj (S.conj g) = g) ∧ (∀ g : G, S.baseRep (S.conj g) = S.baseRep g) ∧
    normChar S.conj S.twistChar * (Matrix.GeneralLinearGroup.det.comp S.baseRep) = S.multiplier
/-- Under `IsPolarizedTwist S`, `twistedPairRep S = π ⊗ ψ` is `(c, J₂, μ)`-polarized. -/
theorem isPolarizedRep_twistedPairRep {G R : Type*} [Group G] [CommRing R]
    {S : PolarizedTwistPair G R} (hS : IsPolarizedTwist S) :
    IsPolarizedRep S.conj (symplecticTwo R).val S.multiplier (twistedPairRep S) := by
  have htw := isPolarizedRep_twistGlRep (isPolarizedRep_of_conj_fixed_gl2 hS.2.1) S.twistChar
  rwa [hS.2.2] at htw
/-- Contragredient self-duality `(twistedPairRep S)^(⊥, J₂) ⊗ μ = twistedPairRep S`. -/
theorem twistedPairRep_eq_contragredient {G R : Type*} [Group G] [CommRing R]
    {S : PolarizedTwistPair G R} (hS : IsPolarizedTwist S) :
    twistGlRep (conjContragredient S.conj (symplecticTwo R) (twistedPairRep S)) S.multiplier =
      twistedPairRep S :=
  (isPolarizedRep_iff_contragredient S.conj (symplecticTwo_mul_transpose R) S.multiplier
    (twistedPairRep S)).mp (isPolarizedRep_twistedPairRep hS)
/-! 3. Bellaiche--Chenevier Endoscopic U(2) x U(1) Packet Assembly and Weight Shifts -/
/-- Explicit `(2, 1)` block-diagonal `3 × 3` matrix embedding `A` and scalar `d`. -/
def blockTwoOneMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (d : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![A 0 0, A 0 1, 0], ![A 1 0, A 1 1, 0], ![0, 0, d]]
private theorem blockTwoOneMatrix_one (R : Type*) [CommRing R] :
    blockTwoOneMatrix (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 :=
  matrix_fin3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem blockTwoOneMatrix_transpose {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (d : R) :
    (blockTwoOneMatrix A d).transpose = blockTwoOneMatrix A.transpose d :=
  matrix_fin3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
/-- Trace of `blockTwoOneMatrix A d` equals `A.trace + d`. -/
@[scoped simp] theorem trace_blockTwoOneMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (d : R) : (blockTwoOneMatrix A d).trace = A.trace + d := by
  simp [blockTwoOneMatrix, Matrix.trace_fin_three, Matrix.trace_fin_two]
/-- Determinant of `blockTwoOneMatrix A d` equals `A.det * d`. -/
@[scoped simp] theorem det_blockTwoOneMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (d : R) : (blockTwoOneMatrix A d).det = A.det * d := by
  simp [blockTwoOneMatrix, Matrix.det_fin_three, Matrix.det_fin_two]
  ring
/-- Multiplicativity of `(2, 1)` block-diagonal matrices. -/
theorem blockTwoOneMatrix_mul {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (d₁ d₂ : R) :
    blockTwoOneMatrix A₁ d₁ * blockTwoOneMatrix A₂ d₂ = blockTwoOneMatrix (A₁ * A₂) (d₁ * d₂) :=
  matrix_fin3_ext
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [blockTwoOneMatrix, Matrix.mul_apply, Fin.sum_univ_three])
/-- Invertible `(2, 1)` block-diagonal embedding `GL₂(R) × Rˣ → GL₃(R)`. -/
def blockTwoOneGl {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨blockTwoOneMatrix A.val (u : R), blockTwoOneMatrix (A⁻¹).val ((u⁻¹ : Rˣ) : R),
   by rw [blockTwoOneMatrix_mul, Units.mul_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
       blockTwoOneMatrix_one],
   by rw [blockTwoOneMatrix_mul, Units.inv_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
       blockTwoOneMatrix_one]⟩
private theorem blockTwoOneGl_val {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (u : Rˣ) :
    (blockTwoOneGl A u).val = blockTwoOneMatrix A.val (u : R) := rfl
/-- Multiplicativity of `blockTwoOneGl` in both factors. -/
theorem blockTwoOneGl_mul {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) R) (u₁ u₂ : Rˣ) :
    blockTwoOneGl (A₁ * A₂) (u₁ * u₂) = blockTwoOneGl A₁ u₁ * blockTwoOneGl A₂ u₂ :=
  Units.ext (blockTwoOneMatrix_mul A₁.val A₂.val (u₁ : R) (u₂ : R)).symm
/-- Rank-three block pairing matrix `J₃ = diag(J₂, 1) ∈ GL₃(R)`. -/
def endoPairingThree (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 3) R :=
  blockTwoOneGl (symplecticTwo R) 1
/-- Orthogonality `J₃ · J₃ᵀ = I₃` of `endoPairingThree R`. -/
theorem endoPairingThree_mul_transpose (R : Type*) [CommRing R] :
    (endoPairingThree R).val * (endoPairingThree R).val.transpose = 1 := by
  change blockTwoOneMatrix (symplecticTwo R).val 1 *
    (blockTwoOneMatrix (symplecticTwo R).val 1).transpose = 1
  rw [blockTwoOneMatrix_transpose, blockTwoOneMatrix_mul, symplecticTwo_mul_transpose, mul_one,
    blockTwoOneMatrix_one]

/-- Bellaiche--Chenevier endoscopic `U(2) × U(1)` rank-three packet `(c, π, ψ, χ₃, μ)`. -/
@[scoped ext] structure EndoscopicPacket (G R : Type*) [Group G] [CommRing R] where
  /-- The CM conjugation group endomorphism `c : G →* G`. -/
  conj : G →* G
  /-- The untwisted two-dimensional representation `π : G →* GL₂(R)`. -/
  twoRep : G →* Matrix.GeneralLinearGroup (Fin 2) R
  /-- The polarizing CM twist character `ψ : G →* Rˣ` on the two-dimensional block. -/
  cmTwist : G →* Rˣ
  /-- The rank-one endoscopic companion character `χ₃ : G →* Rˣ`. -/
  lineChar : G →* Rˣ
  /-- The common conjugate-self-dual multiplier character `μ : G →* Rˣ`. -/
  multiplier : G →* Rˣ
section EndoPacket
variable {G R : Type*} [Group G] [CommRing R]
/-- Assembled rank-three endoscopic representation `ρ_endo = (π ⊗ ψ) ⊕ χ₃ : G →* GL₃(R)`. -/
def endoPacketRep (P : EndoscopicPacket G R) : G →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun g := blockTwoOneGl (twistGlRep P.twoRep P.cmTwist g) (P.lineChar g)
  map_one' := by
    apply Units.ext
    simp only [map_one, blockTwoOneGl_val, Units.val_one]
    exact blockTwoOneMatrix_one R
  map_mul' g h := by
    rw [map_mul, map_mul]
    exact blockTwoOneGl_mul _ _ _ _
/-- Bellaiche--Chenevier endoscopic trace formula `tr(ρ_endo(g)) = ψ(g) · tr(π(g)) + χ₃(g)`. -/
@[scoped simp] theorem trace_endoPacketRep (P : EndoscopicPacket G R) (g : G) :
    ((endoPacketRep P g).val).trace =
      (P.cmTwist g : R) * ((P.twoRep g).val).trace + (P.lineChar g : R) := by
  change (blockTwoOneMatrix (twistGlRep P.twoRep P.cmTwist g).val (P.lineChar g : R)).trace = _
  rw [trace_blockTwoOneMatrix, trace_twistGlRep]
/-- Determinant formula `det(ρ_endo(g)) = ψ(g)^2 · det(π(g)) · χ₃(g)` in `Rˣ`. -/
@[scoped simp] theorem det_endoPacketRep (P : EndoscopicPacket G R) (g : G) :
    Matrix.GeneralLinearGroup.det (endoPacketRep P g) =
      P.cmTwist g ^ 2 * Matrix.GeneralLinearGroup.det (P.twoRep g) * P.lineChar g := by
  apply Units.ext
  change (blockTwoOneMatrix (twistGlRep P.twoRep P.cmTwist g).val (P.lineChar g : R)).det = _
  rw [det_blockTwoOneMatrix, twistGlRep_val, Matrix.det_smul, Fintype.card_fin]
  simp [Units.val_mul]
/-- Joint polarization predicate for an `EndoscopicPacket`. -/
def IsPolarizedPacket (P : EndoscopicPacket G R) : Prop :=
  (∀ g : G, P.conj (P.conj g) = g) ∧
    IsPolarizedRep P.conj (symplecticTwo R).val P.multiplier (twistGlRep P.twoRep P.cmTwist) ∧
    normChar P.conj P.lineChar = P.multiplier
/-- Assembling an `EndoscopicPacket` from a `PolarizedTwistPair` and `χ₃` with `N_c(χ₃) = μ`. -/
theorem isPolarizedPacket_of_twistPair {S : PolarizedTwistPair G R} (hS : IsPolarizedTwist S)
    {χ₃ : G →* Rˣ} (hχ₃ : normChar S.conj χ₃ = S.multiplier) :
    IsPolarizedPacket ⟨S.conj, S.baseRep, S.twistChar, χ₃, S.multiplier⟩ :=
  ⟨hS.1, isPolarizedRep_twistedPairRep hS, hχ₃⟩
/-- Bidirectional characterization of `(c, J₃, μ)`-polarization on `endoPacketRep P`. -/
theorem isPolarizedRep_endoPacket_iff (P : EndoscopicPacket G R) :
    IsPolarizedRep P.conj (endoPairingThree R).val P.multiplier (endoPacketRep P) ↔
      IsPolarizedRep P.conj (symplecticTwo R).val P.multiplier (twistGlRep P.twoRep P.cmTwist) ∧
        normChar P.conj P.lineChar = P.multiplier := by
  rw [isPolarizedRep_iff_matrix, isPolarizedRep_iff_matrix]
  have hblock : ∀ g : G, (endoPacketRep P g).val.transpose * (endoPairingThree R).val *
        (endoPacketRep P (P.conj g)).val =
      blockTwoOneMatrix ((twistGlRep P.twoRep P.cmTwist g).val.transpose * (symplecticTwo R).val *
          (twistGlRep P.twoRep P.cmTwist (P.conj g)).val)
        ((P.lineChar g : R) * (P.lineChar (P.conj g) : R)) := by
    intro g
    change (blockTwoOneMatrix (twistGlRep P.twoRep P.cmTwist g).val (P.lineChar g : R)).transpose *
      blockTwoOneMatrix (symplecticTwo R).val 1 *
      blockTwoOneMatrix (twistGlRep P.twoRep P.cmTwist (P.conj g)).val
        (P.lineChar (P.conj g) : R) = _
    rw [blockTwoOneMatrix_transpose, blockTwoOneMatrix_mul, blockTwoOneMatrix_mul, mul_one]
  have hsmul : ∀ g : G, (P.multiplier g : R) • (endoPairingThree R).val =
      blockTwoOneMatrix ((P.multiplier g : R) • (symplecticTwo R).val) (P.multiplier g : R) :=
    fun g ↦ matrix_fin3_ext rfl rfl (mul_zero _) rfl rfl (mul_zero _)
      (mul_zero _) (mul_zero _) (mul_one _)
  refine ⟨fun h ↦ ⟨fun g ↦ ?_, ?_⟩, fun ⟨h2, h1⟩ g ↦ ?_⟩
  · have hg := h g
    rw [hblock g, hsmul g] at hg
    exact matrix_fin2_ext (congrFun (congrFun hg 0) 0) (congrFun (congrFun hg 0) 1)
      (congrFun (congrFun hg 1) 0) (congrFun (congrFun hg 1) 1)
  · ext g : 1
    apply Units.ext
    have hg := h g
    rw [hblock g, hsmul g] at hg
    exact congrFun (congrFun hg 2) 2
  · rw [hblock g, hsmul g, h2 g]
    have hu : normChar P.conj P.lineChar g = P.multiplier g := by rw [h1]
    rw [show (P.lineChar g : R) * (P.lineChar (P.conj g) : R) = (P.multiplier g : R) from
      congrArg Units.val hu]
/-- Polarized endoscopic packet representation `endoPacketRep P` is `(c, J₃, μ)`-polarized. -/
theorem isPolarizedRep_endoPacketRep {P : EndoscopicPacket G R} (hP : IsPolarizedPacket P) :
    IsPolarizedRep P.conj (endoPairingThree R).val P.multiplier (endoPacketRep P) :=
  (isPolarizedRep_endoPacket_iff P).mpr ⟨hP.2.1, hP.2.2⟩
/-- Contragredient self-duality `(endoPacketRep P)^(⊥, J₃) ⊗ μ = endoPacketRep P` in `GL₃(R)`. -/
theorem endoPacketRep_eq_contragredient {P : EndoscopicPacket G R} (hP : IsPolarizedPacket P) :
    twistGlRep (conjContragredient P.conj (endoPairingThree R) (endoPacketRep P)) P.multiplier =
      endoPacketRep P :=
  (isPolarizedRep_iff_contragredient P.conj (endoPairingThree_mul_transpose R) P.multiplier
    (endoPacketRep P)).mp (isPolarizedRep_endoPacketRep hP)
/-- Independent anti-cyclotomic twisting of an `EndoscopicPacket` on `U(2)` and `U(1)`. -/
def twistEndoscopicPacket (P : EndoscopicPacket G R) (ν₁ ν₂ : G →* Rˣ) : EndoscopicPacket G R :=
  ⟨P.conj, P.twoRep, antiCycTwist P.conj P.cmTwist ν₁, antiCycTwist P.conj P.lineChar ν₂,
   P.multiplier⟩
/-- Independent anti-cyclotomic block twisting preserves `IsPolarizedPacket`. -/
theorem isPolarizedPacket_twistPacket {P : EndoscopicPacket G R} (hP : IsPolarizedPacket P)
    (ν₁ ν₂ : G →* Rˣ) : IsPolarizedPacket (twistEndoscopicPacket P ν₁ ν₂) := by
  refine ⟨hP.1, ?_, ?_⟩
  · have htw_eq : twistGlRep P.twoRep (antiCycTwist P.conj P.cmTwist ν₁) =
        twistGlRep (twistGlRep P.twoRep P.cmTwist) (antiCycRatio P.conj ν₁) := by
      ext g : 1
      apply Units.ext
      simp [twistGlRep_val, antiCycTwist_apply, Units.val_mul, smul_smul, mul_comm]
    rw [twistEndoscopicPacket, htw_eq]
    have hpol := isPolarizedRep_twistGlRep hP.2.1 (antiCycRatio P.conj ν₁)
    have hnorm1 : normChar P.conj (antiCycRatio P.conj ν₁) = 1 :=
      isAntiCyclotomic_antiCycRatio hP.1 ν₁
    rwa [hnorm1, char_one_mul] at hpol
  · change normChar P.conj (P.lineChar * antiCycRatio P.conj ν₂) = P.multiplier
    rw [normChar_mul, hP.2.2]
    have hnorm2 : normChar P.conj (antiCycRatio P.conj ν₂) = 1 :=
      isAntiCyclotomic_antiCycRatio hP.1 ν₂
    rw [hnorm2, char_mul_one]
end EndoPacket

/-- Discrete Hodge--Tate weight parameters `(lowTwo, highTwo, cmShift, lineWeight)`. -/
@[scoped ext] structure HodgeWeightTriple where
  /-- Lower Hodge--Tate weight of the untwisted rank-two block. -/
  lowTwo : ℤ
  /-- Upper Hodge--Tate weight of the untwisted rank-two block. -/
  highTwo : ℤ
  /-- Algebraic weight shift contributed by the polarizing CM character `ψ`. -/
  cmShift : ℤ
  /-- Algebraic weight of the rank-one endoscopic companion character `χ₃`. -/
  lineWeight : ℤ
/-- Shifted lower Hodge--Tate weight `lowTwo + cmShift` of the polarized `U(2)` block. -/
def shiftedLowWeight (W : HodgeWeightTriple) : ℤ := W.lowTwo + W.cmShift
/-- Shifted upper Hodge--Tate weight `highTwo + cmShift` of the polarized `U(2)` block. -/
def shiftedHighWeight (W : HodgeWeightTriple) : ℤ := W.highTwo + W.cmShift
/-- CM weight translation preserves strict regularity of the rank-two Hodge--Tate weights. -/
theorem shiftedLowWeight_lt_high {W : HodgeWeightTriple} (hW : W.lowTwo < W.highTwo) :
    shiftedLowWeight W < shiftedHighWeight W := by
  dsimp [shiftedLowWeight, shiftedHighWeight]
  linarith
/-- Strictly increasing regular rank-three Hodge--Tate weight condition `k₁ < k₂ < k₃`. -/
def IsRegularEndoTriple (k₁ k₂ k₃ : ℤ) : Prop := k₁ < k₂ ∧ k₂ < k₃
/-- Regularity and non-collision condition for `lineWeight` against shifted rank-two weights. -/
def IsDisjointLineWeight (W : HodgeWeightTriple) : Prop :=
  W.lowTwo < W.highTwo ∧ W.lineWeight ≠ shiftedLowWeight W ∧ W.lineWeight ≠ shiftedHighWeight W
/-- Ordered triple `(k₁, k₂, k₃)` inserting `W.lineWeight` into the shifted two-block weights. -/
def sortedEndoWeights (W : HodgeWeightTriple) : ℤ × ℤ × ℤ :=
  if W.lineWeight < shiftedLowWeight W then (W.lineWeight, shiftedLowWeight W, shiftedHighWeight W)
  else if W.lineWeight < shiftedHighWeight W then
    (shiftedLowWeight W, W.lineWeight, shiftedHighWeight W)
  else (shiftedLowWeight W, shiftedHighWeight W, W.lineWeight)
/-- Every `HodgeWeightTriple` satisfying `IsDisjointLineWeight W` produces a regular triple. -/
theorem isRegularEndo_of_disjoint {W : HodgeWeightTriple} (hW : IsDisjointLineWeight W) :
    IsRegularEndoTriple (sortedEndoWeights W).1 (sortedEndoWeights W).2.1
      (sortedEndoWeights W).2.2 := by
  have hlt : shiftedLowWeight W < shiftedHighWeight W := shiftedLowWeight_lt_high hW.1
  dsimp [sortedEndoWeights, IsRegularEndoTriple]
  split_ifs with h1 h2
  · exact ⟨h1, hlt⟩
  · exact ⟨lt_of_le_of_ne (not_lt.mp h1) hW.2.1.symm, h2⟩
  · exact ⟨hlt, lt_of_le_of_ne (not_lt.mp h2) hW.2.2.symm⟩
/-- Regularity of `sortedEndoWeights W` iff `IsDisjointLineWeight W` when `W.lowTwo < W.highTwo`. -/
theorem isRegularEndo_sorted_iff {W : HodgeWeightTriple} (h2 : W.lowTwo < W.highTwo) :
    IsRegularEndoTriple (sortedEndoWeights W).1 (sortedEndoWeights W).2.1
      (sortedEndoWeights W).2.2 ↔ IsDisjointLineWeight W := by
  refine ⟨fun hreg ↦ ⟨h2, ?_, ?_⟩, isRegularEndo_of_disjoint⟩
  · dsimp [sortedEndoWeights, IsRegularEndoTriple] at hreg
    split_ifs at hreg
    · linarith
    · linarith
    · linarith
  · dsimp [sortedEndoWeights, IsRegularEndoTriple] at hreg
    split_ifs at hreg
    · linarith
    · linarith
    · linarith
/-- Sorting preserves the total Hodge--Tate weight sum. -/
theorem sum_sortedEndoWeights (W : HodgeWeightTriple) :
    (sortedEndoWeights W).1 + (sortedEndoWeights W).2.1 + (sortedEndoWeights W).2.2 =
      shiftedLowWeight W + shiftedHighWeight W + W.lineWeight := by
  dsimp [sortedEndoWeights]
  split_ifs
  · ring
  · ring
  · ring
/-- Anti-cyclotomic shift `(cmShift + d₁, lineWeight + d₂)` of a `HodgeWeightTriple`. -/
def shiftWeightTriple (W : HodgeWeightTriple) (d₁ d₂ : ℤ) : HodgeWeightTriple :=
  ⟨W.lowTwo, W.highTwo, W.cmShift + d₁, W.lineWeight + d₂⟩
/-- When `W.lowTwo + 1 < W.highTwo`, shifting places `lineWeight + d₂` in the middle chamber. -/
theorem exists_interlaced_shift {W : HodgeWeightTriple} (hgap : W.lowTwo + 1 < W.highTwo)
    (d₁ : ℤ) : ∃ d₂ : ℤ, IsDisjointLineWeight (shiftWeightTriple W d₁ d₂) ∧
      (sortedEndoWeights (shiftWeightTriple W d₁ d₂)).2.1 = W.lineWeight + d₂ := by
  let d₂ : ℤ := W.lowTwo + W.cmShift + d₁ + 1 - W.lineWeight
  have hlow : shiftedLowWeight (shiftWeightTriple W d₁ d₂) <
      (shiftWeightTriple W d₁ d₂).lineWeight := by
    dsimp [d₂, shiftWeightTriple, shiftedLowWeight]
    omega
  have hhigh : (shiftWeightTriple W d₁ d₂).lineWeight <
      shiftedHighWeight (shiftWeightTriple W d₁ d₂) := by
    dsimp [d₂, shiftWeightTriple, shiftedHighWeight]
    omega
  refine ⟨d₂, ⟨show W.lowTwo < W.highTwo from by omega, ne_of_gt hlow, ne_of_lt hhigh⟩, ?_⟩
  dsimp [sortedEndoWeights]
  split_ifs
  · omega
  · rfl
/-- Conjugate-dual Hodge--Tate weight reflection `(k₁, k₂, k₃) ↦ (w - k₃, w - k₂, w - k₁)`. -/
def conjDualWeights (w : ℤ) (k : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (w - k.2.2, w - k.2.1, w - k.1)
/-- Conjugate-dual weight reflection preserves strict regularity `k₁ < k₂ < k₃`. -/
theorem isRegularEndo_conjDualWeights (w : ℤ) {k : ℤ × ℤ × ℤ}
    (hk : IsRegularEndoTriple k.1 k.2.1 k.2.2) :
    IsRegularEndoTriple (conjDualWeights w k).1 (conjDualWeights w k).2.1
      (conjDualWeights w k).2.2 := by
  dsimp [conjDualWeights, IsRegularEndoTriple] at hk ⊢
  exact ⟨by omega, by omega⟩
/-- Conjugate-dual weight reflection is involutive. -/
theorem conjDualWeights_involutive (w : ℤ) (k : ℤ × ℤ × ℤ) :
    conjDualWeights w (conjDualWeights w k) = k :=
  Prod.ext (sub_sub_cancel w k.1)
    (Prod.ext (sub_sub_cancel w k.2.1) (sub_sub_cancel w k.2.2))
/-! 4. Closed Ground Realizations Over ZMod 5, ZMod 7, ZMod 11, and Z -/
private theorem splitPlaceChar_val_of_sub {R : Type*} [CommRing R] {a w : ℤ} {m n : ℕ}
    (ha : a = m) (hb : w - a = n) (p : Rˣ × Rˣ) :
    (splitPlaceChar R a w p : R) = (p.1 : R) ^ m * (p.2 : R) ^ n := by
  rw [splitPlaceChar_apply, hb, ha, zpow_natCast, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
private theorem zpow_splitProd_val {R : Type*} [CommRing R] {w : ℤ} {n : ℕ}
    (hw : w = n) (p : Rˣ × Rˣ) :
    (zpowChar (splitProdChar R) w p : R) = ((p.1 : R) * (p.2 : R)) ^ n := by
  rw [zpowChar_apply, splitProdChar_apply, hw, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_mul]
/-- Split-place upper-shear `PolarizedTwistPair` satisfies `IsPolarizedTwist` over any `R`. -/
theorem isPolarizedTwist_splitShear (R : Type*) [CommRing R] :
    IsPolarizedTwist ⟨swapInvolution R, upperShearGlTwo R (splitProdChar R),
      splitPlaceChar R 1 1, zpowChar (splitProdChar R) 2⟩ := by
  refine ⟨(isCmTarget_splitCmTarget R 1).1, fun p ↦ Units.ext (by
    simp [upperShearGlTwo, swapInvolution_apply, splitProdChar_apply, mul_comm]), ?_⟩
  ext p : 1
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, det_upperShearGlTwo,
    normChar_splitPlaceChar, zpowChar_apply, zpow_one]
  rw [← sq]
  rfl
private theorem normChar_splitProd_eq_sq (R : Type*) [CommRing R] :
    normChar (swapInvolution R) (splitProdChar R) = zpowChar (splitProdChar R) 2 := by
  ext p : 1
  simp only [normChar_apply, swapInvolution_apply, splitProdChar_apply, zpowChar_apply]
  rw [mul_comm p.2 p.1, ← sq]
  rfl
/-- Concrete non-diagonal split-place unit pair `(3, 4)` in `(ZMod 5)ˣ × (ZMod 5)ˣ`. -/
def samplePairModFive : (ZMod 5)ˣ × (ZMod 5)ˣ :=
  (⟨3, 2, by linear_combination zmod_zero 5, by linear_combination zmod_zero 5⟩,
   ⟨4, 4, by linear_combination 3 * zmod_zero 5, by linear_combination 3 * zmod_zero 5⟩)
/-- Closed ground `CmNormTarget` over `ZMod 5` of odd norm weight `3`. -/
def cmTargetModFive : CmNormTarget ((ZMod 5)ˣ × (ZMod 5)ˣ) (ZMod 5) := splitCmTarget (ZMod 5) 3
/-- Closed ground split-place character `(u, v) ↦ u · v²` over `ZMod 5`. -/
def cmCharModFive : (ZMod 5)ˣ × (ZMod 5)ˣ →* (ZMod 5)ˣ := splitPlaceChar (ZMod 5) 1 3
/-- Closed ground verification of `cmTargetModFive`, `cmCharModFive`, and `samplePairModFive`. -/
theorem cmTargetModFive_ground :
    IsCmTarget cmTargetModFive ∧ SolvesCmNorm cmTargetModFive cmCharModFive ∧
      IsCompatibleCmSign cmTargetModFive (samplePairModFive.1, samplePairModFive.1) ∧
      (cmCharModFive samplePairModFive : ZMod 5) = 3 := by
  refine ⟨isCmTarget_splitCmTarget (ZMod 5) 3, solvesCmNorm_splitPlaceChar (ZMod 5) 1 3,
    compatibleCmSign_of_solves (solvesCmNorm_splitPlaceChar (ZMod 5) 1 3) rfl, ?_⟩
  rw [cmCharModFive, splitPlaceChar_val_of_sub (m := 1) (n := 2) (by norm_num) (by norm_num)]
  dsimp [samplePairModFive]
  linear_combination 9 * zmod_zero 5
/-- Concrete non-diagonal split-place unit pair `(5, 2)` in `(ZMod 7)ˣ × (ZMod 7)ˣ`. -/
def samplePairModSeven : (ZMod 7)ˣ × (ZMod 7)ˣ :=
  (⟨5, 3, by linear_combination 2 * zmod_zero 7, by linear_combination 2 * zmod_zero 7⟩,
   ⟨2, 4, by linear_combination zmod_zero 7, by linear_combination zmod_zero 7⟩)
/-- Closed ground `CmNormTarget` over `ZMod 7` of odd norm weight `5`. -/
def cmTargetModSeven : CmNormTarget ((ZMod 7)ˣ × (ZMod 7)ˣ) (ZMod 7) := splitCmTarget (ZMod 7) 5
/-- Closed ground split-place character `(u, v) ↦ u² · v³` over `ZMod 7`. -/
def cmCharModSeven : (ZMod 7)ˣ × (ZMod 7)ˣ →* (ZMod 7)ˣ := splitPlaceChar (ZMod 7) 2 5
/-- Closed ground verification of `cmTargetModSeven`, `cmCharModSeven`, and `samplePairModSeven`. -/
theorem cmTargetModSeven_ground :
    IsCmTarget cmTargetModSeven ∧ SolvesCmNorm cmTargetModSeven cmCharModSeven ∧
      IsCompatibleCmSign cmTargetModSeven (samplePairModSeven.1, samplePairModSeven.1) ∧
      (cmCharModSeven samplePairModSeven : ZMod 7) = 4 := by
  refine ⟨isCmTarget_splitCmTarget (ZMod 7) 5, solvesCmNorm_splitPlaceChar (ZMod 7) 2 5,
    compatibleCmSign_of_solves (solvesCmNorm_splitPlaceChar (ZMod 7) 2 5) rfl, ?_⟩
  rw [cmCharModSeven, splitPlaceChar_val_of_sub (m := 2) (n := 3) (by norm_num) (by norm_num)]
  dsimp [samplePairModSeven]
  linear_combination 28 * zmod_zero 7
/-- Concrete non-diagonal split-place unit pair `(2, 3)` in `(ZMod 11)ˣ × (ZMod 11)ˣ`. -/
def samplePairModEleven : (ZMod 11)ˣ × (ZMod 11)ˣ :=
  (⟨2, 6, by linear_combination zmod_zero 11, by linear_combination zmod_zero 11⟩,
   ⟨3, 4, by linear_combination zmod_zero 11, by linear_combination zmod_zero 11⟩)
/-- Closed ground `CmNormTarget` over `ZMod 11` of odd norm weight `7`. -/
def cmTargetModEleven : CmNormTarget ((ZMod 11)ˣ × (ZMod 11)ˣ) (ZMod 11) :=
  splitCmTarget (ZMod 11) 7
/-- Closed ground split-place character `(u, v) ↦ u³ · v⁴` over `ZMod 11`. -/
def cmCharModEleven : (ZMod 11)ˣ × (ZMod 11)ˣ →* (ZMod 11)ˣ := splitPlaceChar (ZMod 11) 3 7
/-- Ground verification of `cmTargetModEleven`, `cmCharModEleven`, and `samplePairModEleven`. -/
theorem cmTargetModEleven_ground :
    IsCmTarget cmTargetModEleven ∧ SolvesCmNorm cmTargetModEleven cmCharModEleven ∧
      IsCompatibleCmSign cmTargetModEleven (samplePairModEleven.1, samplePairModEleven.1) ∧
      (cmCharModEleven samplePairModEleven : ZMod 11) = 10 := by
  refine ⟨isCmTarget_splitCmTarget (ZMod 11) 7, solvesCmNorm_splitPlaceChar (ZMod 11) 3 7,
    compatibleCmSign_of_solves (solvesCmNorm_splitPlaceChar (ZMod 11) 3 7) rfl, ?_⟩
  rw [cmCharModEleven, splitPlaceChar_val_of_sub (m := 3) (n := 4) (by norm_num) (by norm_num)]
  dsimp [samplePairModEleven]
  linear_combination 58 * zmod_zero 11
/-- Closed ground `PolarizedTwistPair` over `ZMod 5` with upper-shear `GL₂` base representation. -/
def twistPairModFive : PolarizedTwistPair ((ZMod 5)ˣ × (ZMod 5)ˣ) (ZMod 5) :=
  ⟨swapInvolution (ZMod 5), upperShearGlTwo (ZMod 5) (splitProdChar (ZMod 5)),
   splitPlaceChar (ZMod 5) 1 1, zpowChar (splitProdChar (ZMod 5)) 2⟩
/-- Closed ground verification of `twistPairModFive`. -/
theorem twistPairModFive_ground :
    IsPolarizedTwist twistPairModFive ∧
      IsPolarizedRep twistPairModFive.conj (symplecticTwo (ZMod 5)).val
        twistPairModFive.multiplier (twistedPairRep twistPairModFive) ∧
      ((twistedPairRep twistPairModFive samplePairModFive).val 0 1 : ZMod 5) = 3 ∧
      twistPairModFive.twistChar samplePairModFive ≠
        twistPairModFive.multiplier samplePairModFive := by
  have htw : IsPolarizedTwist twistPairModFive := isPolarizedTwist_splitShear (ZMod 5)
  refine ⟨htw, isPolarizedRep_twistedPairRep htw, ?_, fun heq ↦ ?_⟩
  · change (splitPlaceChar (ZMod 5) 1 1 samplePairModFive : ZMod 5) *
      ((splitProdChar (ZMod 5) samplePairModFive : ZMod 5) - 1) = 3
    rw [splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      splitProdChar_apply, Units.val_mul]
    dsimp [samplePairModFive]
    linear_combination 6 * zmod_zero 5
  · have hv : (splitPlaceChar (ZMod 5) 1 1 samplePairModFive : ZMod 5) =
        (zpowChar (splitProdChar (ZMod 5)) 2 samplePairModFive : ZMod 5) := congrArg Units.val heq
    rw [splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      zpow_splitProd_val (n := 2) (by norm_num)] at hv
    dsimp [samplePairModFive] at hv
    have h4 : ((3 : ZMod 5) * 4) ^ 2 = 4 := by linear_combination 28 * zmod_zero 5
    rw [pow_one, pow_zero, mul_one, h4] at hv
    exact zmod_natCast_ne (n := 5) (a := 3) (b := 4) (by omega) hv
/-- Closed ground `PolarizedTwistPair` over `ZMod 7` with upper-shear `GL₂` base representation. -/
def twistPairModSeven : PolarizedTwistPair ((ZMod 7)ˣ × (ZMod 7)ˣ) (ZMod 7) :=
  ⟨swapInvolution (ZMod 7), upperShearGlTwo (ZMod 7) (splitProdChar (ZMod 7)),
   splitPlaceChar (ZMod 7) 1 1, zpowChar (splitProdChar (ZMod 7)) 2⟩
/-- Closed ground verification of `twistPairModSeven`. -/
theorem twistPairModSeven_ground :
    IsPolarizedTwist twistPairModSeven ∧
      IsPolarizedRep twistPairModSeven.conj (symplecticTwo (ZMod 7)).val
        twistPairModSeven.multiplier (twistedPairRep twistPairModSeven) ∧
      ((twistedPairRep twistPairModSeven samplePairModSeven).val 0 1 : ZMod 7) = 3 ∧
      twistPairModSeven.twistChar samplePairModSeven ≠
        twistPairModSeven.multiplier samplePairModSeven := by
  have htw : IsPolarizedTwist twistPairModSeven := isPolarizedTwist_splitShear (ZMod 7)
  refine ⟨htw, isPolarizedRep_twistedPairRep htw, ?_, fun heq ↦ ?_⟩
  · change (splitPlaceChar (ZMod 7) 1 1 samplePairModSeven : ZMod 7) *
      ((splitProdChar (ZMod 7) samplePairModSeven : ZMod 7) - 1) = 3
    rw [splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      splitProdChar_apply, Units.val_mul]
    dsimp [samplePairModSeven]
    linear_combination 6 * zmod_zero 7
  · have hv : (splitPlaceChar (ZMod 7) 1 1 samplePairModSeven : ZMod 7) =
        (zpowChar (splitProdChar (ZMod 7)) 2 samplePairModSeven : ZMod 7) := congrArg Units.val heq
    rw [splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      zpow_splitProd_val (n := 2) (by norm_num)] at hv
    dsimp [samplePairModSeven] at hv
    have h2 : ((5 : ZMod 7) * 2) ^ 2 = 2 := by linear_combination 14 * zmod_zero 7
    rw [pow_one, pow_zero, mul_one, h2] at hv
    exact zmod_natCast_ne (n := 7) (a := 5) (b := 2) (by omega) hv
/-- Closed ground `PolarizedTwistPair` over `ZMod 11` with quadratic-determinant upper shear. -/
def twistPairModEleven : PolarizedTwistPair ((ZMod 11)ˣ × (ZMod 11)ˣ) (ZMod 11) :=
  ⟨swapInvolution (ZMod 11), upperShearGlTwo (ZMod 11) (zpowChar (splitProdChar (ZMod 11)) 2),
   splitPlaceChar (ZMod 11) 3 4, zpowChar (splitProdChar (ZMod 11)) 6⟩
/-- Closed ground verification of `twistPairModEleven`. -/
theorem twistPairModEleven_ground :
    IsPolarizedTwist twistPairModEleven ∧
      IsPolarizedRep twistPairModEleven.conj (symplecticTwo (ZMod 11)).val
        twistPairModEleven.multiplier (twistedPairRep twistPairModEleven) ∧
      ((twistedPairRep twistPairModEleven samplePairModEleven).val 0 1 : ZMod 11) = 4 ∧
      twistPairModEleven.twistChar samplePairModEleven ≠
        twistPairModEleven.multiplier samplePairModEleven := by
  have htw : IsPolarizedTwist twistPairModEleven := by
    refine ⟨(isCmTarget_splitCmTarget (ZMod 11) 4).1, fun p ↦ Units.ext (by
      simp [twistPairModEleven, upperShearGlTwo, swapInvolution_apply, splitProdChar_apply,
        mul_comm]), ?_⟩
    ext p : 1
    simp only [twistPairModEleven, MonoidHom.mul_apply, MonoidHom.comp_apply, det_upperShearGlTwo,
      normChar_splitPlaceChar, zpowChar_apply, ← zpow_add]
    norm_num
  have hL : (splitPlaceChar (ZMod 11) 3 4 samplePairModEleven : ZMod 11) = 2 := by
    rw [splitPlaceChar_val_of_sub (m := 3) (n := 1) (by norm_num) (by norm_num)]
    dsimp [samplePairModEleven]
    linear_combination 2 * zmod_zero 11
  refine ⟨htw, isPolarizedRep_twistedPairRep htw, ?_, fun heq ↦ ?_⟩
  · change (splitPlaceChar (ZMod 11) 3 4 samplePairModEleven : ZMod 11) *
      ((zpowChar (splitProdChar (ZMod 11)) 2 samplePairModEleven : ZMod 11) - 1) = 4
    rw [hL, zpow_splitProd_val (n := 2) (by norm_num)]
    dsimp [samplePairModEleven]
    linear_combination 6 * zmod_zero 11
  · have hv : (splitPlaceChar (ZMod 11) 3 4 samplePairModEleven : ZMod 11) =
        (zpowChar (splitProdChar (ZMod 11)) 6 samplePairModEleven : ZMod 11) :=
      congrArg Units.val heq
    rw [hL, zpow_splitProd_val (n := 6) (by norm_num)] at hv
    dsimp [samplePairModEleven] at hv
    have h5 : ((2 : ZMod 11) * 3) ^ 6 = 5 := by linear_combination 4241 * zmod_zero 11
    rw [h5] at hv
    exact zmod_natCast_ne (n := 11) (a := 2) (b := 5) (by omega) hv
/-- Closed ground rank-three `EndoscopicPacket` over `ZMod 5`. -/
def endoPacketModFive : EndoscopicPacket ((ZMod 5)ˣ × (ZMod 5)ˣ) (ZMod 5) :=
  ⟨twistPairModFive.conj, twistPairModFive.baseRep, twistPairModFive.twistChar,
   splitProdChar (ZMod 5), twistPairModFive.multiplier⟩
/-- Closed ground verification of `endoPacketModFive`. -/
theorem endoPacketModFive_ground :
    IsPolarizedPacket endoPacketModFive ∧
      IsPolarizedRep endoPacketModFive.conj (endoPairingThree (ZMod 5)).val
        endoPacketModFive.multiplier (endoPacketRep endoPacketModFive) ∧
      ((endoPacketRep endoPacketModFive samplePairModFive).val).trace = 1 ∧
      endoPacketModFive.cmTwist samplePairModFive ≠
        endoPacketModFive.lineChar samplePairModFive := by
  have hp : IsPolarizedPacket endoPacketModFive :=
    isPolarizedPacket_of_twistPair twistPairModFive_ground.1 (normChar_splitProd_eq_sq (ZMod 5))
  refine ⟨hp, isPolarizedRep_endoPacketRep hp, ?_, fun heq ↦ ?_⟩
  · rw [trace_endoPacketRep]
    change (splitPlaceChar (ZMod 5) 1 1 samplePairModFive : ZMod 5) *
        ((upperShearGlTwo (ZMod 5) (splitProdChar (ZMod 5)) samplePairModFive).val).trace +
      (splitProdChar (ZMod 5) samplePairModFive : ZMod 5) = 1
    rw [trace_upperShearGlTwo,
      splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      splitProdChar_apply, Units.val_mul]
    dsimp [samplePairModFive]
    linear_combination 10 * zmod_zero 5
  · have hv : (splitPlaceChar (ZMod 5) 1 1 samplePairModFive : ZMod 5) =
        (splitProdChar (ZMod 5) samplePairModFive : ZMod 5) := congrArg Units.val heq
    rw [splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      splitProdChar_apply, Units.val_mul] at hv
    dsimp [samplePairModFive] at hv
    have h2 : (3 : ZMod 5) * 4 = 2 := by linear_combination 2 * zmod_zero 5
    rw [pow_one, pow_zero, mul_one, h2] at hv
    exact zmod_natCast_ne (n := 5) (a := 3) (b := 2) (by omega) hv
/-- Closed ground rank-three `EndoscopicPacket` over `ZMod 7`. -/
def endoPacketModSeven : EndoscopicPacket ((ZMod 7)ˣ × (ZMod 7)ˣ) (ZMod 7) :=
  ⟨twistPairModSeven.conj, twistPairModSeven.baseRep, twistPairModSeven.twistChar,
   splitProdChar (ZMod 7), twistPairModSeven.multiplier⟩
/-- Closed ground verification of `endoPacketModSeven`. -/
theorem endoPacketModSeven_ground :
    IsPolarizedPacket endoPacketModSeven ∧
      IsPolarizedRep endoPacketModSeven.conj (endoPairingThree (ZMod 7)).val
        endoPacketModSeven.multiplier (endoPacketRep endoPacketModSeven) ∧
      ((endoPacketRep endoPacketModSeven samplePairModSeven).val).trace = 2 ∧
      endoPacketModSeven.cmTwist samplePairModSeven ≠
        endoPacketModSeven.lineChar samplePairModSeven := by
  have hp : IsPolarizedPacket endoPacketModSeven :=
    isPolarizedPacket_of_twistPair twistPairModSeven_ground.1 (normChar_splitProd_eq_sq (ZMod 7))
  refine ⟨hp, isPolarizedRep_endoPacketRep hp, ?_, fun heq ↦ ?_⟩
  · rw [trace_endoPacketRep]
    change (splitPlaceChar (ZMod 7) 1 1 samplePairModSeven : ZMod 7) *
        ((upperShearGlTwo (ZMod 7) (splitProdChar (ZMod 7)) samplePairModSeven).val).trace +
      (splitProdChar (ZMod 7) samplePairModSeven : ZMod 7) = 2
    rw [trace_upperShearGlTwo,
      splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      splitProdChar_apply, Units.val_mul]
    dsimp [samplePairModSeven]
    linear_combination 9 * zmod_zero 7
  · have hv : (splitPlaceChar (ZMod 7) 1 1 samplePairModSeven : ZMod 7) =
        (splitProdChar (ZMod 7) samplePairModSeven : ZMod 7) := congrArg Units.val heq
    rw [splitPlaceChar_val_of_sub (m := 1) (n := 0) (by norm_num) (by norm_num),
      splitProdChar_apply, Units.val_mul] at hv
    dsimp [samplePairModSeven] at hv
    have h3 : (5 : ZMod 7) * 2 = 3 := by linear_combination zmod_zero 7
    rw [pow_one, pow_zero, mul_one, h3] at hv
    exact zmod_natCast_ne (n := 7) (a := 5) (b := 3) (by omega) hv
/-- Closed ground rank-three `EndoscopicPacket` over `ZMod 11`. -/
def endoPacketModEleven : EndoscopicPacket ((ZMod 11)ˣ × (ZMod 11)ˣ) (ZMod 11) :=
  ⟨twistPairModEleven.conj, twistPairModEleven.baseRep, twistPairModEleven.twistChar,
   splitPlaceChar (ZMod 11) 5 6, twistPairModEleven.multiplier⟩
/-- Closed ground verification of `endoPacketModEleven`. -/
theorem endoPacketModEleven_ground :
    IsPolarizedPacket endoPacketModEleven ∧
      IsPolarizedRep endoPacketModEleven.conj (endoPairingThree (ZMod 11)).val
        endoPacketModEleven.multiplier (endoPacketRep endoPacketModEleven) ∧
      ((endoPacketRep endoPacketModEleven samplePairModEleven).val).trace = 5 ∧
      endoPacketModEleven.cmTwist samplePairModEleven ≠
        endoPacketModEleven.lineChar samplePairModEleven := by
  have hp : IsPolarizedPacket endoPacketModEleven :=
    isPolarizedPacket_of_twistPair twistPairModEleven_ground.1
      (normChar_splitPlaceChar (ZMod 11) 5 6)
  have hcm : (splitPlaceChar (ZMod 11) 3 4 samplePairModEleven : ZMod 11) = 2 := by
    rw [splitPlaceChar_val_of_sub (m := 3) (n := 1) (by norm_num) (by norm_num)]
    dsimp [samplePairModEleven]
    linear_combination 2 * zmod_zero 11
  have hln : (splitPlaceChar (ZMod 11) 5 6 samplePairModEleven : ZMod 11) = 8 := by
    rw [splitPlaceChar_val_of_sub (m := 5) (n := 1) (by norm_num) (by norm_num)]
    dsimp [samplePairModEleven]
    linear_combination 8 * zmod_zero 11
  refine ⟨hp, isPolarizedRep_endoPacketRep hp, ?_, fun heq ↦ ?_⟩
  · rw [trace_endoPacketRep]
    change (splitPlaceChar (ZMod 11) 3 4 samplePairModEleven : ZMod 11) *
        ((upperShearGlTwo (ZMod 11) (zpowChar (splitProdChar (ZMod 11)) 2)
          samplePairModEleven).val).trace +
      (splitPlaceChar (ZMod 11) 5 6 samplePairModEleven : ZMod 11) = 5
    rw [hcm, hln, trace_upperShearGlTwo, zpow_splitProd_val (n := 2) (by norm_num)]
    dsimp [samplePairModEleven]
    linear_combination 7 * zmod_zero 11
  · have hv : (splitPlaceChar (ZMod 11) 3 4 samplePairModEleven : ZMod 11) =
        (splitPlaceChar (ZMod 11) 5 6 samplePairModEleven : ZMod 11) := congrArg Units.val heq
    rw [hcm, hln] at hv
    exact zmod_natCast_ne (n := 11) (a := 2) (b := 8) (by omega) hv
/-- Closed ground `HodgeWeightTriple` in the lower Weyl chamber (`c₃ < lowTwo + cmShift`). -/
def weightTripleBelow : HodgeWeightTriple := ⟨-1, 2, 3, 0⟩
/-- Closed ground verification of `weightTripleBelow`. -/
theorem weightTripleBelow_ground :
    IsDisjointLineWeight weightTripleBelow ∧
      IsRegularEndoTriple (sortedEndoWeights weightTripleBelow).1
        (sortedEndoWeights weightTripleBelow).2.1 (sortedEndoWeights weightTripleBelow).2.2 ∧
      sortedEndoWeights weightTripleBelow = (0, 2, 5) := by
  have hdisj : IsDisjointLineWeight weightTripleBelow := by
    dsimp [IsDisjointLineWeight, weightTripleBelow, shiftedLowWeight, shiftedHighWeight]
    omega
  exact ⟨hdisj, isRegularEndo_of_disjoint hdisj, rfl⟩
/-- Closed ground `HodgeWeightTriple` in the Bellaiche--Chenevier interlaced chamber. -/
def weightTripleInterlaced : HodgeWeightTriple := ⟨1, 5, 2, 4⟩
/-- Closed ground verification of `weightTripleInterlaced`. -/
theorem weightTripleInterlaced_ground :
    IsDisjointLineWeight weightTripleInterlaced ∧
      IsRegularEndoTriple (sortedEndoWeights weightTripleInterlaced).1
        (sortedEndoWeights weightTripleInterlaced).2.1
        (sortedEndoWeights weightTripleInterlaced).2.2 ∧
      sortedEndoWeights weightTripleInterlaced = (3, 4, 7) := by
  have hdisj : IsDisjointLineWeight weightTripleInterlaced := by
    dsimp [IsDisjointLineWeight, weightTripleInterlaced, shiftedLowWeight, shiftedHighWeight]
    omega
  exact ⟨hdisj, isRegularEndo_of_disjoint hdisj, rfl⟩
/-- Closed ground `HodgeWeightTriple` in the upper Weyl chamber (`highTwo + cmShift < c₃`). -/
def weightTripleAbove : HodgeWeightTriple := ⟨-2, 1, 4, 8⟩
/-- Closed ground verification of `weightTripleAbove`. -/
theorem weightTripleAbove_ground :
    IsDisjointLineWeight weightTripleAbove ∧
      IsRegularEndoTriple (sortedEndoWeights weightTripleAbove).1
        (sortedEndoWeights weightTripleAbove).2.1 (sortedEndoWeights weightTripleAbove).2.2 ∧
      sortedEndoWeights weightTripleAbove = (2, 5, 8) := by
  have hdisj : IsDisjointLineWeight weightTripleAbove := by
    dsimp [IsDisjointLineWeight, weightTripleAbove, shiftedLowWeight, shiftedHighWeight]
    omega
  exact ⟨hdisj, isRegularEndo_of_disjoint hdisj, rfl⟩

/-! 5. Sharpness and Local Obstruction Theorems -/

/-- Odd-weight `CmNormTarget` `(id, id, 1)` on `(ZMod 3)ˣ` exhibiting local parity obstruction. -/
def oddObstructionModThree : CmNormTarget (ZMod 3)ˣ (ZMod 3) :=
  ⟨MonoidHom.id (ZMod 3)ˣ, MonoidHom.id (ZMod 3)ˣ, 1⟩
/-- `oddObstructionModThree` satisfies `IsCmTarget`. -/
theorem isCmTarget_oddObstructionModThree : IsCmTarget oddObstructionModThree :=
  ⟨fun g ↦ by simp [oddObstructionModThree], fun g ↦ by simp [oddObstructionModThree]⟩
/-- Sharpness 1: local sign incompatibility at `-1 ∈ (ZMod 3)ˣ` obstructs odd weight `1`. -/
theorem no_solvesCmNorm_odd_modThree :
    ¬ ∃ ψ : (ZMod 3)ˣ →* (ZMod 3)ˣ, SolvesCmNorm oddObstructionModThree ψ := by
  rintro ⟨ψ, hψ⟩
  rcases (compatibleCmSign_of_solves hψ (g₀ := (-1 : (ZMod 3)ˣ)) rfl).2 with ⟨u, hu⟩
  have husq : (u : ZMod 3) ^ 2 = 1 := by
    have hlt : (u : ZMod 3).val < 3 := ZMod.val_lt (u : ZMod 3)
    have hcast : (((u : ZMod 3).val : ℕ) : ZMod 3) = (u : ZMod 3) := ZMod.natCast_zmod_val _
    have hcases : (u : ZMod 3).val = 0 ∨ (u : ZMod 3).val = 1 ∨ (u : ZMod 3).val = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0, Nat.cast_zero] at hcast
      have hmul : (u : ZMod 3) * ↑u⁻¹ = 1 := Units.mul_inv u
      rw [← hcast, zero_mul] at hmul
      simp at hmul
    · rw [h1, Nat.cast_one] at hcast
      rw [← hcast]
      ring
    · rw [h2, Nat.cast_ofNat] at hcast
      rw [← hcast]
      linear_combination zmod_zero 3
  have huval := congrArg Units.val hu
  simp only [oddObstructionModThree, MonoidHom.id_apply, zpow_one, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one] at huval
  have hneg : (-1 : ZMod 3) = 2 := by linear_combination -1 * zmod_zero 3
  rw [husq, hneg] at huval
  exact zmod_natCast_ne (n := 3) (a := 1) (b := 2) (by omega) huval
/-- Sharpness 2: twisting by `cmCharModFive` (`N_c(ψ) ≠ 1`) breaks multiplier-`1` polarization. -/
theorem not_polarized_of_nonAntiCycTwist :
    ¬ IsPolarizedRep (swapInvolution (ZMod 5)) (symplecticTwo (ZMod 5)).val 1
        (twistGlRep (1 : (ZMod 5)ˣ × (ZMod 5)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))
          cmCharModFive) := by
  intro hpol
  have hmat := (isPolarizedRep_iff_matrix _ _ _ _).mp hpol samplePairModFive
  simp only [twistGlRep_val, MonoidHom.one_apply, Units.val_one, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, one_smul] at hmat
  have h01 : ((cmCharModFive samplePairModFive : ZMod 5) *
      (cmCharModFive (swapInvolution (ZMod 5) samplePairModFive) : ZMod 5)) * 1 = 1 :=
    congrFun (congrFun hmat 0) 1
  have hprod : (cmCharModFive samplePairModFive : ZMod 5) *
      (cmCharModFive (swapInvolution (ZMod 5) samplePairModFive) : ZMod 5) = 3 := by
    have hn := congrArg
      (fun f : (ZMod 5)ˣ × (ZMod 5)ˣ →* (ZMod 5)ˣ ↦ (f samplePairModFive : ZMod 5))
      cmTargetModFive_ground.2.1
    simp only [normChar_apply, Units.val_mul, cmTargetModFive, splitCmTarget] at hn
    rw [hn, targetNormChar_apply, ← zpowChar_apply, zpow_splitProd_val (n := 3) (by norm_num)]
    dsimp [samplePairModFive]
    linear_combination 345 * zmod_zero 5
  rw [mul_one, hprod] at h01
  exact zmod_natCast_ne (n := 5) (a := 3) (b := 1) (by omega) h01
/-- Sharpness 3: asymmetric `p ↦ B(p.1)` is not `(swap, J₂, μ)`-polarized for any `μ`. -/
theorem not_polarized_asymmetricGlTwo (μ : (ZMod 5)ˣ × (ZMod 5)ˣ →* (ZMod 5)ˣ) :
    ¬ IsPolarizedRep (swapInvolution (ZMod 5)) (symplecticTwo (ZMod 5)).val μ
        (upperShearGlTwo (ZMod 5) (MonoidHom.fst (ZMod 5)ˣ (ZMod 5)ˣ)) := by
  intro hpol
  have hmat := (isPolarizedRep_iff_matrix _ _ _ _).mp hpol samplePairModFive
  have h11 := congrFun (congrFun hmat 1) 1
  have hlhs : ((upperShearGlTwo (ZMod 5) (MonoidHom.fst (ZMod 5)ˣ (ZMod 5)ˣ)
        samplePairModFive).val.transpose * (symplecticTwo (ZMod 5)).val *
      (upperShearGlTwo (ZMod 5) (MonoidHom.fst (ZMod 5)ˣ (ZMod 5)ˣ)
        (swapInvolution (ZMod 5) samplePairModFive)).val) 1 1 = (4 : ZMod 5) := by
    simp [upperShearGlTwo, symplecticTwo, swapInvolution_apply, samplePairModFive,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -zmod_zero 5
  have hrhs : (((μ samplePairModFive : ZMod 5) • (symplecticTwo (ZMod 5)).val) 1 1) = 0 := by
    simp [symplecticTwo]
  rw [hlhs, hrhs] at h11
  exact zmod_natCast_ne (n := 5) (a := 4) (b := 0) (by omega) h11
/-- Degenerate rank-one pairing matrix `![![1, 0], ![0, 0]]` over `ZMod 5`. -/
def singularRankOneForm : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 0], ![0, 0]]
/-- Sharpness 4: `det P = 0` admits `A₁ ≠ A₂ ∈ GL₂(ZMod 5)` with equal left pairings. -/
theorem distinct_operators_singularForm :
    singularRankOneForm.det = 0 ∧
      ∃ A₁ A₂ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5), A₁ ≠ A₂ ∧
        ∀ u v : Fin 2 → ZMod 5, bilinearPairing singularRankOneForm (A₁.val.mulVec u) v =
          bilinearPairing singularRankOneForm (A₂.val.mulVec u) v := by
  let B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
    { val := Matrix.of ![![1, 0], ![1, 1]]
      inv := Matrix.of ![![1, 0], ![-1, 1]]
      val_inv := by
        exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      inv_val := by
        exact matrix_fin2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two])
          (by simp [Matrix.mul_apply, Fin.sum_univ_two]) }
  refine ⟨by simp [singularRankOneForm, Matrix.det_fin_two], 1, B, fun heq ↦ ?_, fun u v ↦ ?_⟩
  · have h10 : ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)).val 1 0 : ZMod 5) = B.val 1 0 :=
      congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) ↦ M.val 1 0) heq
    have hzero : ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5)).val 1 0 : ZMod 5) = 0 :=
      Matrix.one_apply_ne (by omega : (1 : Fin 2) ≠ 0)
    rw [hzero] at h10
    exact zmod_natCast_ne (n := 5) (a := 0) (b := 1) (by omega) h10
  · simp [B, singularRankOneForm, bilinearPairing_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]

end NumberTheory.GaloisDeformation.PolarizedCmTwist
end
