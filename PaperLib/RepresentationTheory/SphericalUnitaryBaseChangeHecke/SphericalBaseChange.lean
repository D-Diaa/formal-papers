module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.RepresentationTheory.Reductive.Satake
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Ring

/-!
# Spherical Unitary Base-Change and Endoscopic Satake Homomorphisms

Weyl-group combinatorics (`SignedPerm`, relative root systems `C_m` and `BC_m`, dominance),
spherical Satake algebras (`glSatakeAlg`, `unitaryInertSatakeAlg`, orbit-sum basis, Satake bridge),
inert and split base-change maps (`inertBaseChangeSatakeHom`, `sphericalInertBaseChangeHom`,
`splitBaseChangeSatakeHom`), endoscopic Satake homomorphisms (`endoscopicSatakeHom`,
`sphericalEndoscopicHeckeHom`, `endoscopicSatakeHomU11`), and exact `U(1,1)` / `U(2,1)` Satake
polynomials (`u11HeckeSatake`, recurrence, trivial-representation volume, endoscopic evaluation, and
`GL_2`/`GL_3` minuscule base-change identities) under standard Lean axioms.
-/

public section

open scoped TensorProduct HeckeCosetModule

namespace UnitaryEndoscopy

/-! ### 1. Hyperoctahedral Weyl Group and Cocharacter Lattices -/

section CocharLattices

/-- Multiplicative cocharacter lattice `X_*(T_{GL_n}) ≅ ℤ^n` for `GL_n`. -/
@[ext] structure GLCochar (n : ℕ) where
  /-- Coordinate vector in `Fin n → ℤ`. -/
  toVec : Fin n → ℤ
deriving DecidableEq

instance instCommGroupGLCochar (n : ℕ) : CommGroup (GLCochar n) where
  one := ⟨0⟩
  mul a b := ⟨a.toVec + b.toVec⟩
  inv a := ⟨-a.toVec⟩
  div a b := ⟨a.toVec - b.toVec⟩
  mul_assoc _ _ _ := GLCochar.ext (add_assoc _ _ _)
  one_mul _ := GLCochar.ext (zero_add _)
  mul_one _ := GLCochar.ext (add_zero _)
  mul_comm _ _ := GLCochar.ext (add_comm _ _)
  inv_mul_cancel _ := GLCochar.ext (neg_add_cancel _)
  div_eq_mul_inv _ _ := GLCochar.ext (sub_eq_add_neg _ _)

/-- Coordinate vector of `1 : GLCochar n`. -/
@[simp] theorem GLCochar.one_toVec (n : ℕ) (i : Fin n) : (1 : GLCochar n).toVec i = 0 := rfl
/-- Coordinate vector of a product in `GLCochar n`. -/
@[simp] theorem GLCochar.mul_toVec {n : ℕ} (a b : GLCochar n) (i : Fin n) :
    (a * b).toVec i = a.toVec i + b.toVec i := rfl
/-- Coordinate vector of an inverse in `GLCochar n`. -/
@[simp] theorem GLCochar.inv_toVec {n : ℕ} (a : GLCochar n) (i : Fin n) :
    a⁻¹.toVec i = -a.toVec i := rfl

/-- Multiplicative equivalence `GLCochar n ≃* Multiplicative (Fin n → ℤ)`. -/
def glCocharEquiv (n : ℕ) : GLCochar n ≃* Multiplicative (Fin n → ℤ) :=
  ⟨⟨fun a ↦ Multiplicative.ofAdd a.toVec, fun x ↦ ⟨Multiplicative.toAdd x⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Standard `i`-th basis cocharacter `e_i` of `GLCochar n`. -/
def glCocharBasis (n : ℕ) (i : Fin n) : GLCochar n := ⟨Pi.single i 1⟩

/-- Coordinate evaluation of `glCocharBasis`. -/
@[simp] theorem glCocharBasis_toVec (n : ℕ) (i j : Fin n) :
    (glCocharBasis n i).toVec j = if j = i then 1 else 0 := by simp [glCocharBasis, Pi.single_apply]

instance instMulDistribMulActionPermGLCochar (n : ℕ) :
    MulDistribMulAction (Equiv.Perm (Fin n)) (GLCochar n) where
  smul σ v := ⟨fun i ↦ v.toVec (σ⁻¹ i)⟩
  one_smul _ := by ext; rfl
  mul_smul _ _ _ := by ext; rfl
  smul_mul _ _ _ := by ext; rfl
  smul_one _ := by ext; rfl

/-- Coordinate action of `Equiv.Perm (Fin n)` on `GLCochar n`. -/
@[simp] theorem perm_smul_glCochar_toVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : GLCochar n)
    (i : Fin n) : (σ • v).toVec i = v.toVec (σ⁻¹ i) := rfl

/-- Action of `σ : Equiv.Perm (Fin n)` on the basis cocharacter `glCocharBasis n i`. -/
@[simp] theorem perm_smul_glCocharBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ • glCocharBasis n i = glCocharBasis n (σ i) := by
  ext j; simp only [perm_smul_glCochar_toVec, glCocharBasis_toVec]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (by simpa [Equiv.Perm.inv_def] using congrArg σ h₁) h₂
  · exact absurd (by simpa [Equiv.Perm.inv_def] using congrArg (⇑σ⁻¹) h₂) h₁
  · rfl

/-- Multiplicative cocharacter lattice `X_*(A_{U_n}) ≅ ℤ^m` (`m = ⌊n/2⌋`) for quasi-split inert
`U_n`. -/
@[ext]
structure UnitaryCochar (m : ℕ) where
  /-- Coordinate vector in `Fin m → ℤ`. -/
  toVec : Fin m → ℤ
deriving DecidableEq

instance instCommGroupUnitaryCochar (m : ℕ) : CommGroup (UnitaryCochar m) where
  one := ⟨0⟩
  mul a b := ⟨a.toVec + b.toVec⟩
  inv a := ⟨-a.toVec⟩
  div a b := ⟨a.toVec - b.toVec⟩
  mul_assoc _ _ _ := UnitaryCochar.ext (add_assoc _ _ _)
  one_mul _ := UnitaryCochar.ext (zero_add _)
  mul_one _ := UnitaryCochar.ext (add_zero _)
  mul_comm _ _ := UnitaryCochar.ext (add_comm _ _)
  inv_mul_cancel _ := UnitaryCochar.ext (neg_add_cancel _)
  div_eq_mul_inv _ _ := UnitaryCochar.ext (sub_eq_add_neg _ _)

/-- Coordinate vector of `1 : UnitaryCochar m`. -/
@[simp] theorem UnitaryCochar.one_toVec (m : ℕ) (i : Fin m) : (1 : UnitaryCochar m).toVec i = 0 :=
  rfl
/-- Coordinate vector of a product in `UnitaryCochar m`. -/
@[simp] theorem UnitaryCochar.mul_toVec {m : ℕ} (a b : UnitaryCochar m) (i : Fin m) :
    (a * b).toVec i = a.toVec i + b.toVec i := rfl
/-- Coordinate vector of an inverse in `UnitaryCochar m`. -/
@[simp] theorem UnitaryCochar.inv_toVec {m : ℕ} (a : UnitaryCochar m) (i : Fin m) :
    a⁻¹.toVec i = -a.toVec i := rfl

private theorem unitaryCochar_npow_toVec {m : ℕ} (a : UnitaryCochar m) (k : ℕ) (i : Fin m) :
    (a ^ k).toVec i = k * a.toVec i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, UnitaryCochar.mul_toVec, ih]; push_cast; ring

/-- Coordinate vector of an integer power in `UnitaryCochar m`. -/
@[simp] theorem UnitaryCochar.zpow_toVec {m : ℕ} (a : UnitaryCochar m) (k : ℤ) (i : Fin m) :
    (a ^ k).toVec i = k * a.toVec i := by
  cases k with
  | ofNat k => simpa using unitaryCochar_npow_toVec a k i
  | negSucc k =>
    rw [zpow_negSucc, UnitaryCochar.inv_toVec, unitaryCochar_npow_toVec]
    have : (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) := rfl; rw [this]; ring

/-- Multiplicative equivalence `UnitaryCochar m ≃* Multiplicative (Fin m → ℤ)`. -/
def unitaryCocharEquiv (m : ℕ) : UnitaryCochar m ≃* Multiplicative (Fin m → ℤ) :=
  ⟨⟨fun a ↦ Multiplicative.ofAdd a.toVec, fun x ↦ ⟨Multiplicative.toAdd x⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Standard `i`-th basis cocharacter `e_i` of `UnitaryCochar m`. -/
def unitaryCocharBasis (m : ℕ) (i : Fin m) : UnitaryCochar m := ⟨Pi.single i 1⟩

/-- Coordinate evaluation of `unitaryCocharBasis`. -/
@[simp] theorem unitaryCocharBasis_toVec (m : ℕ) (i j : Fin m) :
    (unitaryCocharBasis m i).toVec j = if j = i then 1 else 0 := by
  simp [unitaryCocharBasis, Pi.single_apply]

instance instMulDistribMulActionSignedPermUnitaryCochar (m : ℕ) :
    MulDistribMulAction (SignedPerm m) (UnitaryCochar m) where
  smul w v := ⟨fun i ↦
    if w.sign (w.perm⁻¹ i) then -v.toVec (w.perm⁻¹ i) else v.toVec (w.perm⁻¹ i)⟩
  one_smul v := by ext i; simp [HSMul.hSMul, SMul.smul]
  mul_smul w₁ w₂ v := by
    ext i; dsimp only [HSMul.hSMul, SMul.smul]
    rw [SignedPerm.mul_perm, SignedPerm.mul_sign, mul_inv_rev, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    cases w₁.sign (w₁.perm⁻¹ i) <;> cases w₂.sign (w₂.perm.symm (w₁.perm⁻¹ i)) <;>
      simp [Equiv.Perm.inv_def]
  smul_mul w a b := by
    ext i; dsimp only [HSMul.hSMul, SMul.smul]
    change (if w.sign (w.perm⁻¹ i) then -(a.toVec (w.perm⁻¹ i) + b.toVec (w.perm⁻¹ i))
      else a.toVec (w.perm⁻¹ i) + b.toVec (w.perm⁻¹ i)) =
      (if w.sign (w.perm⁻¹ i) then -a.toVec (w.perm⁻¹ i) else a.toVec (w.perm⁻¹ i)) +
      (if w.sign (w.perm⁻¹ i) then -b.toVec (w.perm⁻¹ i) else b.toVec (w.perm⁻¹ i))
    cases w.sign (w.perm⁻¹ i) <;> simp [add_comm]
  smul_one w := by
    ext i; dsimp only [HSMul.hSMul, SMul.smul]; cases w.sign (w.perm⁻¹ i) <;> simp

/-- Coordinate action of `SignedPerm m` on `UnitaryCochar m`. -/
@[simp] theorem signedPerm_smul_toVec {m : ℕ} (w : SignedPerm m) (v : UnitaryCochar m)
    (i : Fin m) :
    (w • v).toVec i =
      if w.sign (w.perm⁻¹ i) then -v.toVec (w.perm⁻¹ i) else v.toVec (w.perm⁻¹ i) := rfl

/-- Action of `SignedPerm m` on a basis cocharacter `unitaryCocharBasis m i`. -/
theorem signedPerm_smul_unitaryCocharBasis {m : ℕ} (w : SignedPerm m) (i : Fin m) :
    w • unitaryCocharBasis m i =
      if w.sign i then (unitaryCocharBasis m (w.perm i))⁻¹
      else unitaryCocharBasis m (w.perm i) := by
  ext j; by_cases hji : j = w.perm i
  · subst hji; cases hs : w.sign i <;> simp [hs]
  · have hne : w.perm.symm j ≠ i := fun h ↦ hji (by simpa using congrArg w.perm h)
    cases w.sign i <;> cases w.sign (w.perm⁻¹ j) <;> simp [hji, hne, Equiv.Perm.inv_def]

end CocharLattices

/-! ### 2. Relative Root Systems (`C_m` and `BC_m`) and Dominance -/

section RootSystemsAndDominance

/-- Signed-permutation action on integer vectors `Fin m → ℤ`. -/
def signedPermActVec {m : ℕ} (w : SignedPerm m) (α : Fin m → ℤ) : Fin m → ℤ :=
  (w • UnitaryCochar.mk α).toVec

/-- Coordinate evaluation of `signedPermActVec`. -/
@[simp] theorem signedPermActVec_apply {m : ℕ} (w : SignedPerm m) (α : Fin m → ℤ) (i : Fin m) :
    signedPermActVec w α i =
      if w.sign (w.perm⁻¹ i) then -α (w.perm⁻¹ i) else α (w.perm⁻¹ i) := by
  rw [signedPermActVec, signedPerm_smul_toVec]

private theorem signedPermActVec_add {m : ℕ} (w : SignedPerm m) (α β : Fin m → ℤ) :
    signedPermActVec w (α + β) = signedPermActVec w α + signedPermActVec w β :=
  congrArg UnitaryCochar.toVec (smul_mul' w (UnitaryCochar.mk α) (UnitaryCochar.mk β))

private theorem signedPermActVec_smul_single {m : ℕ} (w : SignedPerm m) (c : ℤ) (i : Fin m) :
    signedPermActVec w (c • Pi.single i (1 : ℤ)) =
      (if w.sign i then -c else c) • Pi.single (w.perm i) (1 : ℤ) := by
  ext j; simp only [signedPermActVec_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hji : j = w.perm i
  · subst hji; simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]; cases w.sign i <;> simp
  · have hne : w.perm.symm j ≠ i := fun h ↦ hji (by simpa using congrArg w.perm h)
    cases w.sign i <;> cases w.sign (w.perm⁻¹ j) <;> simp [hji, hne, Equiv.Perm.inv_def]

/-- Relative root system of type `C_m` (for even quasi-split inert `U_{2m}`): roots
`± e_i ± e_j` (`i ≠ j`) and `± 2 e_i`. -/
def rootSetC (m : ℕ) : Set (Fin m → ℤ) :=
  {α | (∃ i j : Fin m, i ≠ j ∧ ∃ s₁ s₂ : Bool,
      α = (if s₁ then (-1 : ℤ) else 1) • Pi.single i 1 +
          (if s₂ then (-1 : ℤ) else 1) • Pi.single j 1) ∨
    (∃ i : Fin m, ∃ s : Bool, α = (if s then (-2 : ℤ) else 2) • Pi.single i 1)}

/-- Relative root system of type `BC_m` (for odd quasi-split inert `U_{2m+1}`): `rootSetC m`
together with the short roots `± e_i`. -/
def rootSetBC (m : ℕ) : Set (Fin m → ℤ) :=
  rootSetC m ∪ {α | ∃ i : Fin m, ∃ s : Bool, α = (if s then (-1 : ℤ) else 1) • Pi.single i 1}

/-- The type-`C_m` relative root system is preserved by `SignedPerm m`. -/
theorem signedPerm_mem_rootSetC {m : ℕ} (w : SignedPerm m) {α : Fin m → ℤ} (hα : α ∈ rootSetC m) :
    signedPermActVec w α ∈ rootSetC m := by
  rcases hα with ⟨i, j, hij, s₁, s₂, rfl⟩ | ⟨i, s, rfl⟩
  · left; refine ⟨w.perm i, w.perm j, fun h ↦ hij (w.perm.injective h),
      xor (w.sign i) s₁, xor (w.sign j) s₂, ?_⟩
    rw [signedPermActVec_add, signedPermActVec_smul_single, signedPermActVec_smul_single]
    congr 1 <;> (cases w.sign _ <;> cases s₁ <;> cases s₂ <;> simp)
  · right; refine ⟨w.perm i, xor (w.sign i) s, ?_⟩
    rw [signedPermActVec_smul_single]; cases w.sign i <;> cases s <;> simp

/-- The type-`BC_m` relative root system is preserved by `SignedPerm m`. -/
theorem signedPerm_mem_rootSetBC {m : ℕ} (w : SignedPerm m) {α : Fin m → ℤ}
    (hα : α ∈ rootSetBC m) : signedPermActVec w α ∈ rootSetBC m := by
  rcases hα with hC | ⟨i, s, rfl⟩
  · exact Or.inl (signedPerm_mem_rootSetC w hC)
  · right; refine ⟨w.perm i, xor (w.sign i) s, ?_⟩
    rw [signedPermActVec_smul_single]; cases w.sign i <;> cases s <;> simp

/-- Dominance condition for `UnitaryCochar m` under `SignedPerm m`: all coordinates are
nonnegative and weakly decreasing. -/
def IsSignedDominant {m : ℕ} (v : UnitaryCochar m) : Prop :=
  (∀ i : Fin m, 0 ≤ v.toVec i) ∧ Antitone v.toVec

/-- Unfolding lemma for `IsSignedDominant`. -/
theorem isSignedDominant_iff {m : ℕ} {v : UnitaryCochar m} :
    IsSignedDominant v ↔ (∀ i : Fin m, 0 ≤ v.toVec i) ∧ Antitone v.toVec := by rfl

/-- The dominant cone `{u : UnitaryCochar m | IsSignedDominant u}` for `SignedPerm m`. -/
def signedDominantSet (m : ℕ) : Set (UnitaryCochar m) := {u | IsSignedDominant u}

/-- Membership in `signedDominantSet m` is `IsSignedDominant`. -/
@[simp] theorem mem_signedDominantSet {m : ℕ} {v : UnitaryCochar m} :
    v ∈ signedDominantSet m ↔ IsSignedDominant v := Iff.rfl

private theorem antitone_eq_of_comp_perm {m : ℕ} {f g : Fin m → ℤ}
    (hf : Antitone f) (hg : Antitone g) (σ : Equiv.Perm (Fin m)) (h : ∀ i, g i = f (σ i)) :
    g = f := by
  have hle : ∀ (a b : Fin m → ℤ), Antitone a → Antitone b →
      (∃ τ : Equiv.Perm (Fin m), ∀ i, a i = b (τ i)) → ∀ k, a k ≤ b k := by
    intro a b ha hb ⟨τ, hτ⟩ k; by_contra hlt; push Not at hlt
    have hcard_a : k.1 + 1 ≤ (Finset.univ.filter fun i : Fin m ↦ a k ≤ a i).card := by
      rw [← Fin.card_Iic k]; refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ha hi
    have hcard_b : (Finset.univ.filter fun j : Fin m ↦ a k ≤ b j).card ≤ k.1 := by
      rw [← Fin.card_Iio k]; refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge; exact not_lt_of_ge (le_trans hj (hb hge)) hlt
    have hbij : (Finset.univ.filter fun i : Fin m ↦ a k ≤ a i).card =
        (Finset.univ.filter fun j : Fin m ↦ a k ≤ b j).card := by
      refine Finset.card_bij (fun i _ ↦ τ i) (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [← hτ i])
        (fun _ _ _ _ heq ↦ τ.injective heq) fun j hj ↦ ⟨τ⁻¹ j, ?_, by simp [Equiv.Perm.inv_def]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hτ (τ⁻¹ j)]; simpa [Equiv.Perm.inv_def] using hj
    omega
  ext k; refine le_antisymm (hle g f hg hf ⟨σ, h⟩ k) (hle f g hf hg ⟨σ⁻¹, fun i ↦ ?_⟩ k)
  simpa [Equiv.Perm.inv_def] using (h (σ⁻¹ i)).symm

/-- Every cocharacter `v : UnitaryCochar m` lies in the `SignedPerm m`-orbit of a unique dominant
cocharacter in `signedDominantSet m`. -/
theorem existsUnique_dominant_signedPerm {m : ℕ} (v : UnitaryCochar m) :
    ∃! d : signedDominantSet m, ∃ w : SignedPerm m, w • (d : UnitaryCochar m) = v := by
  let a : Fin m → ℤ := fun i ↦ |v.toVec i|
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc a
  let d₀ : UnitaryCochar m := ⟨fun i ↦ a (σ i)⟩
  refine ⟨⟨d₀, fun _ ↦ abs_nonneg _, Tuple.antitone_sortDesc a⟩,
    ⟨⟨σ, fun i ↦ decide (v.toVec (σ i) < 0)⟩, ?_⟩, ?_⟩
  · ext i; simp only [signedPerm_smul_toVec]
    change (if decide (v.toVec (σ (σ⁻¹ i)) < 0) then -|v.toVec (σ (σ⁻¹ i))|
      else |v.toVec (σ (σ⁻¹ i))|) = _
    rw [show σ (σ⁻¹ i) = i by simp [Equiv.Perm.inv_def]]
    by_cases hneg : v.toVec i < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  · rintro ⟨d, hd⟩ ⟨w, hw⟩; apply Subtype.ext; ext i
    have hcomp : ∀ j, d.toVec j = d₀.toVec (σ⁻¹ (w.perm j)) := fun j ↦ by
      have h1 : |d.toVec j| = |(w • d).toVec (w.perm j)| := by
        simp only [signedPerm_smul_toVec, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        cases w.sign j <;> simp
      rw [abs_of_nonneg (hd.1 j), hw] at h1
      simpa [d₀, a, Equiv.Perm.inv_def] using h1
    exact congrFun (antitone_eq_of_comp_perm (Tuple.antitone_sortDesc a) hd.2 (σ⁻¹ * w.perm) hcomp)
      i

end RootSystemsAndDominance

/-! ### 3. Satake Algebras, Orbit-Sum Basis, and Satake Isomorphism Bridge -/

section SatakeAlgebras

/-- The `GL_n` spherical Satake algebra `R[X_*(T_{GL_n})]^{S_n}`. -/
noncomputable abbrev glSatakeAlg (R : Type*) [CommSemiring R] (n : ℕ) :=
  HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) R (GLCochar n)

/-- The quasi-split inert `U_n` spherical Satake algebra `R[X_*(A_{U_n})]^{W(C_{⌊n/2⌋})}`. -/
noncomputable abbrev unitaryInertSatakeAlg (R : Type*) [CommSemiring R] (n : ℕ) :=
  HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n / 2)) R (UnitaryCochar (n / 2))

/-- The orbit-sum `R`-basis of `unitaryInertSatakeAlg R n` indexed by
`signedDominantSet (n / 2)`. -/
noncomputable def unitaryInertOrbitSumBasis (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Basis (signedDominantSet (n / 2)) R (unitaryInertSatakeAlg R n) :=
  HeckeCosetModule.orbitSumBasis (W := SignedPerm (n / 2)) (R := R)
    (Λpos := signedDominantSet (n / 2)) existsUnique_dominant_signedPerm

/-- Evaluation of `unitaryInertOrbitSumBasis` at a dominant cocharacter. -/
@[simp] theorem unitaryInertOrbitSumBasis_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (lam : signedDominantSet (n / 2)) :
    unitaryInertOrbitSumBasis R n lam =
      HeckeCosetModule.orbitSum (SignedPerm (n / 2)) R (lam : UnitaryCochar (n / 2)) := by
  rw [unitaryInertOrbitSumBasis]
  exact HeckeCosetModule.orbitSumBasis_apply existsUnique_dominant_signedPerm lam

/-- Coordinate of an element of `unitaryInertSatakeAlg R n` in `unitaryInertOrbitSumBasis`. -/
@[simp] theorem unitaryInertOrbitSumBasis_repr_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (p : unitaryInertSatakeAlg R n) (lam : signedDominantSet (n / 2)) :
    (unitaryInertOrbitSumBasis R n).repr p lam = p.1.coeff (lam : UnitaryCochar (n / 2)) := by
  rw [unitaryInertOrbitSumBasis]
  exact HeckeCosetModule.orbitSumBasis_repr_apply existsUnique_dominant_signedPerm p lam

/-- The first minuscule elementary Satake generator `T_1^{sat} = ∑_{i=0}^{n-1} X_i` in
`glSatakeAlg R n` (and `0` when `n = 0`). -/
noncomputable def glMinusculeOne (R : Type*) [CommSemiring R] (n : ℕ) : glSatakeAlg R n :=
  if h : 0 < n then
    HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) R (glCocharBasis n ⟨0, h⟩)
  else 0

/-- Coercion of `glMinusculeOne R n` (`0 < n`) to `MonoidAlgebra R (GLCochar n)` is the sum of
the `n` basis monomials `X_0 + ⋯ + X_{n-1}`. -/
theorem coe_glMinusculeOne (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n) :
    (glMinusculeOne R n : MonoidAlgebra R (GLCochar n)) =
      ∑ i : Fin n, MonoidAlgebra.single (glCocharBasis n i) (1 : R) := by
  classical
  simp only [glMinusculeOne, dite_eq_left hn, HeckeCosetModule.coe_orbitSum_def]
  have hrange : (Set.finite_range fun σ : Equiv.Perm (Fin n) ↦
      σ • glCocharBasis n ⟨0, hn⟩).toFinset = Finset.univ.image (glCocharBasis n) := by
    ext ν; simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ ⟨0, hn⟩, h ▸ (perm_smul_glCocharBasis σ ⟨0, hn⟩).symm⟩,
      fun ⟨i, h⟩ ↦ ⟨Equiv.swap ⟨0, hn⟩ i, by rw [perm_smul_glCocharBasis, Equiv.swap_apply_left,
        h]⟩⟩
  rw [hrange, Finset.sum_image]
  intro i _ j _ hij
  have h1 := congrArg (fun v : GLCochar n ↦ v.toVec i) hij
  simp only [glCocharBasis_toVec, ↓reduceIte] at h1; by_contra hne; simp [hne] at h1

section UnitarySatakeBridge
variable {G R : Type*} [Group G] {K B : Subgroup G} [IsHeckeTriple (⊤ : Submonoid G) K K]
  [CommRing R] (n : ℕ) (hBK : ∀ g : G, ∃ b ∈ B, ∃ x ∈ K, g = b * x)
  {ω : B →* UnitaryCochar (n / 2)} (hω : K.subgroupOf B ≤ ω.ker)
  (δ : UnitaryCochar (n / 2) →* Rˣ)
  (hinv : ∀ f : 𝕋 (⊤ : Submonoid G) K R,
    HeckeCosetModule.satakeTransform hBK hω δ f ∈ unitaryInertSatakeAlg R n)
  [PartialOrder (signedDominantSet (n / 2))]
  (c : Module.Basis (signedDominantSet (n / 2)) R (𝕋 (⊤ : Submonoid G) K R))
  (hfin : ∀ lam : signedDominantSet (n / 2), {μ : signedDominantSet (n / 2) | μ ≤ lam}.Finite)
  (hlead : ∀ lam : signedDominantSet (n / 2),
    IsUnit ((HeckeCosetModule.satakeTransform hBK hω δ (c lam)).coeff
      (lam : UnitaryCochar (n / 2))))
  (hsupp : ∀ lam μ : signedDominantSet (n / 2),
    (HeckeCosetModule.satakeTransform hBK hω δ (c lam)).coeff (μ : UnitaryCochar (n / 2)) ≠ 0 →
      μ ≤ lam)

/-- Satake isomorphism bridge for a quasi-split inert unitary group `U_n`: any spherical Hecke
algebra `𝕋 (⊤ : Submonoid G) K R` satisfying the Iwasawa, Weyl-invariance, and dominance
triangularity hypotheses for `SignedPerm (n / 2)` is canonically isomorphic to
`unitaryInertSatakeAlg R n`. -/
noncomputable def unitaryInertSatakeEquiv :
    𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] unitaryInertSatakeAlg R n :=
  HeckeCosetModule.satakeAlgEquiv hBK hω δ hinv c existsUnique_dominant_signedPerm hfin hlead hsupp

/-- Coercion of `unitaryInertSatakeEquiv` to `MonoidAlgebra R (UnitaryCochar (n / 2))` equals
`HeckeCosetModule.satakeTransform`. -/
@[simp] theorem coe_unitaryInertSatakeEquiv_apply (f : 𝕋 (⊤ : Submonoid G) K R) :
    ((unitaryInertSatakeEquiv n hBK hω δ hinv c hfin hlead hsupp f :
      unitaryInertSatakeAlg R n) : MonoidAlgebra R (UnitaryCochar (n / 2))) =
      HeckeCosetModule.satakeTransform hBK hω δ f := by
  rw [unitaryInertSatakeEquiv]
  exact HeckeCosetModule.coe_satakeAlgEquiv_apply hBK hω δ hinv c existsUnique_dominant_signedPerm
    hfin hlead hsupp f

end UnitarySatakeBridge

end SatakeAlgebras

/-! ### 4. Inert and Split Base-Change and Endoscopic Satake Homomorphisms -/

section WInvTransferHelper

private theorem monoidAlgebra_algHom_ext {R M S : Type*} [CommSemiring R] [Monoid M]
    [Semiring S] [Algebra R S] {f g : MonoidAlgebra R M →ₐ[R] S}
    (h : ∀ m : M, f (MonoidAlgebra.single m 1) = g (MonoidAlgebra.single m 1)) : f = g :=
  MonoidAlgebra.algHom_ext h (AlgHom.ext fun r ↦ by
    change f (algebraMap R _ r) = g (algebraMap R _ r); rw [AlgHom.commutes, AlgHom.commutes])

private noncomputable def codRestrictWInv {W₁ W₂ R Λ₁ Λ₂ : Type*}
    [Group W₁] [Group W₂] [CommSemiring R] [Monoid Λ₁] [Monoid Λ₂]
    [MulDistribMulAction W₁ Λ₁] [MulDistribMulAction W₂ Λ₂]
    (Φ : MonoidAlgebra R Λ₁ →ₐ[R] MonoidAlgebra R Λ₂) (liftW : W₂ → W₁)
    (hcomm : ∀ (w : W₂) (v : Λ₁),
      MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ₂ w)
        (Φ (MonoidAlgebra.single v 1)) = Φ (MonoidAlgebra.single (liftW w • v) 1)) :
    HeckeCosetModule.wInvariantSubalgebra W₁ R Λ₁ →ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra W₂ R Λ₂ :=
  (Φ.comp (HeckeCosetModule.wInvariantSubalgebra W₁ R Λ₁).val).codRestrict _ fun p ↦ by
    rw [HeckeCosetModule.mem_wInvariantSubalgebra_domCongr]; intro w
    have hcomp :
        (MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ₂ w)).toAlgHom.comp Φ =
        Φ.comp (MonoidAlgebra.domCongr R R
          (MulDistribMulAction.toMulEquiv Λ₁ (liftW w))).toAlgHom :=
      monoidAlgebra_algHom_ext fun v ↦ by simpa using hcomm w v
    have hp := HeckeCosetModule.mem_wInvariantSubalgebra_domCongr.mp p.2 (liftW w)
    change MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ₂ w) (Φ p.1) = Φ p.1
    exact (AlgHom.congr_fun hcomp p.1).trans (by simp [hp])

end WInvTransferHelper

section InertBaseChange

/-- The inert base-change cocharacter homomorphism `X_*(T_{GL_n}) →* X_*(A_{U_n})` sending
`(v_0, …, v_{n-1})` to `(v_0 - v_{n-1}, v_1 - v_{n-2}, …, v_{m-1} - v_{n-m})` (`m = ⌊n/2⌋`). -/
def inertBaseChangeCocharHom (n : ℕ) : GLCochar n →* UnitaryCochar (n / 2) where
  toFun v := ⟨fun j ↦ v.toVec ⟨j.1, by omega⟩ - v.toVec ⟨n - 1 - j.1, by omega⟩⟩
  map_one' := by ext j; simp
  map_mul' a b := by ext j; simp; ring

/-- Coordinate formula for `inertBaseChangeCocharHom`. -/
@[simp] theorem inertBaseChangeCocharHom_toVec (n : ℕ) (v : GLCochar n) (j : Fin (n / 2)) :
    (inertBaseChangeCocharHom n v).toVec j =
      v.toVec ⟨j.1, by omega⟩ - v.toVec ⟨n - 1 - j.1, by omega⟩ := by
  rw [inertBaseChangeCocharHom]; rfl

/-- On a left-half basis cocharacter `e_i` (`i < ⌊n/2⌋`), `inertBaseChangeCocharHom n` yields
`+e_i` in `UnitaryCochar (n / 2)`. -/
theorem inertBaseChangeCocharHom_basis_left {n : ℕ} {i : Fin n} (hi : i.1 < n / 2) :
    inertBaseChangeCocharHom n (glCocharBasis n i) = unitaryCocharBasis (n / 2) ⟨i.1, hi⟩ := by
  ext j; simp only [inertBaseChangeCocharHom_toVec, glCocharBasis_toVec, unitaryCocharBasis_toVec]
  have hne : (⟨n - 1 - j.1, by omega⟩ : Fin n) ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [ite_eq_right hne, sub_zero]
  by_cases hji : j.1 = i.1
  · rw [ite_eq_left (Fin.ext hji), ite_eq_left (Fin.ext hji)]
  · rw [ite_eq_right (fun h ↦ hji (congrArg Fin.val h)),
      ite_eq_right (fun h ↦ hji (congrArg Fin.val h))]

/-- On a right-half basis cocharacter `e_i` (`n - ⌊n/2⌋ ≤ i`), `inertBaseChangeCocharHom n` yields
`-e_{n-1-i}` in `UnitaryCochar (n / 2)`. -/
theorem inertBaseChangeCocharHom_basis_right {n : ℕ} {i : Fin n} (hi : n - n / 2 ≤ i.1) :
    inertBaseChangeCocharHom n (glCocharBasis n i) =
      (unitaryCocharBasis (n / 2) ⟨n - 1 - i.1, by omega⟩)⁻¹ := by
  ext j; simp only [inertBaseChangeCocharHom_toVec, glCocharBasis_toVec, UnitaryCochar.inv_toVec,
    unitaryCocharBasis_toVec]
  rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega), zero_sub]
  by_cases hji : j.1 = n - 1 - i.1
  · rw [ite_eq_left (Fin.ext (by dsimp; omega)), ite_eq_left (Fin.ext hji)]
  · rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
      ite_eq_right (fun h ↦ hji (congrArg Fin.val h))]

/-- On the middle basis cocharacter `e_{⌊n/2⌋}` when `n` is odd, `inertBaseChangeCocharHom n`
evaluates to `1`. -/
theorem inertBaseChangeCocharHom_basis_mid {n : ℕ} {i : Fin n} (hmid : i.1 = n / 2)
    (hodd : n % 2 = 1) : inertBaseChangeCocharHom n (glCocharBasis n i) = 1 := by
  ext j; simp only [inertBaseChangeCocharHom_toVec, glCocharBasis_toVec, UnitaryCochar.one_toVec]
  rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
    ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega), sub_zero]

private def liftSignedPermFun (n : ℕ) (w : SignedPerm (n / 2)) (i : Fin n) : Fin n :=
  if h₁ : i.1 < n / 2 then
    let j : Fin (n / 2) := ⟨i.1, h₁⟩
    let k : Fin (n / 2) := w.perm j
    if w.sign j then ⟨n - 1 - k.1, by omega⟩ else ⟨k.1, by omega⟩
  else if h₂ : n - n / 2 ≤ i.1 then
    let j : Fin (n / 2) := ⟨n - 1 - i.1, by omega⟩
    let k : Fin (n / 2) := w.perm j
    if w.sign j then ⟨k.1, by omega⟩ else ⟨n - 1 - k.1, by omega⟩
  else i

private theorem liftSignedPermFun_one (n : ℕ) (i : Fin n) : liftSignedPermFun n 1 i = i := by
  unfold liftSignedPermFun; by_cases h₁ : i.1 < n / 2
  · simp [h₁]
  · by_cases h₂ : n - n / 2 ≤ i.1
    · simp only [h₁, ↓reduceDIte, h₂, SignedPerm.one_perm, Equiv.Perm.coe_one, id_eq,
        SignedPerm.one_sign, Bool.false_eq_true, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
    · simp [h₁, h₂]

private def mirrorFin (n : ℕ) (b : Bool) (k : Fin (n / 2)) : Fin n :=
  if b then ⟨n - 1 - k.1, by omega⟩ else ⟨k.1, by omega⟩

private theorem liftSignedPermFun_mirrorFin (n : ℕ) (w : SignedPerm (n / 2)) (b : Bool)
    (k : Fin (n / 2)) :
    liftSignedPermFun n w (mirrorFin n b k) =
      mirrorFin n (xor (w.sign k) b) (w.perm k) := by
  unfold mirrorFin liftSignedPermFun; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, k.2, ↓reduceDIte, Fin.eta]
  · have hge : ¬ n - 1 - k.1 < n / 2 := by omega
    have hge' : n - n / 2 ≤ n - 1 - k.1 := by omega
    have hsub : (⟨n - 1 - (n - 1 - k.1), by omega⟩ : Fin (n / 2)) = k := Fin.ext (by dsimp; omega)
    simp only [↓reduceIte, Bool.xor_true, hge, ↓reduceDIte, hge', hsub]
    cases w.sign k <;> rfl

private theorem liftSignedPermFun_mul (n : ℕ) (w₁ w₂ : SignedPerm (n / 2)) (i : Fin n) :
    liftSignedPermFun n (w₁ * w₂) i = liftSignedPermFun n w₁ (liftSignedPermFun n w₂ i) := by
  have hmir : ∀ b k, liftSignedPermFun n (w₁ * w₂) (mirrorFin n b k) =
      liftSignedPermFun n w₁ (liftSignedPermFun n w₂ (mirrorFin n b k)) := fun b k ↦ by
    rw [liftSignedPermFun_mirrorFin, liftSignedPermFun_mirrorFin, liftSignedPermFun_mirrorFin]
    congr 1; rw [SignedPerm.mul_sign, Bool.xor_assoc]
  by_cases h₁ : i.1 < n / 2
  · exact (show i = mirrorFin n false ⟨i.1, h₁⟩ from Fin.ext rfl) ▸ hmir false ⟨i.1, h₁⟩
  · by_cases h₂ : n - n / 2 ≤ i.1
    · exact (show i = mirrorFin n true ⟨n - 1 - i.1, by omega⟩ from
        Fin.ext (by simp [mirrorFin]; omega)) ▸ hmir true ⟨n - 1 - i.1, by omega⟩
    · unfold liftSignedPermFun; simp [h₁, h₂]

/-- Canonical Weyl group embedding `SignedPerm (n / 2) →* Equiv.Perm (Fin n)` realizing
`W(C_{⌊n/2⌋})` as the centralizer of the order-reversing involution on `Fin n`. -/
def liftSignedPerm (n : ℕ) : SignedPerm (n / 2) →* Equiv.Perm (Fin n) where
  toFun w :=
    { toFun := liftSignedPermFun n w
      invFun := liftSignedPermFun n w⁻¹
      left_inv i := by rw [← liftSignedPermFun_mul, inv_mul_cancel, liftSignedPermFun_one]
      right_inv i := by rw [← liftSignedPermFun_mul, mul_inv_cancel, liftSignedPermFun_one] }
  map_one' := Equiv.ext fun i ↦ liftSignedPermFun_one n i
  map_mul' w₁ w₂ := Equiv.ext fun i ↦ liftSignedPermFun_mul n w₁ w₂ i

/-- Equivariance of `inertBaseChangeCocharHom` with respect to `liftSignedPerm`. -/
theorem inertBaseChangeCocharHom_liftSignedPerm_smul (n : ℕ) (w : SignedPerm (n / 2))
    (v : GLCochar n) :
    inertBaseChangeCocharHom n (liftSignedPerm n w • v) = w • inertBaseChangeCocharHom n v := by
  ext j; simp only [inertBaseChangeCocharHom_toVec, perm_smul_glCochar_toVec, signedPerm_smul_toVec]
  rw [← map_inv (liftSignedPerm n) w]
  change v.toVec (liftSignedPermFun n w⁻¹ ⟨j.1, by omega⟩) -
      v.toVec (liftSignedPermFun n w⁻¹ ⟨n - 1 - j.1, by omega⟩) = _
  unfold liftSignedPermFun
  have hge : ¬ n - 1 - j.1 < n / 2 := by omega
  have hge' : n - n / 2 ≤ n - 1 - j.1 := by omega
  have hsub : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin (n / 2)) = j := Fin.ext (by dsimp; omega)
  simp only [j.2, ↓reduceDIte, hge, hge', hsub, Fin.eta, SignedPerm.inv_perm, SignedPerm.inv_sign]
  cases w.sign (w.perm⁻¹ j) <;> simp

/-- The inert base-change Satake homomorphism `glSatakeAlg R n →ₐ[R] unitaryInertSatakeAlg R n`
induced by `inertBaseChangeCocharHom n`. -/
noncomputable def inertBaseChangeSatakeHom (R : Type*) [CommSemiring R] (n : ℕ) :
    glSatakeAlg R n →ₐ[R] unitaryInertSatakeAlg R n :=
  codRestrictWInv (MonoidAlgebra.mapDomainAlgHom R R (inertBaseChangeCocharHom n))
    (liftSignedPerm n) fun w v ↦ by simp [inertBaseChangeCocharHom_liftSignedPerm_smul]

/-- Coercion of `inertBaseChangeSatakeHom` to `MonoidAlgebra R (UnitaryCochar (n / 2))`. -/
@[simp] theorem coe_inertBaseChangeSatakeHom_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (p : glSatakeAlg R n) :
    (inertBaseChangeSatakeHom R n p : MonoidAlgebra R (UnitaryCochar (n / 2))) =
      MonoidAlgebra.mapDomainAlgHom R R (inertBaseChangeCocharHom n) p.1 := by
  rw [inertBaseChangeSatakeHom, codRestrictWInv]; rfl

/-- Satake parameter compatibility for inert base change: evaluating `inertBaseChangeSatakeHom` at
a unitary Satake character `χ : UnitaryCochar (n / 2) →* Sˣ` equals evaluating on `glSatakeAlg` at
the conjugate-self-dual character `χ.comp (inertBaseChangeCocharHom n)`. -/
theorem wOrbitAlgHom_inertBaseChangeSatakeHom (R : Type*) {S : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S] (n : ℕ) (χ : UnitaryCochar (n / 2) →* Sˣ) :
    (HeckeCosetModule.wOrbitAlgHom R (W := SignedPerm (n / 2)) χ).comp
        (inertBaseChangeSatakeHom R n) =
      HeckeCosetModule.wOrbitAlgHom R (W := Equiv.Perm (Fin n))
        (χ.comp (inertBaseChangeCocharHom n)) := by
  ext p; simp only [AlgHom.comp_apply, HeckeCosetModule.wOrbitAlgHom_apply,
    coe_inertBaseChangeSatakeHom_apply]
  exact AlgHom.congr_fun (monoidAlgebra_algHom_ext (f :=
      (MonoidAlgebra.lift R S (UnitaryCochar (n / 2)) ((Units.coeHom S).comp χ)).comp
        (MonoidAlgebra.mapDomainAlgHom R R (inertBaseChangeCocharHom n)))
    (g := MonoidAlgebra.lift R S (GLCochar n)
      ((Units.coeHom S).comp (χ.comp (inertBaseChangeCocharHom n)))) fun v ↦ by simp) p.1

/-- Conjugate-self-dual Satake coordinates of `χ.comp (inertBaseChangeCocharHom n)` on the
standard basis of `GLCochar n`: `(χ(e_0), …, χ(e_{m-1}), [1], χ(e_{m-1})⁻¹, …, χ(e_0)⁻¹)`. -/
theorem inertBaseChangeChar_basis {S : Type*} [Monoid S] {n : ℕ}
    (χ : UnitaryCochar (n / 2) →* Sˣ) (i : Fin n) :
    (χ.comp (inertBaseChangeCocharHom n)) (glCocharBasis n i) =
      if h₁ : i.1 < n / 2 then χ (unitaryCocharBasis (n / 2) ⟨i.1, h₁⟩)
      else if h₂ : n - n / 2 ≤ i.1 then
        (χ (unitaryCocharBasis (n / 2) ⟨n - 1 - i.1, by omega⟩))⁻¹
      else 1 := by
  simp only [MonoidHom.comp_apply]; by_cases h₁ : i.1 < n / 2
  · rw [dite_eq_left h₁, inertBaseChangeCocharHom_basis_left h₁]
  · rw [dite_eq_right h₁]; by_cases h₂ : n - n / 2 ≤ i.1
    · rw [dite_eq_left h₂, inertBaseChangeCocharHom_basis_right h₂, map_inv]
    · rw [dite_eq_right h₂, inertBaseChangeCocharHom_basis_mid (by omega) (by omega), map_one]

/-- Spherical inert base-change Hecke homomorphism `𝕋 (⊤ : Submonoid G₁) K₁ R →ₐ[R]
𝕋 (⊤ : Submonoid G₂) K₂ R` lifted across Satake isomorphisms via
`HeckeCosetModule.sphericalHeckeTransfer`. -/
noncomputable def sphericalInertBaseChangeHom {G₁ G₂ R : Type*} [Group G₁] [Group G₂]
    {K₁ : Subgroup G₁} {K₂ : Subgroup G₂}
    [IsHeckeTriple (⊤ : Submonoid G₁) K₁ K₁] [IsHeckeTriple (⊤ : Submonoid G₂) K₂ K₂]
    [CommSemiring R] (n : ℕ)
    (S_GL : 𝕋 (⊤ : Submonoid G₁) K₁ R ≃ₐ[R] glSatakeAlg R n)
    (S_U : 𝕋 (⊤ : Submonoid G₂) K₂ R ≃ₐ[R] unitaryInertSatakeAlg R n) :
    𝕋 (⊤ : Submonoid G₁) K₁ R →ₐ[R] 𝕋 (⊤ : Submonoid G₂) K₂ R :=
  HeckeCosetModule.sphericalHeckeTransfer S_GL S_U (inertBaseChangeSatakeHom R n)

/-- Intertwining property `S_U ∘ b = inertBaseChangeSatakeHom ∘ S_GL` for
`sphericalInertBaseChangeHom`. -/
@[simp]
theorem comp_sphericalInertBaseChangeHom {G₁ G₂ R : Type*} [Group G₁] [Group G₂]
    {K₁ : Subgroup G₁} {K₂ : Subgroup G₂}
    [IsHeckeTriple (⊤ : Submonoid G₁) K₁ K₁] [IsHeckeTriple (⊤ : Submonoid G₂) K₂ K₂]
    [CommSemiring R] (n : ℕ)
    (S_GL : 𝕋 (⊤ : Submonoid G₁) K₁ R ≃ₐ[R] glSatakeAlg R n)
    (S_U : 𝕋 (⊤ : Submonoid G₂) K₂ R ≃ₐ[R] unitaryInertSatakeAlg R n) :
    S_U.toAlgHom.comp (sphericalInertBaseChangeHom n S_GL S_U) =
      (inertBaseChangeSatakeHom R n).comp S_GL.toAlgHom := by
  rw [sphericalInertBaseChangeHom]
  exact HeckeCosetModule.comp_sphericalHeckeTransfer S_GL S_U (inertBaseChangeSatakeHom R n)

end InertBaseChange

section SplitBaseChange

/-- The inversion (contragredient) automorphism `v ↦ v⁻¹` on `GLCochar n`. -/
def glContragredientCocharHom (n : ℕ) : GLCochar n →* GLCochar n where
  toFun v := v⁻¹
  map_one' := inv_one
  map_mul' a b := by rw [mul_inv, mul_comm]

/-- Contragredient involution `X_i ↦ X_i⁻¹` on `glSatakeAlg R n`. -/
noncomputable def glContragredientSatakeHom (R : Type*) [CommSemiring R] (n : ℕ) :
    glSatakeAlg R n →ₐ[R] glSatakeAlg R n :=
  codRestrictWInv (MonoidAlgebra.mapDomainAlgHom R R (glContragredientCocharHom n)) id
    fun σ v ↦ by simp [glContragredientCocharHom, smul_inv']

/-- Coercion of `glContragredientSatakeHom` to `MonoidAlgebra R (GLCochar n)`. -/
@[simp]
theorem coe_glContragredientSatakeHom_apply (R : Type*) [CommSemiring R] (n : ℕ)
    (p : glSatakeAlg R n) :
    (glContragredientSatakeHom R n p : MonoidAlgebra R (GLCochar n)) =
      MonoidAlgebra.mapDomainAlgHom R R (glContragredientCocharHom n) p.1 := by
  rw [glContragredientSatakeHom, codRestrictWInv]; rfl

/-- `glContragredientSatakeHom` is an involution on `glSatakeAlg R n`. -/
@[simp]
theorem glContragredientSatakeHom_comp_self (R : Type*) [CommSemiring R] (n : ℕ) :
    (glContragredientSatakeHom R n).comp (glContragredientSatakeHom R n) =
      AlgHom.id R (glSatakeAlg R n) := by
  ext p
  simp only [AlgHom.comp_apply, AlgHom.id_apply, coe_glContragredientSatakeHom_apply]
  rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp]
  have hid : (glContragredientCocharHom n).comp (glContragredientCocharHom n) =
      MonoidHom.id (GLCochar n) := by ext v i; simp [glContragredientCocharHom]
  rw [hid, MonoidAlgebra.mapDomainAlgHom_id, AlgHom.id_apply]

/-- The split base-change Satake homomorphism
`glSatakeAlg R n ⊗[R] glSatakeAlg R n →ₐ[R] glSatakeAlg R n` sending `f₁ ⊗ f₂ ↦ f₁ * θ(f₂)`,
where `θ = glContragredientSatakeHom R n` is the contragredient involution (`X_i ↦ X_i⁻¹`). -/
noncomputable def splitBaseChangeSatakeHom (R : Type*) [CommSemiring R] (n : ℕ) :
    glSatakeAlg R n ⊗[R] glSatakeAlg R n →ₐ[R] glSatakeAlg R n :=
  Algebra.TensorProduct.productMap (AlgHom.id R (glSatakeAlg R n)) (glContragredientSatakeHom R n)

/-- Evaluation of `splitBaseChangeSatakeHom` on a pure tensor `f₁ ⊗ₜ f₂`. -/
@[simp]
theorem splitBaseChangeSatakeHom_tmul (R : Type*) [CommSemiring R] (n : ℕ)
    (f₁ f₂ : glSatakeAlg R n) :
    splitBaseChangeSatakeHom R n (f₁ ⊗ₜ[R] f₂) = f₁ * glContragredientSatakeHom R n f₂ := by
  simp [splitBaseChangeSatakeHom]

end SplitBaseChange

section EndoscopicSatake

/-- Product action of `SignedPerm m₁ × SignedPerm m₂` on `UnitaryCochar m₁ × UnitaryCochar m₂`. -/
instance instMulDistribMulActionProdSignedPerm (m₁ m₂ : ℕ) :
    MulDistribMulAction (SignedPerm m₁ × SignedPerm m₂) (UnitaryCochar m₁ × UnitaryCochar m₂) where
  smul w v := (w.1 • v.1, w.2 • v.2)
  one_smul _ := Prod.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_mul _ _ _ := Prod.ext (smul_mul' _ _ _) (smul_mul' _ _ _)
  smul_one _ := Prod.ext (smul_one _) (smul_one _)

private theorem existsUnique_dominant_prod (m₁ m₂ : ℕ)
    (v : UnitaryCochar m₁ × UnitaryCochar m₂) :
    ∃! d : (signedDominantSet m₁ ×ˢ signedDominantSet m₂),
      ∃ w : SignedPerm m₁ × SignedPerm m₂, w • (d : UnitaryCochar m₁ × UnitaryCochar m₂) = v := by
  obtain ⟨d₁, ⟨w₁, hw₁⟩, hu₁⟩ := existsUnique_dominant_signedPerm v.1
  obtain ⟨d₂, ⟨w₂, hw₂⟩, hu₂⟩ := existsUnique_dominant_signedPerm v.2
  refine ⟨⟨(d₁.1, d₂.1), d₁.2, d₂.2⟩, ⟨(w₁, w₂), Prod.ext hw₁ hw₂⟩, ?_⟩
  rintro ⟨⟨u₁, u₂⟩, hu₁', hu₂'⟩ ⟨⟨y₁, y₂⟩, hy⟩
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (hu₁ ⟨u₁, hu₁'⟩ ⟨y₁, congrArg Prod.fst hy⟩))
    (congrArg Subtype.val (hu₂ ⟨u₂, hu₂'⟩ ⟨y₂, congrArg Prod.snd hy⟩)))

private noncomputable def unitarySatakeTensorToProd (R : Type*) [CommSemiring R] (n₁ n₂ : ℕ) :
    unitaryInertSatakeAlg R n₁ ⊗[R] unitaryInertSatakeAlg R n₂ →ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) R
        (UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2)) :=
  Algebra.TensorProduct.productMap
    (codRestrictWInv (MonoidAlgebra.mapDomainAlgHom R R
      (MonoidHom.inl (UnitaryCochar (n₁ / 2)) (UnitaryCochar (n₂ / 2)))) Prod.fst fun w v ↦ by
      simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        MonoidHom.inl_apply, MonoidAlgebra.domCongr_single, MulDistribMulAction.toMulEquiv_apply]
      change MonoidAlgebra.single (w.1 • v, w.2 • (1 : UnitaryCochar (n₂ / 2))) (1 : R) = _
      rw [smul_one])
    (codRestrictWInv (MonoidAlgebra.mapDomainAlgHom R R
      (MonoidHom.inr (UnitaryCochar (n₁ / 2)) (UnitaryCochar (n₂ / 2)))) Prod.snd fun w v ↦ by
      simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        MonoidHom.inr_apply, MonoidAlgebra.domCongr_single, MulDistribMulAction.toMulEquiv_apply]
      change MonoidAlgebra.single (w.1 • (1 : UnitaryCochar (n₁ / 2)), w.2 • v) (1 : R) = _
      rw [smul_one])

private theorem coe_unitarySatakeTensorToProd_tmul (R : Type*) [CommSemiring R] (n₁ n₂ : ℕ)
    (p₁ : unitaryInertSatakeAlg R n₁) (p₂ : unitaryInertSatakeAlg R n₂)
    (ν : UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2)) :
    (unitarySatakeTensorToProd R n₁ n₂ (p₁ ⊗ₜ[R] p₂) :
        MonoidAlgebra R (UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2))).coeff ν =
      p₁.1.coeff ν.1 * p₂.1.coeff ν.2 := by
  classical
  have hgen : ∀ (f₁ : MonoidAlgebra R (UnitaryCochar (n₁ / 2)))
      (f₂ : MonoidAlgebra R (UnitaryCochar (n₂ / 2))),
      (MonoidAlgebra.mapDomainAlgHom R R
            (MonoidHom.inl (UnitaryCochar (n₁ / 2)) (UnitaryCochar (n₂ / 2))) f₁ *
          MonoidAlgebra.mapDomainAlgHom R R
            (MonoidHom.inr (UnitaryCochar (n₁ / 2)) (UnitaryCochar (n₂ / 2))) f₂).coeff ν =
        f₁.coeff ν.1 * f₂.coeff ν.2 := by
    intro f₁ f₂; induction f₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
        MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
    | single v₁ r₁ =>
      induction f₂ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
          MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
      | single v₂ r₂ =>
        simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
          MonoidHom.inl_apply, MonoidHom.inr_apply, MonoidAlgebra.single_mul_single,
          Prod.mk_mul_mk, mul_one, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          Prod.ext_iff]
        split_ifs <;> simp_all
  exact hgen p₁.1 p₂.1

/-- Canonical `R`-algebra isomorphism identifying
`unitaryInertSatakeAlg R n₁ ⊗[R] unitaryInertSatakeAlg R n₂` with the product Weyl-invariant
Satake algebra of `U_{n₁} × U_{n₂}`. -/
noncomputable def unitarySatakeTensorEquiv (R : Type*) [CommSemiring R] (n₁ n₂ : ℕ) :
    unitaryInertSatakeAlg R n₁ ⊗[R] unitaryInertSatakeAlg R n₂ ≃ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) R
        (UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2)) :=
  AlgEquiv.ofBijective (unitarySatakeTensorToProd R n₁ n₂) <| by
    let bT := (unitaryInertOrbitSumBasis R n₁).tensorProduct (unitaryInertOrbitSumBasis R n₂)
    let bP := HeckeCosetModule.orbitSumBasis
      (W := SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) (R := R)
      (existsUnique_dominant_prod (n₁ / 2) (n₂ / 2))
    let eIdx : (signedDominantSet (n₁ / 2) × signedDominantSet (n₂ / 2)) ≃
        ↑(signedDominantSet (n₁ / 2) ×ˢ signedDominantSet (n₂ / 2)) :=
      ⟨fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hmap : ∀ idx, unitarySatakeTensorToProd R n₁ n₂ (bT idx) = bP (eIdx idx) := by
      rintro ⟨lam₁, lam₂⟩; apply Subtype.ext; ext ⟨ν₁, ν₂⟩
      simp only [bT, Module.Basis.tensorProduct_apply, unitaryInertOrbitSumBasis_apply,
        coe_unitarySatakeTensorToProd_tmul, bP, HeckeCosetModule.orbitSumBasis_apply]
      by_cases h₁ : ∃ w₁ : SignedPerm (n₁ / 2), w₁ • (lam₁ : UnitaryCochar (n₁ / 2)) = ν₁
      · by_cases h₂ : ∃ w₂ : SignedPerm (n₂ / 2), w₂ • (lam₂ : UnitaryCochar (n₂ / 2)) = ν₂
        · obtain ⟨w₁, hw₁⟩ := h₁; obtain ⟨w₂, hw₂⟩ := h₂
          rw [HeckeCosetModule.coeff_orbitSum_of_exists ⟨w₁, hw₁⟩,
            HeckeCosetModule.coeff_orbitSum_of_exists ⟨w₂, hw₂⟩, mul_one,
            HeckeCosetModule.coeff_orbitSum_of_exists ⟨(w₁, w₂), Prod.ext hw₁ hw₂⟩]
        · rw [HeckeCosetModule.coeff_orbitSum_of_not_exists h₂, mul_zero,
            HeckeCosetModule.coeff_orbitSum_of_not_exists]
          rintro ⟨⟨_, w₂⟩, hw⟩; exact h₂ ⟨w₂, congrArg Prod.snd hw⟩
      · rw [HeckeCosetModule.coeff_orbitSum_of_not_exists h₁, zero_mul,
          HeckeCosetModule.coeff_orbitSum_of_not_exists]
        rintro ⟨⟨w₁, _⟩, hw⟩; exact h₁ ⟨w₁, congrArg Prod.fst hw⟩
    have hlin : (unitarySatakeTensorToProd R n₁ n₂).toLinearMap =
        bT.equiv (bP.reindex eIdx.symm) (Equiv.refl _) := bT.ext fun idx ↦ by simpa using hmap idx
    change Function.Bijective (unitarySatakeTensorToProd R n₁ n₂).toLinearMap
    rw [hlin]; exact (bT.equiv (bP.reindex eIdx.symm) (Equiv.refl _)).bijective

private def endoscopicCocharProj (n₁ n₂ : ℕ) :
    UnitaryCochar ((n₁ + n₂) / 2) →* UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2) where
  toFun v := (⟨fun i ↦ v.toVec ⟨i.1, by omega⟩⟩, ⟨fun j ↦ v.toVec ⟨n₁ / 2 + j.1, by omega⟩⟩)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp

private def endoscopicScalarChar {R : Type*} [CommRing R] (n₁ n₂ : ℕ) (η₁ η₂ : Rˣ) :
    UnitaryCochar ((n₁ + n₂) / 2) →* Rˣ where
  toFun v :=
    (∏ i : Fin (n₁ / 2), η₁ ^ v.toVec ⟨i.1, by omega⟩) *
    (∏ j : Fin (n₂ / 2), η₂ ^ v.toVec ⟨n₁ / 2 + j.1, by omega⟩) *
    (if h : n₁ / 2 + n₂ / 2 < (n₁ + n₂) / 2 then
      (η₁ * η₂) ^ v.toVec ⟨n₁ / 2 + n₂ / 2, h⟩ else 1)
  map_one' := by simp
  map_mul' a b := by
    simp only [UnitaryCochar.mul_toVec, zpow_add, Finset.prod_mul_distrib]
    split_ifs <;> [skip; simp only [mul_one]] <;> ac_rfl

private def embedBlockPermFun (n₁ n₂ : ℕ)
    (w : Equiv.Perm (Fin (n₁ / 2)) × Equiv.Perm (Fin (n₂ / 2)))
    (k : Fin ((n₁ + n₂) / 2)) : Fin ((n₁ + n₂) / 2) :=
  if h₁ : k.1 < n₁ / 2 then ⟨(w.1 ⟨k.1, h₁⟩).1, by omega⟩
  else if h₂ : k.1 < n₁ / 2 + n₂ / 2 then
    ⟨n₁ / 2 + (w.2 ⟨k.1 - n₁ / 2, by omega⟩).1, by omega⟩
  else k

private theorem embedBlockPermFun_one (n₁ n₂ : ℕ) (k : Fin ((n₁ + n₂) / 2)) :
    embedBlockPermFun n₁ n₂ 1 k = k := by
  unfold embedBlockPermFun; by_cases h₁ : k.1 < n₁ / 2
  · simp [h₁]
  · by_cases h₂ : k.1 < n₁ / 2 + n₂ / 2
    · simp only [Prod.snd_one, Equiv.Perm.coe_one, id_eq, h₁, ↓reduceDIte, h₂]
      exact Fin.ext (by dsimp; omega)
    · simp [h₁, h₂]

private theorem embedBlockPermFun_mul (n₁ n₂ : ℕ)
    (a b : Equiv.Perm (Fin (n₁ / 2)) × Equiv.Perm (Fin (n₂ / 2)))
    (k : Fin ((n₁ + n₂) / 2)) :
    embedBlockPermFun n₁ n₂ (a * b) k =
      embedBlockPermFun n₁ n₂ a (embedBlockPermFun n₁ n₂ b k) := by
  by_cases h₁ : k.1 < n₁ / 2
  · unfold embedBlockPermFun; simp [h₁, Equiv.Perm.coe_mul]
  · by_cases h₂ : k.1 < n₁ / 2 + n₂ / 2
    · set j := b.2 ⟨k.1 - n₁ / 2, by omega⟩
      have hge : ¬ n₁ / 2 + j.1 < n₁ / 2 := by omega
      have hlt : n₁ / 2 + j.1 < n₁ / 2 + n₂ / 2 := by omega
      have hsub : (⟨n₁ / 2 + j.1 - n₁ / 2, by omega⟩ : Fin (n₂ / 2)) = j :=
        Fin.ext (by dsimp; omega)
      simp only [embedBlockPermFun, h₁, ↓reduceDIte, h₂, Prod.snd_mul, Equiv.Perm.coe_mul,
        Function.comp_apply]
      change (⟨n₁ / 2 + (a.2 j).1, _⟩ : Fin ((n₁ + n₂) / 2)) =
        if h₁' : n₁ / 2 + j.1 < n₁ / 2 then _
        else if h₂' : n₁ / 2 + j.1 < n₁ / 2 + n₂ / 2 then _ else _
      rw [dite_eq_right hge, dite_eq_left hlt]
      exact Fin.ext (congrArg (n₁ / 2 + ·) (congrArg (fun x ↦ (a.2 x).1) hsub.symm))
    · unfold embedBlockPermFun; simp [h₁, h₂]

private def embedBlockSignedPerm (n₁ n₂ : ℕ)
    (w : SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) : SignedPerm ((n₁ + n₂) / 2) where
  perm :=
    { toFun := embedBlockPermFun n₁ n₂ (w.1.perm, w.2.perm)
      invFun := embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹)
      left_inv k := by
        rw [← embedBlockPermFun_mul, show (w.1.perm⁻¹, w.2.perm⁻¹) * (w.1.perm, w.2.perm) = 1 by
          ext <;> simp, embedBlockPermFun_one]
      right_inv k := by
        rw [← embedBlockPermFun_mul, show (w.1.perm, w.2.perm) * (w.1.perm⁻¹, w.2.perm⁻¹) = 1 by
          ext <;> simp, embedBlockPermFun_one] }
  sign k :=
    if h₁ : k.1 < n₁ / 2 then w.1.sign ⟨k.1, h₁⟩
    else if h₂ : k.1 < n₁ / 2 + n₂ / 2 then w.2.sign ⟨k.1 - n₁ / 2, by omega⟩
    else false

private theorem embedBlock_smul_left (n₁ n₂ : ℕ) (w : SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2))
    (v : UnitaryCochar ((n₁ + n₂) / 2)) (i : Fin (n₁ / 2)) :
    (embedBlockSignedPerm n₁ n₂ w • v).toVec ⟨i.1, by omega⟩ =
      if w.1.sign (w.1.perm⁻¹ i) then -v.toVec ⟨(w.1.perm⁻¹ i).1, by omega⟩
      else v.toVec ⟨(w.1.perm⁻¹ i).1, by omega⟩ := by
  simp only [signedPerm_smul_toVec]
  change (if (embedBlockSignedPerm n₁ n₂ w).sign
        (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨i.1, by omega⟩) then
      -v.toVec (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨i.1, by omega⟩)
    else v.toVec (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨i.1, by omega⟩)) = _
  simp [embedBlockSignedPerm, embedBlockPermFun]

private theorem embedBlock_smul_right (n₁ n₂ : ℕ) (w : SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2))
    (v : UnitaryCochar ((n₁ + n₂) / 2)) (j : Fin (n₂ / 2)) :
    (embedBlockSignedPerm n₁ n₂ w • v).toVec ⟨n₁ / 2 + j.1, by omega⟩ =
      if w.2.sign (w.2.perm⁻¹ j) then -v.toVec ⟨n₁ / 2 + (w.2.perm⁻¹ j).1, by omega⟩
      else v.toVec ⟨n₁ / 2 + (w.2.perm⁻¹ j).1, by omega⟩ := by
  have hge : ¬ n₁ / 2 + j.1 < n₁ / 2 := by omega
  have hlt : n₁ / 2 + j.1 < n₁ / 2 + n₂ / 2 := by omega
  simp only [signedPerm_smul_toVec]
  change (if (embedBlockSignedPerm n₁ n₂ w).sign
        (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨n₁ / 2 + j.1, by omega⟩) then
      -v.toVec (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨n₁ / 2 + j.1, by omega⟩)
    else v.toVec (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨n₁ / 2 + j.1, by omega⟩)) = _
  simp [embedBlockSignedPerm, embedBlockPermFun, hge, hlt]

private theorem endoscopicCocharProj_block_smul (n₁ n₂ : ℕ)
    (w : SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) (v : UnitaryCochar ((n₁ + n₂) / 2)) :
    endoscopicCocharProj n₁ n₂ (embedBlockSignedPerm n₁ n₂ w • v) =
      w • endoscopicCocharProj n₁ n₂ v := by
  ext i
  · exact embedBlock_smul_left n₁ n₂ w v i
  · exact embedBlock_smul_right n₁ n₂ w v i

private theorem zpow_neg_of_sq_eq_one {R : Type*} [CommRing R] {η : Rˣ} (hη : η ^ 2 = 1) (k : ℤ) :
    η ^ (-k) = η ^ k := by
  have hinv : η⁻¹ = η := inv_eq_of_mul_eq_one_right (by simpa [sq] using hη)
  rw [zpow_neg, ← inv_zpow, hinv]

private theorem endoscopicScalarChar_block_smul {R : Type*} [CommRing R] (n₁ n₂ : ℕ)
    {η₁ η₂ : Rˣ} (hη₁ : η₁ ^ 2 = 1) (hη₂ : η₂ ^ 2 = 1)
    (w : SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) (v : UnitaryCochar ((n₁ + n₂) / 2)) :
    endoscopicScalarChar n₁ n₂ η₁ η₂ (embedBlockSignedPerm n₁ n₂ w • v) =
      endoscopicScalarChar n₁ n₂ η₁ η₂ v := by
  simp only [endoscopicScalarChar, MonoidHom.coe_mk, OneHom.coe_mk]
  have h1 : (∏ i : Fin (n₁ / 2), η₁ ^ (embedBlockSignedPerm n₁ n₂ w • v).toVec ⟨i.1, by omega⟩) =
      ∏ i : Fin (n₁ / 2), η₁ ^ v.toVec ⟨i.1, by omega⟩ := by
    have hpt : ∀ i : Fin (n₁ / 2),
        η₁ ^ (embedBlockSignedPerm n₁ n₂ w • v).toVec ⟨i.1, by omega⟩ =
          η₁ ^ v.toVec ⟨(w.1.perm⁻¹ i).1, by omega⟩ := fun i ↦ by
      rw [embedBlock_smul_left]; cases w.1.sign (w.1.perm⁻¹ i) <;> simp [zpow_neg_of_sq_eq_one hη₁]
    simp_rw [hpt]
    exact Equiv.prod_comp w.1.perm⁻¹ (fun i : Fin (n₁ / 2) ↦ η₁ ^ v.toVec ⟨i.1, by omega⟩)
  have h2 : (∏ j : Fin (n₂ / 2),
        η₂ ^ (embedBlockSignedPerm n₁ n₂ w • v).toVec ⟨n₁ / 2 + j.1, by omega⟩) =
      ∏ j : Fin (n₂ / 2), η₂ ^ v.toVec ⟨n₁ / 2 + j.1, by omega⟩ := by
    have hpt : ∀ j : Fin (n₂ / 2),
        η₂ ^ (embedBlockSignedPerm n₁ n₂ w • v).toVec ⟨n₁ / 2 + j.1, by omega⟩ =
          η₂ ^ v.toVec ⟨n₁ / 2 + (w.2.perm⁻¹ j).1, by omega⟩ := fun j ↦ by
      rw [embedBlock_smul_right]; cases w.2.sign (w.2.perm⁻¹ j) <;> simp [zpow_neg_of_sq_eq_one hη₂]
    simp_rw [hpt]
    exact Equiv.prod_comp w.2.perm⁻¹ (fun j : Fin (n₂ / 2) ↦ η₂ ^ v.toVec ⟨n₁ / 2 + j.1, by omega⟩)
  rw [h1, h2]; congr 1
  split_ifs with h
  · congr 1
    change (if (embedBlockSignedPerm n₁ n₂ w).sign
        (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨n₁ / 2 + n₂ / 2, h⟩) then
      -v.toVec (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨n₁ / 2 + n₂ / 2, h⟩)
      else v.toVec (embedBlockPermFun n₁ n₂ (w.1.perm⁻¹, w.2.perm⁻¹) ⟨n₁ / 2 + n₂ / 2, h⟩)) = _
    have hge1 : ¬ n₁ / 2 + n₂ / 2 < n₁ / 2 := by omega
    simp [embedBlockSignedPerm, embedBlockPermFun, hge1]
  · rfl

private noncomputable def endoscopicAmbientAlgHom (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (η₁ η₂ : Rˣ) :
    MonoidAlgebra R (UnitaryCochar ((n₁ + n₂) / 2)) →ₐ[R]
      MonoidAlgebra R (UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2)) :=
  MonoidAlgebra.lift R _ (UnitaryCochar ((n₁ + n₂) / 2))
    { toFun v := MonoidAlgebra.single (endoscopicCocharProj n₁ n₂ v)
        (endoscopicScalarChar n₁ n₂ η₁ η₂ v : R)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' a b := by
        rw [MonoidAlgebra.single_mul_single, map_mul, map_mul, Units.val_mul] }

/-- Endoscopic Satake homomorphism
`unitaryInertSatakeAlg R (n₁ + n₂) →ₐ[R] unitaryInertSatakeAlg R n₁ ⊗[R] unitaryInertSatakeAlg R n₂`
attached to quadratic characters `η₁, η₂ : Rˣ` (`η₁ ^ 2 = 1`, `η₂ ^ 2 = 1`) defining an unramified
endoscopic `L`-embedding `^L(U_{n₁} × U_{n₂}) ↪ ^L U_{n₁ + n₂}`. -/
noncomputable def endoscopicSatakeHom (R : Type*) [CommRing R] (n₁ n₂ : ℕ)
    (η₁ η₂ : Rˣ) (hη₁ : η₁ ^ 2 = 1) (hη₂ : η₂ ^ 2 = 1) :
    unitaryInertSatakeAlg R (n₁ + n₂) →ₐ[R]
      unitaryInertSatakeAlg R n₁ ⊗[R] unitaryInertSatakeAlg R n₂ :=
  (unitarySatakeTensorEquiv R n₁ n₂).symm.toAlgHom.comp <|
    codRestrictWInv (endoscopicAmbientAlgHom R n₁ n₂ η₁ η₂) (embedBlockSignedPerm n₁ n₂)
      fun w v ↦ by
        simp only [endoscopicAmbientAlgHom, MonoidAlgebra.lift_single, one_smul,
          MonoidHom.coe_mk, OneHom.coe_mk, MonoidAlgebra.domCongr_single,
          MulDistribMulAction.toMulEquiv_apply]
        rw [endoscopicCocharProj_block_smul, endoscopicScalarChar_block_smul n₁ n₂ hη₁ hη₂]

/-- Spherical endoscopic Hecke homomorphism lifted across Satake isomorphisms for `U_{n₁ + n₂}`
and `U_{n₁} × U_{n₂}` via `HeckeCosetModule.sphericalHeckeTransfer`. -/
noncomputable def sphericalEndoscopicHeckeHom {G H R : Type*} [Group G] [Group H]
    {K_G : Subgroup G} {K_H : Subgroup H}
    [IsHeckeTriple (⊤ : Submonoid G) K_G K_G] [IsHeckeTriple (⊤ : Submonoid H) K_H K_H]
    [CommRing R] (n₁ n₂ : ℕ) (η₁ η₂ : Rˣ) (hη₁ : η₁ ^ 2 = 1) (hη₂ : η₂ ^ 2 = 1)
    (S_G : 𝕋 (⊤ : Submonoid G) K_G R ≃ₐ[R] unitaryInertSatakeAlg R (n₁ + n₂))
    (S_H : 𝕋 (⊤ : Submonoid H) K_H R ≃ₐ[R]
      HeckeCosetModule.wInvariantSubalgebra (SignedPerm (n₁ / 2) × SignedPerm (n₂ / 2)) R
        (UnitaryCochar (n₁ / 2) × UnitaryCochar (n₂ / 2))) :
    𝕋 (⊤ : Submonoid G) K_G R →ₐ[R] 𝕋 (⊤ : Submonoid H) K_H R :=
  HeckeCosetModule.sphericalHeckeTransfer S_G S_H
    ((unitarySatakeTensorEquiv R n₁ n₂).toAlgHom.comp
      (endoscopicSatakeHom R n₁ n₂ η₁ η₂ hη₁ hη₂))

/-- Cocharacter character `UnitaryCochar 1 →* Rˣ` sending `v ↦ u ^ (v.toVec 0)`. -/
def unitaryCharOfUnit {R : Type*} [CommRing R] (u : Rˣ) : UnitaryCochar 1 →* Rˣ where
  toFun v := u ^ v.toVec 0
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

/-- Pointwise evaluation of `unitaryCharOfUnit`. -/
@[simp]
theorem unitaryCharOfUnit_apply {R : Type*} [CommRing R] (u : Rˣ) (v : UnitaryCochar 1) :
    unitaryCharOfUnit u v = u ^ v.toVec 0 := by
  rw [unitaryCharOfUnit]; rfl

/-- Explicit rank-`2` endoscopic Satake homomorphism `unitaryInertSatakeAlg R 2 →ₐ[R] R` sending
`Y ↦ -1`, dual to the non-trivial endoscopic `L`-embedding `^L(U(1) × U(1)) ↪ ^L U(1,1)`. -/
noncomputable def endoscopicSatakeHomU11 (R : Type*) [CommRing R] :
    unitaryInertSatakeAlg R 2 →ₐ[R] R :=
  HeckeCosetModule.wOrbitAlgHom R (W := SignedPerm 1) (unitaryCharOfUnit (-1 : Rˣ))

/-- Evaluation formula for `endoscopicSatakeHomU11`. -/
@[simp]
theorem endoscopicSatakeHomU11_apply (R : Type*) [CommRing R] (p : unitaryInertSatakeAlg R 2) :
    endoscopicSatakeHomU11 R p =
      MonoidAlgebra.lift R R (UnitaryCochar 1)
        ((Units.coeHom R).comp (unitaryCharOfUnit (-1 : Rˣ))) p.1 := by
  rw [endoscopicSatakeHomU11, HeckeCosetModule.wOrbitAlgHom_apply]

/-- Compatibility of `endoscopicSatakeHomU11` with `endoscopicSatakeHom R 1 1 1 (-1)`:
evaluating `endoscopicSatakeHom R 1 1 1 (-1)` at the trivial character of `U(1) × U(1)` recovers
`endoscopicSatakeHomU11`. -/
theorem endoscopicSatakeHomU11_eq_comp_endoscopicSatakeHom (R : Type*) [CommRing R] :
    (HeckeCosetModule.wOrbitAlgHom R (W := SignedPerm 0 × SignedPerm 0)
        (1 : UnitaryCochar 0 × UnitaryCochar 0 →* Rˣ)).comp
      ((unitarySatakeTensorEquiv R 1 1).toAlgHom.comp
        (endoscopicSatakeHom R 1 1 1 (-1) (by simp) (by simp))) =
      endoscopicSatakeHomU11 R := by
  ext p
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, endoscopicSatakeHom,
    AlgEquiv.apply_symm_apply, HeckeCosetModule.wOrbitAlgHom_apply]
  rw [endoscopicSatakeHomU11_apply]
  change MonoidAlgebra.lift R R (UnitaryCochar 0 × UnitaryCochar 0)
      ((Units.coeHom R).comp (1 : UnitaryCochar 0 × UnitaryCochar 0 →* Rˣ))
      (endoscopicAmbientAlgHom R 1 1 1 (-1) p.1) = _
  have hlift : (MonoidAlgebra.lift R R (UnitaryCochar 0 × UnitaryCochar 0)
        ((Units.coeHom R).comp (1 : UnitaryCochar 0 × UnitaryCochar 0 →* Rˣ))).comp
      (endoscopicAmbientAlgHom R 1 1 1 (-1)) =
      MonoidAlgebra.lift R R (UnitaryCochar 1)
        ((Units.coeHom R).comp (unitaryCharOfUnit (-1 : Rˣ))) :=
    monoidAlgebra_algHom_ext fun v ↦ by
      simp [endoscopicAmbientAlgHom, endoscopicScalarChar, unitaryCharOfUnit]
  exact AlgHom.congr_fun hlift p.1

end EndoscopicSatake

/-! ### 5. Exact `U(1,1)` and `U(2,1)` Spherical Satake Polynomials and Witnesses -/

section RankOneSatake

private noncomputable def u1Mon (R : Type*) [CommSemiring R] (j : ℤ) :
    MonoidAlgebra R (UnitaryCochar 1) :=
  MonoidAlgebra.single (unitaryCocharBasis 1 0 ^ j) 1

private theorem u1Mon_coeff {R : Type*} [CommSemiring R] (j : ℤ) (v : UnitaryCochar 1) :
    (u1Mon R j).coeff v = if v.toVec 0 = j then 1 else 0 := by
  classical
  simp only [u1Mon, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : unitaryCocharBasis 1 0 ^ j = v ↔ v.toVec 0 = j :=
    ⟨by rintro rfl; simp, fun hv ↦ by ext i; fin_cases i; simp [hv]⟩
  by_cases h : v.toVec 0 = j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

private theorem signedPerm1_toVec0 (w : SignedPerm 1) (v : UnitaryCochar 1) :
    (w • v).toVec 0 = if w.sign 0 then -v.toVec 0 else v.toVec 0 := by
  rw [signedPerm_smul_toVec, Subsingleton.elim (w.perm⁻¹ 0) 0]

private theorem coe_orbitSum_u1 (R : Type*) [CommSemiring R] :
    (HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) :
      MonoidAlgebra R (UnitaryCochar 1)) = u1Mon R 1 + u1Mon R (-1) := by
  classical
  ext v; rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, u1Mon_coeff, u1Mon_coeff]
  by_cases h1 : v.toVec 0 = 1
  · rw [HeckeCosetModule.coeff_orbitSum_of_exists
        ⟨1, by rw [one_smul]; ext i; fin_cases i; simp [h1]⟩,
      ite_eq_left h1, ite_eq_right (by omega), add_zero]
  · by_cases hm1 : v.toVec 0 = -1
    · rw [HeckeCosetModule.coeff_orbitSum_of_exists
        ⟨⟨1, fun _ ↦ true⟩, by ext i; fin_cases i; simp [hm1]⟩,
        ite_eq_right h1, ite_eq_left hm1, zero_add]
    · have hno : ¬ ∃ w : SignedPerm 1, w • unitaryCocharBasis 1 0 = v := by
        rintro ⟨w, hw⟩; have h0 := congrArg (fun u : UnitaryCochar 1 ↦ u.toVec 0) hw
        rw [signedPerm1_toVec0] at h0; simp only [unitaryCocharBasis_toVec, ↓reduceIte] at h0
        cases hws : w.sign 0 <;> simp [hws] at h0
        · exact h1 h0.symm
        · exact hm1 h0.symm
      rw [HeckeCosetModule.coeff_orbitSum_of_not_exists hno, ite_eq_right h1, ite_eq_right hm1,
        add_zero]

private theorem u11_coeff_formula {R : Type*} [CommRing R] (q : R) (k : ℕ)
    (v : UnitaryCochar 1) :
    (q ^ (k + 1) • (u1Mon R (k + 1 : ℤ) + u1Mon R (-(k + 1 : ℤ))) +
      ((q - 1) * q ^ k) • ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), u1Mon R j).coeff v =
      if |v.toVec 0| = (k + 1 : ℤ) then q ^ (k + 1)
      else if |v.toVec 0| ≤ (k : ℤ) then (q - 1) * q ^ k else 0 := by
  classical
  have hsum : (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), u1Mon R j).coeff v =
      if |v.toVec 0| ≤ (k : ℤ) then 1 else 0 := by
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; simp_rw [u1Mon_coeff]
    have hiff : v.toVec 0 ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) ↔ |v.toVec 0| ≤ (k : ℤ) := by
      simp [Finset.mem_Icc, abs_le]
    by_cases h : |v.toVec 0| ≤ (k : ℤ)
    · rw [Finset.sum_eq_single (v.toVec 0) (fun _ _ hj ↦ ite_eq_right (Ne.symm hj))
        (fun hnot ↦ absurd (hiff.mpr h) hnot), ite_eq_left rfl, ite_eq_left h]
    · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun (heq : v.toVec 0 = j) ↦
        h (hiff.mp (heq.symm ▸ hj)), ite_eq_right h]
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    u1Mon_coeff, u1Mon_coeff, hsum, smul_eq_mul, smul_eq_mul]
  have hdisj : ¬ (v.toVec 0 = (k + 1 : ℤ) ∧ v.toVec 0 = -(k + 1 : ℤ)) := by omega
  by_cases ha : |v.toVec 0| = (k + 1 : ℤ)
  · rw [ite_eq_left ha, ite_eq_right (by omega : ¬ |v.toVec 0| ≤ (k : ℤ)), mul_zero, add_zero]
    rcases eq_or_eq_neg_of_abs_eq ha with hp | hn
    · rw [ite_eq_left hp, ite_eq_right (fun h ↦ hdisj ⟨hp, h⟩), add_zero, mul_one]
    · rw [ite_eq_right (fun h ↦ hdisj ⟨h, hn⟩), ite_eq_left hn, zero_add, mul_one]
  · have hnp : v.toVec 0 ≠ (k + 1 : ℤ) := fun h ↦ ha (by rw [h]; exact abs_of_nonneg (by omega))
    have hnn : v.toVec 0 ≠ -(k + 1 : ℤ) := fun h ↦
      ha (by rw [h, abs_neg]; exact abs_of_nonneg (by omega))
    rw [ite_eq_right ha, ite_eq_right hnp, ite_eq_right hnn, add_zero, mul_zero, zero_add]
    split_ifs <;> simp

/-- Exact spherical Hecke Satake polynomial `S(T_r)` for `U(1,1)` in `unitaryInertSatakeAlg R 2`:
`1` for `r = 0`, and `q^r (Y^r + Y^{-r}) + (q - 1) q^{r - 1} ∑_{j = -(r - 1)}^{r - 1} Y^j`
for `r ≥ 1`. -/
noncomputable def u11HeckeSatake (R : Type*) [CommRing R] (q : R) : ℕ → unitaryInertSatakeAlg R 2
  | 0 => 1
  | k + 1 =>
    ⟨q ^ (k + 1) • (u1Mon R (k + 1 : ℤ) + u1Mon R (-(k + 1 : ℤ))) +
        ((q - 1) * q ^ k) • ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), u1Mon R j, by
      rw [HeckeCosetModule.mem_wInvariantSubalgebra_iff]
      intro w v; rw [u11_coeff_formula, u11_coeff_formula, signedPerm1_toVec0]
      cases w.sign 0 <;> simp⟩

/-- The zeroth spherical Hecke Satake polynomial is `1`. -/
@[simp] theorem u11HeckeSatake_zero (R : Type*) [CommRing R] (q : R) :
    u11HeckeSatake R q 0 = 1 := by rfl

/-- Coefficient formula for `u11HeckeSatake R q (k + 1)`. -/
theorem coeff_u11HeckeSatake_succ (R : Type*) [CommRing R] (q : R) (k : ℕ) (v : UnitaryCochar 1) :
    (u11HeckeSatake R q (k + 1) : MonoidAlgebra R (UnitaryCochar 1)).coeff v =
      if |v.toVec 0| = (k + 1 : ℤ) then q ^ (k + 1)
      else if |v.toVec 0| ≤ (k : ℤ) then (q - 1) * q ^ k else 0 := by
  rw [u11HeckeSatake]; exact u11_coeff_formula q k v

private theorem mul_u1Mon_coeff {R : Type*} [CommRing R] (p : MonoidAlgebra R (UnitaryCochar 1))
    (d : ℤ) (v : UnitaryCochar 1) :
    (u1Mon R d * p).coeff v = p.coeff (v * unitaryCocharBasis 1 0 ^ (-d)) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, MonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  | single u r =>
    simp only [u1Mon, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hiff : unitaryCocharBasis 1 0 ^ d * u = v ↔ u = v * unitaryCocharBasis 1 0 ^ (-d) :=
      ⟨by rintro rfl; rw [mul_comm (unitaryCocharBasis 1 0 ^ d), mul_assoc, ← zpow_add,
            add_neg_cancel, zpow_zero, mul_one],
       by rintro rfl; rw [mul_comm v, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩
    by_cases h : u = v * unitaryCocharBasis 1 0 ^ (-d)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]

private def u11Val {R : Type*} [CommRing R] (q : R) (k : ℕ) (x : ℤ) : R :=
  if |x| = (k + 1 : ℤ) then q ^ (k + 1)
  else if |x| ≤ (k : ℤ) then (q - 1) * q ^ k else 0

private theorem u11Val_lead {R : Type*} [CommRing R] (q : R) (k : ℕ) {x : ℤ}
    (h0 : 0 ≤ x) (h : x = (k + 1 : ℤ)) : u11Val q k x = q ^ (k + 1) := by
  rw [u11Val, abs_of_nonneg h0, ite_eq_left h]

private theorem u11Val_inner {R : Type*} [CommRing R] (q : R) (k : ℕ) {x : ℤ}
    (h1 : -(k : ℤ) ≤ x) (h2 : x ≤ (k : ℤ)) : u11Val q k x = (q - 1) * q ^ k := by
  have ha : |x| ≤ (k : ℤ) := abs_le.mpr ⟨h1, h2⟩
  rw [u11Val, ite_eq_right (by omega), ite_eq_left ha]

private theorem u11Val_zero {R : Type*} [CommRing R] (q : R) (k : ℕ) {x : ℤ}
    (h : (k + 1 : ℤ) < x) : u11Val q k x = 0 := by
  rw [u11Val, abs_of_nonneg (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem u11_rec_pointwise {R : Type*} [CommRing R] (q : R) (k : ℕ) (x : ℤ) :
    q * (u11Val q (k + 1) (x - 1) + u11Val q (k + 1) (x + 1)) =
      u11Val q (k + 2) x + q ^ 2 * u11Val q k x := by
  have hnonneg : ∀ y : ℤ, 0 ≤ y →
      q * (u11Val q (k + 1) (y - 1) + u11Val q (k + 1) (y + 1)) =
        u11Val q (k + 2) y + q ^ 2 * u11Val q k y := by
    intro y hy
    have hcase : y = (k + 3 : ℤ) ∨ y = (k + 2 : ℤ) ∨ y = (k + 1 : ℤ) ∨
        y ≤ (k : ℤ) ∨ (k + 3 : ℤ) < y := by omega
    rcases hcase with rfl | rfl | rfl | hle | hgt
    · rw [u11Val_lead q (k + 1) (by omega) (by omega), u11Val_zero q (k + 1) (by omega),
        u11Val_lead q (k + 2) (by omega) (by omega), u11Val_zero q k (by omega)]; ring
    · rw [u11Val_inner q (k + 1) (by omega) (by omega), u11Val_zero q (k + 1) (by omega),
        u11Val_inner q (k + 2) (by omega) (by omega), u11Val_zero q k (by omega)]; ring
    · rw [u11Val_inner q (k + 1) (by omega) (by omega),
        u11Val_lead q (k + 1) (by omega) (by omega),
        u11Val_inner q (k + 2) (by omega) (by omega), u11Val_lead q k (by omega) (by omega)]; ring
    · rw [u11Val_inner q (k + 1) (by omega) (by omega),
        u11Val_inner q (k + 1) (by omega) (by omega),
        u11Val_inner q (k + 2) (by omega) (by omega), u11Val_inner q k (by omega) (by omega)]; ring
    · rw [u11Val_zero q (k + 1) (by omega), u11Val_zero q (k + 1) (by omega),
        u11Val_zero q (k + 2) (by omega), u11Val_zero q k (by omega)]; ring
  by_cases hx : 0 ≤ x
  · exact hnonneg x hx
  · have h := hnonneg (-x) (by omega)
    have hneg : ∀ m z, u11Val q m (-z) = u11Val q m z := fun _ _ ↦ by simp [u11Val]
    rw [show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega, hneg, hneg, hneg, hneg,
      add_comm] at h
    exact h

/-- Exact spherical Hecke recurrence for `U(1,1)`: for every `r ≥ 2`,
`q (Y + Y⁻¹) · S(T_r) = S(T_{r+1}) + q^2 · S(T_{r-1})`. -/
theorem u11HeckeSatake_recurrence (R : Type*) [CommRing R] (q : R) {r : ℕ} (hr : 2 ≤ r) :
    q • HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) *
        u11HeckeSatake R q r =
      u11HeckeSatake R q (r + 1) + q ^ 2 • u11HeckeSatake R q (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2 + k - 1 = k + 1 by omega, show 2 + k = k + 2 by omega]
  apply Subtype.ext; ext v
  change (q • (HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) :
      MonoidAlgebra R (UnitaryCochar 1)) * (u11HeckeSatake R q (k + 2)).1).coeff v =
    ((u11HeckeSatake R q (k + 3)).1 + q ^ 2 • (u11HeckeSatake R q (k + 1)).1).coeff v
  rw [coe_orbitSum_u1, smul_mul_assoc, add_mul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_u1Mon_coeff, mul_u1Mon_coeff,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, coeff_u11HeckeSatake_succ, coeff_u11HeckeSatake_succ,
    coeff_u11HeckeSatake_succ, coeff_u11HeckeSatake_succ,
    show (v * unitaryCocharBasis 1 0 ^ (-1 : ℤ)).toVec 0 = v.toVec 0 - 1 by simp; omega,
    show (v * unitaryCocharBasis 1 0 ^ (-(-1 : ℤ))).toVec 0 = v.toVec 0 + 1 by simp]
  exact u11_rec_pointwise q k (v.toVec 0)

private theorem lift_unitaryChar_u1Mon {R : Type*} [CommRing R] (u : Rˣ) (j : ℤ) :
    MonoidAlgebra.lift R R (UnitaryCochar 1) ((Units.coeHom R).comp (unitaryCharOfUnit u))
      (u1Mon R j) = ((u ^ j : Rˣ) : R) := by simp [u1Mon, unitaryCharOfUnit]

private theorem icc_succ_split (k : ℕ) :
    Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
      insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem geom_sym_sum {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) :
    ((q : R) - 1) * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ((q ^ j : Rˣ) : R) =
      (q : R) ^ (k + 1) - ((q⁻¹ ^ k : Rˣ) : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq3 : (q : R) * ((q⁻¹ ^ (k + 1) : Rˣ) : R) = ((q⁻¹ ^ k : Rˣ) : R) := by
      rw [pow_succ', Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    rw [icc_succ_split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      mul_add, mul_add, ih, zpow_natCast, Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast,
      ← inv_pow, sub_mul, hq3, pow_succ (q : R)]; ring

/-- Trivial-representation volume formula for `U(1,1)` at `r = 0`. -/
theorem eval_q_u11HeckeSatake_zero (R : Type*) [CommRing R] (q : Rˣ) :
    HeckeCosetModule.wOrbitAlgHom R (W := SignedPerm 1) (unitaryCharOfUnit q)
      (u11HeckeSatake R (q : R) 0) = 1 := by simp [u11HeckeSatake]

/-- Trivial-representation volume formula for `U(1,1)`: evaluating `u11HeckeSatake R q r` (`r ≥ 1`)
at the trivial-representation Satake parameter `Y = q` yields `(q + 1) * q ^ (2 * r - 1)`. -/
theorem eval_q_u11HeckeSatake (R : Type*) [CommRing R] (q : Rˣ) {r : ℕ} (hr : 1 ≤ r) :
    HeckeCosetModule.wOrbitAlgHom R (W := SignedPerm 1) (unitaryCharOfUnit q)
      (u11HeckeSatake R (q : R) r) = ((q : R) + 1) * (q : R) ^ (2 * r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1 + k = k + 1 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    HeckeCosetModule.wOrbitAlgHom_apply, u11HeckeSatake]
  simp only [map_add, map_smul, map_sum, lift_unitaryChar_u1Mon, smul_eq_mul]
  have h1 : (q : R) ^ (k + 1) * ((q ^ (-(k + 1 : ℤ)) : Rˣ) : R) = 1 := by
    rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, ← inv_pow,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one]
  have h2 : ((q⁻¹ ^ k : Rˣ) : R) * (q : R) ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow,
      Units.val_one]
  have h3 : ((q ^ (k + 1 : ℤ) : Rˣ) : R) = (q : R) ^ (k + 1) := by
    rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [h3, mul_add, h1, mul_assoc ((q : R) - 1), mul_comm ((q : R) ^ k), ← mul_assoc ((q : R) - 1),
    geom_sym_sum q k, sub_mul, h2, ← pow_add, ← pow_add,
    show k + 1 + (k + 1) = 2 * k + 2 by omega, show k + 1 + k = 2 * k + 1 by omega, pow_succ]; ring

private theorem neg_one_zpow_val {R : Type*} [CommRing R] (n : ℕ) :
    ((((-1 : Rˣ) ^ (n : ℤ)) : Rˣ) : R) = (-1 : R) ^ n ∧
    ((((-1 : Rˣ) ^ (-(n : ℤ))) : Rˣ) : R) = (-1 : R) ^ n :=
  ⟨by rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one],
   by rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, Units.val_pow_eq_pow_val,
     Units.val_neg, Units.val_one]⟩

private theorem alt_sym_sum {R : Type*} [CommRing R] (k : ℕ) :
    ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ((((-1 : Rˣ) ^ j) : Rˣ) : R) = (-1 : R) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [icc_succ_split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      (neg_one_zpow_val (k + 1)).1, (neg_one_zpow_val (k + 1)).2, pow_succ]; ring

/-- Endoscopic image of `u11HeckeSatake R q 0` is `1`. -/
theorem endoscopicSatakeHomU11_u11HeckeSatake_zero (R : Type*) [CommRing R] (q : R) :
    endoscopicSatakeHomU11 R (u11HeckeSatake R q 0) = 1 := by simp [u11HeckeSatake]

/-- Endoscopic image formula for `U(1,1)`: for every `r ≥ 1`,
`endoscopicSatakeHomU11 R (u11HeckeSatake R q r) = (-1)^r (q + 1) q^{r - 1}`. -/
theorem endoscopicSatakeHomU11_u11HeckeSatake (R : Type*) [CommRing R] (q : R)
    {r : ℕ} (hr : 1 ≤ r) :
    endoscopicSatakeHomU11 R (u11HeckeSatake R q r) = (-1 : R) ^ r * (q + 1) * q ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 1 + k = k + 1 by omega, show k + 1 - 1 = k by omega,
    endoscopicSatakeHomU11_apply, u11HeckeSatake]
  simp only [map_add, map_smul, map_sum, lift_unitaryChar_u1Mon, smul_eq_mul, alt_sym_sum,
    show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    (neg_one_zpow_val (k + 1)).1, (neg_one_zpow_val (k + 1)).2, pow_succ (-1 : R), pow_succ q]
  ring

/-- The first spherical Hecke Satake polynomial `S(T_1) = q^2 (Y + Y⁻¹) + (q - 1)` for `U(2,1)` in
`unitaryInertSatakeAlg R 3`. -/
noncomputable def u21HeckeSatakeOne (R : Type*) [CommRing R] (q : R) :
    unitaryInertSatakeAlg R 3 :=
  q ^ 2 • HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) + (q - 1) • 1

/-- Inert base change of the bare `GL_2` minuscule generator `T_1^{sat}` equals the `U(1,1)`
fundamental orbit sum `Y + Y⁻¹`. -/
theorem inertBaseChange_glMinusculeOne_gl2 (R : Type*) [CommSemiring R] :
    inertBaseChangeSatakeHom R 2 (glMinusculeOne R 2) =
      HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) := by
  apply Subtype.ext
  rw [coe_inertBaseChangeSatakeHom_apply, coe_glMinusculeOne R (by omega), map_sum,
    Fin.sum_univ_two, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, coe_orbitSum_u1,
    inertBaseChangeCocharHom_basis_left (by decide),
    inertBaseChangeCocharHom_basis_right (by decide)]
  simp [u1Mon]

/-- Inert base change of the normalized `GL_2` minuscule generator `q · T_1^{sat}` equals
`S(T_1) - (q - 1)` for `U(1,1)`. -/
theorem inertBaseChange_T1_gl2 (R : Type*) [CommRing R] (q : R) :
    inertBaseChangeSatakeHom R 2 (q • glMinusculeOne R 2) =
      u11HeckeSatake R q 1 - (q - 1) • 1 := by
  rw [map_smul, inertBaseChange_glMinusculeOne_gl2]; apply Subtype.ext
  change q • (HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) :
      MonoidAlgebra R (UnitaryCochar 1)) =
    (u11HeckeSatake R q 1).1 - (q - 1) • (1 : MonoidAlgebra R (UnitaryCochar 1))
  rw [coe_orbitSum_u1, u11HeckeSatake]
  have h0 : u1Mon R 0 = 1 := by simp [u1Mon, MonoidAlgebra.one_def]
  simp only [Nat.cast_zero, zero_add, neg_zero, pow_one, pow_zero, mul_one, Finset.Icc_self,
    Finset.sum_singleton, h0, add_sub_cancel_right]

/-- Inert base change of the bare `GL_3` minuscule generator `T_1^{sat}` equals `(Y + Y⁻¹) + 1` in
`unitaryInertSatakeAlg R 3`. -/
theorem inertBaseChange_glMinusculeOne_gl3 (R : Type*) [CommSemiring R] :
    inertBaseChangeSatakeHom R 3 (glMinusculeOne R 3) =
      HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) + 1 := by
  apply Subtype.ext
  rw [coe_inertBaseChangeSatakeHom_apply, coe_glMinusculeOne R (by omega), map_sum,
    Fin.sum_univ_three, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  change _ = (HeckeCosetModule.orbitSum (SignedPerm 1) R (unitaryCocharBasis 1 0) :
      MonoidAlgebra R (UnitaryCochar 1)) + 1
  rw [coe_orbitSum_u1, inertBaseChangeCocharHom_basis_left (by decide),
    inertBaseChangeCocharHom_basis_mid rfl rfl, inertBaseChangeCocharHom_basis_right (by decide),
    ← MonoidAlgebra.one_def]
  simp only [u1Mon, zpow_one, zpow_neg_one]; rw [add_right_comm]; rfl

/-- Inert base change of the normalized `GL_3` minuscule generator `q^2 · T_1^{sat}` equals
`u21HeckeSatakeOne R q + (q^2 - q + 1)` for `U(2,1)`. -/
theorem inertBaseChange_T1_gl3 (R : Type*) [CommRing R] (q : R) :
    inertBaseChangeSatakeHom R 3 (q ^ 2 • glMinusculeOne R 3) =
      u21HeckeSatakeOne R q + (q ^ 2 - q + 1) • 1 := by
  rw [map_smul, inertBaseChange_glMinusculeOne_gl3, smul_add, u21HeckeSatakeOne, add_assoc,
    ← add_smul]
  congr 2; ring

/-- Concrete numerical witness over `ℚ` at `q = 3` confirming nontriviality of the Satake algebras,
exact trivial-representation and endoscopic evaluations of `u11HeckeSatake`, and the `GL_2` and
`GL_3` minuscule base-change identities. -/
theorem unitarySatake_rat_q3_witness :
    Nontrivial (glSatakeAlg ℚ 2) ∧ Nontrivial (unitaryInertSatakeAlg ℚ 2) ∧
    endoscopicSatakeHomU11 ℚ (u11HeckeSatake ℚ 3 1) = -4 ∧
    endoscopicSatakeHomU11 ℚ (u11HeckeSatake ℚ 3 2) = 12 ∧
    HeckeCosetModule.wOrbitAlgHom ℚ (W := SignedPerm 1)
      (unitaryCharOfUnit (Units.mk0 (3 : ℚ) (by decide))) (u11HeckeSatake ℚ 3 2) = 108 ∧
    endoscopicSatakeHomU11 ℚ (inertBaseChangeSatakeHom ℚ 2 ((3 : ℚ) • glMinusculeOne ℚ 2)) = -6 ∧
    endoscopicSatakeHomU11 ℚ (inertBaseChangeSatakeHom ℚ 3 ((3 : ℚ) ^ 2 • glMinusculeOne ℚ 3)) =
      -9 := by
  have h1 := endoscopicSatakeHomU11_u11HeckeSatake ℚ (3 : ℚ) (r := 1) le_rfl
  have h2 := endoscopicSatakeHomU11_u11HeckeSatake ℚ (3 : ℚ) (r := 2) (by decide)
  have hvol := eval_q_u11HeckeSatake ℚ (Units.mk0 (3 : ℚ) (by decide)) (r := 2) (by decide)
  have hgl2 := congrArg (endoscopicSatakeHomU11 ℚ) (inertBaseChange_T1_gl2 ℚ (3 : ℚ))
  have hgl3 := congrArg (endoscopicSatakeHomU11 ℚ) (inertBaseChange_T1_gl3 ℚ (3 : ℚ))
  have horb : endoscopicSatakeHomU11 ℚ
      (HeckeCosetModule.orbitSum (SignedPerm 1) ℚ (unitaryCocharBasis 1 0)) = -2 := by
    rw [endoscopicSatakeHomU11_apply, coe_orbitSum_u1, map_add, lift_unitaryChar_u1Mon,
      lift_unitaryChar_u1Mon]; simp; ring
  have hntU : Nontrivial (unitaryInertSatakeAlg ℚ 2) :=
    ⟨⟨u11HeckeSatake ℚ 3 1, 1, fun h ↦ by
      have := congrArg (endoscopicSatakeHomU11 ℚ) h; rw [h1, map_one] at this; norm_num at this⟩⟩
  have hntGL : Nontrivial (glSatakeAlg ℚ 2) :=
    ⟨⟨(3 : ℚ) • glMinusculeOne ℚ 2, 1, fun h ↦ by
      have := congrArg (fun x ↦ endoscopicSatakeHomU11 ℚ (inertBaseChangeSatakeHom ℚ 2 x)) h
      simp only [map_one] at this
      rw [inertBaseChange_T1_gl2, map_sub, map_smul, map_one, h1] at this; norm_num at this⟩⟩
  refine ⟨hntGL, hntU, by rw [h1]; norm_num, by rw [h2]; norm_num,
    by simpa using hvol.trans (by norm_num),
    by rw [hgl2, map_sub, map_smul, map_one, h1]; norm_num,
    by rw [hgl3, map_add, u21HeckeSatakeOne, map_add, map_smul, map_smul, map_smul, map_one, horb]
       norm_num⟩

end RankOneSatake

end UnitaryEndoscopy
