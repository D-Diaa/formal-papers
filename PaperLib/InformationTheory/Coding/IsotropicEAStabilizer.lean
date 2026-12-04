module

public import PaperLib.InformationTheory.Coding.QuantumStabilizer

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Entanglement-Assisted Stabilizer Codes from Isotropic Submodules

Symplectic orthogonal complements over prime fields `ZMod p`, construction of Hilbert-space
entanglement-assisted qudit stabilizer codes `QuantumCoding.EAStabilizerCode` from any isotropic
`ZMod p`-submodule `L ≤ symplecticOrthogonal p L`, exact stabilizer-group and code-subspace
dimension laws, and full Knill--Laflamme distance characterization on Alice's register, together
with concrete `[[3, 1, 2; 1]]_2` binary and `[[4, 2, 2; 0]]_3` ternary witnesses.

## Main declarations

- `QuantumCoding.symplecticOrthogonal`, `QuantumCoding.symplecticOrthogonal_def`,
  `QuantumCoding.mem_symplecticOrthogonal_iff`, `QuantumCoding.symplecticOrthogonal_finrank`:
  symplectic orthogonal complement of a `ZMod p`-submodule of `(J → F) × (J → F)` and its
  dimension complementarity law.
- `QuantumCoding.ofIsotropicSubmodule`: construction of an `EAStabilizerCode α β n c` from any
  isotropic submodule `L ≤ symplecticOrthogonal p L` via trace-dual bases `α, β`.
- `QuantumCoding.natCard_stabilizer_ofIsotropicSubmodule`,
  `QuantumCoding.finrank_codeSubspace_ofIsotropicSubmodule`,
  `QuantumCoding.finrank_codeSubspace_ofIsotropicFSubmodule`: exact stabilizer cardinality and
  code-subspace dimension formulas over `ZMod p` and over `F`.
- `QuantumCoding.detectsAliceErrorsUpTo_ofIsotropicSubmodule`,
  `QuantumCoding.detectsAliceErrorsUpTo_ofIsotropicSubmodule_iff`: Knill--Laflamme distance
  characterization via `(symplecticOrthogonal p L) \ L`.
- `QuantumCoding.ea3121BinaryCode`, `QuantumCoding.ea4220TernaryCode`: concrete binary and
  ternary witness codes with sharp distance bounds.
-/

public section

namespace QuantumCoding

open scoped InnerProductSpace Finset Matrix

/-! ### 1. Symplectic orthogonal complement over `ZMod p` -/

section SymplecticOrthogonal

private lemma quditSymplecticTrace_smul_left {p : ℕ} [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (c : ZMod p) (a b : J → F) :
    Matrix.quditSymplecticTrace p (c • a) b = c * Matrix.quditSymplecticTrace p a b := by
  simp_rw [Matrix.quditSymplecticTrace_def, Pi.smul_apply, smul_mul_assoc, map_smul,
    smul_eq_mul, ← Finset.mul_sum]

private lemma quditSymplecticTrace_smul_right {p : ℕ} [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (c : ZMod p) (a b : J → F) :
    Matrix.quditSymplecticTrace p a (c • b) = c * Matrix.quditSymplecticTrace p a b := by
  rw [Matrix.quditSymplecticTrace_comm, quditSymplecticTrace_smul_left,
    Matrix.quditSymplecticTrace_comm]

/-- Symplectic orthogonal complement of a `ZMod p`-submodule `L ≤ (J → F) × (J → F)` with
respect to `⟨a, b'⟩ - ⟨a', b⟩` via `Matrix.quditSymplecticTrace`. -/
def symplecticOrthogonal (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F] [Algebra (ZMod p) F]
    [Fintype J] (L : Submodule (ZMod p) ((J → F) × (J → F))) :
    Submodule (ZMod p) ((J → F) × (J → F)) where
  carrier := {v | ∀ u ∈ L,
    Matrix.quditSymplecticTrace p u.1 v.2 - Matrix.quditSymplecticTrace p v.1 u.2 = 0}
  zero_mem' u _ := by simp
  add_mem' {v₁ v₂} h₁ h₂ u hu := by
    change Matrix.quditSymplecticTrace p u.1 (v₁.2 + v₂.2) -
        Matrix.quditSymplecticTrace p (v₁.1 + v₂.1) u.2 = 0
    rw [Matrix.quditSymplecticTrace_add_right, Matrix.quditSymplecticTrace_add_left]
    linear_combination h₁ u hu + h₂ u hu
  smul_mem' c {v} hv u hu := by
    change Matrix.quditSymplecticTrace p u.1 (c • v.2) -
        Matrix.quditSymplecticTrace p (c • v.1) u.2 = 0
    rw [quditSymplecticTrace_smul_right, quditSymplecticTrace_smul_left, ← mul_sub, hv u hu,
      mul_zero]

/-- Definitional expansion of `QuantumCoding.symplecticOrthogonal`. -/
theorem symplecticOrthogonal_def (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (L : Submodule (ZMod p) ((J → F) × (J → F))) :
    symplecticOrthogonal p L =
      { toAddSubmonoid :=
          { carrier := {v | ∀ u ∈ L,
              Matrix.quditSymplecticTrace p u.1 v.2 -
                Matrix.quditSymplecticTrace p v.1 u.2 = 0}
            zero_mem' := fun u _ ↦ by simp
            add_mem' := fun {v₁ v₂} h₁ h₂ u hu ↦ by
              change Matrix.quditSymplecticTrace p u.1 (v₁.2 + v₂.2) -
                  Matrix.quditSymplecticTrace p (v₁.1 + v₂.1) u.2 = 0
              rw [Matrix.quditSymplecticTrace_add_right, Matrix.quditSymplecticTrace_add_left]
              linear_combination h₁ u hu + h₂ u hu }
        smul_mem' := fun c {v} hv u hu ↦ by
          change Matrix.quditSymplecticTrace p u.1 (c • v.2) -
              Matrix.quditSymplecticTrace p (c • v.1) u.2 = 0
          rw [quditSymplecticTrace_smul_right, quditSymplecticTrace_smul_left, ← mul_sub,
            hv u hu, mul_zero] } := by rfl

/-- Membership characterization for `QuantumCoding.symplecticOrthogonal`. -/
@[simp, grind =]
theorem mem_symplecticOrthogonal_iff (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (L : Submodule (ZMod p) ((J → F) × (J → F)))
    (v : (J → F) × (J → F)) :
    v ∈ symplecticOrthogonal p L ↔
      ∀ u ∈ L, Matrix.quditSymplecticTrace p u.1 v.2 - Matrix.quditSymplecticTrace p v.1 u.2 = 0 :=
  by rfl

/-- Dimension duality for `symplecticOrthogonal p L` over `ZMod p`. -/
theorem symplecticOrthogonal_finrank (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype J] (L : Submodule (ZMod p) ((J → F) × (J → F))) :
    Module.finrank (ZMod p) L + Module.finrank (ZMod p) (symplecticOrthogonal p L) =
      2 * Fintype.card J * Module.finrank (ZMod p) F := by
  classical
  let V := (J → F) × (J → F)
  let Φ : V →ₗ[ZMod p] Module.Dual (ZMod p) V :=
    { toFun := fun v ↦
        { toFun := fun u ↦
            Matrix.quditSymplecticTrace p u.1 v.2 - Matrix.quditSymplecticTrace p v.1 u.2
          map_add' := fun u₁ u₂ ↦ by
            rw [Prod.fst_add, Prod.snd_add, Matrix.quditSymplecticTrace_add_left,
              Matrix.quditSymplecticTrace_add_right]
            ring
          map_smul' := fun c u ↦ by
            rw [Prod.smul_fst, Prod.smul_snd, quditSymplecticTrace_smul_left,
              quditSymplecticTrace_smul_right, RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ by
        change Matrix.quditSymplecticTrace p u.1 (v₁.2 + v₂.2) -
            Matrix.quditSymplecticTrace p (v₁.1 + v₂.1) u.2 =
          (Matrix.quditSymplecticTrace p u.1 v₁.2 - Matrix.quditSymplecticTrace p v₁.1 u.2) +
            (Matrix.quditSymplecticTrace p u.1 v₂.2 - Matrix.quditSymplecticTrace p v₂.1 u.2)
        rw [Matrix.quditSymplecticTrace_add_right, Matrix.quditSymplecticTrace_add_left]
        ring
      map_smul' := fun c v ↦ LinearMap.ext fun u ↦ by
        change Matrix.quditSymplecticTrace p u.1 (c • v.2) -
            Matrix.quditSymplecticTrace p (c • v.1) u.2 =
          c * (Matrix.quditSymplecticTrace p u.1 v.2 - Matrix.quditSymplecticTrace p v.1 u.2)
        rw [quditSymplecticTrace_smul_right, quditSymplecticTrace_smul_left]
        ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hb : b = 0 := by
      ext j
      refine (traceForm_nondegenerate (ZMod p) F).1 (b j) fun x ↦ ?_
      have h0 := congrArg (fun f : Module.Dual (ZMod p) V ↦ f (Pi.single j x, 0)) hab
      rw [LinearMap.zero_apply] at h0
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rw [Matrix.quditSymplecticTrace_zero_right, sub_zero, Matrix.quditSymplecticTrace_def] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa [Algebra.traceForm_apply, mul_comm] using h0
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have ha : a = 0 := by
      ext j
      refine (traceForm_nondegenerate (ZMod p) F).1 (a j) fun x ↦ ?_
      have h0 := congrArg (fun f : Module.Dual (ZMod p) V ↦ f (0, Pi.single j x)) hab
      rw [LinearMap.zero_apply] at h0
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rw [Matrix.quditSymplecticTrace_zero_left, zero_sub, neg_eq_zero,
        Matrix.quditSymplecticTrace_def] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa [Algebra.traceForm_apply] using h0
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact Prod.ext ha hb
  have hfinV : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hdim_dual : Module.finrank (ZMod p) (Module.Dual (ZMod p) V) =
      Module.finrank (ZMod p) V :=
    Subspace.dual_finrank_eq
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual.symm).mp hΦ_inj⟩
  have hmap : Submodule.map Φ (symplecticOrthogonal p L) = L.dualAnnihilator := by
    ext f
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [L.mem_dualAnnihilator]
      intro u hu
      exact (mem_symplecticOrthogonal_iff p L v).mp hv u hu
    · intro hf
      obtain ⟨v, rfl⟩ := hΦ_bij.2 f
      refine ⟨v, (mem_symplecticOrthogonal_iff p L v).mpr fun u hu ↦ ?_, rfl⟩
      exact (L.mem_dualAnnihilator _).mp hf u hu
  have hfin_orth : Module.finrank (ZMod p) (symplecticOrthogonal p L) =
      Module.finrank (ZMod p) L.dualAnnihilator := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective Φ hΦ_inj (symplecticOrthogonal p L)).finrank_eq
  have hdual_sum := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [← hfin_orth] at hdual_sum
  have hdimV : Module.finrank (ZMod p) V = 2 * Fintype.card J * Module.finrank (ZMod p) F := by
    dsimp only [V]
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    ring
  rw [hdual_sum, hdimV]

end SymplecticOrthogonal

/-! ### 2. Stabilizer code construction from isotropic submodules -/

section IsotropicStabilizer

private def liftPhaseIndex {p : ℕ} (c : ZMod p) : ZMod (2 * p) :=
  ((2 * c.val : ℕ) : ZMod (2 * p))

private lemma quditHalfPhase_pow_val {p : ℕ} [NeZero p] (r : ZMod (2 * p)) :
    Matrix.quditHalfPhase p ^ r.val = WeylHeisenberg.rootOfUnity r := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [Matrix.quditHalfPhase_def, ← Complex.exp_nat_mul, WeylHeisenberg.rootOfUnity_def]
  congr 1; push_cast; field_simp [hp]

private lemma quditHalfPhase_pow_liftPhaseIndex {p : ℕ} [NeZero p] (c : ZMod p) :
    Matrix.quditHalfPhase p ^ (liftPhaseIndex c).val = WeylHeisenberg.rootOfUnity c := by
  have hlt : 2 * c.val < 2 * p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (by omega)
  rw [liftPhaseIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_mul, Matrix.quditHalfPhase_sq,
    WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]

private lemma toEuclideanLin_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ (EuclideanSpace.basisFun m ℂ).toBasis _ A B

private noncomputable def isoPhase (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J] (a b : J → F) : ZMod (2 * p) :=
  if p = 2 then ((Matrix.quditSymplecticTrace p a b).val : ZMod (2 * p)) else 0

private noncomputable def isoGen {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (a b : J → F) : Matrix.quditPauliGroup α β J :=
  let g1 : Matrix.unitaryGroup (J → I → ZMod p) ℂ :=
    ⟨Matrix.quditHalfPhase p • 1, Matrix.quditHalfPhase_smul_one_mem_unitaryGroup p⟩
  let g2 : Matrix.unitaryGroup (J → I → ZMod p) ℂ :=
    ⟨Matrix.quditPauli α β a b, Matrix.quditPauli_mem_unitaryGroup α β a b⟩
  have h : (g1 ^ (isoPhase p a b).val * g2 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (Matrix.quditHalfPhase p ^ (isoPhase p a b).val) • Matrix.quditPauli α β a b := by
    change (Matrix.quditHalfPhase p • (1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) ^
      (isoPhase p a b).val * Matrix.quditPauli α β a b = _
    rw [smul_pow, one_pow, smul_mul_assoc, one_mul]
  ⟨⟨(Matrix.quditHalfPhase p ^ (isoPhase p a b).val) • Matrix.quditPauli α β a b,
      h ▸ (g1 ^ (isoPhase p a b).val * g2).2⟩,
    by
      have heq : (⟨(Matrix.quditHalfPhase p ^ (isoPhase p a b).val) • Matrix.quditPauli α β a b,
          h ▸ (g1 ^ (isoPhase p a b).val * g2).2⟩ : Matrix.unitaryGroup (J → I → ZMod p) ℂ) =
          g1 ^ (isoPhase p a b).val * g2 := Subtype.ext h.symm
      rw [heq]
      exact mul_mem (pow_mem (Matrix.quditHalfPhase_one_mem_quditPauliGroup α β J) _)
        (Matrix.quditPauli_unitary_mem_quditPauliGroup α β a b)⟩

private lemma quditPauliGroup_val_mul {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (g h : Matrix.quditPauliGroup α β J) :
    ((g * h).1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (g.1 : Matrix _ _ ℂ) * (h.1 : Matrix _ _ ℂ) := rfl

private lemma quditPauliGroup_val_pow {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (g : Matrix.quditPauliGroup α β J) (k : ℕ) :
    ((g ^ k).1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (g.1 : Matrix _ _ ℂ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, quditPauliGroup_val_mul, ih]

private lemma quditPauli_pow {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b : J → F) (k : ℕ) :
    Matrix.quditPauli α β a b ^ k =
      WeylHeisenberg.rootOfUnity
          (((k * (k - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b) •
        Matrix.quditPauli α β ((k : ZMod p) • a) ((k : ZMod p) • b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, Matrix.quditPauli_mul hαβ, smul_smul,
      ← WeylHeisenberg.rootOfUnity_add]
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
          Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        simp [Nat.add_comm]
    have h1 : (((k * (k - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b +
        Matrix.quditSymplecticTrace p a ((k : ZMod p) • b)) =
        (((k + 1) * ((k + 1) - 1) / 2 : ℕ) : ZMod p) * Matrix.quditSymplecticTrace p a b := by
      rw [Nat.add_sub_cancel, htri, quditSymplecticTrace_smul_right]
      push_cast; ring
    have ha : (k : ZMod p) • a + a = ((k + 1 : ℕ) : ZMod p) • a := by
      push_cast; rw [add_smul, one_smul]
    have hb : (k : ZMod p) • b + b = ((k + 1 : ℕ) : ZMod p) • b := by
      push_cast; rw [add_smul, one_smul]
    rw [h1, ha, hb]

private lemma isoGen_pow_prime {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b : J → F) :
    isoGen α β a b ^ p = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change ((isoGen α β a b ^ p).1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
    ((1 : Matrix.quditPauliGroup α β J).1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
  rw [quditPauliGroup_val_pow]
  have h1 : ((1 : Matrix.quditPauliGroup α β J).1 :
      Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) = 1 := rfl
  rw [h1]
  dsimp only [isoGen]
  rw [smul_pow, quditPauli_pow hαβ, smul_smul]
  simp only [ZMod.natCast_self, zero_smul, Matrix.quditPauli_zero_zero]
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hp_odd
  · have hlt : (Matrix.quditSymplecticTrace 2 a b).val < 2 * 2 :=
      lt_trans (ZMod.val_lt _) (by omega)
    have hval : (isoPhase 2 a b).val = (Matrix.quditSymplecticTrace 2 a b).val := by
      have hif : (if (2 : ℕ) = 2 then
          ((Matrix.quditSymplecticTrace 2 a b).val : ZMod (2 * 2)) else 0) =
          ((Matrix.quditSymplecticTrace 2 a b).val : ZMod (2 * 2)) :=
        ite_eq_left_of_eq_true _ _ (eq_true rfl)
      rw [isoPhase, hif, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, ← pow_mul, mul_comm _ 2, pow_mul, Matrix.quditHalfPhase_sq,
      WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val,
      ← WeylHeisenberg.rootOfUnity_add]
    have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have h2 : Matrix.quditSymplecticTrace 2 a b + Matrix.quditSymplecticTrace 2 a b = 0 := by
      rw [← two_mul, h20, zero_mul]
    simp [h2]
  · have hne2 : p ≠ 2 := by omega
    have h2dvd : 2 ∣ p - 1 := Nat.even_iff.mpr (by omega) |>.two_dvd
    obtain ⟨s, hs⟩ := h2dvd
    have htri : p * (p - 1) / 2 = p * s := by
      rw [hs, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_right _ (by omega)]
    have h0 : ((p * (p - 1) / 2 : ℕ) : ZMod p) = 0 := by
      rw [htri, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    simp [isoPhase, hne2, h0]

private lemma isoGen_commute {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {a₁ b₁ a₂ b₂ : J → F}
    (hcomm : Matrix.quditSymplecticTrace p a₁ b₂ - Matrix.quditSymplecticTrace p a₂ b₁ = 0) :
    Commute (isoGen α β a₁ b₁) (isoGen α β a₂ b₂) := by
  apply Subtype.ext; apply Subtype.ext
  change ((isoGen α β a₁ b₁ * isoGen α β a₂ b₂).1 :
      Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
    ((isoGen α β a₂ b₂ * isoGen α β a₁ b₁).1 :
      Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
  rw [quditPauliGroup_val_mul, quditPauliGroup_val_mul]
  dsimp only [isoGen]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Matrix.quditHalfPhase p ^ _),
    Matrix.quditPauli_mul_comm hαβ]
  have hneg : Matrix.quditSymplecticTrace p a₂ b₁ - Matrix.quditSymplecticTrace p a₁ b₂ = 0 := by
    linear_combination -hcomm
  rw [hneg, WeylHeisenberg.rootOfUnity_zero, one_smul]

private def finProd {G : Type*} [Monoid G] : ∀ {m : ℕ}, (Fin m → G) → G
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i ↦ f i.succ)

private lemma finProd_one {G : Type*} [Monoid G] :
    ∀ {m : ℕ}, finProd (fun _ : Fin m ↦ (1 : G)) = 1
  | 0 => rfl
  | _ + 1 => by simp [finProd, finProd_one]

private lemma finProd_congr {G : Type*} [Monoid G] :
    ∀ {m : ℕ} {f g : Fin m → G}, (∀ i, f i = g i) → finProd f = finProd g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    change f 0 * finProd (fun i ↦ f i.succ) = g 0 * finProd (fun i ↦ g i.succ)
    rw [h 0, finProd_congr fun i ↦ h i.succ]

private lemma commute_finProd_right {G : Type*} [Monoid G] (x : G) :
    ∀ {m : ℕ} {f : Fin m → G}, (∀ i, Commute x (f i)) → Commute x (finProd f)
  | 0, _, _ => Commute.one_right x
  | _ + 1, _f, h => (h 0).mul_right (commute_finProd_right x fun i ↦ h i.succ)

private lemma finProd_mul_finProd {G : Type*} [Monoid G] :
    ∀ {m : ℕ} {f g : Fin m → G}, (∀ i j, Commute (f i) (g j)) →
      finProd f * finProd g = finProd (fun i ↦ f i * g i)
  | 0, _, _, _ => one_mul 1
  | _ + 1, f, g, hfg => by
    have hcomm : Commute (g 0) (finProd (fun i ↦ f i.succ)) :=
      commute_finProd_right (g 0) fun i ↦ (hfg i.succ 0).symm
    have ih := finProd_mul_finProd (f := fun i ↦ f i.succ) (g := fun i ↦ g i.succ)
      fun i j ↦ hfg i.succ j.succ
    change (f 0 * finProd (fun i ↦ f i.succ)) * (g 0 * finProd (fun i ↦ g i.succ)) =
      (f 0 * g 0) * finProd (fun i ↦ f i.succ * g i.succ)
    calc
      (f 0 * finProd (fun i ↦ f i.succ)) * (g 0 * finProd (fun i ↦ g i.succ))
        = f 0 * (finProd (fun i ↦ f i.succ) * g 0) * finProd (fun i ↦ g i.succ) := by
            simp only [mul_assoc]
      _ = f 0 * (g 0 * finProd (fun i ↦ f i.succ)) * finProd (fun i ↦ g i.succ) := by
            rw [hcomm.eq]
      _ = (f 0 * g 0) * (finProd (fun i ↦ f i.succ) * finProd (fun i ↦ g i.succ)) := by
            simp only [mul_assoc]
      _ = (f 0 * g 0) * finProd (fun i ↦ f i.succ * g i.succ) := by rw [ih]

private lemma finProd_single_eq {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (k : Fin m) {f : Fin m → G}, (∀ j, j ≠ k → f j = 1) → finProd f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, hf => by
    induction k using Fin.cases with
    | zero =>
      have htail : finProd (fun i : Fin m ↦ f i.succ) = 1 := by
        have heq : (fun i : Fin m ↦ f i.succ) = fun _ ↦ (1 : G) :=
          funext fun i ↦ hf i.succ (Fin.succ_ne_zero i)
        rw [heq, finProd_one]
      simp [finProd, htail]
    | succ k =>
      have h0 : f 0 = 1 := hf 0 (Fin.succ_ne_zero k).symm
      have ih := finProd_single_eq k (f := fun i : Fin m ↦ f i.succ)
        fun j hj ↦ hf j.succ (fun h ↦ hj (Fin.succ_inj.mp h))
      simp [finProd, h0, ih]

private lemma finProd_mem_subgroup {G : Type*} [Group G] (S : Subgroup G) :
    ∀ {m : ℕ} {f : Fin m → G}, (∀ i, f i ∈ S) → finProd f ∈ S
  | 0, _, _ => S.one_mem
  | _ + 1, _f, hf => S.mul_mem (hf 0) (finProd_mem_subgroup S fun i ↦ hf i.succ)

private lemma pow_val_add {G : Type*} [Monoid G] {p : ℕ} [NeZero p] (g : G) (hp : g ^ p = 1)
    (x y : ZMod p) : g ^ x.val * g ^ y.val = g ^ (x + y).val := by
  rw [← pow_add]
  have hmod : x.val + y.val = (x + y).val + p * ((x.val + y.val) / p) := by
    rw [ZMod.val_add, Nat.mod_add_div]
  rw [hmod, pow_add, pow_mul, hp, one_pow, mul_one]

private noncomputable def isoStabilizerMap {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F)))
    (cvec : Fin (Module.finrank (ZMod p) L) → ZMod p) :
    Matrix.quditPauliGroup α β (Fin n ⊕ Fin c) :=
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  finProd fun k : Fin (Module.finrank (ZMod p) L) ↦
    isoGen α β (B k).1.1 (B k).1.2 ^ (cvec k).val

private lemma isoStabilizerMap_add {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L) (u v : Fin (Module.finrank (ZMod p) L) → ZMod p) :
    isoStabilizerMap α β L u * isoStabilizerMap α β L v =
      isoStabilizerMap α β L (u + v) := by
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  dsimp only [isoStabilizerMap]
  rw [finProd_mul_finProd]
  · exact finProd_congr fun k ↦ pow_val_add _ (isoGen_pow_prime hαβ _ _) (u k) (v k)
  · intro i j
    refine (isoGen_commute hαβ (hiso (B j).2 _ (B i).2)).pow_left _ |>.pow_right _

private lemma isoStabilizerMap_zero {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) {n c : ℕ}
    (L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))) :
    isoStabilizerMap α β L 0 = 1 := by
  dsimp only [isoStabilizerMap]
  rw [finProd_congr fun k ↦ show
      isoGen α β (Module.finBasis (ZMod p) L k).1.1
        (Module.finBasis (ZMod p) L k).1.2 ^
        ((0 : Fin (Module.finrank (ZMod p) L) → ZMod p) k).val =
      1 by simp]
  exact finProd_one

private lemma isoGen_pow_matrix {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b : J → F) (u : ZMod p) :
    ((isoGen α β a b ^ u.val).1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (Matrix.quditHalfPhase p ^ (u.val • isoPhase p a b +
        liftPhaseIndex (((u.val * (u.val - 1) / 2 : ℕ) : ZMod p) *
          Matrix.quditSymplecticTrace p a b)).val) •
        Matrix.quditPauli α β (u • a) (u • b) := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (NeZero.ne p)⟩
  rw [quditPauliGroup_val_pow]
  dsimp only [isoGen]
  rw [smul_pow, quditPauli_pow hαβ, smul_smul, ← pow_mul, ZMod.natCast_zmod_val,
    ← quditHalfPhase_pow_liftPhaseIndex]
  have hphase : Matrix.quditHalfPhase p ^ ((isoPhase p a b).val * u.val) =
      Matrix.quditHalfPhase p ^ (u.val • isoPhase p a b).val := by
    have hp2 : Matrix.quditHalfPhase p ^ (2 * p) = 1 := Matrix.quditHalfPhase_pow_two_mul p
    have heq : (u.val • isoPhase p a b).val = ((isoPhase p a b).val * u.val) % (2 * p) := by
      rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm u.val]
    have hmod : (isoPhase p a b).val * u.val =
        (u.val • isoPhase p a b).val +
          (2 * p) * (((isoPhase p a b).val * u.val) / (2 * p)) := by
      rw [heq]; exact (Nat.mod_add_div _ _).symm
    conv_lhs => rw [hmod, pow_add, pow_mul, hp2, one_pow, mul_one]
  rw [hphase, ← pow_add]
  have hpowadd := pow_val_add (Matrix.quditHalfPhase p) (Matrix.quditHalfPhase_pow_two_mul p)
    (u.val • isoPhase p a b)
    (liftPhaseIndex (((u.val * (u.val - 1) / 2 : ℕ) : ZMod p) *
      Matrix.quditSymplecticTrace p a b))
  rw [← pow_add] at hpowadd
  rw [hpowadd]

private lemma finProd_isoGen_matrix {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ} :
    ∀ {m : ℕ} (x : Fin m → (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F)))
      (u : Fin m → ZMod p),
      ∃ r : ZMod (2 * p),
        ((finProd fun k ↦ isoGen α β (x k).1 (x k).2 ^ (u k).val).1 :
            Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) =
          (Matrix.quditHalfPhase p ^ r.val) •
            Matrix.quditPauli α β (∑ k : Fin m, (u k) • (x k).1)
              (∑ k : Fin m, (u k) • (x k).2)
  | 0, _, _ => ⟨0, by simp [finProd]⟩
  | m + 1, x, u => by
    have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (NeZero.ne p)⟩
    obtain ⟨r_tail, htail⟩ := finProd_isoGen_matrix hαβ
      (fun k : Fin m ↦ x k.succ) (fun k : Fin m ↦ u k.succ)
    let r0 := (u 0).val • isoPhase p (x 0).1 (x 0).2 +
      liftPhaseIndex ((((u 0).val * ((u 0).val - 1) / 2 : ℕ) : ZMod p) *
        Matrix.quditSymplecticTrace p (x 0).1 (x 0).2)
    let c_prod := Matrix.quditSymplecticTrace p
      (∑ k : Fin m, u k.succ • (x k.succ).1) (u 0 • (x 0).2)
    refine ⟨r0 + r_tail + liftPhaseIndex c_prod, ?_⟩
    change ((isoGen α β (x 0).1 (x 0).2 ^ (u 0).val *
        finProd (fun k : Fin m ↦ isoGen α β (x k.succ).1 (x k.succ).2 ^ (u k.succ).val)).1 :
        Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) = _
    rw [quditPauliGroup_val_mul, isoGen_pow_matrix hαβ, htail, smul_mul_smul_comm,
      Matrix.quditPauli_mul hαβ, smul_smul,
      Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ u k • (x k).1),
      Fin.sum_univ_succ (f := fun k : Fin (m + 1) ↦ u k • (x k).2),
      ← quditHalfPhase_pow_liftPhaseIndex c_prod]
    simp only [quditHalfPhase_pow_val]
    rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]

private lemma isoStabilizerMap_matrix {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    (L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F)))
    (u : Fin (Module.finrank (ZMod p) L) → ZMod p) :
    let _ : Finite L := Subtype.finite
    let B := Module.finBasis (ZMod p) L
    ∃ r : ZMod (2 * p),
      ((isoStabilizerMap α β L u).1 :
          Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) =
        (Matrix.quditHalfPhase p ^ r.val) •
          Matrix.quditPauli α β (B.equivFun.symm u).1.1 (B.equivFun.symm u).1.2 := by
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  obtain ⟨r, hr⟩ := finProd_isoGen_matrix hαβ (fun k ↦ (B k).1) u
  refine ⟨r, ?_⟩
  rw [isoStabilizerMap, hr]
  have hsum : (B.equivFun.symm u : L).1 =
      (∑ k : Fin (Module.finrank (ZMod p) L), (u k) • (B k).1.1,
       ∑ k : Fin (Module.finrank (ZMod p) L), (u k) • (B k).1.2) := by
    rw [Module.Basis.equivFun_symm_apply]
    apply Prod.ext
    · simp only [Submodule.coe_sum, SetLike.val_smul, Prod.fst_sum, Prod.smul_fst]
    · simp only [Submodule.coe_sum, SetLike.val_smul, Prod.snd_sum, Prod.smul_snd]
  rw [hsum]

/-- Construction of an entanglement-assisted stabilizer code from any isotropic `ZMod p`-submodule
`L ≤ symplecticOrthogonal p L`, choosing basis generators and order-dividing-`p` half-phases. -/
noncomputable def ofIsotropicSubmodule {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L) : EAStabilizerCode α β n c where
  stabilizer :=
    let _ : Finite L := Subtype.finite
    let B := Module.finBasis (ZMod p) L
    Subgroup.closure (Set.range fun k ↦ isoGen α β (B k).1.1 (B k).1.2)
  commutative := by
    let _ : Finite L := Subtype.finite
    let B := Module.finBasis (ZMod p) L
    intro g hg h hh
    have hgen : ∀ k₁ k₂,
        Commute (isoGen α β (B k₁).1.1 (B k₁).1.2) (isoGen α β (B k₂).1.1 (B k₂).1.2) :=
      fun k₁ k₂ ↦ isoGen_commute hαβ (hiso (B k₂).2 _ (B k₁).2)
    have hright : ∀ k,
        ∀ x ∈ Subgroup.closure (Set.range fun j ↦ isoGen α β (B j).1.1 (B j).1.2),
        Commute (isoGen α β (B k).1.1 (B k).1.2) x := by
      intro k x hx
      induction hx using Subgroup.closure_induction with
      | mem _ hmem => obtain ⟨j, rfl⟩ := hmem; exact hgen k j
      | one => exact Commute.one_right _
      | mul _ _ _ _ ih1 ih2 => exact ih1.mul_right ih2
      | inv _ _ ih => exact ih.inv_right
    have hcomm : Commute g h := by
      induction hg using Subgroup.closure_induction with
      | mem _ hmem => obtain ⟨k, rfl⟩ := hmem; exact hright k h hh
      | one => exact Commute.one_left h
      | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
      | inv _ _ ih => exact ih.inv_left
    exact hcomm.eq
  disjoint_center := by
    classical
    let _ := Fintype.ofFinite F
    let _ : Finite L := Subtype.finite
    let B := Module.finBasis (ZMod p) L
    let H : Subgroup (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)) :=
      { carrier := Set.range (isoStabilizerMap α β L)
        one_mem' := ⟨0, isoStabilizerMap_zero α β L⟩
        mul_mem' := by
          rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, (isoStabilizerMap_add hαβ hiso u v).symm⟩
        inv_mem' := by
          rintro _ ⟨u, rfl⟩
          refine ⟨-u, eq_inv_of_mul_eq_one_left ?_⟩
          rw [isoStabilizerMap_add hαβ hiso, neg_add_cancel, isoStabilizerMap_zero] }
    have hsub : Subgroup.closure (Set.range fun k ↦ isoGen α β (B k).1.1 (B k).1.2) ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, ?_⟩
      dsimp only [isoStabilizerMap]
      rw [finProd_single_eq k fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
      have h1 : (1 : ZMod p).val = 1 := by
        have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
        exact ZMod.val_one p
      simp [B, h1]
    rw [eq_bot_iff]
    rintro g ⟨hg_stab, hg_cent⟩
    obtain ⟨u, hu⟩ := hsub hg_stab
    rw [← hu] at hg_cent ⊢
    obtain ⟨r, hr⟩ := (Matrix.mem_center_quditPauliGroup_iff hαβ).mp hg_cent
    obtain ⟨s, hs⟩ := isoStabilizerMap_matrix hαβ L u
    have htr := congrArg (fun M : Matrix _ _ ℂ ↦ M.trace) (hr.symm.trans hs)
    simp only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Matrix.trace_quditPauli] at htr
    have hcard_pos : ((Fintype.card ((Fin n ⊕ Fin c) → I → ZMod p) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hr0 : Matrix.quditHalfPhase p ^ r.val ≠ 0 := by
      rw [Matrix.quditHalfPhase_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
    have hab0 : (B.equivFun.symm u).1.1 = 0 ∧ (B.equivFun.symm u).1.2 = 0 := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), mul_zero] at htr
      exact mul_ne_zero hr0 hcard_pos htr
    have hu0 : u = 0 := by
      apply B.equivFun.symm.injective
      apply Subtype.ext
      exact Prod.ext (hab0.1.trans (by simp)) (hab0.2.trans (by simp))
    rw [hu0, isoStabilizerMap_zero]
    rfl

private lemma stabilizer_ofIsotropicSubmodule_eq_range {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L) :
    ((ofIsotropicSubmodule α β hαβ hiso).stabilizer :
        Set (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c))) =
      Set.range (isoStabilizerMap α β L) := by
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  let H : Subgroup (Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)) :=
    { carrier := Set.range (isoStabilizerMap α β L)
      one_mem' := ⟨0, isoStabilizerMap_zero α β L⟩
      mul_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, (isoStabilizerMap_add hαβ hiso u v).symm⟩
      inv_mem' := by
        rintro _ ⟨u, rfl⟩
        refine ⟨-u, eq_inv_of_mul_eq_one_left ?_⟩
        rw [isoStabilizerMap_add hαβ hiso, neg_add_cancel, isoStabilizerMap_zero] }
  have hle : (ofIsotropicSubmodule α β hαβ hiso).stabilizer ≤ H := by
    change Subgroup.closure _ ≤ H
    rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k 1, ?_⟩
    dsimp only [isoStabilizerMap]
    rw [finProd_single_eq k fun j hj ↦ by simp [Pi.single_eq_of_ne hj]]
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [ZMod.val_one]
  have hge : H ≤ (ofIsotropicSubmodule α β hαβ hiso).stabilizer := by
    rintro _ ⟨u, rfl⟩
    dsimp only [isoStabilizerMap]
    refine finProd_mem_subgroup _ fun k ↦ Subgroup.pow_mem _ ?_ _
    exact Subgroup.subset_closure ⟨k, rfl⟩
  exact congrArg SetLike.coe (le_antisymm hle hge)

/-- Exact stabilizer group cardinality `p ^ Module.finrank (ZMod p) L` for
`ofIsotropicSubmodule`. -/
theorem natCard_stabilizer_ofIsotropicSubmodule {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L) :
    Nat.card (ofIsotropicSubmodule α β hαβ hiso).stabilizer =
      p ^ Module.finrank (ZMod p) L := by
  classical
  let _ := Fintype.ofFinite F
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  let φ : (Fin (Module.finrank (ZMod p) L) → ZMod p) →
      (ofIsotropicSubmodule α β hαβ hiso).stabilizer := fun u ↦
    ⟨isoStabilizerMap α β L u, by
      change isoStabilizerMap α β L u ∈
        ((ofIsotropicSubmodule α β hαβ hiso).stabilizer : Set _)
      rw [stabilizer_ofIsotropicSubmodule_eq_range hαβ hiso]
      exact ⟨u, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have heq : isoStabilizerMap α β L u = isoStabilizerMap α β L v := congrArg Subtype.val huv
      have h1 : isoStabilizerMap α β L (u - v) = 1 := by
        rw [sub_eq_add_neg, ← isoStabilizerMap_add hαβ hiso, heq, isoStabilizerMap_add hαβ hiso,
          add_neg_cancel, isoStabilizerMap_zero]
      obtain ⟨s, hs⟩ := isoStabilizerMap_matrix hαβ L (u - v)
      rw [h1] at hs
      have h1mat : ((1 : Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)).1 :
          Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) = 1 := rfl
      rw [h1mat] at hs
      have htr := congrArg (fun M : Matrix _ _ ℂ ↦ M.trace) hs
      simp only [Matrix.trace_one, Matrix.trace_smul, Matrix.trace_quditPauli, smul_eq_mul] at htr
      have hcard_pos : ((Fintype.card ((Fin n ⊕ Fin c) → I → ZMod p) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hab0 : (B.equivFun.symm (u - v)).1.1 = 0 ∧ (B.equivFun.symm (u - v)).1.2 = 0 := by
        by_contra hnot
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), mul_zero] at htr
        exact hcard_pos htr
      have huv0 : u - v = 0 := by
        apply B.equivFun.symm.injective
        apply Subtype.ext
        exact Prod.ext (hab0.1.trans (by simp)) (hab0.2.trans (by simp))
      exact sub_eq_zero.mp huv0
    · change g ∈ ((ofIsotropicSubmodule α β hαβ hiso).stabilizer : Set _) at hg
      rw [stabilizer_ofIsotropicSubmodule_eq_range hαβ hiso] at hg
      obtain ⟨u, rfl⟩ := hg
      exact ⟨u, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hbij).symm, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card p, Fintype.card_fin]

/-- Exact code-subspace dimension `p ^ (Fintype.card I * (n + c) - Module.finrank (ZMod p) L)`
for `ofIsotropicSubmodule`. -/
theorem finrank_codeSubspace_ofIsotropicSubmodule {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L) :
    Module.finrank ℂ (ofIsotropicSubmodule α β hαβ hiso).codeSubspace =
      p ^ (Fintype.card I * (n + c) - Module.finrank (ZMod p) L) := by
  classical
  let _ := Fintype.ofFinite F
  have hmul := (ofIsotropicSubmodule α β hαβ hiso).natCard_stabilizer_mul_finrank_codeSubspace
  rw [natCard_stabilizer_ofIsotropicSubmodule α β hαβ hiso] at hmul
  have hF : Fintype.card F = p ^ Fintype.card I := by
    rw [← ZMod.card p, ← Fintype.card_fun]
    exact Fintype.card_congr α.equivFun.toEquiv
  have hle : Module.finrank (ZMod p) L ≤ Fintype.card I * (n + c) := by
    have horth := symplecticOrthogonal_finrank p L
    have hle_orth :
        Module.finrank (ZMod p) L ≤ Module.finrank (ZMod p) (symplecticOrthogonal p L) :=
      Submodule.finrank_mono hiso
    have hdimF : Module.finrank (ZMod p) F = Fintype.card I := Module.finrank_eq_card_basis α
    have hcomm : 2 * (n + c) * Fintype.card I = 2 * (Fintype.card I * (n + c)) := by ring
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdimF, hcomm] at horth
    omega
  rw [hF, ← pow_mul] at hmul
  have hpow_eq : p ^ Module.finrank (ZMod p) L *
      Module.finrank ℂ (ofIsotropicSubmodule α β hαβ hiso).codeSubspace =
      p ^ Module.finrank (ZMod p) L *
        p ^ (Fintype.card I * (n + c) - Module.finrank (ZMod p) L) := by
    rw [hmul, ← pow_add, Nat.add_sub_cancel' hle]
  exact mul_left_cancel₀ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hpow_eq

/-- Specialization of `finrank_codeSubspace_ofIsotropicSubmodule` to an isotropic `F`-linear
submodule `L_F`, yielding `Fintype.card F ^ (n + c - Module.finrank F L_F)`. -/
theorem finrank_codeSubspace_ofIsotropicFSubmodule {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    (L_F : Submodule F (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F)))
    (hiso : L_F.restrictScalars (ZMod p) ≤
      symplecticOrthogonal p (L_F.restrictScalars (ZMod p))) :
    Module.finrank ℂ (ofIsotropicSubmodule α β hαβ hiso).codeSubspace =
      Fintype.card F ^ (n + c - Module.finrank F L_F) := by
  rw [finrank_codeSubspace_ofIsotropicSubmodule α β hαβ hiso]
  have hF : Fintype.card F = p ^ Fintype.card I := by
    rw [← ZMod.card p, ← Fintype.card_fun]
    exact Fintype.card_congr α.equivFun.toEquiv
  have hrank : Module.finrank (ZMod p) (L_F.restrictScalars (ZMod p)) =
      Fintype.card I * Module.finrank F L_F := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F L_F
    have hdimF : Module.finrank (ZMod p) F = Fintype.card I := Module.finrank_eq_card_basis α
    rw [hdimF] at hmul
    exact hmul.symm
  rw [hrank, ← Nat.mul_sub_left_distrib, pow_mul, ← hF]

private lemma exists_phase_smul_quditPauli_mem_stabilizer {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L)
    {a b : (Fin n ⊕ Fin c) → F} (hab : (a, b) ∈ L) :
    ∃ (r : ZMod (2 * p)) (g : Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)),
      g ∈ (ofIsotropicSubmodule α β hαβ hiso).stabilizer ∧
        (g.1 : Matrix _ _ ℂ) = (Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β a b := by
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  let u := B.equivFun ⟨(a, b), hab⟩
  obtain ⟨r, hr⟩ := isoStabilizerMap_matrix hαβ L u
  have heq : (B.equivFun.symm u : L).1 = (a, b) := by simp [u]
  rw [heq] at hr
  refine ⟨r, isoStabilizerMap α β L u, ?_, hr⟩
  change isoStabilizerMap α β L u ∈
    ((ofIsotropicSubmodule α β hαβ hiso).stabilizer : Set _)
  rw [stabilizer_ofIsotropicSubmodule_eq_range hαβ hiso]
  exact ⟨u, rfl⟩

private lemma mem_stabilizer_ofIsotropicSubmodule_imp {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n c : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L)
    {g : Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)}
    (hg : g ∈ (ofIsotropicSubmodule α β hαβ hiso).stabilizer) :
    ∃ (r : ZMod (2 * p)) (ab : ((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F)),
      ab ∈ L ∧
        (g.1 : Matrix _ _ ℂ) =
          (Matrix.quditHalfPhase p ^ r.val) • Matrix.quditPauli α β ab.1 ab.2 := by
  let _ : Finite L := Subtype.finite
  let B := Module.finBasis (ZMod p) L
  change g ∈ ((ofIsotropicSubmodule α β hαβ hiso).stabilizer : Set _) at hg
  rw [stabilizer_ofIsotropicSubmodule_eq_range hαβ hiso] at hg
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨r, hr⟩ := isoStabilizerMap_matrix hαβ L u
  exact ⟨r, (B.equivFun.symm u).1, (B.equivFun.symm u).2, hr⟩

/-- Backward distance bound for `ofIsotropicSubmodule`: if every vector in
`(symplecticOrthogonal p L) \ L` supported on Alice's register has Pauli weight at least `d`,
then the code subspace detects all Alice errors of weight `< d`. -/
theorem detectsAliceErrorsUpTo_ofIsotropicSubmodule {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Finite F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (hαβ : FiniteField.IsTraceDualBasis p α β) {n c d : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L)
    (hd : ∀ a b : Fin n → F,
      (Sum.elim a 0, Sum.elim b 0) ∈ symplecticOrthogonal p L →
      (Sum.elim a 0, Sum.elim b 0) ∉ L → d ≤ pauliWeight a b) :
    DetectsAliceErrorsUpTo α β (ofIsotropicSubmodule α β hαβ hiso).codeSubspace d := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (NeZero.ne p)⟩
  let S := ofIsotropicSubmodule α β hαβ hiso
  rw [detectsAliceErrorsUpTo_def]
  intro a b hab_wt
  by_cases hmemL : (Sum.elim a 0, Sum.elim b 0) ∈ L
  · obtain ⟨r, g, hgS, hgmat⟩ := exists_phase_smul_quditPauli_mem_stabilizer hαβ hiso hmemL
    have hr0 : Matrix.quditHalfPhase p ^ r.val ≠ 0 := by
      rw [quditHalfPhase_pow_val, WeylHeisenberg.rootOfUnity_def]
      exact Complex.exp_ne_zero _
    refine ⟨(Matrix.quditHalfPhase p ^ r.val)⁻¹, fun u _ v hv ↦ ?_⟩
    have hE : Matrix.quditPauli α β (Sum.elim a 0) (Sum.elim b 0) =
        (Matrix.quditHalfPhase p ^ r.val)⁻¹ •
          (g.1 : Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) := by
      rw [hgmat, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    rw [hE, map_smul, LinearMap.smul_apply, (S.mem_codeSubspace_iff v).mp hv g hgS,
      inner_smul_right]
  · have hnot_orth : (Sum.elim a 0, Sum.elim b 0) ∉ symplecticOrthogonal p L :=
      fun horth ↦ Nat.not_le.mpr hab_wt (hd a b horth hmemL)
    rw [mem_symplecticOrthogonal_iff] at hnot_orth
    push Not at hnot_orth
    obtain ⟨⟨a', b'⟩, hab', hne⟩ := hnot_orth
    obtain ⟨r, g, hgS, hgmat⟩ := exists_phase_smul_quditPauli_mem_stabilizer hαβ hiso hab'
    let E := Matrix.quditPauli α β (Sum.elim a (0 : Fin c → F)) (Sum.elim b 0)
    let gM : Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ := g.1
    let ω := WeylHeisenberg.rootOfUnity
      (Matrix.quditSymplecticTrace p (Sum.elim a 0) b' -
       Matrix.quditSymplecticTrace p a' (Sum.elim b 0))
    have hω_ne : ω ≠ 1 := by
      rw [ne_eq, WeylHeisenberg.rootOfUnity_eq_one_iff]
      intro h0
      exact hne (by linear_combination -h0)
    have hcomm : gM * E = ω • (E * gM) := by
      dsimp only [gM]
      rw [hgmat, smul_mul_assoc, mul_smul_comm, Matrix.quditPauli_mul_comm hαβ, smul_smul,
        mul_comm (Matrix.quditHalfPhase p ^ _), ← smul_smul]
    refine ⟨0, fun u hu v hv ↦ ?_⟩
    rw [zero_mul]
    have hleft : ⟪u, (gM * E).toEuclideanLin v⟫_ℂ = ⟪u, E.toEuclideanLin v⟫_ℂ := by
      rw [toEuclideanLin_mul, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hinv : ((g⁻¹ : Matrix.quditPauliGroup α β (Fin n ⊕ Fin c)).1 :
          Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ) = gMᴴ := rfl
      rw [← hinv, (S.mem_codeSubspace_iff u).mp hu g⁻¹ (S.stabilizer.inv_mem hgS)]
    have hright : ⟪u, (gM * E).toEuclideanLin v⟫_ℂ = ω * ⟪u, E.toEuclideanLin v⟫_ℂ := by
      rw [hcomm, map_smul, LinearMap.smul_apply, toEuclideanLin_mul, LinearMap.comp_apply,
        (S.mem_codeSubspace_iff v).mp hv g hgS, inner_smul_right]
    have heq : ⟪u, E.toEuclideanLin v⟫_ℂ = ω * ⟪u, E.toEuclideanLin v⟫_ℂ := hleft.symm.trans hright
    have hmul : (1 - ω) * ⟪u, E.toEuclideanLin v⟫_ℂ = 0 := by
      calc
        (1 - ω) * ⟪u, E.toEuclideanLin v⟫_ℂ
            = ⟪u, E.toEuclideanLin v⟫_ℂ - ω * ⟪u, E.toEuclideanLin v⟫_ℂ := by ring
        _ = 0 := sub_eq_zero.mpr heq
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne.symm)

/-- Full distance characterization for `ofIsotropicSubmodule`: `S.codeSubspace` detects Alice
errors up to distance `d` iff every vector in `(symplecticOrthogonal p L) \ L` supported on
Alice's register has Pauli weight at least `d`. -/
theorem detectsAliceErrorsUpTo_ofIsotropicSubmodule_iff {p : ℕ} [Fact p.Prime] {F I : Type*}
    [Field F] [Finite F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (hαβ : FiniteField.IsTraceDualBasis p α β) {n c d : ℕ}
    {L : Submodule (ZMod p) (((Fin n ⊕ Fin c) → F) × ((Fin n ⊕ Fin c) → F))}
    (hiso : L ≤ symplecticOrthogonal p L) :
    DetectsAliceErrorsUpTo α β (ofIsotropicSubmodule α β hαβ hiso).codeSubspace d ↔
      ∀ a b : Fin n → F,
        (Sum.elim a 0, Sum.elim b 0) ∈ symplecticOrthogonal p L →
        (Sum.elim a 0, Sum.elim b 0) ∉ L → d ≤ pauliWeight a b := by
  classical
  let _ := Fintype.ofFinite F
  refine ⟨fun hdet a b horth hnotL ↦ ?_, detectsAliceErrorsUpTo_ofIsotropicSubmodule α β hαβ hiso⟩
  by_contra hlt
  push Not at hlt
  let S := ofIsotropicSubmodule α β hαβ hiso
  let P : Matrix ((Fin n ⊕ Fin c) → I → ZMod p) ((Fin n ⊕ Fin c) → I → ZMod p) ℂ := S.projector
  let E := Matrix.quditPauli α β (Sum.elim a (0 : Fin c → F)) (Sum.elim b 0)
  rw [detectsAliceErrorsUpTo_def] at hdet
  obtain ⟨μ, hμ⟩ := hdet a b hlt
  have hPadj : P.toEuclideanLin.adjoint = P.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      show Pᴴ = P from S.projector_isHermitian.eq]
  have hinner : ∀ x y : EuclideanSpace ℂ ((Fin n ⊕ Fin c) → I → ZMod p),
      ⟪x, (P * E * P).toEuclideanLin y⟫_ℂ = ⟪x, (μ • P).toEuclideanLin y⟫_ℂ := by
    intro x y
    calc
      ⟪x, (P * E * P).toEuclideanLin y⟫_ℂ
          = ⟪x, P.toEuclideanLin (E.toEuclideanLin (P.toEuclideanLin y))⟫_ℂ := by
              simp only [toEuclideanLin_mul, LinearMap.comp_apply]
      _ = ⟪P.toEuclideanLin.adjoint x, E.toEuclideanLin (P.toEuclideanLin y)⟫_ℂ :=
              (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪P.toEuclideanLin x, E.toEuclideanLin (P.toEuclideanLin y)⟫_ℂ := by
              rw [hPadj]
      _ = μ * ⟪P.toEuclideanLin x, P.toEuclideanLin y⟫_ℂ :=
              hμ _ (S.projector_toEuclideanLin_mem x) _ (S.projector_toEuclideanLin_mem y)
      _ = μ * ⟪P.toEuclideanLin.adjoint x, P.toEuclideanLin y⟫_ℂ := by
              rw [hPadj]
      _ = μ * ⟪x, P.toEuclideanLin (P.toEuclideanLin y)⟫_ℂ := by
              rw [LinearMap.adjoint_inner_left]
      _ = μ * ⟪x, P.toEuclideanLin y⟫_ℂ := by
              rw [← LinearMap.comp_apply, ← toEuclideanLin_mul,
                show P * P = P from S.projector_mul_projector]
      _ = ⟪x, (μ • P).toEuclideanLin y⟫_ℂ := by
              rw [← inner_smul_right, ← LinearMap.smul_apply, ← map_smul]
  have hPEP : P * E * P = μ • P := by
    ext i j
    let b := EuclideanSpace.basisFun ((Fin n ⊕ Fin c) → I → ZMod p) ℂ
    have hij := hinner (b i) (b j)
    have hmat : ∀ M : Matrix ((Fin n ⊕ Fin c) → I → ZMod p)
        ((Fin n ⊕ Fin c) → I → ZMod p) ℂ,
        ⟪b i, M.toEuclideanLin (b j)⟫_ℂ = M i j := by
      intro M
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      change ⟪b.toBasis i, Matrix.toLin b.toBasis b.toBasis M (b.toBasis j)⟫_ℂ = M i j
      rw [Matrix.toLin_self, inner_sum]
      simp_rw [show ∀ k, b.toBasis k = b k from fun _ ↦ rfl, inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hmat (P * E * P), hmat (μ • P), Matrix.smul_apply, smul_eq_mul] at hij
    exact hij
  have hEcomm : E * P = P * E := by
    have : Finite S.stabilizer := S.finite_stabilizer
    let _ := Fintype.ofFinite S.stabilizer
    change E * S.projector = S.projector * E
    rw [S.projector_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    obtain ⟨r, ⟨a', b'⟩, hab', hgmat⟩ := mem_stabilizer_ofIsotropicSubmodule_imp hαβ hiso g.2
    have h0 : Matrix.quditSymplecticTrace p a' (Sum.elim b 0) -
        Matrix.quditSymplecticTrace p (Sum.elim a 0) b' = 0 :=
      (mem_symplecticOrthogonal_iff p L _).mp horth (a', b') hab'
    rw [hgmat, mul_smul_comm, smul_mul_assoc, Matrix.quditPauli_mul_comm hαβ,
      h0, WeylHeisenberg.rootOfUnity_zero, one_smul]
  have hEP : E * P = μ • P := by
    calc E * P
        = E * (P * P) := by rw [show P * P = P from S.projector_mul_projector]
      _ = (E * P) * P := by rw [Matrix.mul_assoc]
      _ = (P * E) * P := by rw [hEcomm]
      _ = P * E * P := rfl
      _ = μ • P := hPEP
  have htr_zero : (E * P).trace = 0 := by
    have : Finite S.stabilizer := S.finite_stabilizer
    let _ := Fintype.ofFinite S.stabilizer
    change (E * S.projector).trace = 0
    rw [S.projector_eq_sum, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul]
    have hsum0 : ∑ g : S.stabilizer,
        (E * (g.1.1 : Matrix ((Fin n ⊕ Fin c) → I → ZMod p)
          ((Fin n ⊕ Fin c) → I → ZMod p) ℂ)).trace = 0 := by
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      obtain ⟨r, ⟨a', b'⟩, hab', hgmat⟩ := mem_stabilizer_ofIsotropicSubmodule_imp hαβ hiso g.2
      rw [hgmat, mul_smul_comm, Matrix.quditPauli_mul hαβ, smul_smul, Matrix.trace_smul,
        Matrix.trace_quditPauli, smul_eq_mul]
      have hne : ¬ (Sum.elim a 0 + a' = 0 ∧ Sum.elim b 0 + b' = 0) := by
        rintro ⟨ha, hb⟩
        have heq : (Sum.elim a 0, Sum.elim b 0) = -(a', b') := by
          ext i
          · exact eq_neg_of_add_eq_zero_left (congrFun ha i)
          · exact eq_neg_of_add_eq_zero_left (congrFun hb i)
        exact hnotL (heq ▸ L.neg_mem hab')
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
    rw [hsum0, mul_zero]
  have htr_μ : μ * P.trace = 0 := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← hEP, htr_zero]
  have htr_ne : P.trace ≠ 0 := by
    change S.projector.trace ≠ 0
    rw [S.trace_projector]
    refine div_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
    · exact S.natCard_stabilizer_ne_zero
  have hμ0 : μ = 0 := (mul_eq_zero.mp htr_μ).resolve_right htr_ne
  rw [hμ0, zero_smul] at hEP
  have hP0 : P = 0 := by
    calc P
        = (Eᴴ * E) * P := by rw [Matrix.quditPauli_conjTranspose_mul_self, Matrix.one_mul]
      _ = Eᴴ * (E * P) := by rw [Matrix.mul_assoc]
      _ = Eᴴ * 0 := by rw [hEP]
      _ = 0 := Matrix.mul_zero _
  have htrP0 : P.trace = 0 := by rw [hP0, Matrix.trace_zero]
  exact htr_ne htrP0

end IsotropicStabilizer

/-! ### 3. Concrete binary and ternary non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isTraceDualBasis_singleton (p : ℕ) [Fact p.Prime] :
    FiniteField.IsTraceDualBasis p (Module.Basis.singleton Unit (ZMod p))
      (Module.Basis.singleton Unit (ZMod p)) := by
  rw [FiniteField.isTraceDualBasis_def]
  intro i j; cases i; cases j; simp [Algebra.trace_self]

private lemma zmod_symplecticTrace_eq {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]
    (a b : J → ZMod p) :
    Matrix.quditSymplecticTrace p a b = ∑ j : J, a j * b j := by
  simp [Matrix.quditSymplecticTrace_def, Algebra.trace_self]

private lemma mem_symplecticOrthogonal_span {p : ℕ} [Fact p.Prime] {F J : Type*} [Field F]
    [Algebra (ZMod p) F] [Fintype J]
    (s : Set ((J → F) × (J → F))) (v : (J → F) × (J → F))
    (hv : ∀ u ∈ s,
      Matrix.quditSymplecticTrace p u.1 v.2 - Matrix.quditSymplecticTrace p v.1 u.2 = 0) :
    v ∈ symplecticOrthogonal p (Submodule.span (ZMod p) s) := by
  rw [mem_symplecticOrthogonal_iff]
  intro w hw
  refine Submodule.span_induction (p := fun u _ ↦
    Matrix.quditSymplecticTrace p u.1 v.2 - Matrix.quditSymplecticTrace p v.1 u.2 = 0)
    ?_ ?_ ?_ ?_ hw
  · exact hv
  · simp
  · intro x y _ _ hx hy
    rw [Prod.fst_add, Prod.snd_add, Matrix.quditSymplecticTrace_add_left,
      Matrix.quditSymplecticTrace_add_right]
    linear_combination hx + hy
  · intro c x _ hx
    rw [Prod.smul_fst, Prod.smul_snd, quditSymplecticTrace_smul_left,
      quditSymplecticTrace_smul_right, ← mul_sub, hx, mul_zero]

private lemma not_pauliWeight_eq_one_of_zero {m : ℕ} {F : Type*} [DecidableEq F] [Zero F]
    {a b : Fin m → F} (hw : pauliWeight a b = 1)
    (h0 : ∀ j : Fin m, (∀ k : Fin m, k ≠ j → a k = 0 ∧ b k = 0) → a j = 0 ∧ b j = 0) :
    False := by
  rw [pauliWeight_def, Finset.card_eq_one] at hw
  obtain ⟨j, hj⟩ := hw
  have hzero : ∀ k : Fin m, k ≠ j → a k = 0 ∧ b k = 0 := by
    intro k hk
    have hnot : k ∉ Finset.univ.filter (fun i : Fin m ↦ a i ≠ 0 ∨ b i ≠ 0) := by
      rw [hj]; simp [hk]
    simpa using hnot
  obtain ⟨haj, hbj⟩ := h0 j hzero
  have hmem : j ∈ ({j} : Finset (Fin m)) := Finset.mem_singleton_self j
  rw [← hj] at hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, haj, hbj, ne_eq,
    not_true_eq_false, or_self] at hmem

private def ea3121Gen0 : ((Fin 3 ⊕ Fin 1) → ZMod 2) × ((Fin 3 ⊕ Fin 1) → ZMod 2) :=
  (Sum.elim ![1, 1, 1] ![1], 0)

private def ea3121Gen1 : ((Fin 3 ⊕ Fin 1) → ZMod 2) × ((Fin 3 ⊕ Fin 1) → ZMod 2) :=
  (0, Sum.elim ![1, 1, 1] ![1])

private def ea3121Gen2 : ((Fin 3 ⊕ Fin 1) → ZMod 2) × ((Fin 3 ⊕ Fin 1) → ZMod 2) :=
  (Sum.elim ![1, 0, 0] ![1], Sum.elim ![0, 1, 0] ![1])

private def ea3121Submodule :
    Submodule (ZMod 2) (((Fin 3 ⊕ Fin 1) → ZMod 2) × ((Fin 3 ⊕ Fin 1) → ZMod 2)) :=
  Submodule.span (ZMod 2) {ea3121Gen0, ea3121Gen1, ea3121Gen2}

private lemma ea3121_isotropic :
    ea3121Submodule ≤ symplecticOrthogonal 2 ea3121Submodule := by
  rw [ea3121Submodule, Submodule.span_le]
  intro v hv
  refine mem_symplecticOrthogonal_span _ v fun u hu ↦ ?_
  rw [zmod_symplecticTrace_eq, zmod_symplecticTrace_eq]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide

/-- Concrete binary `[[3, 1, 2; 1]]_2` entanglement-assisted stabilizer code witness constructed
via `ofIsotropicSubmodule`. -/
noncomputable def ea3121BinaryCode :
    EAStabilizerCode (Module.Basis.singleton Unit (ZMod 2))
      (Module.Basis.singleton Unit (ZMod 2)) 3 1 :=
  ofIsotropicSubmodule (Module.Basis.singleton Unit (ZMod 2))
    (Module.Basis.singleton Unit (ZMod 2)) (isTraceDualBasis_singleton 2) ea3121_isotropic

private lemma ea3121_finrank : Module.finrank (ZMod 2) ea3121Submodule = 3 := by
  let gens : Fin 3 → (((Fin 3 ⊕ Fin 1) → ZMod 2) × ((Fin 3 ⊕ Fin 1) → ZMod 2)) :=
    ![ea3121Gen0, ea3121Gen1, ea3121Gen2]
  have hli : LinearIndependent (ZMod 2) gens := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v ↦ v.2 (Sum.inl 0)) hc
    have h1 := congrArg (fun v ↦ v.2 (Sum.inl 1)) hc
    have h2 := congrArg (fun v ↦ v.1 (Sum.inl 0)) hc
    simp only [Fin.sum_univ_three, gens, Matrix.cons_val_zero, Matrix.cons_val_one,
      ea3121Gen0, ea3121Gen1, ea3121Gen2, Matrix.cons_val_two] at h0 h1 h2
    fin_cases i <;> simp_all
  have hspan : ea3121Submodule = Submodule.span (ZMod 2) (Set.range gens) := by
    rw [ea3121Submodule]
    congr 1; ext x
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gens]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- The binary `[[3, 1, 2; 1]]_2` witness has code-subspace dimension `2` (`> 0`). -/
theorem finrank_codeSubspace_ea3121BinaryCode :
    Module.finrank ℂ ea3121BinaryCode.codeSubspace = 2 := by
  rw [ea3121BinaryCode, finrank_codeSubspace_ofIsotropicSubmodule, Fintype.card_unit, one_mul,
    ea3121_finrank]
  norm_num

/-- The binary `[[3, 1, 2; 1]]_2` witness detects all weight-`< 2` Alice Pauli errors. -/
theorem detectsAliceErrorsUpTo_ea3121BinaryCode :
    DetectsAliceErrorsUpTo (Module.Basis.singleton Unit (ZMod 2))
      (Module.Basis.singleton Unit (ZMod 2)) ea3121BinaryCode.codeSubspace 2 := by
  rw [ea3121BinaryCode]
  refine detectsAliceErrorsUpTo_ofIsotropicSubmodule _ _ _ ea3121_isotropic fun a b horth hnotL ↦ ?_
  by_contra hlt
  push Not at hlt
  rcases (by omega : pauliWeight a b = 0 ∨ pauliWeight a b = 1) with hw0 | hw1
  · obtain ⟨rfl, rfl⟩ := (pauliWeight_eq_zero_iff a b).mp hw0
    have h0 : (Sum.elim (0 : Fin 3 → ZMod 2) (0 : Fin 1 → ZMod 2),
        Sum.elim (0 : Fin 3 → ZMod 2) (0 : Fin 1 → ZMod 2)) = 0 := by
      ext i <;> cases i <;> simp
    exact hnotL (h0 ▸ ea3121Submodule.zero_mem)
  · have hb0 : Matrix.quditSymplecticTrace 2 ea3121Gen0.1 (Sum.elim b 0) -
        Matrix.quditSymplecticTrace 2 (Sum.elim a 0) ea3121Gen0.2 = 0 :=
      (mem_symplecticOrthogonal_iff 2 ea3121Submodule _).mp horth ea3121Gen0
        (Submodule.subset_span (by simp))
    have ha0 : Matrix.quditSymplecticTrace 2 ea3121Gen1.1 (Sum.elim b 0) -
        Matrix.quditSymplecticTrace 2 (Sum.elim a 0) ea3121Gen1.2 = 0 :=
      (mem_symplecticOrthogonal_iff 2 ea3121Submodule _).mp horth ea3121Gen1
        (Submodule.subset_span (by simp))
    simp only [zmod_symplecticTrace_eq, ea3121Gen0, ea3121Gen1, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one] at hb0 ha0
    refine not_pauliWeight_eq_one_of_zero hw1 fun j hzero ↦ ?_
    fin_cases j
    · exact ⟨by simpa [(hzero 1 (by decide)).1, (hzero 2 (by decide)).1] using ha0,
        by simpa [(hzero 1 (by decide)).2, (hzero 2 (by decide)).2] using hb0⟩
    · exact ⟨by simpa [(hzero 0 (by decide)).1, (hzero 2 (by decide)).1] using ha0,
        by simpa [(hzero 0 (by decide)).2, (hzero 2 (by decide)).2] using hb0⟩
    · exact ⟨by simpa [(hzero 0 (by decide)).1, (hzero 1 (by decide)).1] using ha0,
        by simpa [(hzero 0 (by decide)).2, (hzero 1 (by decide)).2] using hb0⟩

/-- The binary `[[3, 1, 2; 1]]_2` witness does not detect all weight-`< 3` Alice Pauli errors. -/
theorem not_detectsAliceErrorsUpTo_ea3121BinaryCode :
    ¬ DetectsAliceErrorsUpTo (Module.Basis.singleton Unit (ZMod 2))
      (Module.Basis.singleton Unit (ZMod 2)) ea3121BinaryCode.codeSubspace 3 := by
  rw [ea3121BinaryCode, detectsAliceErrorsUpTo_ofIsotropicSubmodule_iff]
  push Not
  refine ⟨![1, 0, 1], 0, ?_, ?_, ?_⟩
  · refine mem_symplecticOrthogonal_span _ _ fun u hu ↦ ?_
    rw [zmod_symplecticTrace_eq, zmod_symplecticTrace_eq]
    rcases hu with rfl | rfl | rfl <;> decide
  · intro hmem
    rw [ea3121Submodule, Submodule.mem_span_triple] at hmem
    obtain ⟨c₀, c₁, c₂, hcomb⟩ := hmem
    have hb0 := congrArg (fun v ↦ v.2 (Sum.inl 0)) hcomb
    have hb1 := congrArg (fun v ↦ v.2 (Sum.inl 1)) hcomb
    have ha3 := congrArg (fun v ↦ v.1 (Sum.inr 0)) hcomb
    have ha0 := congrArg (fun v ↦ v.1 (Sum.inl 0)) hcomb
    simp only [ea3121Gen0, ea3121Gen1, ea3121Gen2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at hb0 hb1 ha3 ha0
    have hc1 : c₁ = 0 := hb0
    have hc2 : c₂ = 0 := by simpa [hc1] using hb1
    have hc0 : c₀ = 0 := by simpa [hc2] using ha3
    simp [hc0, hc2] at ha0
  · rw [pauliWeight_def]; decide

private def ea4220TernaryGen0 : ((Fin 4 ⊕ Fin 0) → ZMod 3) × ((Fin 4 ⊕ Fin 0) → ZMod 3) :=
  (Sum.elim ![1, 1, 1, 1] 0, 0)

private def ea4220TernaryGen1 : ((Fin 4 ⊕ Fin 0) → ZMod 3) × ((Fin 4 ⊕ Fin 0) → ZMod 3) :=
  (0, Sum.elim ![1, 1, 2, 2] 0)

private def ea4220TernarySubmodule :
    Submodule (ZMod 3) (((Fin 4 ⊕ Fin 0) → ZMod 3) × ((Fin 4 ⊕ Fin 0) → ZMod 3)) :=
  Submodule.span (ZMod 3) {ea4220TernaryGen0, ea4220TernaryGen1}

private lemma ea4220Ternary_isotropic :
    ea4220TernarySubmodule ≤ symplecticOrthogonal 3 ea4220TernarySubmodule := by
  rw [ea4220TernarySubmodule, Submodule.span_le]
  intro v hv
  refine mem_symplecticOrthogonal_span _ v fun u hu ↦ ?_
  rw [zmod_symplecticTrace_eq, zmod_symplecticTrace_eq]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Concrete ternary `[[4, 2, 2; 0]]_3` quantum MDS stabilizer code witness constructed via
`ofIsotropicSubmodule`. -/
noncomputable def ea4220TernaryCode :
    EAStabilizerCode (Module.Basis.singleton Unit (ZMod 3))
      (Module.Basis.singleton Unit (ZMod 3)) 4 0 :=
  ofIsotropicSubmodule (Module.Basis.singleton Unit (ZMod 3))
    (Module.Basis.singleton Unit (ZMod 3)) (isTraceDualBasis_singleton 3) ea4220Ternary_isotropic

private lemma ea4220Ternary_finrank : Module.finrank (ZMod 3) ea4220TernarySubmodule = 2 := by
  let gens : Fin 2 → (((Fin 4 ⊕ Fin 0) → ZMod 3) × ((Fin 4 ⊕ Fin 0) → ZMod 3)) :=
    ![ea4220TernaryGen0, ea4220TernaryGen1]
  have hli : LinearIndependent (ZMod 3) gens := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v ↦ v.1 (Sum.inl 0)) hc
    have h1 := congrArg (fun v ↦ v.2 (Sum.inl 0)) hc
    simp only [Fin.sum_univ_two, gens, Matrix.cons_val_zero, Matrix.cons_val_one,
      ea4220TernaryGen0, ea4220TernaryGen1] at h0 h1
    fin_cases i <;> simp_all
  have hspan : ea4220TernarySubmodule = Submodule.span (ZMod 3) (Set.range gens) := by
    rw [ea4220TernarySubmodule]
    congr 1; ext x
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [gens]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- The ternary `[[4, 2, 2; 0]]_3` witness has code-subspace dimension `9` (`3 ^ 2`). -/
theorem finrank_codeSubspace_ea4220TernaryCode :
    Module.finrank ℂ ea4220TernaryCode.codeSubspace = 9 := by
  rw [ea4220TernaryCode, finrank_codeSubspace_ofIsotropicSubmodule, Fintype.card_unit, one_mul,
    ea4220Ternary_finrank]
  norm_num

/-- The ternary `[[4, 2, 2; 0]]_3` witness detects all weight-`< 2` Alice Pauli errors. -/
theorem detectsAliceErrorsUpTo_ea4220TernaryCode :
    DetectsAliceErrorsUpTo (Module.Basis.singleton Unit (ZMod 3))
      (Module.Basis.singleton Unit (ZMod 3)) ea4220TernaryCode.codeSubspace 2 := by
  rw [ea4220TernaryCode]
  refine detectsAliceErrorsUpTo_ofIsotropicSubmodule _ _ _ ea4220Ternary_isotropic
    fun a b horth hnotL ↦ ?_
  by_contra hlt
  push Not at hlt
  rcases (by omega : pauliWeight a b = 0 ∨ pauliWeight a b = 1) with hw0 | hw1
  · obtain ⟨rfl, rfl⟩ := (pauliWeight_eq_zero_iff a b).mp hw0
    have h0 : (Sum.elim (0 : Fin 4 → ZMod 3) (0 : Fin 0 → ZMod 3),
        Sum.elim (0 : Fin 4 → ZMod 3) (0 : Fin 0 → ZMod 3)) = 0 := by
      ext i <;> cases i with | inl j => simp | inr j => exact Fin.elim0 j
    exact hnotL (h0 ▸ ea4220TernarySubmodule.zero_mem)
  · have hb0 : Matrix.quditSymplecticTrace 3 ea4220TernaryGen0.1 (Sum.elim b 0) -
        Matrix.quditSymplecticTrace 3 (Sum.elim a 0) ea4220TernaryGen0.2 = 0 :=
      (mem_symplecticOrthogonal_iff 3 ea4220TernarySubmodule _).mp horth ea4220TernaryGen0
        (Submodule.subset_span (by simp))
    have ha0 : Matrix.quditSymplecticTrace 3 ea4220TernaryGen1.1 (Sum.elim b 0) -
        Matrix.quditSymplecticTrace 3 (Sum.elim a 0) ea4220TernaryGen1.2 = 0 :=
      (mem_symplecticOrthogonal_iff 3 ea4220TernarySubmodule _).mp horth ea4220TernaryGen1
        (Submodule.subset_span (by simp))
    simp only [zmod_symplecticTrace_eq, ea4220TernaryGen0, ea4220TernaryGen1,
      Fintype.sum_sum_type, Fin.sum_univ_four] at hb0 ha0
    refine not_pauliWeight_eq_one_of_zero hw1 fun j hzero ↦ ?_
    have h2ne : (2 : ZMod 3) ≠ 0 := by decide
    fin_cases j
    · exact ⟨by simpa [(hzero 1 (by decide)).1, (hzero 2 (by decide)).1,
          (hzero 3 (by decide)).1] using ha0,
        by simpa [(hzero 1 (by decide)).2, (hzero 2 (by decide)).2,
          (hzero 3 (by decide)).2] using hb0⟩
    · exact ⟨by simpa [(hzero 0 (by decide)).1, (hzero 2 (by decide)).1,
          (hzero 3 (by decide)).1] using ha0,
        by simpa [(hzero 0 (by decide)).2, (hzero 2 (by decide)).2,
          (hzero 3 (by decide)).2] using hb0⟩
    · exact ⟨(mul_eq_zero.mp (by simpa [(hzero 0 (by decide)).1, (hzero 1 (by decide)).1,
          (hzero 3 (by decide)).1] using ha0)).resolve_right h2ne,
        by simpa [(hzero 0 (by decide)).2, (hzero 1 (by decide)).2,
          (hzero 3 (by decide)).2] using hb0⟩
    · exact ⟨(mul_eq_zero.mp (by simpa [(hzero 0 (by decide)).1, (hzero 1 (by decide)).1,
          (hzero 2 (by decide)).1] using ha0)).resolve_right h2ne,
        by simpa [(hzero 0 (by decide)).2, (hzero 1 (by decide)).2,
          (hzero 2 (by decide)).2] using hb0⟩

/-- The ternary `[[4, 2, 2; 0]]_3` witness does not detect all weight-`< 3` Alice Pauli errors. -/
theorem not_detectsAliceErrorsUpTo_ea4220TernaryCode :
    ¬ DetectsAliceErrorsUpTo (Module.Basis.singleton Unit (ZMod 3))
      (Module.Basis.singleton Unit (ZMod 3)) ea4220TernaryCode.codeSubspace 3 := by
  rw [ea4220TernaryCode, detectsAliceErrorsUpTo_ofIsotropicSubmodule_iff]
  push Not
  refine ⟨![1, 2, 0, 0], 0, ?_, ?_, ?_⟩
  · refine mem_symplecticOrthogonal_span _ _ fun u hu ↦ ?_
    rw [zmod_symplecticTrace_eq, zmod_symplecticTrace_eq]
    rcases hu with rfl | rfl <;> decide
  · intro hmem
    rw [ea4220TernarySubmodule, Submodule.mem_span_pair] at hmem
    obtain ⟨c₀, c₁, hcomb⟩ := hmem
    have hb0 := congrArg (fun v ↦ v.2 (Sum.inl 0)) hcomb
    have ha0 := congrArg (fun v ↦ v.1 (Sum.inl 0)) hcomb
    have ha2 := congrArg (fun v ↦ v.1 (Sum.inl 2)) hcomb
    have hc1 : c₁ = 0 := by simpa [ea4220TernaryGen0, ea4220TernaryGen1] using hb0
    have hc0 : c₀ = 0 := by simpa [ea4220TernaryGen0, ea4220TernaryGen1] using ha2
    simp [ea4220TernaryGen0, ea4220TernaryGen1, hc0] at ha0
  · rw [pauliWeight_def]; decide

end Witnesses

end QuantumCoding
