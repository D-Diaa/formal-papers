/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# General-Rank Yangians and Quasi-Split Type AIII Twisted Yangians

This module constructs the RTT presentation of the Yangian $Y(\mathfrak{gl}_N)$ and the
extended and unitary twisted Yangians $\mathscr{X}_N$ and $\mathscr{Y}_N$ of quasi-split
type AIII over an arbitrary commutative ring $R$, together with their universal mapping
properties, transpose anti-automorphisms, canonical homomorphisms
$Y(\mathfrak{gl}_m) \to \mathscr{X}_N$ ($2m \le N$), and evaluation/counit witnesses.

## Main declarations

* `ReflectionEquation.GlGen`, `ReflectionEquation.glCoeffOf`,
  `ReflectionEquation.glFreeCoeff`, `ReflectionEquation.GlRel`,
  `ReflectionEquation.YangianGl`:
  RTT presentation of $Y(\mathfrak{gl}_N)$ over any commutative ring $R$, with generators
  `tGen`, coefficients `tCoeff`, generating series `tSeries`, generating matrix `tMatrix`,
  universal property `liftGl`, extensionality `gl_hom_ext`, induction `gl_induction`,
  counit `counitGl`, and evaluation matrix representations `evalMatGl`.
* `ReflectionEquation.revIdx`, `ReflectionEquation.TwistedGen`,
  `ReflectionEquation.extCoeffOf`, `ReflectionEquation.extFreeCoeff`,
  `ReflectionEquation.quaternaryLhs`, `ReflectionEquation.quaternaryRhs`,
  `ReflectionEquation.ExtQuaternaryRel`, `ReflectionEquation.ExtendedTwistedYangian`:
  the extended twisted Yangian $\mathscr{X}_N$ of quasi-split type AIII, with generators
  `sGen`, coefficients `sCoeff`, generating series `sSeries`, generating matrix `sMatrix`,
  universal property `liftExt`, extensionality `ext_hom_ext`, induction `ext_induction`,
  transpose anti-automorphism `transposeAntiAut`, and truncation homomorphism `ofYangianGl`
  for $2m \le N$.
* `ReflectionEquation.unitarySum`, `ReflectionEquation.TwistedRel`,
  `ReflectionEquation.TwistedYangianAIII`:
  the twisted Yangian $\mathscr{Y}_N$ of quasi-split type AIII with unitary relation
  $\sum_a s_{ia'}(u) s_{aj}(-u) = \delta_{ij'}$, generators `yGen`, coefficients `yCoeff`,
  generating series `ySeries`, generating matrix `yMatrix`, universal property
  `liftTwisted`, extensionality `twisted_hom_ext`, induction `twisted_induction`,
  surjective quotient map `toTwistedYangian`, and transpose anti-automorphism
  `transposeAntiAutTwisted`.
* `ReflectionEquation.counitExt`, `ReflectionEquation.counitTwisted`,
  `ReflectionEquation.evalDiagTwisted`, `ReflectionEquation.nontrivial_yangianGl`,
  `ReflectionEquation.nontrivial_extendedTwistedYangian`,
  `ReflectionEquation.nontrivial_twistedYangianAIII`,
  `ReflectionEquation.tGen_not_commute_gl2`, `ReflectionEquation.yGen_diag_ne_zero`,
  `ReflectionEquation.sGen_diag_ne_zero`:
  positive and negative witnesses verifying nontriviality, generator non-vanishing, and
  noncommutativity.
-/

@[expose] public section

namespace ReflectionEquation

/-! ### Section 1: General-Rank RTT Yangian $Y(\mathfrak{gl}_N)$ -/

section YangianGl


/-- Generator index `(i, j, r)` for $Y(\mathfrak{gl}_N)$, representing $t_{ij}^{(r+1)}$. -/
structure GlGen (N : ℕ) where
  /-- Row index in `Fin N`. -/
  row : Fin N
  /-- Column index in `Fin N`. -/
  col : Fin N
  /-- Zero-based degree index (`deg = r` represents $t_{ij}^{(r+1)}$). -/
  deg : ℕ
  deriving DecidableEq

/-- Coefficient sequence associated to `f : Fin N → Fin N → ℕ → A`:
`0 ↦ δ_{ij}` and `r + 1 ↦ f i j r`. -/
def glCoeffOf {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A) (i j : Fin N) : ℕ → A
  | 0 => if i = j then 1 else 0
  | r + 1 => f i j r

/-- Definitional expansion of `ReflectionEquation.glCoeffOf`. -/
theorem glCoeffOf_def {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A) (i j : Fin N) :
    glCoeffOf f i j = fun n ↦ match n with
      | 0 => if i = j then 1 else 0
      | r + 1 => f i j r := rfl

@[simp, grind =]
theorem glCoeffOf_zero {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A) (i j : Fin N) :
    glCoeffOf f i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem glCoeffOf_succ {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A)
    (i j : Fin N) (r : ℕ) : glCoeffOf f i j (r + 1) = f i j r := rfl

/-- Free-algebra series coefficient $t_{ij}^{(n)}$ in `FreeAlgebra R (GlGen N)`. -/
def glFreeCoeff (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) :
    ℕ → FreeAlgebra R (GlGen N) :=
  glCoeffOf (fun a b r ↦ FreeAlgebra.ι R ⟨a, b, r⟩) i j

/-- Definitional expansion of `ReflectionEquation.glFreeCoeff`. -/
theorem glFreeCoeff_def (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) :
    glFreeCoeff R i j = glCoeffOf (fun a b r ↦ FreeAlgebra.ι R ⟨a, b, r⟩) i j := rfl

@[simp, grind =]
theorem glFreeCoeff_zero (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) :
    glFreeCoeff R i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem glFreeCoeff_succ (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    glFreeCoeff R i j (r + 1) = FreeAlgebra.ι R ⟨i, j, r⟩ := rfl

private theorem map_glFreeCoeff {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (i j : Fin N) (n : ℕ) :
    FreeAlgebra.lift R (fun g : GlGen N ↦ f g.row g.col g.deg) (glFreeCoeff R i j n) =
      glCoeffOf f i j n := by
  cases n with
  | zero => by_cases h : i = j <;> simp [h]
  | succ r => simp

/-- Defining RTT relation of $Y(\mathfrak{gl}_N)$ encoding the coefficient of $u^{-r} v^{-s}$ in
$(u - v)[t_{ij}(u), t_{kl}(v)] = t_{kj}(u) t_{il}(v) - t_{kj}(v) t_{il}(u)$. -/
inductive GlRel (R : Type*) [CommRing R] (N : ℕ) :
    FreeAlgebra R (GlGen N) → FreeAlgebra R (GlGen N) → Prop where
  | rtt (i j k l : Fin N) (r s : ℕ) :
      GlRel R N
        ((glFreeCoeff R i j (r + 1) * glFreeCoeff R k l s -
            glFreeCoeff R k l s * glFreeCoeff R i j (r + 1)) -
          (glFreeCoeff R i j r * glFreeCoeff R k l (s + 1) -
            glFreeCoeff R k l (s + 1) * glFreeCoeff R i j r))
        (glFreeCoeff R k j r * glFreeCoeff R i l s -
          glFreeCoeff R k j s * glFreeCoeff R i l r)

/-- The RTT Yangian $Y(\mathfrak{gl}_N)$ over a commutative ring `R`. -/
abbrev YangianGl (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  RingQuot (GlRel R N)

/-- Canonical generator $t_{ij}^{(r+1)}$ of `YangianGl R N`. -/
def tGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) : YangianGl R N :=
  RingQuot.mkAlgHom R (GlRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩)

/-- Definitional expansion of `ReflectionEquation.tGen`. -/
theorem tGen_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    tGen (R := R) i j r = RingQuot.mkAlgHom R (GlRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩) := rfl

/-- Generating-series coefficient $t_{ij}^{(n)}$ in `YangianGl R N`. -/
def tCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) : ℕ → YangianGl R N :=
  glCoeffOf (tGen (R := R)) i j

/-- Definitional expansion of `ReflectionEquation.tCoeff`. -/
theorem tCoeff_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    tCoeff (R := R) i j = glCoeffOf (tGen (R := R)) i j := rfl

@[simp, grind =]
theorem tCoeff_zero {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    tCoeff (R := R) i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem tCoeff_succ {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    tCoeff (R := R) i j (r + 1) = tGen i j r := rfl

private theorem mkAlgHom_glFreeCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (n : ℕ) :
    RingQuot.mkAlgHom R (GlRel R N) (glFreeCoeff R i j n) = tCoeff (R := R) i j n := by
  cases n with
  | zero => by_cases h : i = j <;> simp [h]
  | succ r => rfl

/-- The defining RTT relation in `YangianGl R N`. -/
theorem tCoeff_rtt {R : Type*} [CommRing R] {N : ℕ} (i j k l : Fin N) (r s : ℕ) :
    ((tCoeff (R := R) i j (r + 1) * tCoeff k l s -
        tCoeff k l s * tCoeff i j (r + 1)) -
      (tCoeff i j r * tCoeff k l (s + 1) -
        tCoeff k l (s + 1) * tCoeff i j r)) =
      tCoeff k j r * tCoeff i l s - tCoeff k j s * tCoeff i l r := by
  have h := RingQuot.mkAlgHom_rel R (GlRel.rtt (R := R) i j k l r s)
  simpa only [map_sub, map_mul, mkAlgHom_glFreeCoeff] using h

/-- Formal generating series $t_{ij}(u) = \delta_{ij} + \sum_{r \ge 1} t_{ij}^{(r)} u^{-r}$. -/
def tSeries {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) : PowerSeries (YangianGl R N) :=
  PowerSeries.mk fun n ↦ tCoeff i j n

/-- Definitional expansion of `ReflectionEquation.tSeries`. -/
theorem tSeries_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    tSeries (R := R) i j = PowerSeries.mk fun n ↦ tCoeff i j n := rfl

@[simp, grind =]
theorem coeff_tSeries {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (n : ℕ) :
    PowerSeries.coeff n (tSeries (R := R) i j) = tCoeff i j n := PowerSeries.coeff_mk n _

/-- Generating $N \times N$ matrix $T(u) = (t_{ij}(u))$ of `YangianGl R N`. -/
def tMatrix (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin N) (Fin N) (PowerSeries (YangianGl R N)) :=
  Matrix.of fun i j ↦ tSeries i j

/-- Definitional expansion of `ReflectionEquation.tMatrix`. -/
theorem tMatrix_def (R : Type*) [CommRing R] (N : ℕ) :
    tMatrix R N = Matrix.of fun i j ↦ tSeries i j := rfl

@[simp, grind =]
theorem tMatrix_apply (R : Type*) [CommRing R] (N : ℕ) (i j : Fin N) :
    tMatrix R N i j = tSeries i j := rfl

/-- Universal mapping property of `YangianGl R N`. -/
def liftGl {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ} (f : Fin N → Fin N →
    ℕ → A)
    (hf : ∀ (i j k l : Fin N) (r s : ℕ),
      ((glCoeffOf f i j (r + 1) * glCoeffOf f k l s -
          glCoeffOf f k l s * glCoeffOf f i j (r + 1)) -
        (glCoeffOf f i j r * glCoeffOf f k l (s + 1) -
          glCoeffOf f k l (s + 1) * glCoeffOf f i j r)) =
        glCoeffOf f k j r * glCoeffOf f i l s - glCoeffOf f k j s * glCoeffOf f i l r) :
    YangianGl R N →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : GlGen N ↦ f g.row g.col g.deg), by
      intro x y hxy
      cases hxy with
      | rtt i j k l r s =>
        simp only [map_sub, map_mul, map_glFreeCoeff]
        exact hf i j k l r s⟩

@[simp, grind =]
theorem liftGl_tGen {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (hf) (i j : Fin N) (r : ℕ) :
    liftGl (R := R) f hf (tGen i j r) = f i j r := by
  change RingQuot.liftAlgHom R _
    (RingQuot.mkAlgHom R (GlRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩)) = f i j r
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp, grind =]
theorem liftGl_tCoeff {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (hf) (i j : Fin N) (n : ℕ) :
    liftGl (R := R) f hf (tCoeff i j n) = glCoeffOf f i j n := by
  cases n with
  | zero => by_cases h : i = j <;> simp [h]
  | succ r => exact liftGl_tGen f hf i j r

/-- Extensionality for `R`-algebra homomorphisms out of `YangianGl R N`. -/
@[ext]
theorem gl_hom_ext {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    {φ ψ : YangianGl R N →ₐ[R] A}
    (h : ∀ (i j : Fin N) (r : ℕ), φ (tGen i j r) = ψ (tGen i j r)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j, r⟩
  exact h i j r

/-- Structural induction principle for `YangianGl R N`. -/
theorem gl_induction {R : Type*} [CommRing R] {N : ℕ} {P : YangianGl R N → Prop}
    (algebraMap : ∀ r : R, P (algebraMap R (YangianGl R N) r))
    (tGen : ∀ (i j : Fin N) (r : ℕ), P (tGen i j r))
    (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b))
    (x : YangianGl R N) : P x := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (GlRel R N) x
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using algebraMap r
  | grade1 g => exact tGen g.row g.col g.deg
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | mul a b ha hb => simpa only [map_mul] using mul _ _ ha hb

private theorem matrix_single_mul_single {R : Type*} [CommRing R] {N : ℕ} (i j k l : Fin N) :
    Matrix.single i j (1 : R) * Matrix.single k l (1 : R) =
      if j = k then Matrix.single i l (1 : R) else 0 := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single j]
    · by_cases hip : i = p <;> by_cases hlq : l = q <;> simp [hip, hlq]
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbj : b = j
    · subst hbj; simp [Ne.symm hjk]
    · simp [Ne.symm hbj]

/-- Evaluation matrix representation `YangianGl R N →ₐ[R] Matrix (Fin N) (Fin N) R` at
parameter `a : R`, sending $t_{ij}^{(r+1)} \mapsto a^r E_{ij}$. -/
def evalMatGl {R : Type*} [CommRing R] (N : ℕ) (a : R) : YangianGl R N →ₐ[R] Matrix (Fin N)
    (Fin N) R :=
  liftGl (fun i j r ↦ a ^ r • Matrix.single i j (1 : R)) (fun i j k l r s ↦ by
    cases r with
    | zero =>
      cases s with
      | zero =>
        by_cases hij : i = j <;> by_cases hkl : k = l <;>
          by_cases hkj : k = j <;> by_cases hil : i = l <;> simp [hij, hkl, hkj, hil]
      | succ m =>
        simp only [glCoeffOf_succ, glCoeffOf_zero, pow_zero, one_smul]
        have hcomm : (if i = j then (1 : Matrix (Fin N) (Fin N) R) else 0) *
            (a ^ (m + 1) • Matrix.single k l (1 : R)) -
            (a ^ (m + 1) • Matrix.single k l (1 : R)) *
            (if i = j then (1 : Matrix (Fin N) (Fin N) R) else 0) = 0 := by
          split_ifs <;> simp
        rw [hcomm, sub_zero, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          matrix_single_mul_single, matrix_single_mul_single]
        by_cases hjk : j = k <;> by_cases hil : i = l
        · subst hjk hil; simp
        · subst hjk; simp [hil, Ne.symm hil]
        · subst hil; simp [hjk, Ne.symm hjk]
        · simp [hjk, hil, Ne.symm hjk, Ne.symm hil]
    | succ n =>
      cases s with
      | zero =>
        simp only [glCoeffOf_succ, glCoeffOf_zero, pow_zero, one_smul]
        have hcomm : (a ^ (n + 1) • Matrix.single i j (1 : R)) *
            (if k = l then (1 : Matrix (Fin N) (Fin N) R) else 0) -
            (if k = l then (1 : Matrix (Fin N) (Fin N) R) else 0) *
            (a ^ (n + 1) • Matrix.single i j (1 : R)) = 0 := by
          split_ifs <;> simp
        rw [hcomm, zero_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          matrix_single_mul_single, matrix_single_mul_single]
        by_cases hjk : j = k <;> by_cases hil : i = l
        · subst hjk hil; simp
        · subst hjk; simp [hil, Ne.symm hil]
        · subst hil; simp [hjk, Ne.symm hjk]
        · simp [hjk, hil, Ne.symm hjk, Ne.symm hil]
      | succ m =>
        simp only [glCoeffOf_succ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_smul, ← pow_add]
        rw [show n + 1 + m = n + (m + 1) by omega, show n + m = m + n by omega]
        abel_nf)

@[simp, grind =]
theorem evalMatGl_tGen {R : Type*} [CommRing R] {N : ℕ} (a : R) (i j : Fin N) (r : ℕ) :
    evalMatGl N a (tGen i j r) = a ^ r • Matrix.single i j (1 : R) :=
  liftGl_tGen _ _ i j r

/-- Counit homomorphism `YangianGl R N →ₐ[R] R` sending $t_{ij}^{(r+1)} \mapsto 0$. -/
def counitGl (R : Type*) [CommRing R] (N : ℕ) : YangianGl R N →ₐ[R] R :=
  liftGl (fun _ _ _ ↦ (0 : R)) (fun i j k l r s ↦ by
    cases r <;> cases s <;> simp only [glCoeffOf_zero, glCoeffOf_succ] <;>
      first | (split_ifs <;> ring) | ring)

@[simp, grind =]
theorem counitGl_tGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ)
    : counitGl R N (tGen i j r) = 0 :=
  liftGl_tGen _ _ i j r

end YangianGl

/-! ### Section 2: Extended Twisted Yangian $\mathscr{X}_N$ of Quasi-Split Type AIII -/

section ExtendedTwistedYangian


/-- Order-reversing involution `i' = N - 1 - i` on `Fin N`. -/
def revIdx {N : ℕ} (i : Fin N) : Fin N := Fin.rev i

/-- Definitional expansion of `ReflectionEquation.revIdx`. -/
theorem revIdx_def {N : ℕ} (i : Fin N) : revIdx i = Fin.rev i := rfl

@[simp, grind =]
theorem revIdx_revIdx {N : ℕ} (i : Fin N) : revIdx (revIdx i) = i := Fin.rev_rev i

/-- `revIdx` is an involution on `Fin N`. -/
theorem revIdx_involutive (N : ℕ) : Function.Involutive (revIdx (N := N)) := revIdx_revIdx

/-- Injectivity of `revIdx`. -/
theorem revIdx_inj {N : ℕ} {i j : Fin N} : revIdx i = revIdx j ↔ i = j := Fin.rev_inj

/-- Equivalence `revIdx i = j ↔ i = revIdx j`. -/
theorem revIdx_eq_iff {N : ℕ} {i j : Fin N} : revIdx i = j ↔ i = revIdx j :=
  ⟨fun h ↦ h ▸ (revIdx_revIdx i).symm, fun h ↦ h ▸ revIdx_revIdx j⟩

/-- Generator index `(i, j, r)` for twisted Yangians of type AIII, representing
$s_{ij}^{(r+1)}$. -/
structure TwistedGen (N : ℕ) where
  /-- Row index in `Fin N`. -/
  row : Fin N
  /-- Column index in `Fin N`. -/
  col : Fin N
  /-- Zero-based degree index (`deg = r` represents $s_{ij}^{(r+1)}$). -/
  deg : ℕ
  deriving DecidableEq

/-- Integer-indexed coefficient sequence associated to `f : Fin N → Fin N → ℕ → A`:
`m < 0 ↦ 0`, `m = 0 ↦ δ_{ij}`, `m = r + 1 ↦ f i j r`. -/
def extCoeffOf {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A)
    (i j : Fin N) : ℤ → A
  | Int.ofNat 0 => if i = j then 1 else 0
  | Int.ofNat (r + 1) => f i j r
  | Int.negSucc _ => 0

/-- Definitional expansion of `ReflectionEquation.extCoeffOf`. -/
theorem extCoeffOf_def {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A)
    (i j : Fin N) :
    extCoeffOf f i j = fun m ↦ match m with
      | Int.ofNat 0 => if i = j then 1 else 0
      | Int.ofNat (r + 1) => f i j r
      | Int.negSucc _ => 0 := rfl

@[simp, grind =]
theorem extCoeffOf_zero {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A) (i j : Fin N) :
    extCoeffOf f i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem extCoeffOf_succ {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A)
    (i j : Fin N) (r : ℕ) : extCoeffOf f i j ((r : ℤ) + 1) = f i j r := rfl

@[simp, grind =]
theorem extCoeffOf_negSucc {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A)
    (i j : Fin N) (k : ℕ) : extCoeffOf f i j (Int.negSucc k) = 0 := rfl

/-- `extCoeffOf f i j m = 0` whenever `m < 0`. -/
theorem extCoeffOf_of_neg {A : Type*} [Ring A] {N : ℕ} (f : Fin N → Fin N → ℕ → A)
    (i j : Fin N) {m : ℤ} (hm : m < 0) : extCoeffOf f i j m = 0 := by
  cases m with
  | ofNat n => exact absurd hm (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc k => rfl

/-- Free-algebra series coefficient $s_{ij}^{(m)}$ in `FreeAlgebra R (TwistedGen N)`. -/
def extFreeCoeff (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) :
    ℤ → FreeAlgebra R (TwistedGen N) :=
  extCoeffOf (fun a b r ↦ FreeAlgebra.ι R ⟨a, b, r⟩) i j

/-- Definitional expansion of `ReflectionEquation.extFreeCoeff`. -/
theorem extFreeCoeff_def (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) :
    extFreeCoeff R i j = extCoeffOf (fun a b r ↦ FreeAlgebra.ι R ⟨a, b, r⟩) i j := rfl

@[simp, grind =]
theorem extFreeCoeff_zero (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) :
    extFreeCoeff R i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem extFreeCoeff_succ (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    extFreeCoeff R i j ((r : ℤ) + 1) = FreeAlgebra.ι R ⟨i, j, r⟩ := rfl

@[simp, grind =]
theorem extFreeCoeff_negSucc (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N) (k : ℕ) :
    extFreeCoeff R i j (Int.negSucc k) = 0 := rfl

/-- `extFreeCoeff R i j m = 0` whenever `m < 0`. -/
theorem extFreeCoeff_of_neg (R : Type*) [CommRing R] {N : ℕ} (i j : Fin N)
    {m : ℤ} (hm : m < 0) : extFreeCoeff R i j m = 0 := extCoeffOf_of_neg _ i j hm

private theorem map_extFreeCoeff {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (i j : Fin N) (m : ℤ) :
    FreeAlgebra.lift R (fun g : TwistedGen N ↦ f g.row g.col g.deg) (extFreeCoeff R i j m) =
      extCoeffOf f i j m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => by_cases h : i = j <;> simp [h]
    | succ r => simp
  | negSucc k => simp

/-- Left-hand side of the $u^{-r} v^{-s}$ coefficient in the quaternary reflection relation. -/
def quaternaryLhs {A : Type*} [Ring A] {N : ℕ} (c : Fin N → Fin N → ℤ → A)
    (i j k l : Fin N) (r s : ℤ) : A :=
  (c i j (r + 2) * c k l s - c k l s * c i j (r + 2)) -
    (c i j r * c k l (s + 2) - c k l (s + 2) * c i j r)

/-- Definitional expansion of `ReflectionEquation.quaternaryLhs`. -/
theorem quaternaryLhs_def {A : Type*} [Ring A] {N : ℕ} (c : Fin N → Fin N → ℤ → A)
    (i j k l : Fin N) (r s : ℤ) :
    quaternaryLhs c i j k l r s =
      (c i j (r + 2) * c k l s - c k l s * c i j (r + 2)) -
        (c i j r * c k l (s + 2) - c k l (s + 2) * c i j r) := rfl

/-- Right-hand side of the $u^{-r} v^{-s}$ coefficient in the quaternary reflection relation. -/
def quaternaryRhs {A : Type*} [Ring A] {N : ℕ} (c : Fin N → Fin N → ℤ → A)
    (i j k l : Fin N) (r s : ℤ) : A :=
  ((c k j (r + 1) * c i l s - c k j s * c i l (r + 1)) +
    (c k j r * c i l (s + 1) - c k j (s + 1) * c i l r)) +
  ((if k = revIdx j then
      ∑ a : Fin N, (c i (revIdx a) (r + 1) * c a l s - c i (revIdx a) r * c a l (s + 1))
    else 0) -
   (if i = revIdx l then
      ∑ a : Fin N, (c k (revIdx a) s * c a j (r + 1) - c k (revIdx a) (s + 1) * c a j r)
    else 0)) -
  (if i = revIdx j then
    ∑ a : Fin N, (c k (revIdx a) r * c a l s - c k (revIdx a) s * c a l r)
  else 0)

/-- Definitional expansion of `ReflectionEquation.quaternaryRhs`. -/
theorem quaternaryRhs_def {A : Type*} [Ring A] {N : ℕ} (c : Fin N → Fin N → ℤ → A)
    (i j k l : Fin N) (r s : ℤ) :
    quaternaryRhs c i j k l r s =
      ((c k j (r + 1) * c i l s - c k j s * c i l (r + 1)) +
        (c k j r * c i l (s + 1) - c k j (s + 1) * c i l r)) +
      ((if k = revIdx j then
          ∑ a : Fin N, (c i (revIdx a) (r + 1) * c a l s - c i (revIdx a) r * c a l (s + 1))
        else 0) -
       (if i = revIdx l then
          ∑ a : Fin N, (c k (revIdx a) s * c a j (r + 1) - c k (revIdx a) (s + 1) * c a j r)
        else 0)) -
      (if i = revIdx j then
        ∑ a : Fin N, (c k (revIdx a) r * c a l s - c k (revIdx a) s * c a l r)
      else 0) := rfl

private theorem map_quaternaryLhs {R : Type*} [CommRing R] {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    {N : ℕ} (φ : A →ₐ[R] B) (c : Fin N → Fin N → ℤ → A) (i j k l : Fin N) (r s : ℤ) :
    φ (quaternaryLhs c i j k l r s) =
      quaternaryLhs (fun a b m ↦ φ (c a b m)) i j k l r s := by
  simp only [quaternaryLhs_def, map_sub, map_mul]

private theorem map_quaternaryRhs {R : Type*} [CommRing R] {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    {N : ℕ} (φ : A →ₐ[R] B) (c : Fin N → Fin N → ℤ → A) (i j k l : Fin N) (r s : ℤ) :
    φ (quaternaryRhs c i j k l r s) =
      quaternaryRhs (fun a b m ↦ φ (c a b m)) i j k l r s := by
  simp only [quaternaryRhs_def, map_sub, map_add, map_mul, apply_ite φ, map_zero, map_sum]

/-- Defining quaternary reflection relation of $\mathscr{X}_N$ in
`FreeAlgebra R (TwistedGen N)` for all $r, s \in \mathbb{Z}$. -/
inductive ExtQuaternaryRel (R : Type*) [CommRing R] (N : ℕ) :
    FreeAlgebra R (TwistedGen N) → FreeAlgebra R (TwistedGen N) → Prop where
  | quaternary (i j k l : Fin N) (r s : ℤ) :
      ExtQuaternaryRel R N
        (quaternaryLhs (extFreeCoeff R) i j k l r s)
        (quaternaryRhs (extFreeCoeff R) i j k l r s)

/-- The extended twisted Yangian $\mathscr{X}_N$ of quasi-split type AIII over `R`. -/
abbrev ExtendedTwistedYangian (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  RingQuot (ExtQuaternaryRel R N)

/-- Canonical generator $s_{ij}^{(r+1)}$ of `ExtendedTwistedYangian R N`. -/
def sGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) : ExtendedTwistedYangian R N :=
  RingQuot.mkAlgHom R (ExtQuaternaryRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩)

/-- Definitional expansion of `ReflectionEquation.sGen`. -/
theorem sGen_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    sGen (R := R) i j r =
      RingQuot.mkAlgHom R (ExtQuaternaryRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩) := rfl

/-- Integer-indexed series coefficient $s_{ij}^{(m)}$ in `ExtendedTwistedYangian R N`. -/
def sCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) : ℤ → ExtendedTwistedYangian R N :=
  extCoeffOf (sGen (R := R)) i j

/-- Definitional expansion of `ReflectionEquation.sCoeff`. -/
theorem sCoeff_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    sCoeff (R := R) i j = extCoeffOf (sGen (R := R)) i j := rfl

@[simp, grind =]
theorem sCoeff_zero {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    sCoeff (R := R) i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem sCoeff_succ {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    sCoeff (R := R) i j ((r : ℤ) + 1) = sGen i j r := rfl

@[simp, grind =]
theorem sCoeff_negSucc {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (k : ℕ) :
    sCoeff (R := R) i j (Int.negSucc k) = 0 := rfl

/-- `sCoeff i j m = 0` whenever `m < 0`. -/
theorem sCoeff_neg {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) {m : ℤ} (hm : m < 0) :
    sCoeff (R := R) i j m = 0 := extCoeffOf_of_neg _ i j hm

private theorem mkAlgHom_extFreeCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (m : ℤ) :
    RingQuot.mkAlgHom R (ExtQuaternaryRel R N) (extFreeCoeff R i j m) =
      sCoeff (R := R) i j m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => by_cases h : i = j <;> simp [h]
    | succ r => rfl
  | negSucc k => simp

/-- The defining quaternary reflection relation in `ExtendedTwistedYangian R N`. -/
theorem sCoeff_quaternary {R : Type*} [CommRing R] {N : ℕ} (i j k l : Fin N) (r s : ℤ) :
    quaternaryLhs (sCoeff (R := R)) i j k l r s =
      quaternaryRhs (sCoeff (R := R)) i j k l r s := by
  have h := RingQuot.mkAlgHom_rel R (ExtQuaternaryRel.quaternary (R := R) i j k l r s)
  rw [map_quaternaryLhs, map_quaternaryRhs] at h
  simpa only [mkAlgHom_extFreeCoeff] using h

/-- Formal generating series $s_{ij}(u) = \delta_{ij} + \sum_{r \ge 1} s_{ij}^{(r)} u^{-r}$. -/
def sSeries {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N)
    : PowerSeries (ExtendedTwistedYangian R N) :=
  PowerSeries.mk fun n ↦ sCoeff i j (n : ℤ)

/-- Definitional expansion of `ReflectionEquation.sSeries`. -/
theorem sSeries_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    sSeries (R := R) i j = PowerSeries.mk fun n ↦ sCoeff i j (n : ℤ) := rfl

@[simp, grind =]
theorem coeff_sSeries {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (n : ℕ) :
    PowerSeries.coeff n (sSeries (R := R) i j) = sCoeff i j (n : ℤ) := PowerSeries.coeff_mk n _

/-- Generating $N \times N$ matrix $S(u) = (s_{ij}(u))$ of `ExtendedTwistedYangian R N`. -/
def sMatrix (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin N) (Fin N) (PowerSeries (ExtendedTwistedYangian R N)) :=
  Matrix.of fun i j ↦ sSeries i j

/-- Definitional expansion of `ReflectionEquation.sMatrix`. -/
theorem sMatrix_def (R : Type*) [CommRing R] (N : ℕ) :
    sMatrix R N = Matrix.of fun i j ↦ sSeries i j := rfl

@[simp, grind =]
theorem sMatrix_apply (R : Type*) [CommRing R] (N : ℕ) (i j : Fin N) :
    sMatrix R N i j = sSeries i j := rfl

/-- Universal mapping property of `ExtendedTwistedYangian R N`. -/
def liftExt {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ} (f : Fin N → Fin N →
    ℕ → A)
    (hf : ∀ (i j k l : Fin N) (r s : ℤ),
      quaternaryLhs (extCoeffOf f) i j k l r s = quaternaryRhs (extCoeffOf f) i j k l r s) :
    ExtendedTwistedYangian R N →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : TwistedGen N ↦ f g.row g.col g.deg), by
      intro x y hxy
      cases hxy with
      | quaternary i j k l r s =>
        rw [map_quaternaryLhs, map_quaternaryRhs]
        simpa only [map_extFreeCoeff] using hf i j k l r s⟩

@[simp, grind =]
theorem liftExt_sGen {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (hf) (i j : Fin N) (r : ℕ) :
    liftExt (R := R) f hf (sGen i j r) = f i j r := by
  change RingQuot.liftAlgHom R _
    (RingQuot.mkAlgHom R (ExtQuaternaryRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩)) = f i j r
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp, grind =]
theorem liftExt_sCoeff {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (hf) (i j : Fin N) (m : ℤ) :
    liftExt (R := R) f hf (sCoeff i j m) = extCoeffOf f i j m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => by_cases h : i = j <;> simp [h]
    | succ r => exact liftExt_sGen f hf i j r
  | negSucc k => simp

/-- Extensionality for `R`-algebra homomorphisms out of `ExtendedTwistedYangian R N`. -/
@[ext]
theorem ext_hom_ext {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    {φ ψ : ExtendedTwistedYangian R N →ₐ[R] A}
    (h : ∀ (i j : Fin N) (r : ℕ), φ (sGen i j r) = ψ (sGen i j r)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j, r⟩
  exact h i j r

/-- Structural induction principle for `ExtendedTwistedYangian R N`. -/
theorem ext_induction {R : Type*} [CommRing R] {N : ℕ} {P : ExtendedTwistedYangian R N → Prop}
    (algebraMap : ∀ r : R, P (algebraMap R (ExtendedTwistedYangian R N) r))
    (sGen : ∀ (i j : Fin N) (r : ℕ), P (sGen i j r))
    (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b))
    (x : ExtendedTwistedYangian R N) : P x := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (ExtQuaternaryRel R N) x
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using algebraMap r
  | grade1 g => exact sGen g.row g.col g.deg
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | mul a b ha hb => simpa only [map_mul] using mul _ _ ha hb

private theorem unop_sum {ι A : Type*} [AddCommMonoid A] (s : Finset ι) (f : ι → Aᵐᵒᵖ) :
    MulOpposite.unop (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.unop (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem extCoeffOf_op_transpose {A : Type*} [Ring A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (i j : Fin N) (m : ℤ) :
    extCoeffOf (fun a b r ↦ MulOpposite.op (f b a r)) i j m =
      MulOpposite.op (extCoeffOf f j i m) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => by_cases h : i = j <;> simp [h, eq_comm]
    | succ r => rfl
  | negSucc k => rfl

private theorem quaternary_op_transpose {A : Type*} [Ring A] {N : ℕ}
    (c : Fin N → Fin N → ℤ → A)
    (hc : ∀ (i j k l : Fin N) (r s : ℤ),
      quaternaryLhs c i j k l r s = quaternaryRhs c i j k l r s)
    (i j k l : Fin N) (r s : ℤ) :
    quaternaryLhs (fun a b m ↦ MulOpposite.op (c b a m)) i j k l r s =
      quaternaryRhs (fun a b m ↦ MulOpposite.op (c b a m)) i j k l r s := by
  apply MulOpposite.unop_injective
  have hreidx : ∀ (x y : Fin N) (u v : ℤ),
      (∑ a : Fin N, c y a v * c (revIdx a) x u) =
        ∑ a : Fin N, c y (revIdx a) v * c a x u := fun x y u v ↦ by
    refine Fintype.sum_equiv ⟨revIdx, revIdx, revIdx_revIdx, revIdx_revIdx⟩ _ _ ?_
    intro a; simp
  have h1 : MulOpposite.unop
      (quaternaryLhs (fun a b m ↦ MulOpposite.op (c b a m)) i j k l r s) =
      -(quaternaryLhs c j i l k r s) := by
    simp only [quaternaryLhs_def, MulOpposite.unop_sub, MulOpposite.unop_mul,
      MulOpposite.unop_op]
    abel
  have h2 : MulOpposite.unop
      (quaternaryRhs (fun a b m ↦ MulOpposite.op (c b a m)) i j k l r s) =
      -(quaternaryRhs c j i l k r s) := by
    simp only [quaternaryRhs_def, MulOpposite.unop_sub, MulOpposite.unop_add,
      unop_sum, MulOpposite.unop_mul, MulOpposite.unop_op,
      apply_ite MulOpposite.unop, MulOpposite.unop_zero, Finset.sum_sub_distrib, hreidx]
    have hkj : (k = revIdx j) ↔ (j = revIdx k) := by rw [eq_comm, revIdx_eq_iff, eq_comm]
    have hil : (i = revIdx l) ↔ (l = revIdx i) := by rw [eq_comm, revIdx_eq_iff, eq_comm]
    have hij : (i = revIdx j) ↔ (j = revIdx i) := by rw [eq_comm, revIdx_eq_iff, eq_comm]
    simp only [hkj, hil, hij]
    by_cases hij' : j = revIdx i <;> simp only [hij', ↓reduceIte] <;> abel
  rw [h1, h2, hc j i l k r s]

/-- Transpose anti-automorphism of `ExtendedTwistedYangian R N`, sending
$s_{ij}^{(r+1)} \mapsto s_{ji}^{(r+1)}$. -/
def transposeAntiAut (R : Type*) [CommRing R] (N : ℕ) :
    ExtendedTwistedYangian R N ≃ₐ[R] (ExtendedTwistedYangian R N)ᵐᵒᵖ :=
  let fwd : ExtendedTwistedYangian R N →ₐ[R] (ExtendedTwistedYangian R N)ᵐᵒᵖ :=
    liftExt (fun i j r ↦ MulOpposite.op (sGen j i r)) (fun i j k l r s ↦ by
      have h := quaternary_op_transpose (sCoeff (R := R) (N := N))
        (sCoeff_quaternary (R := R)) i j k l r s
      have heq : extCoeffOf (fun (a b : Fin N) (d : ℕ) ↦ MulOpposite.op (sGen (R := R) b a d)) =
          fun a b m ↦ MulOpposite.op (sCoeff (R := R) b a m) := by
        funext a b m; exact extCoeffOf_op_transpose (sGen (R := R)) a b m
      simpa only [heq] using h)
  let inv : (ExtendedTwistedYangian R N)ᵐᵒᵖ →ₐ[R] ExtendedTwistedYangian R N :=
    { toFun := fun x ↦ MulOpposite.unop (fwd (MulOpposite.unop x))
      map_one' := by simp only [MulOpposite.unop_one, map_one]
      map_mul' := fun x y ↦ by simp only [MulOpposite.unop_mul, map_mul]
      map_zero' := by simp only [MulOpposite.unop_zero, map_zero]
      map_add' := fun x y ↦ by simp only [MulOpposite.unop_add, map_add]
      commutes' := fun r ↦ by
        change MulOpposite.unop (fwd (algebraMap R _ r)) = algebraMap R _ r
        rw [AlgHom.commutes]; rfl }
  AlgEquiv.ofAlgHom fwd inv
    (by
      apply AlgHom.ext; intro x
      induction x using MulOpposite.rec' with
      | h a =>
        change fwd (MulOpposite.unop (fwd a)) = MulOpposite.op a
        induction a using ext_induction with
        | algebraMap r =>
          rw [AlgHom.commutes]
          change fwd (algebraMap R _ r) = MulOpposite.op (algebraMap R _ r)
          rw [AlgHom.commutes]; rfl
        | sGen i j r => simp [fwd]
        | add u v hu hv => simp only [map_add, MulOpposite.unop_add, MulOpposite.op_add, hu, hv]
        | mul u v hu hv => simp only [map_mul, MulOpposite.unop_mul, MulOpposite.op_mul, hu, hv])
    (by apply ext_hom_ext; intro i j r; simp [inv, fwd])

@[simp, grind =]
theorem transposeAntiAut_sGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    transposeAntiAut R N (sGen i j r) = MulOpposite.op (sGen j i r) :=
  liftExt_sGen _ _ i j r

@[simp, grind =]
theorem transposeAntiAut_sCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (m : ℤ) :
    transposeAntiAut R N (sCoeff i j m) = MulOpposite.op (sCoeff j i m) := by
  change liftExt _ _ (sCoeff i j m) = MulOpposite.op (sCoeff j i m)
  rw [liftExt_sCoeff, extCoeffOf_op_transpose]
  rfl

/-- Canonical truncation homomorphism `YangianGl R m →ₐ[R] ExtendedTwistedYangian R N` for
`2 * m ≤ N`, sending $t_{ij}^{(r+1)} \mapsto s_{ij}^{(r+1)}$ via the upper-left block
index inclusion. -/
def ofYangianGl {R : Type*} [CommRing R] {m N : ℕ} (hm : 2 * m ≤ N) :
    YangianGl R m →ₐ[R] ExtendedTwistedYangian R N :=
  let ι : Fin m → Fin N := Fin.castLE (by omega)
  liftGl (fun i j r ↦ sGen (ι i) (ι j) r) (by
    have hne : ∀ a b : Fin m, ι a ≠ revIdx (ι b) := fun a b h ↦ by
      have hval := congrArg Fin.val h
      simp only [ι, revIdx_def, Fin.val_castLE, Fin.val_rev] at hval
      omega
    have hcoeff : ∀ (a b : Fin m) (n : ℕ),
        glCoeffOf (fun x y d ↦ sGen (R := R) (ι x) (ι y) d) a b n =
          sCoeff (R := R) (ι a) (ι b) (n : ℤ) := fun a b n ↦ by
      cases n with
      | zero => simp only [glCoeffOf_zero, Nat.cast_zero, sCoeff_zero, ι, Fin.castLE_inj]
      | succ d => simp only [glCoeffOf_succ, Nat.cast_add, Nat.cast_one, sCoeff_succ]
    intro i j k l r s
    simp only [hcoeff]
    let D (p q : ℤ) : ExtendedTwistedYangian R N :=
      ((sCoeff (ι i) (ι j) (p + 1) * sCoeff (ι k) (ι l) q -
          sCoeff (ι k) (ι l) q * sCoeff (ι i) (ι j) (p + 1)) -
        (sCoeff (ι i) (ι j) p * sCoeff (ι k) (ι l) (q + 1) -
          sCoeff (ι k) (ι l) (q + 1) * sCoeff (ι i) (ι j) p)) -
      (sCoeff (ι k) (ι j) p * sCoeff (ι i) (ι l) q -
        sCoeff (ι k) (ι j) q * sCoeff (ι i) (ι l) p)
    have hstep : ∀ p q : ℤ, D (p + 1) q + D p (q + 1) = 0 := fun p q ↦ by
      have hq := sCoeff_quaternary (R := R) (ι i) (ι j) (ι k) (ι l) p q
      simp only [quaternaryLhs_def, quaternaryRhs_def, hne k j, hne i l, hne i j,
        ↓reduceIte, sub_zero, add_zero] at hq
      have habel : D (p + 1) q + D p (q + 1) =
          ((sCoeff (ι i) (ι j) (p + 2) * sCoeff (ι k) (ι l) q -
              sCoeff (ι k) (ι l) q * sCoeff (ι i) (ι j) (p + 2)) -
            (sCoeff (ι i) (ι j) p * sCoeff (ι k) (ι l) (q + 2) -
              sCoeff (ι k) (ι l) (q + 2) * sCoeff (ι i) (ι j) p)) -
          ((sCoeff (ι k) (ι j) (p + 1) * sCoeff (ι i) (ι l) q -
              sCoeff (ι k) (ι j) q * sCoeff (ι i) (ι l) (p + 1)) +
            (sCoeff (ι k) (ι j) p * sCoeff (ι i) (ι l) (q + 1) -
              sCoeff (ι k) (ι j) (q + 1) * sCoeff (ι i) (ι l) p)) := by
        dsimp only [D]
        rw [show p + 1 + 1 = p + 2 by omega, show q + 1 + 1 = q + 2 by omega]
        abel
      rw [habel]
      exact sub_eq_zero.mpr hq
    have hneg : ∀ p : ℤ, D p (-1) = 0 := fun p ↦ by
      dsimp only [D]
      rw [show (-1 : ℤ) + 1 = 0 by omega]
      simp only [show (-1 : ℤ) = Int.negSucc 0 from rfl, sCoeff_negSucc, sCoeff_zero,
        mul_zero, zero_mul, sub_zero, zero_sub]
      by_cases hkl : ι k = ι l <;> simp [hkl]
    have hall : ∀ (n : ℕ) (p : ℤ), D p (n : ℤ) = 0 := fun n ↦ by
      induction n with
      | zero =>
        intro p
        have hs := hstep p (-1)
        rw [hneg (p + 1), zero_add, show (-1 : ℤ) + 1 = 0 by omega] at hs
        exact hs
      | succ n ih =>
        intro p
        have hs := hstep p (n : ℤ)
        rw [ih (p + 1), zero_add] at hs
        simpa only [Nat.cast_add, Nat.cast_one] using hs
    have hfin := hall s (r : ℤ)
    dsimp only [D] at hfin
    simpa only [Nat.cast_add, Nat.cast_one] using sub_eq_zero.mp hfin)

@[simp, grind =]
theorem ofYangianGl_tGen {R : Type*} [CommRing R] {m N : ℕ} (hm : 2 * m ≤ N) (i j : Fin m) (r : ℕ) :
    ofYangianGl (R := R) hm (tGen i j r) =
      sGen (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) r :=
  liftGl_tGen _ _ i j r

@[simp, grind =]
theorem ofYangianGl_tCoeff {R : Type*} [CommRing R] {m N : ℕ} (hm : 2 * m ≤
    N) (i j : Fin m) (n : ℕ) :
    ofYangianGl (R := R) hm (tCoeff i j n) =
      sCoeff (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) (n : ℤ) := by
  cases n with
  | zero =>
    simp only [tCoeff_zero, Nat.cast_zero, sCoeff_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show Fin.castLE (by omega : m ≤ N) i ≠ Fin.castLE (by omega : m ≤ N) j from
        fun heq ↦ h (Fin.castLE_inj.mp heq)]
  | succ r =>
    simp only [tCoeff_succ, Nat.cast_add, Nat.cast_one, sCoeff_succ]
    exact ofYangianGl_tGen hm i j r

end ExtendedTwistedYangian

/-! ### Section 3: Twisted Yangian $\mathscr{Y}_N$ of Quasi-Split Type AIII -/

section TwistedYangianAIII


/-- Unitary relation sum $\sum_{p=0}^{r+1} (-1)^{r+1-p} \sum_a c_{ia'}^{(p)} c_{aj}^{(r+1-p)}$. -/
def unitarySum {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (c : Fin N → Fin N → ℤ → A) (i j : Fin N) (r : ℕ) : A :=
  ∑ p ∈ Finset.range (r + 2),
    (-1 : R) ^ (r + 1 - p) •
      ∑ a : Fin N, c i (revIdx a) (p : ℤ) * c a j ((r + 1 - p : ℕ) : ℤ)

/-- Definitional expansion of `ReflectionEquation.unitarySum`. -/
theorem unitarySum_def {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (c : Fin N → Fin N → ℤ → A) (i j : Fin N) (r : ℕ) :
    unitarySum (R := R) c i j r =
      ∑ p ∈ Finset.range (r + 2),
        (-1 : R) ^ (r + 1 - p) •
          ∑ a : Fin N, c i (revIdx a) (p : ℤ) * c a j ((r + 1 - p : ℕ) : ℤ) := rfl

private theorem map_unitarySum {R : Type*} [CommRing R] {A B : Type*} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B]
    {N : ℕ} (φ : A →ₐ[R] B) (c : Fin N → Fin N → ℤ → A) (i j : Fin N) (r : ℕ) :
    φ (unitarySum (R := R) c i j r) =
      unitarySum (R := R) (fun a b m ↦ φ (c a b m)) i j r := by
  simp only [unitarySum_def, map_sum, map_smul, map_mul]

/-- Defining relations of the twisted Yangian $\mathscr{Y}_N$ of quasi-split type AIII:
the quaternary reflection relation and the unitary relation. -/
inductive TwistedRel (R : Type*) [CommRing R] (N : ℕ) :
    FreeAlgebra R (TwistedGen N) → FreeAlgebra R (TwistedGen N) → Prop where
  | quaternary {x y : FreeAlgebra R (TwistedGen N)} (h : ExtQuaternaryRel R N x y) :
      TwistedRel R N x y
  | unitary (i j : Fin N) (r : ℕ) :
      TwistedRel R N (unitarySum (R := R) (extFreeCoeff R) i j r) 0

/-- The twisted Yangian $\mathscr{Y}_N$ of quasi-split type AIII over `R`. -/
abbrev TwistedYangianAIII (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  RingQuot (TwistedRel R N)

/-- Canonical generator $s_{ij}^{(r+1)}$ of `TwistedYangianAIII R N`. -/
def yGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) : TwistedYangianAIII R N :=
  RingQuot.mkAlgHom R (TwistedRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩)

/-- Definitional expansion of `ReflectionEquation.yGen`. -/
theorem yGen_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    yGen (R := R) i j r =
      RingQuot.mkAlgHom R (TwistedRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩) := rfl

/-- Integer-indexed series coefficient $s_{ij}^{(m)}$ in `TwistedYangianAIII R N`. -/
def yCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) : ℤ → TwistedYangianAIII R N :=
  extCoeffOf (yGen (R := R)) i j

/-- Definitional expansion of `ReflectionEquation.yCoeff`. -/
theorem yCoeff_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    yCoeff (R := R) i j = extCoeffOf (yGen (R := R)) i j := rfl

@[simp, grind =]
theorem yCoeff_zero {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    yCoeff (R := R) i j 0 = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem yCoeff_succ {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    yCoeff (R := R) i j ((r : ℤ) + 1) = yGen i j r := rfl

@[simp, grind =]
theorem yCoeff_negSucc {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (k : ℕ) :
    yCoeff (R := R) i j (Int.negSucc k) = 0 := rfl

/-- `yCoeff i j m = 0` whenever `m < 0`. -/
theorem yCoeff_neg {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) {m : ℤ} (hm : m < 0) :
    yCoeff (R := R) i j m = 0 := extCoeffOf_of_neg _ i j hm

private theorem mkAlgHom_twistedFreeCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (m : ℤ) :
    RingQuot.mkAlgHom R (TwistedRel R N) (extFreeCoeff R i j m) = yCoeff (R := R) i j m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => by_cases h : i = j <;> simp [h]
    | succ r => rfl
  | negSucc k => simp

/-- The quaternary reflection relation in `TwistedYangianAIII R N`. -/
theorem yCoeff_quaternary {R : Type*} [CommRing R] {N : ℕ} (i j k l : Fin N) (r s : ℤ) :
    quaternaryLhs (yCoeff (R := R)) i j k l r s =
      quaternaryRhs (yCoeff (R := R)) i j k l r s := by
  have h := RingQuot.mkAlgHom_rel R
    (TwistedRel.quaternary (ExtQuaternaryRel.quaternary (R := R) i j k l r s))
  rw [map_quaternaryLhs, map_quaternaryRhs] at h
  simpa only [mkAlgHom_twistedFreeCoeff] using h

/-- The unitary relation in `TwistedYangianAIII R N`. -/
theorem yCoeff_unitary {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    unitarySum (R := R) (yCoeff (R := R)) i j r = 0 := by
  have h := RingQuot.mkAlgHom_rel R (TwistedRel.unitary (R := R) i j r)
  rw [map_unitarySum, map_zero] at h
  simpa only [mkAlgHom_twistedFreeCoeff] using h

/-- Formal generating series $s_{ij}(u) = \delta_{ij} + \sum_{r \ge 1} s_{ij}^{(r)} u^{-r}$. -/
def ySeries {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) : PowerSeries (TwistedYangianAIII R N) :=
  PowerSeries.mk fun n ↦ yCoeff i j (n : ℤ)

/-- Definitional expansion of `ReflectionEquation.ySeries`. -/
theorem ySeries_def {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) :
    ySeries (R := R) i j = PowerSeries.mk fun n ↦ yCoeff i j (n : ℤ) := rfl

@[simp, grind =]
theorem coeff_ySeries {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (n : ℕ) :
    PowerSeries.coeff n (ySeries (R := R) i j) = yCoeff i j (n : ℤ) := PowerSeries.coeff_mk n _

/-- Generating $N \times N$ matrix $S(u) = (s_{ij}(u))$ of `TwistedYangianAIII R N`. -/
def yMatrix (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin N) (Fin N) (PowerSeries (TwistedYangianAIII R N)) :=
  Matrix.of fun i j ↦ ySeries i j

/-- Definitional expansion of `ReflectionEquation.yMatrix`. -/
theorem yMatrix_def (R : Type*) [CommRing R] (N : ℕ) :
    yMatrix R N = Matrix.of fun i j ↦ ySeries i j := rfl

@[simp, grind =]
theorem yMatrix_apply (R : Type*) [CommRing R] (N : ℕ) (i j : Fin N) :
    yMatrix R N i j = ySeries i j := rfl

/-- Universal mapping property of `TwistedYangianAIII R N`. -/
def liftTwisted {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ} (f : Fin N →
    Fin N → ℕ → A)
    (hquat : ∀ (i j k l : Fin N) (r s : ℤ),
      quaternaryLhs (extCoeffOf f) i j k l r s = quaternaryRhs (extCoeffOf f) i j k l r s)
    (hunit : ∀ (i j : Fin N) (r : ℕ), unitarySum (R := R) (extCoeffOf f) i j r = 0) :
    TwistedYangianAIII R N →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : TwistedGen N ↦ f g.row g.col g.deg), by
      intro x y hxy
      cases hxy with
      | quaternary hq =>
        cases hq with
        | quaternary i j k l r s =>
          rw [map_quaternaryLhs, map_quaternaryRhs]
          simpa only [map_extFreeCoeff] using hquat i j k l r s
      | unitary i j r =>
        rw [map_unitarySum, map_zero]
        simpa only [map_extFreeCoeff] using hunit i j r⟩

@[simp, grind =]
theorem liftTwisted_yGen {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (hquat) (hunit) (i j : Fin N) (r : ℕ) :
    liftTwisted (R := R) f hquat hunit (yGen i j r) = f i j r := by
  change RingQuot.liftAlgHom R _
    (RingQuot.mkAlgHom R (TwistedRel R N) (FreeAlgebra.ι R ⟨i, j, r⟩)) = f i j r
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp, grind =]
theorem liftTwisted_yCoeff {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    (f : Fin N → Fin N → ℕ → A) (hquat) (hunit) (i j : Fin N) (m : ℤ) :
    liftTwisted (R := R) f hquat hunit (yCoeff i j m) = extCoeffOf f i j m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => by_cases h : i = j <;> simp [h]
    | succ r => exact liftTwisted_yGen f hquat hunit i j r
  | negSucc k => simp

/-- Extensionality for `R`-algebra homomorphisms out of `TwistedYangianAIII R N`. -/
@[ext]
theorem twisted_hom_ext {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {N : ℕ}
    {φ ψ : TwistedYangianAIII R N →ₐ[R] A}
    (h : ∀ (i j : Fin N) (r : ℕ), φ (yGen i j r) = ψ (yGen i j r)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j, r⟩
  exact h i j r

/-- Structural induction principle for `TwistedYangianAIII R N`. -/
theorem twisted_induction {R : Type*} [CommRing R] {N : ℕ} {P : TwistedYangianAIII R N → Prop}
    (algebraMap : ∀ r : R, P (algebraMap R (TwistedYangianAIII R N) r))
    (yGen : ∀ (i j : Fin N) (r : ℕ), P (yGen i j r))
    (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b))
    (x : TwistedYangianAIII R N) : P x := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (TwistedRel R N) x
  induction w using FreeAlgebra.induction with
  | grade0 r => simpa only [AlgHom.commutes] using algebraMap r
  | grade1 g => exact yGen g.row g.col g.deg
  | add a b ha hb => simpa only [map_add] using add _ _ ha hb
  | mul a b ha hb => simpa only [map_mul] using mul _ _ ha hb

/-- Canonical quotient homomorphism `ExtendedTwistedYangian R N →ₐ[R] TwistedYangianAIII R N`. -/
def toTwistedYangian (R : Type*) [CommRing R] (N : ℕ) :
    ExtendedTwistedYangian R N →ₐ[R] TwistedYangianAIII R N :=
  liftExt (yGen (R := R)) (yCoeff_quaternary (R := R))

/-- Definitional expansion of `ReflectionEquation.toTwistedYangian`. -/
theorem toTwistedYangian_def (R : Type*) [CommRing R] (N : ℕ) :
    toTwistedYangian R N = liftExt (yGen (R := R)) (yCoeff_quaternary (R := R)) := rfl

@[simp, grind =]
theorem toTwistedYangian_sGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    toTwistedYangian R N (sGen i j r) = yGen i j r := liftExt_sGen _ _ i j r

@[simp, grind =]
theorem toTwistedYangian_sCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (m : ℤ) :
    toTwistedYangian R N (sCoeff i j m) = yCoeff i j m := liftExt_sCoeff _ _ i j m

/-- The canonical quotient homomorphism `toTwistedYangian R N` is surjective. -/
theorem toTwistedYangian_surjective (R : Type*) [CommRing R] (N : ℕ) :
    Function.Surjective (toTwistedYangian R N) := fun y ↦ by
  induction y using twisted_induction with
  | algebraMap r => exact ⟨algebraMap R _ r, AlgHom.commutes _ r⟩
  | yGen i j r => exact ⟨sGen i j r, toTwistedYangian_sGen i j r⟩
  | add a b ha hb =>
    rcases ha with ⟨xa, rfl⟩; rcases hb with ⟨xb, rfl⟩
    exact ⟨xa + xb, map_add _ xa xb⟩
  | mul a b ha hb =>
    rcases ha with ⟨xa, rfl⟩; rcases hb with ⟨xb, rfl⟩
    exact ⟨xa * xb, map_mul _ xa xb⟩

private theorem neg_one_pow_reflect {R : Type*} [CommRing R] {r p : ℕ} (hp : p ≤ r + 1) :
    (-1 : R) ^ p = (-1 : R) ^ (r + 1) * (-1 : R) ^ (r + 1 - p) := by
  rw [← pow_add, show r + 1 + (r + 1 - p) = p + 2 * (r + 1 - p) by omega, pow_add, pow_mul]
  simp

/-- Transpose anti-automorphism of `TwistedYangianAIII R N`, sending
$s_{ij}^{(r+1)} \mapsto s_{ji}^{(r+1)}$. -/
def transposeAntiAutTwisted (R : Type*) [CommRing R] (N : ℕ) :
    TwistedYangianAIII R N ≃ₐ[R] (TwistedYangianAIII R N)ᵐᵒᵖ :=
  let fwd : TwistedYangianAIII R N →ₐ[R] (TwistedYangianAIII R N)ᵐᵒᵖ :=
    liftTwisted (fun i j r ↦ MulOpposite.op (yGen j i r))
      (fun i j k l r s ↦ by
        have h := quaternary_op_transpose (yCoeff (R := R) (N := N))
          (yCoeff_quaternary (R := R)) i j k l r s
        have heq : extCoeffOf (fun (a b : Fin N) (d : ℕ) ↦ MulOpposite.op (yGen (R := R) b a d)) =
            fun a b m ↦ MulOpposite.op (yCoeff (R := R) b a m) := by
          funext a b m; exact extCoeffOf_op_transpose (yGen (R := R)) a b m
        simpa only [heq] using h)
      (fun i j r ↦ by
        apply MulOpposite.unop_injective
        have heq : ∀ (a b : Fin N) (m : ℤ),
            extCoeffOf (fun (x y : Fin N) (d : ℕ) ↦ MulOpposite.op (yGen (R := R) y x d)) a b m =
              MulOpposite.op (yCoeff (R := R) b a m) :=
          fun a b m ↦ extCoeffOf_op_transpose (yGen (R := R)) a b m
        simp only [unitarySum_def, heq, MulOpposite.unop_zero, unop_sum,
          MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_op]
        have hreidx : ∀ p : ℕ,
            (∑ a : Fin N,
                yCoeff (R := R) j a ((r + 1 - p : ℕ) : ℤ) * yCoeff (revIdx a) i (p : ℤ)) =
              ∑ a : Fin N,
                yCoeff (R := R) j (revIdx a) ((r + 1 - p : ℕ) : ℤ) * yCoeff a i (p : ℤ) :=
          fun p ↦ by
            refine Fintype.sum_equiv ⟨revIdx, revIdx, revIdx_revIdx, revIdx_revIdx⟩ _ _ ?_
            intro a; simp
        simp_rw [hreidx]
        rw [← Finset.sum_range_reflect
          (fun p ↦ (-1 : R) ^ (r + 1 - p) •
            ∑ a : Fin N,
              yCoeff (R := R) j (revIdx a) ((r + 1 - p : ℕ) : ℤ) * yCoeff a i (p : ℤ)) (r + 2)]
        have hstep : ∀ p ∈ Finset.range (r + 2),
            (-1 : R) ^ (r + 1 - (r + 2 - 1 - p)) •
              ∑ a : Fin N,
                yCoeff (R := R) j (revIdx a) ((r + 1 - (r + 2 - 1 - p) : ℕ) : ℤ) *
                  yCoeff a i ((r + 2 - 1 - p : ℕ) : ℤ) =
            (-1 : R) ^ (r + 1) • ((-1 : R) ^ (r + 1 - p) •
                ∑ a : Fin N, yCoeff (R := R) j (revIdx a) (p : ℤ) *
                  yCoeff a i ((r + 1 - p : ℕ) : ℤ)) := fun p hp ↦ by
          have hple : p ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [show r + 2 - 1 - p = r + 1 - p by omega, show r + 1 - (r + 1 - p) = p by omega,
            smul_smul, ← neg_one_pow_reflect hple]
        rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum]
        have hu := yCoeff_unitary (R := R) j i r
        rw [unitarySum_def] at hu
        rw [hu, smul_zero])
  let inv : (TwistedYangianAIII R N)ᵐᵒᵖ →ₐ[R] TwistedYangianAIII R N :=
    { toFun := fun x ↦ MulOpposite.unop (fwd (MulOpposite.unop x))
      map_one' := by simp only [MulOpposite.unop_one, map_one]
      map_mul' := fun x y ↦ by simp only [MulOpposite.unop_mul, map_mul]
      map_zero' := by simp only [MulOpposite.unop_zero, map_zero]
      map_add' := fun x y ↦ by simp only [MulOpposite.unop_add, map_add]
      commutes' := fun r ↦ by
        change MulOpposite.unop (fwd (algebraMap R _ r)) = algebraMap R _ r
        rw [AlgHom.commutes]; rfl }
  AlgEquiv.ofAlgHom fwd inv
    (by
      apply AlgHom.ext; intro x
      induction x using MulOpposite.rec' with
      | h a =>
        change fwd (MulOpposite.unop (fwd a)) = MulOpposite.op a
        induction a using twisted_induction with
        | algebraMap r =>
          rw [AlgHom.commutes]
          change fwd (algebraMap R _ r) = MulOpposite.op (algebraMap R _ r)
          rw [AlgHom.commutes]; rfl
        | yGen i j r => simp [fwd]
        | add u v hu hv => simp only [map_add, MulOpposite.unop_add, MulOpposite.op_add, hu, hv]
        | mul u v hu hv => simp only [map_mul, MulOpposite.unop_mul, MulOpposite.op_mul, hu, hv])
    (by apply twisted_hom_ext; intro i j r; simp [inv, fwd])

@[simp, grind =]
theorem transposeAntiAutTwisted_yGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    transposeAntiAutTwisted R N (yGen i j r) = MulOpposite.op (yGen j i r) :=
  liftTwisted_yGen _ _ _ i j r

@[simp, grind =]
theorem transposeAntiAutTwisted_yCoeff {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (m : ℤ) :
    transposeAntiAutTwisted R N (yCoeff i j m) = MulOpposite.op (yCoeff j i m) := by
  change liftTwisted _ _ _ (yCoeff i j m) = MulOpposite.op (yCoeff j i m)
  rw [liftTwisted_yCoeff, extCoeffOf_op_transpose]
  rfl

end TwistedYangianAIII

/-! ### Section 4: Counits, Diagonal Representations, and Positive/Negative Witnesses -/

section Witnesses


private theorem quaternary_of_scalar_diag {R : Type*} [CommRing R] {N : ℕ} (d : ℤ →
    R) (i j k l : Fin N) (r s : ℤ) :
    quaternaryLhs (fun a b m ↦ if a = b then d m else 0) i j k l r s =
      quaternaryRhs (fun a b m ↦ if a = b then d m else 0) i j k l r s := by
  have hsum : ∀ (x y : Fin N) (u v : ℤ),
      (∑ a : Fin N, (if x = revIdx a then d u else 0) * (if a = y then d v else 0)) =
        if x = revIdx y then d u * d v else 0 := fun x y u v ↦ by
    rw [Finset.sum_eq_single y]
    · by_cases h : x = revIdx y <;> simp [h]
    · intro b _ hby; simp [hby]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hL : quaternaryLhs (fun a b m ↦ if a = b then d m else 0) i j k l r s = 0 := by
    simp only [quaternaryLhs_def]; ring
  have hT1 : ((if k = j then d (r + 1) else 0) * (if i = l then d s else 0) -
      (if k = j then d s else 0) * (if i = l then d (r + 1) else 0)) +
      ((if k = j then d r else 0) * (if i = l then d (s + 1) else 0) -
      (if k = j then d (s + 1) else 0) * (if i = l then d r else 0)) = 0 := by
    by_cases hkj : k = j <;> by_cases hil : i = l <;> simp [hkj, hil]; ring
  have hT2 : (if k = revIdx j then
        (if i = revIdx l then d (r + 1) * d s else 0) -
        (if i = revIdx l then d r * d (s + 1) else 0) else 0) -
      (if i = revIdx l then
        (if k = revIdx j then d s * d (r + 1) else 0) -
        (if k = revIdx j then d (s + 1) * d r else 0) else 0) = 0 := by
    by_cases hkj : k = revIdx j <;> by_cases hil : i = revIdx l <;> simp [hkj, hil]; ring
  have hT3 : (if i = revIdx j then
      (if k = revIdx l then d r * d s else 0) -
      (if k = revIdx l then d s * d r else 0) else 0) = 0 := by
    by_cases hij : i = revIdx j <;> by_cases hkl : k = revIdx l <;> simp [hij, hkl]; ring
  rw [hL, quaternaryRhs_def]
  simp only [Finset.sum_sub_distrib, hsum, hT1, hT2, hT3, add_zero, sub_zero]

private def diagSeq {R : Type*} [CommRing R] (c : R) : ℤ → R
  | Int.ofNat 0 => 1
  | Int.ofNat (_ + 1) => c
  | Int.negSucc _ => 0

private theorem extCoeffOf_const_diag {R : Type*} [CommRing R] {N : ℕ} (c : R) (i j : Fin N) (m : ℤ)
    :
    extCoeffOf (fun a b _ ↦ if a = b then c else 0) i j m =
      if i = j then diagSeq c m else 0 := by
  cases m with
  | ofNat n => cases n <;> rfl
  | negSucc k => simp [diagSeq]

/-- Counit homomorphism `TwistedYangianAIII R N →ₐ[R] R` sending $s_{ij}^{(r+1)} \mapsto 0$. -/
def counitTwisted (R : Type*) [CommRing R] (N : ℕ) : TwistedYangianAIII R N →ₐ[R] R :=
  liftTwisted (fun _ _ _ ↦ (0 : R))
    (fun i j k l r s ↦ by
      have heq : extCoeffOf (fun (_ _ : Fin N) (_ : ℕ) ↦ (0 : R)) =
          fun a b m ↦ if a = b then diagSeq (0 : R) m else 0 := by
        funext a b m
        have h := extCoeffOf_const_diag (N := N) (0 : R) a b m
        simpa only [ite_self] using h
      rw [heq]
      exact quaternary_of_scalar_diag (diagSeq 0) i j k l r s)
    (fun i j r ↦ by
      rw [unitarySum_def]
      apply Finset.sum_eq_zero
      intro p _
      have hinner : ∑ a : Fin N,
          extCoeffOf (fun (_ _ : Fin N) (_ : ℕ) ↦ (0 : R)) i (revIdx a) (p : ℤ) *
            extCoeffOf (fun (_ _ : Fin N) (_ : ℕ) ↦ (0 : R)) a j ((r + 1 - p : ℕ) : ℤ) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        cases p with
        | zero => simp [Nat.cast_add, Nat.cast_one]
        | succ q => simp [Nat.cast_add, Nat.cast_one]
      rw [hinner, smul_zero])

@[simp, grind =]
theorem counitTwisted_yGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ)
    : counitTwisted R N (yGen i j r) = 0 :=
  liftTwisted_yGen _ _ _ i j r

/-- Counit homomorphism `ExtendedTwistedYangian R N →ₐ[R] R` sending
$s_{ij}^{(r+1)} \mapsto 0$. -/
def counitExt (R : Type*) [CommRing R] (N : ℕ) : ExtendedTwistedYangian R N →ₐ[R] R :=
  (counitTwisted R N).comp (toTwistedYangian R N)

/-- Definitional expansion of `ReflectionEquation.counitExt`. -/
theorem counitExt_def (R : Type*) [CommRing R] (N : ℕ) :
    counitExt R N = (counitTwisted R N).comp (toTwistedYangian R N) := rfl

@[simp, grind =]
theorem counitExt_sGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ)
    : counitExt R N (sGen i j r) = 0 := by
  simp [counitExt_def]

private theorem two_mul_alt_sum {R : Type*} [CommRing R] (r : ℕ) :
    (2 : R) * ∑ k ∈ Finset.range r, (-1 : R) ^ (r - k) = -1 - (-1 : R) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hstep : ∀ k ∈ Finset.range r, (-1 : R) ^ (r + 1 - k) = -((-1 : R) ^ (r - k)) := by
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      rw [show r + 1 - k = (r - k) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib, mul_add, mul_neg, ih,
      show r + 1 - r = 1 by omega, pow_one, pow_succ]
    ring

/-- Diagonal scalar representation `TwistedYangianAIII R N →ₐ[R] R` realizing the unitary
rational series $s_{ij}(u) \mapsto \delta_{ij} \frac{1 + u^{-1}}{1 - u^{-1}}$. -/
def evalDiagTwisted (R : Type*) [CommRing R] (N : ℕ) : TwistedYangianAIII R N →ₐ[R] R :=
  liftTwisted (fun i j _ ↦ if i = j then (2 : R) else 0)
    (fun i j k l r s ↦ by
      have heq : extCoeffOf (fun (a b : Fin N) (_ : ℕ) ↦ if a = b then (2 : R) else 0) =
          fun a b m ↦ if a = b then diagSeq (2 : R) m else 0 := by
        funext a b m
        exact extCoeffOf_const_diag (2 : R) a b m
      rw [heq]
      exact quaternary_of_scalar_diag (diagSeq 2) i j k l r s)
    (fun i j r ↦ by
      rw [unitarySum_def]
      have hd : ∀ (x y : Fin N) (n : ℕ),
          extCoeffOf (fun (u v : Fin N) (_ : ℕ) ↦ if u = v then (2 : R) else 0) x y (n : ℤ) =
            if x = y then (if n = 0 then (1 : R) else 2) else 0 := fun x y n ↦ by
        cases n with
        | zero => simp
        | succ k => simp [Nat.cast_add, Nat.cast_one]
      have hinner : ∀ p : ℕ,
          (∑ a : Fin N,
              extCoeffOf (fun (x y : Fin N) (_ : ℕ) ↦ if x = y then (2 : R) else 0) i
                  (revIdx a) (p : ℤ) *
                extCoeffOf (fun (x y : Fin N) (_ : ℕ) ↦ if x = y then (2 : R) else 0) a j
                  ((r + 1 - p : ℕ) : ℤ)) =
            if i = revIdx j then
              (if p = 0 then (1 : R) else 2) * (if r + 1 - p = 0 then (1 : R) else 2)
            else 0 := fun p ↦ by
        rw [Finset.sum_eq_single j]
        · rw [hd, hd]; by_cases h : i = revIdx j <;> simp [h]
        · intro b _ hbj; rw [hd b j]; simp [hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hinner, smul_eq_mul]
      by_cases hij : i = revIdx j
      · simp only [hij, ↓reduceIte]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : ∀ k ∈ Finset.range r,
            (-1 : R) ^ (r + 1 - (k + 1)) *
              ((if k + 1 = 0 then (1 : R) else 2) *
                (if r + 1 - (k + 1) = 0 then (1 : R) else 2)) =
            4 * (-1 : R) ^ (r - k) := fun k hk ↦ by
          have hkr : k < r := Finset.mem_range.mp hk
          rw [show r + 1 - (k + 1) = r - k by omega,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
          ring
        rw [Finset.sum_congr rfl hmid, ← Finset.mul_sum,
          show (4 : R) * ∑ k ∈ Finset.range r, (-1 : R) ^ (r - k) =
            2 * (2 * ∑ k ∈ Finset.range r, (-1 : R) ^ (r - k)) by ring,
          two_mul_alt_sum]
        simp only [Nat.sub_self, Nat.succ_ne_zero, Nat.sub_zero, ↓reduceIte, pow_zero]
        ring
      · simp [hij])

@[simp, grind =]
theorem evalDiagTwisted_yGen {R : Type*} [CommRing R] {N : ℕ} (i j : Fin N) (r : ℕ) :
    evalDiagTwisted R N (yGen i j r) = if i = j then (2 : R) else 0 :=
  liftTwisted_yGen _ _ _ i j r

/-- Positive witness: `YangianGl R N` is nontrivial whenever `R` is nontrivial. -/
theorem nontrivial_yangianGl (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    Nontrivial (YangianGl R N) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h01 := congrArg (counitGl R N) h
  simp only [map_zero, map_one] at h01
  exact zero_ne_one h01

/-- Positive witness: `ExtendedTwistedYangian R N` is nontrivial whenever `R` is nontrivial. -/
theorem nontrivial_extendedTwistedYangian (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    Nontrivial (ExtendedTwistedYangian R N) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h01 := congrArg (counitExt R N) h
  simp only [map_zero, map_one] at h01
  exact zero_ne_one h01

/-- Positive witness: `TwistedYangianAIII R N` is nontrivial whenever `R` is nontrivial. -/
theorem nontrivial_twistedYangianAIII (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    Nontrivial (TwistedYangianAIII R N) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h01 := congrArg (counitTwisted R N) h
  simp only [map_zero, map_one] at h01
  exact zero_ne_one h01

/-- Negative witness: `YangianGl ℚ 2` is noncommutative, witnessed by `evalMatGl 2 1`. -/
theorem tGen_not_commute_gl2 :
    (tGen (R := ℚ) (0 : Fin 2) 1 0) * tGen 1 0 0 ≠
      tGen (R := ℚ) (1 : Fin 2) 0 0 * tGen 0 1 0 := by
  intro h
  have hev := congrArg (fun x ↦ evalMatGl 2 (1 : ℚ) x 0 0) h
  simp only [map_mul, evalMatGl_tGen, pow_zero, one_smul, matrix_single_mul_single] at hev
  simp at hev

/-- Negative witness: the diagonal generator $s_{00}^{(1)}$ of `TwistedYangianAIII ℚ 1`
is nonzero, witnessed by `evalDiagTwisted ℚ 1`. -/
theorem yGen_diag_ne_zero : (yGen (R := ℚ) (0 : Fin 1) 0 0) ≠ 0 := by
  intro h
  have hev := congrArg (evalDiagTwisted ℚ 1) h
  simp only [evalDiagTwisted_yGen, ↓reduceIte, map_zero] at hev
  norm_num at hev

/-- Negative witness: the diagonal generator $s_{00}^{(1)}$ of `ExtendedTwistedYangian ℚ 1`
is nonzero, witnessed by `evalDiagTwisted ℚ 1 ∘ toTwistedYangian ℚ 1`. -/
theorem sGen_diag_ne_zero : (sGen (R := ℚ) (0 : Fin 1) 0 0) ≠ 0 := by
  intro h
  apply yGen_diag_ne_zero
  have h' := congrArg (toTwistedYangian ℚ 1) h
  simpa only [toTwistedYangian_sGen, map_zero] using h'

end Witnesses

end ReflectionEquation
