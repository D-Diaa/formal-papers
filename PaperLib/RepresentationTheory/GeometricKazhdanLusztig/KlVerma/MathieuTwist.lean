module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Mathieu's Localization-and-Twisting Functor on Lie Algebra Representations

For a Lie algebra `L` over a field `K`, a `K`-field `F` of characteristic zero, an `F`-linear
`L`-module `M`, and an `ad`-nilpotent element `f : L` whose action `T m = ⁅f, m⁆` on `M` is
injective, this module constructs Mathieu's localization `LocMod T hT` (`M[f⁻¹]`) and its
one-parameter family of twisted `L`-actions `twistAct ... z` (`z : F`):

* `LieModule.LocMod`: localization `M[T⁻¹]` as a quotient of `M × ℕ`, with `LocMod.mk`,
  `LocMod.shift` (`T`), `LocMod.invShift` (`T⁻¹`), `LocMod.map`, and `LocMod.extend`.
* `LieModule.twistAct`: Mathieu's `z`-twisted action
  `x ★_z (mk m k) = ∑_{j=0}^N p_j(z + k) • mk (T^{N-j} ⁅(ad f)^j x, m⁆) (k + N)`,
  verified at negative integers `z = -(n : F)` via `LieModule.twistAct_neg_nat` and extended to
  arbitrary `z : F` by polynomial interpolation.
* `LieModule.twistAct_lie`, `LieModule.twistAct_shift_pow`, `LieModule.twistAct_add_param`,
  `LieModule.LocMod.map_twistAct`: Lie bracket, shift equivariance, two-parameter composition
  (giving untwisting `★_{-z} ∘ ★_z = ★_0`), and functoriality.
* `LieModule.TwistedLoc` and `LieModule.twistedLocModule`: the bundled
  `(F ⊗[K] UniversalEnvelopingAlgebra K L)`-module structure on `LocMod T hT`.
-/

public section

open LieAlgebra Module
open scoped TensorProduct

namespace LieModule

universe u v

/-! ### 1. Polynomial Interpolation and Normalized Rising Pochhammer Polynomials -/

section PolyInterp

/-- If a finite `Polynomial F`-linear combination of vectors in an `F`-vector space vanishes at
all sufficiently large negative integers `-(n : F)`, it vanishes at every `z : F`. -/
private lemma eval_sum_smul_eq_zero_of_forall_neg_nat
    {F : Type*} [Field F] [CharZero F] {M : Type*} [AddCommGroup M] [Module F M]
    {ι : Type*} (s : Finset ι) (P : ι → Polynomial F) (v : ι → M)
    (n₀ : ℕ) (h : ∀ n : ℕ, n₀ ≤ n → ∑ i ∈ s, (P i).eval (-(n : F)) • v i = 0)
    (z : F) : ∑ i ∈ s, (P i).eval z • v i = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace F M
  refine B.repr.injective (Finsupp.ext fun k ↦ ?_)
  rw [map_zero, Finsupp.zero_apply]
  let Q : Polynomial F := ∑ i ∈ s, P i * Polynomial.C (B.repr (v i) k)
  have hQeval (x : F) : Q.eval x = B.repr (∑ i ∈ s, (P i).eval x • v i) k := by
    change Polynomial.evalRingHom x (∑ i ∈ s, P i * Polynomial.C (B.repr (v i) k)) =
      B.coord k (∑ i ∈ s, (P i).eval x • v i)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_eq_mul]
  have hQ0 : Q = 0 := by
    by_contra hne
    have hinf : Set.Infinite {x : F | Q.IsRoot x} := by
      refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ -((n₀ + m : ℕ) : F))
        fun m₁ m₂ hm ↦ ?_).mono ?_
      · have h1 : ((n₀ + m₁ : ℕ) : F) = ((n₀ + m₂ : ℕ) : F) := neg_inj.mp hm
        have h2 : n₀ + m₁ = n₀ + m₂ := Nat.cast_injective h1
        omega
      · rintro _ ⟨m, rfl⟩
        change Q.eval (-((n₀ + m : ℕ) : F)) = 0
        rw [hQeval, h (n₀ + m) (Nat.le_add_right n₀ m), map_zero, Finsupp.zero_apply]
    exact hinf (Q.roots.toFinset.finite_toSet.subset fun x hx ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hx))
  rw [← hQeval, hQ0, Polynomial.eval_zero]

/-- Normalized rising Pochhammer polynomial `p_j(X) = X(X+1)⋯(X+j-1) / j!`. -/
noncomputable def normAscPoch (F : Type*) [Field F] (j : ℕ) : Polynomial F :=
  Polynomial.C ((j.factorial : F)⁻¹) * ascPochhammer F j

@[simp] theorem normAscPoch_zero (F : Type*) [Field F] : normAscPoch F 0 = 1 := by
  simp [normAscPoch]

@[simp] theorem normAscPoch_one (F : Type*) [Field F] : normAscPoch F 1 = Polynomial.X := by
  simp [normAscPoch]

theorem normAscPoch_two (F : Type*) [Field F] :
    normAscPoch F 2 = Polynomial.C ((2 : F)⁻¹) * (Polynomial.X * (Polynomial.X + 1)) := by
  simp [normAscPoch, ascPochhammer_succ_left, Nat.factorial]

theorem normAscPoch_eval_neg_nat {F : Type*} [Field F] [CharZero F] (n j : ℕ) :
    (normAscPoch F j).eval (-(n : F)) = (-1 : F) ^ j * (n.choose j : F) := by
  induction j generalizing n with
  | zero => simp [normAscPoch]
  | succ j ih =>
    cases n with
    | zero =>
      simp only [normAscPoch, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Nat.cast_zero, neg_zero, mul_zero, zero_mul, Nat.choose_zero_succ]
    | succ n =>
      have hsucc : (ascPochhammer F (j + 1)).eval (-((n + 1 : ℕ) : F)) =
          -((n + 1 : ℕ) : F) * (ascPochhammer F j).eval (-(n : F)) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        congr 2; push_cast; ring
      have hj1 : ((j + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hjf : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hch : (((j + 1) * (n + 1).choose (j + 1) : ℕ) : F) =
          (((n + 1) * n.choose j : ℕ) : F) := by
        have hnat : (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
          rw [mul_comm]; exact (Nat.add_one_mul_choose_eq n j).symm
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul] at hch
      have hih : (ascPochhammer F j).eval (-(n : F)) =
          (j.factorial : F) * ((-1 : F) ^ j * (n.choose j : F)) := by
        have h0 := ih n
        simp only [normAscPoch, Polynomial.eval_mul, Polynomial.eval_C] at h0
        calc (ascPochhammer F j).eval (-(n : F))
            = (j.factorial : F) * ((j.factorial : F)⁻¹ * (ascPochhammer F j).eval (-(n : F))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hjf, one_mul]
          _ = (j.factorial : F) * ((-1 : F) ^ j * (n.choose j : F)) := by rw [h0]
      simp only [normAscPoch, Polynomial.eval_mul, Polynomial.eval_C, hsucc, hih,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      apply mul_left_cancel₀ hj1
      have hleft : ((j + 1 : ℕ) : F) * (((j + 1 : ℕ) : F)⁻¹ * (j.factorial : F)⁻¹ *
          (-((n + 1 : ℕ) : F) * ((j.factorial : F) * ((-1 : F) ^ j * (n.choose j : F))))) =
          (-1 : F) ^ (j + 1) * (((n + 1 : ℕ) : F) * (n.choose j : F)) := by
        have h1 : ((j + 1 : ℕ) : F) * ((j + 1 : ℕ) : F)⁻¹ = 1 := mul_inv_cancel₀ hj1
        have h2 : (j.factorial : F)⁻¹ * (j.factorial : F) = 1 := inv_mul_cancel₀ hjf
        calc _ = (((j + 1 : ℕ) : F) * ((j + 1 : ℕ) : F)⁻¹) *
              ((j.factorial : F)⁻¹ * (j.factorial : F)) *
              (-1 * (-1 : F) ^ j * (((n + 1 : ℕ) : F) * (n.choose j : F))) := by ring
          _ = (-1 : F) ^ (j + 1) * (((n + 1 : ℕ) : F) * (n.choose j : F)) := by
              rw [h1, h2, one_mul, one_mul, pow_succ]; ring
      rw [hleft, ← hch]; ring

end PolyInterp

/-! ### 2. Localization `LocMod` of an `F`-Module at an Injective Endomorphism -/

section LocModSection

private lemma end_pow_apply_comm {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    (T : Module.End F M) (n : ℕ) (v : M) : (T ^ n) (T v) = T ((T ^ n) v) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']

private lemma end_pow_injective {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) (n : ℕ) : Function.Injective (T ^ n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    intro x y h
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
    exact ih (hT h)

/-- Setoid defining `M[T⁻¹]` as a quotient of `M × ℕ`. -/
def locSetoid {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    (T : Module.End F M) (_hT : Function.Injective T) : Setoid (M × ℕ) where
  r a b := (T ^ b.2) a.1 = (T ^ a.2) b.1
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {a b c} hab hbc ↦ by
        apply end_pow_injective _hT b.2
        calc (T ^ b.2) ((T ^ c.2) a.1) = (T ^ c.2) ((T ^ b.2) a.1) := by
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
          _ = (T ^ c.2) ((T ^ a.2) b.1) := by rw [hab]
          _ = (T ^ a.2) ((T ^ c.2) b.1) := by
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
          _ = (T ^ a.2) ((T ^ b.2) c.1) := by rw [hbc]
          _ = (T ^ b.2) ((T ^ a.2) c.1) := by
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm] }

/-- The localization `M[T⁻¹]` of an `F`-module `M` at an injective linear endomorphism `T`. -/
abbrev LocMod {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    (T : Module.End F M) (hT : Function.Injective T) : Type _ :=
  Quotient (locSetoid T hT)

/-- Constructor `mk m k` representing `T⁻ᵏ m` in `LocMod T hT`. -/
abbrev LocMod.mk {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (m : M) (k : ℕ) : LocMod T hT :=
  Quotient.mk (locSetoid T hT) (m, k)

@[elab_as_elim]
theorem LocMod.ind {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} {p : LocMod T hT → Prop}
    (h : ∀ m k, p (LocMod.mk (hT := hT) m k)) (x : LocMod T hT) : p x :=
  Quotient.inductionOn x fun a ↦ h a.1 a.2

@[elab_as_elim]
theorem LocMod.ind₂ {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} {p : LocMod T hT → LocMod T hT → Prop}
    (h : ∀ m₁ k₁ m₂ k₂, p (LocMod.mk (hT := hT) m₁ k₁) (LocMod.mk (hT := hT) m₂ k₂))
    (x y : LocMod T hT) : p x y :=
  Quotient.inductionOn₂ x y fun a b ↦ h a.1 a.2 b.1 b.2

theorem LocMod.mk_eq_iff {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} {m₁ m₂ : M} {k₁ k₂ : ℕ} :
    LocMod.mk (hT := hT) m₁ k₁ = LocMod.mk (hT := hT) m₂ k₂ ↔ (T ^ k₂) m₁ = (T ^ k₁) m₂ :=
  Quotient.eq (r := locSetoid T hT)

theorem LocMod.mk_pow_add {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (m : M) (k r : ℕ) :
    LocMod.mk (hT := hT) ((T ^ r) m) (k + r) = LocMod.mk (hT := hT) m k := by
  rw [LocMod.mk_eq_iff, ← mul_apply_eq_comp, ← pow_add, add_comm]

/-- Addition on `LocMod T hT`. -/
def locAdd {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} :
    LocMod T hT → LocMod T hT → LocMod T hT :=
  Quotient.lift₂ (fun a b ↦ LocMod.mk (hT := hT) ((T ^ b.2) a.1 + (T ^ a.2) b.1) (a.2 + b.2))
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      change (T ^ a₂.2) a₁.1 = (T ^ a₁.2) a₂.1 at ha
      change (T ^ b₂.2) b₁.1 = (T ^ b₁.2) b₂.1 at hb
      rw [LocMod.mk_eq_iff, map_add, map_add]
      have h1 : (T ^ (a₂.2 + b₂.2)) ((T ^ b₁.2) a₁.1) =
          (T ^ (a₁.2 + b₁.2)) ((T ^ b₂.2) a₂.1) := by
        rw [← mul_apply_eq_comp, ← pow_add, ← mul_apply_eq_comp, ← pow_add,
          show a₂.2 + b₂.2 + b₁.2 = (b₂.2 + b₁.2) + a₂.2 by omega, pow_add, mul_apply_eq_comp,
          ha, ← mul_apply_eq_comp, ← pow_add,
          show b₂.2 + b₁.2 + a₁.2 = a₁.2 + b₁.2 + b₂.2 by omega]
      have h2 : (T ^ (a₂.2 + b₂.2)) ((T ^ a₁.2) b₁.1) =
          (T ^ (a₁.2 + b₁.2)) ((T ^ a₂.2) b₂.1) := by
        rw [← mul_apply_eq_comp, ← pow_add, ← mul_apply_eq_comp, ← pow_add,
          show a₂.2 + b₂.2 + a₁.2 = (a₂.2 + a₁.2) + b₂.2 by omega, pow_add, mul_apply_eq_comp,
          hb, ← mul_apply_eq_comp, ← pow_add,
          show a₂.2 + a₁.2 + b₁.2 = a₁.2 + b₁.2 + a₂.2 by omega]
      rw [h1, h2]

/-- Negation on `LocMod T hT`. -/
def locNeg {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} :
    LocMod T hT → LocMod T hT :=
  Quotient.lift (fun a ↦ LocMod.mk (hT := hT) (-a.1) a.2) fun a b h ↦ by
    change (T ^ b.2) a.1 = (T ^ a.2) b.1 at h
    rw [LocMod.mk_eq_iff, map_neg, map_neg, h]

instance instAddCommGroupLocMod {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] (T : Module.End F M) (hT : Function.Injective T) :
    AddCommGroup (LocMod T hT) :=
  let _ : Zero (LocMod T hT) := ⟨LocMod.mk 0 0⟩
  let _ : Add (LocMod T hT) := ⟨locAdd⟩
  let _ : Neg (LocMod T hT) := ⟨locNeg⟩
  { zero := LocMod.mk 0 0
    add := locAdd
    neg := locNeg
    add_assoc x y z := by
      refine Quotient.inductionOn₃ x y z fun a b c ↦ ?_
      change LocMod.mk (hT := hT) _ _ = LocMod.mk (hT := hT) _ _
      rw [LocMod.mk_eq_iff]
      simp only [map_add, ← mul_apply_eq_comp, ← pow_add]
      have e1 : a.2 + (b.2 + c.2) + (c.2 + b.2) = a.2 + b.2 + c.2 + (b.2 + c.2) := by omega
      have e2 : a.2 + (b.2 + c.2) + (c.2 + a.2) = a.2 + b.2 + c.2 + (a.2 + c.2) := by omega
      have e3 : a.2 + (b.2 + c.2) + (a.2 + b.2) = a.2 + b.2 + c.2 + (a.2 + b.2) := by omega
      rw [e1, e2, e3, add_assoc]
    zero_add x := Quotient.inductionOn x fun a ↦ by
      change LocMod.mk (hT := hT) _ _ = LocMod.mk (hT := hT) _ _
      rw [LocMod.mk_eq_iff]; simp
    add_zero x := Quotient.inductionOn x fun a ↦ by
      change LocMod.mk (hT := hT) _ _ = LocMod.mk (hT := hT) _ _
      rw [LocMod.mk_eq_iff]; simp
    add_comm x y := Quotient.inductionOn₂ x y fun a b ↦ by
      change LocMod.mk (hT := hT) _ _ = LocMod.mk (hT := hT) _ _
      rw [LocMod.mk_eq_iff, add_comm a.2 b.2, add_comm ((T ^ b.2) a.1)]
    neg_add_cancel x := Quotient.inductionOn x fun a ↦ by
      change LocMod.mk (hT := hT) _ _ = LocMod.mk (hT := hT) _ _
      rw [LocMod.mk_eq_iff]; simp
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem LocMod.mk_add {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (m₁ m₂ : M) (k₁ k₂ : ℕ) :
    LocMod.mk (hT := hT) m₁ k₁ + LocMod.mk (hT := hT) m₂ k₂ =
      LocMod.mk (hT := hT) ((T ^ k₂) m₁ + (T ^ k₁) m₂) (k₁ + k₂) := by
  change locAdd (LocMod.mk (hT := hT) m₁ k₁) (LocMod.mk (hT := hT) m₂ k₂) = _
  unfold locAdd; rfl

theorem LocMod.mk_add_same {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (m₁ m₂ : M) (k : ℕ) :
    LocMod.mk (hT := hT) m₁ k + LocMod.mk (hT := hT) m₂ k =
      LocMod.mk (hT := hT) (m₁ + m₂) k := by
  rw [LocMod.mk_add, LocMod.mk_eq_iff, map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← pow_add, map_add]

@[simp] theorem LocMod.mk_zero {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (k : ℕ) :
    LocMod.mk (hT := hT) 0 k = 0 := by
  have hz : (0 : LocMod T hT) = LocMod.mk (hT := hT) 0 0 := rfl
  rw [hz, LocMod.mk_eq_iff]; simp

@[simp] theorem LocMod.mk_neg {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (m : M) (k : ℕ) :
    -(LocMod.mk (hT := hT) m k) = LocMod.mk (hT := hT) (-m) k := by
  change locNeg (LocMod.mk (hT := hT) m k) = _
  unfold locNeg; rfl

theorem LocMod.mk_sub_same {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (m₁ m₂ : M) (k : ℕ) :
    LocMod.mk (hT := hT) m₁ k - LocMod.mk (hT := hT) m₂ k =
      LocMod.mk (hT := hT) (m₁ - m₂) k := by
  rw [sub_eq_add_neg, LocMod.mk_neg, LocMod.mk_add_same, sub_eq_add_neg]

/-- Scalar multiplication on `LocMod T hT`. -/
def locSmul {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (c : F) :
    LocMod T hT → LocMod T hT :=
  Quotient.lift (fun a ↦ LocMod.mk (hT := hT) (c • a.1) a.2) fun a b h ↦ by
    change (T ^ b.2) a.1 = (T ^ a.2) b.1 at h
    rw [LocMod.mk_eq_iff, map_smul, map_smul, h]

instance instModuleLocMod {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] (T : Module.End F M) (hT : Function.Injective T) :
    Module F (LocMod T hT) where
  smul := locSmul
  one_smul x := by
    induction x using LocMod.ind with | h m k =>
    change LocMod.mk (hT := hT) ((1 : F) • m) k = LocMod.mk (hT := hT) m k
    rw [one_smul]
  mul_smul c₁ c₂ x := by
    induction x using LocMod.ind with | h m k =>
    change LocMod.mk (hT := hT) ((c₁ * c₂) • m) k = LocMod.mk (hT := hT) (c₁ • (c₂ • m)) k
    rw [mul_smul]
  smul_zero c := by
    rw [← LocMod.mk_zero (hT := hT) 0]
    change LocMod.mk (hT := hT) (c • (0 : M)) 0 = LocMod.mk (hT := hT) 0 0
    rw [smul_zero]
  smul_add c x y := by
    induction x, y using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
    rw [LocMod.mk_add]
    change LocMod.mk (hT := hT) (c • ((T ^ k₂) m₁ + (T ^ k₁) m₂)) (k₁ + k₂) =
      LocMod.mk (hT := hT) (c • m₁) k₁ + LocMod.mk (hT := hT) (c • m₂) k₂
    rw [LocMod.mk_add, smul_add, map_smul, map_smul]
  add_smul c₁ c₂ x := by
    induction x using LocMod.ind with | h m k =>
    change LocMod.mk (hT := hT) ((c₁ + c₂) • m) k =
      LocMod.mk (hT := hT) (c₁ • m) k + LocMod.mk (hT := hT) (c₂ • m) k
    rw [LocMod.mk_add_same, add_smul]
  zero_smul x := by
    induction x using LocMod.ind with | h m k =>
    change LocMod.mk (hT := hT) ((0 : F) • m) k = 0
    rw [zero_smul, LocMod.mk_zero]

@[simp] theorem LocMod.smul_mk {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (c : F) (m : M) (k : ℕ) :
    c • LocMod.mk (hT := hT) m k = LocMod.mk (hT := hT) (c • m) k := by
  change locSmul c (LocMod.mk (hT := hT) m k) = _
  unfold locSmul; rfl

theorem LocMod.mk_zero_eq_zero_iff {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] {T : Module.End F M} {hT : Function.Injective T} {m : M} :
    LocMod.mk (hT := hT) m 0 = 0 ↔ m = 0 := by
  rw [← LocMod.mk_zero (hT := hT) 0, LocMod.mk_eq_iff]; simp

/-- Multiplication by `T` on `LocMod T hT`. -/
def LocMod.shift {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) : Module.End F (LocMod T hT) where
  toFun := Quotient.lift (fun a ↦ LocMod.mk (hT := hT) (T a.1) a.2) fun a b h ↦ by
    change (T ^ b.2) a.1 = (T ^ a.2) b.1 at h
    rw [LocMod.mk_eq_iff, end_pow_apply_comm, end_pow_apply_comm, h]
  map_add' x y := by
    induction x, y using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
    rw [LocMod.mk_add]
    change LocMod.mk (hT := hT) (T ((T ^ k₂) m₁ + (T ^ k₁) m₂)) (k₁ + k₂) =
      LocMod.mk (hT := hT) (T m₁) k₁ + LocMod.mk (hT := hT) (T m₂) k₂
    rw [LocMod.mk_add, map_add, end_pow_apply_comm, end_pow_apply_comm]
  map_smul' c x := by
    induction x using LocMod.ind with | h m k =>
    rw [LocMod.smul_mk]
    change LocMod.mk (hT := hT) (T (c • m)) k = c • LocMod.mk (hT := hT) (T m) k
    rw [LocMod.smul_mk, map_smul]

@[simp] theorem LocMod.shift_mk {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) (m : M) (k : ℕ) :
    LocMod.shift hT (LocMod.mk (hT := hT) m k) = LocMod.mk (hT := hT) (T m) k := by
  unfold LocMod.shift; rfl

/-- Inverse of `T` on `LocMod T hT`: `mk m k ↦ mk m (k + 1)`. -/
def LocMod.invShift {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) : Module.End F (LocMod T hT) where
  toFun := Quotient.lift (fun a ↦ LocMod.mk (hT := hT) a.1 (a.2 + 1)) fun a b h ↦ by
    change (T ^ b.2) a.1 = (T ^ a.2) b.1 at h
    rw [LocMod.mk_eq_iff, pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h]
  map_add' x y := by
    induction x, y using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
    rw [LocMod.mk_add]
    change LocMod.mk (hT := hT) ((T ^ k₂) m₁ + (T ^ k₁) m₂) (k₁ + k₂ + 1) =
      LocMod.mk (hT := hT) m₁ (k₁ + 1) + LocMod.mk (hT := hT) m₂ (k₂ + 1)
    rw [LocMod.mk_add, LocMod.mk_eq_iff]
    simp only [map_add, ← mul_apply_eq_comp, ← pow_add]
    rw [show k₁ + 1 + (k₂ + 1) + k₂ = k₁ + k₂ + 1 + (k₂ + 1) by omega,
      show k₁ + 1 + (k₂ + 1) + k₁ = k₁ + k₂ + 1 + (k₁ + 1) by omega]
  map_smul' c x := by
    induction x using LocMod.ind with | h m k =>
    rw [LocMod.smul_mk]
    change LocMod.mk (hT := hT) (c • m) (k + 1) = c • LocMod.mk (hT := hT) m (k + 1)
    rw [LocMod.smul_mk]

@[simp] theorem LocMod.invShift_mk {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) (m : M) (k : ℕ) :
    LocMod.invShift hT (LocMod.mk (hT := hT) m k) = LocMod.mk (hT := hT) m (k + 1) := by
  unfold LocMod.invShift; rfl

theorem LocMod.shift_pow_mk {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (r : ℕ) (m : M) (k : ℕ) :
    ((LocMod.shift hT) ^ r) (LocMod.mk (hT := hT) m k) = LocMod.mk (hT := hT) ((T ^ r) m) k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LocMod.shift_mk, pow_succ', mul_apply_eq_comp]

theorem LocMod.invShift_pow_mk {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} {hT : Function.Injective T} (r : ℕ) (m : M) (k : ℕ) :
    ((LocMod.invShift hT) ^ r) (LocMod.mk (hT := hT) m k) = LocMod.mk (hT := hT) m (k + r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LocMod.invShift_mk, ← add_assoc]

theorem LocMod.shift_invShift {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) (v : LocMod T hT) :
    LocMod.shift hT (LocMod.invShift hT v) = v := by
  induction v using LocMod.ind with | h m k =>
  rw [LocMod.invShift_mk, LocMod.shift_mk, LocMod.mk_eq_iff, pow_succ', mul_apply_eq_comp,
    end_pow_apply_comm]

theorem LocMod.invShift_shift {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) (v : LocMod T hT) :
    LocMod.invShift hT (LocMod.shift hT v) = v := by
  induction v using LocMod.ind with | h m k =>
  rw [LocMod.shift_mk, LocMod.invShift_mk, LocMod.mk_eq_iff, pow_succ', mul_apply_eq_comp,
    end_pow_apply_comm]

theorem LocMod.shift_pow_invShift_pow {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] {T : Module.End F M} (hT : Function.Injective T) (k : ℕ) (v : LocMod T hT) :
    ((LocMod.shift hT) ^ k) (((LocMod.invShift hT) ^ k) v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LocMod.shift_invShift, ih]

theorem LocMod.invShift_pow_shift_pow {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] {T : Module.End F M} (hT : Function.Injective T) (k : ℕ) (v : LocMod T hT) :
    ((LocMod.invShift hT) ^ k) (((LocMod.shift hT) ^ k) v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LocMod.invShift_shift, ih]

theorem LocMod.shift_injective {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) :
    Function.Injective (LocMod.shift hT) := fun v₁ v₂ h ↦ by
  rw [← LocMod.invShift_shift hT v₁, ← LocMod.invShift_shift hT v₂, h]

theorem LocMod.shift_invShift_pow {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {T : Module.End F M} (hT : Function.Injective T) (k : ℕ) (v : LocMod T hT) :
    LocMod.shift hT (((LocMod.invShift hT) ^ k) v) =
      ((LocMod.invShift hT) ^ k) (LocMod.shift hT v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LocMod.shift_invShift, ← ih,
      LocMod.invShift_shift]

/-- Functorial map `LocMod T₁ hT₁ →ₗ[F] LocMod T₂ hT₂` induced by a `T`-equivariant linear map. -/
def LocMod.map {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (φ : M₁ →ₗ[F] M₂) (hcomm : ∀ m, φ (T₁ m) = T₂ (φ m)) :
    LocMod T₁ hT₁ →ₗ[F] LocMod T₂ hT₂ where
  toFun := Quotient.lift (fun a ↦ LocMod.mk (hT := hT₂) (φ a.1) a.2) fun a b h ↦ by
    change (T₁ ^ b.2) a.1 = (T₁ ^ a.2) b.1 at h
    have hpow (n : ℕ) (m : M₁) : φ ((T₁ ^ n) m) = (T₂ ^ n) (φ m) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm, ih]
    rw [LocMod.mk_eq_iff, ← hpow, ← hpow, h]
  map_add' x y := by
    induction x, y using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
    have hpow (n : ℕ) (m : M₁) : φ ((T₁ ^ n) m) = (T₂ ^ n) (φ m) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm, ih]
    rw [LocMod.mk_add]
    change LocMod.mk (hT := hT₂) (φ ((T₁ ^ k₂) m₁ + (T₁ ^ k₁) m₂)) (k₁ + k₂) =
      LocMod.mk (hT := hT₂) (φ m₁) k₁ + LocMod.mk (hT := hT₂) (φ m₂) k₂
    rw [LocMod.mk_add, map_add, hpow, hpow]
  map_smul' c x := by
    induction x using LocMod.ind with | h m k =>
    rw [LocMod.smul_mk]
    change LocMod.mk (hT := hT₂) (φ (c • m)) k = c • LocMod.mk (hT := hT₂) (φ m) k
    rw [LocMod.smul_mk, map_smul]

@[simp] theorem LocMod.map_mk {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (φ : M₁ →ₗ[F] M₂) (hcomm : ∀ m, φ (T₁ m) = T₂ (φ m)) (m : M₁) (k : ℕ) :
    LocMod.map hT₁ hT₂ φ hcomm (LocMod.mk (hT := hT₁) m k) = LocMod.mk (hT := hT₂) (φ m) k := by
  unfold LocMod.map; rfl

/-- Universal extension of an `F`-linear map `ι : M₁ →ₗ[F] LocMod T₂ hT₂` intertwining `T₁` with
`LocMod.shift hT₂` to `LocMod T₁ hT₁ →ₗ[F] LocMod T₂ hT₂`. -/
def LocMod.extend {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (ι : M₁ →ₗ[F] LocMod T₂ hT₂) (hιT : ∀ m, ι (T₁ m) = LocMod.shift hT₂ (ι m)) :
    LocMod T₁ hT₁ →ₗ[F] LocMod T₂ hT₂ where
  toFun := Quotient.lift (fun a ↦ ((LocMod.invShift hT₂) ^ a.2) (ι a.1)) fun a b h ↦ by
    change (T₁ ^ b.2) a.1 = (T₁ ^ a.2) b.1 at h
    have hpow (k : ℕ) (m : M₁) : ι ((T₁ ^ k) m) = ((LocMod.shift hT₂) ^ k) (ι m) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hιT, ih]
    apply end_pow_injective (LocMod.shift_injective hT₂) (a.2 + b.2)
    have hL : ((LocMod.shift hT₂) ^ (a.2 + b.2)) (((LocMod.invShift hT₂) ^ a.2) (ι a.1)) =
        ((LocMod.shift hT₂) ^ b.2) (ι a.1) := by
      rw [add_comm, pow_add, mul_apply_eq_comp, LocMod.shift_pow_invShift_pow]
    have hR : ((LocMod.shift hT₂) ^ (a.2 + b.2)) (((LocMod.invShift hT₂) ^ b.2) (ι b.1)) =
        ((LocMod.shift hT₂) ^ a.2) (ι b.1) := by
      rw [pow_add, mul_apply_eq_comp, LocMod.shift_pow_invShift_pow]
    rw [hL, hR, ← hpow, ← hpow, h]
  map_add' u₁ u₂ := by
    induction u₁, u₂ using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
    have hpow (k : ℕ) (m : M₁) : ι ((T₁ ^ k) m) = ((LocMod.shift hT₂) ^ k) (ι m) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hιT, ih]
    rw [LocMod.mk_add]
    change ((LocMod.invShift hT₂) ^ (k₁ + k₂)) (ι ((T₁ ^ k₂) m₁ + (T₁ ^ k₁) m₂)) =
      ((LocMod.invShift hT₂) ^ k₁) (ι m₁) + ((LocMod.invShift hT₂) ^ k₂) (ι m₂)
    rw [map_add, map_add, hpow, hpow]
    have h1 : ((LocMod.invShift hT₂) ^ (k₁ + k₂)) (((LocMod.shift hT₂) ^ k₂) (ι m₁)) =
        ((LocMod.invShift hT₂) ^ k₁) (ι m₁) := by
      rw [pow_add, mul_apply_eq_comp, LocMod.invShift_pow_shift_pow]
    have h2 : ((LocMod.invShift hT₂) ^ (k₁ + k₂)) (((LocMod.shift hT₂) ^ k₁) (ι m₂)) =
        ((LocMod.invShift hT₂) ^ k₂) (ι m₂) := by
      rw [add_comm, pow_add, mul_apply_eq_comp, LocMod.invShift_pow_shift_pow]
    rw [h1, h2]
  map_smul' c u := by
    induction u using LocMod.ind with | h m k =>
    rw [LocMod.smul_mk]
    change ((LocMod.invShift hT₂) ^ k) (ι (c • m)) = c • ((LocMod.invShift hT₂) ^ k) (ι m)
    rw [map_smul, map_smul]

@[simp] theorem LocMod.extend_mk {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (ι : M₁ →ₗ[F] LocMod T₂ hT₂) (hιT : ∀ m, ι (T₁ m) = LocMod.shift hT₂ (ι m))
    (m : M₁) (k : ℕ) :
    LocMod.extend hT₁ hT₂ ι hιT (LocMod.mk (hT := hT₁) m k) =
      ((LocMod.invShift hT₂) ^ k) (ι m) := by
  unfold LocMod.extend; rfl

theorem LocMod.extend_shift {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (ι : M₁ →ₗ[F] LocMod T₂ hT₂) (hιT : ∀ m, ι (T₁ m) = LocMod.shift hT₂ (ι m))
    (v : LocMod T₁ hT₁) :
    LocMod.extend hT₁ hT₂ ι hιT (LocMod.shift hT₁ v) =
      LocMod.shift hT₂ (LocMod.extend hT₁ hT₂ ι hιT v) := by
  induction v using LocMod.ind with | h m k =>
  rw [LocMod.shift_mk, LocMod.extend_mk, LocMod.extend_mk, hιT, LocMod.shift_invShift_pow]

theorem LocMod.extend_invShift {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (ι : M₁ →ₗ[F] LocMod T₂ hT₂) (hιT : ∀ m, ι (T₁ m) = LocMod.shift hT₂ (ι m))
    (v : LocMod T₁ hT₁) :
    LocMod.extend hT₁ hT₂ ι hιT (LocMod.invShift hT₁ v) =
      LocMod.invShift hT₂ (LocMod.extend hT₁ hT₂ ι hιT v) := by
  induction v using LocMod.ind with | h m k =>
  rw [LocMod.invShift_mk, LocMod.extend_mk, LocMod.extend_mk, pow_succ', mul_apply_eq_comp]

theorem LocMod.extend_injective {F : Type*} [Field F] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {T₁ : Module.End F M₁} (hT₁ : Function.Injective T₁)
    {T₂ : Module.End F M₂} (hT₂ : Function.Injective T₂)
    (ι : M₁ →ₗ[F] LocMod T₂ hT₂) (hιT : ∀ m, ι (T₁ m) = LocMod.shift hT₂ (ι m))
    (hι_inj : Function.Injective ι) :
    Function.Injective (LocMod.extend hT₁ hT₂ ι hιT) := fun v₁ v₂ h ↦ by
  have hpow (k : ℕ) (m : M₁) : ι ((T₁ ^ k) m) = ((LocMod.shift hT₂) ^ k) (ι m) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hιT, ih]
  revert h
  induction v₁, v₂ using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
  intro h'
  have h2 := congrArg ((LocMod.shift hT₂) ^ (k₁ + k₂)) h'
  rw [LocMod.extend_mk, LocMod.extend_mk] at h2
  have hL : ((LocMod.shift hT₂) ^ (k₁ + k₂)) (((LocMod.invShift hT₂) ^ k₁) (ι m₁)) =
      ((LocMod.shift hT₂) ^ k₂) (ι m₁) := by
    rw [add_comm, pow_add, mul_apply_eq_comp, LocMod.shift_pow_invShift_pow]
  have hR : ((LocMod.shift hT₂) ^ (k₁ + k₂)) (((LocMod.invShift hT₂) ^ k₂) (ι m₂)) =
      ((LocMod.shift hT₂) ^ k₁) (ι m₂) := by
    rw [pow_add, mul_apply_eq_comp, LocMod.shift_pow_invShift_pow]
  rw [hL, hR, ← hpow, ← hpow] at h2
  exact LocMod.mk_eq_iff.mpr (hι_inj h2)

end LocModSection

/-! ### 3. Mathieu's Twisted Lie Algebra Action `twistAct` -/

section MathieuFunctor

variable {K : Type} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

/-- Left commutation formula for any `F`-linear `L`-module `M`:
`⁅x, T^n m⁆ = ∑_{j=0}^n (-1)^j C(n, j) • T^{n - j} ⁅(ad f)^j x, m⁆` where `T v = ⁅f, v⁆`. -/
private lemma lie_ad_comm_pow {F : Type*} [Field F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (n : ℕ) (x : L) (m : M) :
    let T : Module.End F M :=
      { toFun := fun v ↦ ⁅f, v⁆
        map_add' := fun v₁ v₂ ↦ lie_add f v₁ v₂
        map_smul' := fun a v ↦ hFsmul a f v }
    ⁅x, (T ^ n) m⁆ = ∑ j ∈ Finset.range (n + 1),
      ((-1 : F) ^ j * (n.choose j : F)) • (T ^ (n - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆ := by
  intro T
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hstep : ⁅x, (T ^ (n + 1)) m⁆ =
        T ⁅x, (T ^ n) m⁆ - ⁅LieAlgebra.ad K L f x, (T ^ n) m⁆ := by
      have hpow : (T ^ (n + 1)) m = ⁅f, (T ^ n) m⁆ := by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      rw [hpow]
      change ⁅x, ⁅f, (T ^ n) m⁆⁆ = ⁅f, ⁅x, (T ^ n) m⁆⁆ - ⁅⁅f, x⁆, (T ^ n) m⁆
      rw [lie_lie]; abel
    rw [hstep, ih x, ih (LieAlgebra.ad K L f x), map_sum]
    have hTsum : ∑ j ∈ Finset.range (n + 1),
          T (((-1 : F) ^ j * (n.choose j : F)) •
            (T ^ (n - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆) =
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : F) ^ j * (n.choose j : F)) •
            (T ^ (n + 1 - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_smul]; congr 1
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ', mul_apply_eq_comp]
    rw [hTsum]
    have hshift :
        -∑ j ∈ Finset.range (n + 1),
          ((-1 : F) ^ j * (n.choose j : F)) •
            (T ^ (n - j)) ⁅((LieAlgebra.ad K L f) ^ j) (LieAlgebra.ad K L f x), m⁆ =
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : F) ^ (j + 1) * (n.choose j : F)) •
            (T ^ (n + 1 - (j + 1))) ⁅((LieAlgebra.ad K L f) ^ (j + 1)) x, m⁆ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_smul, pow_succ, show n + 1 - (j + 1) = n - j by omega,
        show ((LieAlgebra.ad K L f) ^ (j + 1)) x =
          ((LieAlgebra.ad K L f) ^ j) (LieAlgebra.ad K L f x) by
          rw [pow_succ, mul_apply_eq_comp]]
      congr 1; ring
    rw [sub_eq_add_neg, hshift]
    let g : ℕ → M := fun j ↦
      (T ^ (n + 1 - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆
    have hL : ∑ j ∈ Finset.range (n + 1), ((-1 : F) ^ j * (n.choose j : F)) • g j =
        (1 : F) • g 0 + ∑ j ∈ Finset.range n,
          ((-1 : F) ^ (j + 1) * (n.choose (j + 1) : F)) • g (j + 1) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hR : ∑ j ∈ Finset.range (n + 1), ((-1 : F) ^ (j + 1) * (n.choose j : F)) • g (j + 1) =
        (∑ j ∈ Finset.range n, ((-1 : F) ^ (j + 1) * (n.choose j : F)) • g (j + 1)) +
          ((-1 : F) ^ (n + 1) * (1 : F)) • g (n + 1) := by
      rw [Finset.sum_range_succ]; simp
    have hRHS : ∑ j ∈ Finset.range (n + 2), ((-1 : F) ^ j * ((n + 1).choose j : F)) • g j =
        (1 : F) • g 0 +
        (∑ j ∈ Finset.range n, ((-1 : F) ^ (j + 1) * ((n + 1).choose (j + 1) : F)) • g (j + 1)) +
          ((-1 : F) ^ (n + 1) * (1 : F)) • g (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [add_comm]
    change (∑ j ∈ Finset.range (n + 1), ((-1 : F) ^ j * (n.choose j : F)) • g j) +
      (∑ j ∈ Finset.range (n + 1), ((-1 : F) ^ (j + 1) * (n.choose j : F)) • g (j + 1)) =
      ∑ j ∈ Finset.range (n + 2), ((-1 : F) ^ j * ((n + 1).choose j : F)) • g j
    rw [hL, hR, hRHS]
    have hmid :
        (∑ j ∈ Finset.range n, ((-1 : F) ^ (j + 1) * (n.choose (j + 1) : F)) • g (j + 1)) +
        (∑ j ∈ Finset.range n, ((-1 : F) ^ (j + 1) * (n.choose j : F)) • g (j + 1)) =
        ∑ j ∈ Finset.range n, ((-1 : F) ^ (j + 1) * ((n + 1).choose (j + 1) : F)) • g (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]; congr 1; ring
    rw [← hmid]; abel

/-- Numerator of Mathieu's `z`-twisted action of `x : L` on `mk m k` (with denominator `k + N`). -/
noncomputable def twistNum {F : Type*} [Field F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (f : L) (T : Module.End F M) (N : ℕ) (z : F) (x : L) (m : M) (k : ℕ) : M :=
  ∑ j ∈ Finset.range (N + 1),
    (normAscPoch F j).eval (z + (k : F)) • (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆

theorem twistNum_def {F : Type*} [Field F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (f : L) (T : Module.End F M) (N : ℕ) (z : F) (x : L) (m : M) (k : ℕ) :
    twistNum (K := K) f T N z x m k =
      ∑ j ∈ Finset.range (N + 1),
        (normAscPoch F j).eval (z + (k : F)) •
          (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆ := by
  rw [twistNum]

/-- Evaluation of `twistNum` at `z = -(n : F)` for any `k ≤ n`. -/
private lemma mk_twistNum_neg_nat {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (x : L) (m : M) (k n : ℕ) (hn : k ≤ n) :
    LocMod.mk (hT := hT) (twistNum (K := K) f T N (-(n : F)) x m k) (k + N) =
      LocMod.mk (hT := hT) ⁅x, (T ^ (n - k)) m⁆ n := by
  have hT_eq : T =
      { toFun := fun v ↦ ⁅f, v⁆
        map_add' := fun v₁ v₂ ↦ lie_add f v₁ v₂
        map_smul' := fun a v ↦ hFsmul a f v } := LinearMap.ext hTdef
  rw [LocMod.mk_eq_iff]
  have hsub : (-(n : F)) + (k : F) = -((n - k : ℕ) : F) := by rw [Nat.cast_sub hn]; ring
  have hcomm := lie_ad_comm_pow (K := K) (F := F) hFsmul f (n - k) x m
  rw [← hT_eq] at hcomm
  rw [hcomm, twistNum, map_sum, map_sum]
  have hkill (j : ℕ) (hj : N + 1 ≤ j) : ((LieAlgebra.ad K L f) ^ j) x = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, pow_add, mul_apply_eq_comp, hN x, map_zero]
  let M0 := min N (n - k)
  have hL :
      ∑ j ∈ Finset.range (N + 1),
        (T ^ n) ((normAscPoch F j).eval (-(n : F) + (k : F)) •
          (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆) =
      ∑ j ∈ Finset.range (M0 + 1),
        (T ^ n) ((normAscPoch F j).eval (-(n : F) + (k : F)) •
          (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left N (n - k))))
      fun j hj1 hj2 ↦ ?_).symm
    have hj_gt : n - k < j := by
      have h1 : j < N + 1 := Finset.mem_range.mp hj1
      have h2 : ¬ j < min N (n - k) + 1 := fun hc ↦ hj2 (Finset.mem_range.mpr hc)
      omega
    rw [hsub, normAscPoch_eval_neg_nat, Nat.choose_eq_zero_of_lt hj_gt, Nat.cast_zero, mul_zero,
      zero_smul, map_zero]
  have hR :
      ∑ j ∈ Finset.range (n - k + 1),
        (T ^ (k + N)) (((-1 : F) ^ j * ((n - k).choose j : F)) •
          (T ^ (n - k - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆) =
      ∑ j ∈ Finset.range (M0 + 1),
        (T ^ (k + N)) (((-1 : F) ^ j * ((n - k).choose j : F)) •
          (T ^ (n - k - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right N (n - k))))
      fun j hj1 hj2 ↦ ?_).symm
    have hge : N + 1 ≤ j := by
      have h1 : j < n - k + 1 := Finset.mem_range.mp hj1
      have h2 : ¬ j < min N (n - k) + 1 := fun hc ↦ hj2 (Finset.mem_range.mpr hc)
      omega
    rw [hkill j hge, zero_lie, map_zero, smul_zero, map_zero]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < min N (n - k) + 1 := Finset.mem_range.mp hj
  have hjle : j ≤ N ∧ j ≤ n - k := ⟨by omega, by omega⟩
  rw [hsub, normAscPoch_eval_neg_nat, map_smul, map_smul, ← mul_apply_eq_comp, ← pow_add,
    ← mul_apply_eq_comp, ← pow_add]
  have hexp : n + (N - j) = k + N + (n - k - j) := by omega
  rw [hexp]

/-- **Mathieu's `z`-twisted action** `x ↦ (LocMod T hT →ₗ[F] LocMod T hT)`. -/
noncomputable def twistAct {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (x : L) : LocMod T hT →ₗ[F] LocMod T hT where
  toFun := Quotient.lift
    (fun a ↦ LocMod.mk (hT := hT) (twistNum (K := K) f T N z x a.1 a.2) (a.2 + N))
    fun a b h ↦ by
      change (T ^ b.2) a.1 = (T ^ a.2) b.1 at h
      rw [LocMod.mk_eq_iff, ← sub_eq_zero]
      let P : Fin 2 × Fin (N + 1) → Polynomial F := fun p ↦
        if p.1 = 0 then (normAscPoch F p.2.1).comp (Polynomial.X + Polynomial.C (a.2 : F))
        else -(normAscPoch F p.2.1).comp (Polynomial.X + Polynomial.C (b.2 : F))
      let v : Fin 2 × Fin (N + 1) → M := fun p ↦
        if p.1 = 0 then (T ^ (b.2 + N)) ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, a.1⁆)
        else (T ^ (a.2 + N)) ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, b.1⁆)
      have hcomb (t : F) :
          (T ^ (b.2 + N)) (twistNum (K := K) f T N t x a.1 a.2) -
          (T ^ (a.2 + N)) (twistNum (K := K) f T N t x b.1 b.2) =
          ∑ p : Fin 2 × Fin (N + 1), (P p).eval t • v p := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [P, v, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
          Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg, twistNum, map_sum,
          map_smul]
        congr 1 <;> exact (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
      rw [hcomb z]
      refine eval_sum_smul_eq_zero_of_forall_neg_nat Finset.univ P v (a.2 + b.2) (fun n hn ↦ ?_) z
      rw [← hcomb, sub_eq_zero, ← LocMod.mk_eq_iff (hT := hT),
        mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x a.1 a.2 n (by omega),
        mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x b.1 b.2 n (by omega)]
      congr 2
      rw [show n - a.2 = (n - a.2 - b.2) + b.2 by omega, pow_add, mul_apply_eq_comp, h,
        ← mul_apply_eq_comp, ← pow_add, show n - a.2 - b.2 + a.2 = n - b.2 by omega]
  map_add' u v := by
    induction u, v using LocMod.ind₂ with | h m₁ k₁ m₂ k₂ =>
    rw [LocMod.mk_add]
    change LocMod.mk (hT := hT)
        (twistNum (K := K) f T N z x ((T ^ k₂) m₁ + (T ^ k₁) m₂) (k₁ + k₂))
        (k₁ + k₂ + N) =
      LocMod.mk (hT := hT) (twistNum (K := K) f T N z x m₁ k₁) (k₁ + N) +
        LocMod.mk (hT := hT) (twistNum (K := K) f T N z x m₂ k₂) (k₂ + N)
    rw [LocMod.mk_add, LocMod.mk_eq_iff, ← sub_eq_zero]
    let P : Fin 3 × Fin (N + 1) → Polynomial F := fun p ↦
      if p.1 = 0 then (normAscPoch F p.2.1).comp (Polynomial.X + Polynomial.C ((k₁ + k₂ : ℕ) : F))
      else if p.1 = 1 then -(normAscPoch F p.2.1).comp (Polynomial.X + Polynomial.C (k₁ : F))
      else -(normAscPoch F p.2.1).comp (Polynomial.X + Polynomial.C (k₂ : F))
    let w : Fin 3 × Fin (N + 1) → M := fun p ↦
      if p.1 = 0 then (T ^ (k₁ + N + (k₂ + N)))
        ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, (T ^ k₂) m₁ + (T ^ k₁) m₂⁆)
      else if p.1 = 1 then (T ^ (k₁ + k₂ + N))
        ((T ^ (k₂ + N)) ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, m₁⁆))
      else (T ^ (k₁ + k₂ + N))
        ((T ^ (k₁ + N)) ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, m₂⁆))
    have hcomb (t : F) :
        (T ^ (k₁ + N + (k₂ + N)))
          (twistNum (K := K) f T N t x ((T ^ k₂) m₁ + (T ^ k₁) m₂) (k₁ + k₂)) -
        (T ^ (k₁ + k₂ + N))
          ((T ^ (k₂ + N)) (twistNum (K := K) f T N t x m₁ k₁) +
           (T ^ (k₁ + N)) (twistNum (K := K) f T N t x m₂ k₂)) =
        ∑ p : Fin 3 × Fin (N + 1), (P p).eval t • w p := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [P, w, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
        Fin.reduceEq, Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, neg_smul, Finset.sum_neg_distrib, twistNum,
        map_add, map_sum, map_smul]
      rw [← Fin.sum_univ_eq_sum_range (f := fun j ↦
          Polynomial.eval (t + ((k₁ + k₂ : ℕ) : F)) (normAscPoch F j) •
            (T ^ (k₁ + N + (k₂ + N)))
              ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, (T ^ k₂) m₁ + (T ^ k₁) m₂⁆)),
        ← Fin.sum_univ_eq_sum_range (f := fun j ↦
          Polynomial.eval (t + (k₁ : F)) (normAscPoch F j) •
            (T ^ (k₁ + k₂ + N)) ((T ^ (k₂ + N))
              ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m₁⁆))),
        ← Fin.sum_univ_eq_sum_range (f := fun j ↦
          Polynomial.eval (t + (k₂ : F)) (normAscPoch F j) •
            (T ^ (k₁ + k₂ + N)) ((T ^ (k₁ + N))
              ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m₂⁆)))]
      abel
    rw [hcomb z]
    refine eval_sum_smul_eq_zero_of_forall_neg_nat Finset.univ P w (k₁ + k₂) (fun n hn ↦ ?_) z
    rw [← hcomb, sub_eq_zero, ← LocMod.mk_eq_iff (hT := hT), ← LocMod.mk_add,
      mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x _ (k₁ + k₂) n (by omega),
      mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x m₁ k₁ n (by omega),
      mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x m₂ k₂ n (by omega),
      LocMod.mk_add_same]
    congr 1
    rw [map_add, lie_add, ← mul_apply_eq_comp, ← pow_add, ← mul_apply_eq_comp, ← pow_add,
      show n - (k₁ + k₂) + k₂ = n - k₁ by omega,
      show n - (k₁ + k₂) + k₁ = n - k₂ by omega]
  map_smul' c u := by
    induction u using LocMod.ind with | h m k =>
    rw [LocMod.smul_mk]
    change LocMod.mk (hT := hT) (twistNum (K := K) f T N z x (c • m) k) (k + N) =
      c • LocMod.mk (hT := hT) (twistNum (K := K) f T N z x m k) (k + N)
    rw [LocMod.smul_mk]
    congr 1
    simp only [twistNum, hFsmul, map_smul, Finset.smul_sum, smul_comm c]

theorem twistAct_mk {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (x : L) (m : M) (k : ℕ) :
    twistAct (K := K) hFsmul f T hTdef hT N hN z x (LocMod.mk (hT := hT) m k) =
      LocMod.mk (hT := hT) (twistNum (K := K) f T N z x m k) (k + N) := by
  unfold twistAct LocMod.mk; rfl

theorem twistAct_neg_nat {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (x : L) (m : M) (k n : ℕ) (hn : k ≤ n) :
    twistAct (K := K) hFsmul f T hTdef hT N hN (-(n : F)) x (LocMod.mk (hT := hT) m k) =
      LocMod.mk (hT := hT) ⁅x, (T ^ (n - k)) m⁆ n := by
  rw [twistAct_mk]
  exact mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x m k n hn

theorem twistAct_zero_mk_zero {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (x : L) (m : M) :
    twistAct (K := K) hFsmul f T hTdef hT N hN 0 x (LocMod.mk (hT := hT) m 0) =
      LocMod.mk (hT := hT) ⁅x, m⁆ 0 := by
  simpa using twistAct_neg_nat hFsmul f T hTdef hT N hN x m 0 0 le_rfl

theorem twistAct_f {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (v : LocMod T hT) :
    twistAct (K := K) hFsmul f T hTdef hT N hN z f v = LocMod.shift hT v := by
  induction v using LocMod.ind with | h m k =>
  rw [twistAct_mk, LocMod.shift_mk, twistNum, Finset.sum_eq_single 0]
  · simp only [normAscPoch_zero, Polynomial.eval_one, one_smul, Nat.sub_zero, pow_zero,
      one_apply_eq_self, ← hTdef]
    exact LocMod.mk_pow_add (T m) k N
  · intro j _ hj0
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, lie_self, map_zero, zero_lie, map_zero,
      smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0

theorem twistAct_add_lie {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (x y : L) (v : LocMod T hT) :
    twistAct (K := K) hFsmul f T hTdef hT N hN z (x + y) v =
      twistAct (K := K) hFsmul f T hTdef hT N hN z x v +
        twistAct (K := K) hFsmul f T hTdef hT N hN z y v := by
  induction v using LocMod.ind with | h m k =>
  rw [twistAct_mk, twistAct_mk, twistAct_mk, LocMod.mk_add_same]
  congr 1
  simp only [twistNum, map_add, add_lie, smul_add, Finset.sum_add_distrib]

theorem twistAct_smul_lie {F : Type*} [Field F] [CharZero F] [Algebra K F]
    {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    [LieRingModule L M] [LieModule K L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (c : K) (x : L) (v : LocMod T hT) :
    twistAct (K := K) hFsmul f T hTdef hT N hN z (c • x) v =
      algebraMap K F c • twistAct (K := K) hFsmul f T hTdef hT N hN z x v := by
  induction v using LocMod.ind with | h m k =>
  rw [twistAct_mk, twistAct_mk, LocMod.smul_mk]
  congr 1
  simp only [twistNum, map_smul, smul_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← algebraMap_smul F c, map_smul, smul_comm]

/-- `twistAct` preserves Lie brackets: `⁅x, y⁆ ★_z v = x ★_z (y ★_z v) - y ★_z (x ★_z v)`. -/
theorem twistAct_lie {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (x y : L) (v : LocMod T hT) :
    twistAct (K := K) hFsmul f T hTdef hT N hN z ⁅x, y⁆ v =
      twistAct (K := K) hFsmul f T hTdef hT N hN z x
        (twistAct (K := K) hFsmul f T hTdef hT N hN z y v) -
      twistAct (K := K) hFsmul f T hTdef hT N hN z y
        (twistAct (K := K) hFsmul f T hTdef hT N hN z x v) := by
  induction v using LocMod.ind with | h m k =>
  rw [twistAct_mk, twistAct_mk, twistAct_mk, twistAct_mk, twistAct_mk, LocMod.mk_sub_same,
    LocMod.mk_eq_iff, ← sub_eq_zero]
  let idx := Sum (Fin (N + 1)) (Fin 2 × Fin (N + 1) × Fin (N + 1))
  let P : idx → Polynomial F := fun p ↦ match p with
    | Sum.inl j => (normAscPoch F j.1).comp (Polynomial.X + Polynomial.C (k : F))
    | Sum.inr (0, i, j) =>
        -((normAscPoch F i.1).comp (Polynomial.X + Polynomial.C ((k + N : ℕ) : F)) *
          (normAscPoch F j.1).comp (Polynomial.X + Polynomial.C (k : F)))
    | Sum.inr (1, i, j) =>
        (normAscPoch F i.1).comp (Polynomial.X + Polynomial.C ((k + N : ℕ) : F)) *
          (normAscPoch F j.1).comp (Polynomial.X + Polynomial.C (k : F))
  let w : idx → M := fun p ↦ match p with
    | Sum.inl j =>
        (T ^ (k + N + N)) ((T ^ (N - j.1)) ⁅((LieAlgebra.ad K L f) ^ j.1) ⁅x, y⁆, m⁆)
    | Sum.inr (0, i, j) =>
        (T ^ (k + N)) ((T ^ (N - i.1)) ⁅((LieAlgebra.ad K L f) ^ i.1) x,
          (T ^ (N - j.1)) ⁅((LieAlgebra.ad K L f) ^ j.1) y, m⁆⁆)
    | Sum.inr (1, i, j) =>
        (T ^ (k + N)) ((T ^ (N - i.1)) ⁅((LieAlgebra.ad K L f) ^ i.1) y,
          (T ^ (N - j.1)) ⁅((LieAlgebra.ad K L f) ^ j.1) x, m⁆⁆)
  have hcomb (t : F) :
      (T ^ (k + N + N)) (twistNum (K := K) f T N t ⁅x, y⁆ m k) -
      (T ^ (k + N))
        (twistNum (K := K) f T N t x (twistNum (K := K) f T N t y m k) (k + N) -
         twistNum (K := K) f T N t y (twistNum (K := K) f T N t x m k) (k + N)) =
      ∑ p : idx, (P p).eval t • w p := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [P, w, Fintype.sum_prod_type, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      neg_smul, Finset.sum_neg_distrib, twistNum, map_sub, map_sum, map_smul, lie_sum, hFsmul,
      Finset.smul_sum, smul_smul]
    have h1 :
        ∑ j : Fin (N + 1),
            Polynomial.eval (t + (k : F)) (normAscPoch F j) •
              (T ^ (k + N + N)) ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ (j : ℕ)) ⁅x, y⁆, m⁆) =
        ∑ j ∈ Finset.range (N + 1),
            Polynomial.eval (t + (k : F)) (normAscPoch F j) •
              (T ^ (k + N + N)) ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) ⁅x, y⁆, m⁆) :=
      Fin.sum_univ_eq_sum_range (fun j ↦
        Polynomial.eval (t + (k : F)) (normAscPoch F j) •
          (T ^ (k + N + N)) ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) ⁅x, y⁆, m⁆)) (N + 1)
    have h2 (u v : L) :
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            (Polynomial.eval (t + ((k + N : ℕ) : F)) (normAscPoch F i) *
              Polynomial.eval (t + (k : F)) (normAscPoch F j)) •
              (T ^ (k + N)) ((T ^ (N - i)) ⁅((LieAlgebra.ad K L f) ^ (i : ℕ)) u,
                (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ (j : ℕ)) v, m⁆⁆) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (Polynomial.eval (t + ((k + N : ℕ) : F)) (normAscPoch F i) *
              Polynomial.eval (t + (k : F)) (normAscPoch F j)) •
              (T ^ (k + N)) ((T ^ (N - i)) ⁅((LieAlgebra.ad K L f) ^ i) u,
                (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) v, m⁆⁆) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin (N + 1),
        (Polynomial.eval (t + ((k + N : ℕ) : F)) (normAscPoch F i) *
          Polynomial.eval (t + (k : F)) (normAscPoch F j)) •
          (T ^ (k + N)) ((T ^ (N - i)) ⁅((LieAlgebra.ad K L f) ^ i) u,
            (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ (j : ℕ)) v, m⁆⁆)) (N + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦
        (Polynomial.eval (t + ((k + N : ℕ) : F)) (normAscPoch F i) *
          Polynomial.eval (t + (k : F)) (normAscPoch F j)) •
          (T ^ (k + N)) ((T ^ (N - i)) ⁅((LieAlgebra.ad K L f) ^ i) u,
            (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) v, m⁆⁆)) (N + 1)
    rw [h1, h2 x y, h2 y x]
    abel
  rw [hcomb z]
  refine eval_sum_smul_eq_zero_of_forall_neg_nat Finset.univ P w k (fun n hn ↦ ?_) z
  rw [← hcomb, sub_eq_zero, ← LocMod.mk_eq_iff (hT := hT), ← LocMod.mk_sub_same]
  change twistAct (K := K) hFsmul f T hTdef hT N hN (-(n : F)) ⁅x, y⁆ (LocMod.mk m k) =
    twistAct (K := K) hFsmul f T hTdef hT N hN (-(n : F)) x
      (twistAct (K := K) hFsmul f T hTdef hT N hN (-(n : F)) y (LocMod.mk m k)) -
    twistAct (K := K) hFsmul f T hTdef hT N hN (-(n : F)) y
      (twistAct (K := K) hFsmul f T hTdef hT N hN (-(n : F)) x (LocMod.mk m k))
  rw [twistAct_neg_nat hFsmul f T hTdef hT N hN ⁅x, y⁆ m k n hn,
    twistAct_neg_nat hFsmul f T hTdef hT N hN y m k n hn,
    twistAct_neg_nat hFsmul f T hTdef hT N hN x m k n hn,
    twistAct_neg_nat hFsmul f T hTdef hT N hN x _ n n le_rfl,
    twistAct_neg_nat hFsmul f T hTdef hT N hN y _ n n le_rfl,
    Nat.sub_self, pow_zero, one_apply_eq_self, one_apply_eq_self, LocMod.mk_sub_same, lie_lie]

/-- Shift equivariance: `shift^r (x ★_{z - r} v) = x ★_z (shift^r v)`. -/
theorem twistAct_shift_pow {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (r : ℕ) (x : L) (v : LocMod T hT) :
    ((LocMod.shift hT) ^ r)
        (twistAct (K := K) hFsmul f T hTdef hT N hN (z - (r : F)) x v) =
      twistAct (K := K) hFsmul f T hTdef hT N hN z x (((LocMod.shift hT) ^ r) v) := by
  induction v using LocMod.ind with | h m k =>
  rw [LocMod.shift_pow_mk, twistAct_mk, LocMod.shift_pow_mk, twistAct_mk, LocMod.mk_eq_iff,
    ← sub_eq_zero]
  let P : Fin 2 × Fin (N + 1) → Polynomial F := fun p ↦
    if p.1 = 0 then
      (normAscPoch F p.2.1).comp (Polynomial.X - Polynomial.C (r : F) + Polynomial.C (k : F))
    else -(normAscPoch F p.2.1).comp (Polynomial.X + Polynomial.C (k : F))
  let w : Fin 2 × Fin (N + 1) → M := fun p ↦
    if p.1 = 0 then
      (T ^ (k + N)) ((T ^ r) ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, m⁆))
    else
      (T ^ (k + N)) ((T ^ (N - p.2.1)) ⁅((LieAlgebra.ad K L f) ^ p.2.1) x, (T ^ r) m⁆)
  have hcomb (t : F) :
      (T ^ (k + N)) ((T ^ r) (twistNum (K := K) f T N (t - (r : F)) x m k)) -
      (T ^ (k + N)) (twistNum (K := K) f T N t x ((T ^ r) m) k) =
      ∑ p : Fin 2 × Fin (N + 1), (P p).eval t • w p := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [P, w, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
      Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
      twistNum, map_sum, map_smul]
    congr 1 <;> exact (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
  rw [hcomb z]
  refine eval_sum_smul_eq_zero_of_forall_neg_nat Finset.univ P w k (fun n hn ↦ ?_) z
  rw [← hcomb, sub_eq_zero, ← LocMod.mk_eq_iff (hT := hT), ← LocMod.shift_pow_mk,
    ← twistAct_mk hFsmul f T hTdef hT N hN, ← twistAct_mk hFsmul f T hTdef hT N hN]
  have hnr : -(n : F) - (r : F) = -((n + r : ℕ) : F) := by push_cast; ring
  rw [hnr, twistAct_neg_nat hFsmul f T hTdef hT N hN x m k (n + r) (by omega),
    twistAct_neg_nat hFsmul f T hTdef hT N hN x ((T ^ r) m) k n hn, LocMod.shift_pow_mk,
    LocMod.mk_pow_add, ← mul_apply_eq_comp, ← pow_add, show n - k + r = n + r - k by omega]

/-- Two-parameter composition law for Mathieu twisting:
`x ★_{z₁ + z₂} v = ∑_{j=0}^N p_j(z₂) • invShift^j (((ad f)^j x) ★_{z₁} v)`. -/
theorem twistAct_add_param {F : Type*} [Field F] [CharZero F]
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z₁ z₂ : F) (x : L) (v : LocMod T hT) :
    twistAct (K := K) hFsmul f T hTdef hT N hN (z₁ + z₂) x v =
      ∑ j ∈ Finset.range (N + 1),
        (normAscPoch F j).eval z₂ •
          ((LocMod.invShift hT) ^ j)
            (twistAct (K := K) hFsmul f T hTdef hT N hN z₁ (((LieAlgebra.ad K L f) ^ j) x) v) := by
  induction v using LocMod.ind with | h m k =>
  have hsum_mk (t₁ t₂ : F) :
      ∑ j ∈ Finset.range (N + 1),
        (normAscPoch F j).eval t₂ •
          ((LocMod.invShift hT) ^ j)
            (twistAct (K := K) hFsmul f T hTdef hT N hN t₁
              (((LieAlgebra.ad K L f) ^ j) x) (LocMod.mk m k)) =
      LocMod.mk (hT := hT)
        (∑ j ∈ Finset.range (N + 1),
          (normAscPoch F j).eval t₂ •
            (T ^ (N - j))
              (twistNum (K := K) f T N t₁ (((LieAlgebra.ad K L f) ^ j) x) m k))
        (k + N + N) := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
        (normAscPoch F j).eval t₂ •
          ((LocMod.invShift hT) ^ j)
            (twistAct (K := K) hFsmul f T hTdef hT N hN t₁
              (((LieAlgebra.ad K L f) ^ j) x) (LocMod.mk m k)) =
        LocMod.mk (hT := hT)
          ((normAscPoch F j).eval t₂ •
            (T ^ (N - j))
              (twistNum (K := K) f T N t₁ (((LieAlgebra.ad K L f) ^ j) x) m k))
          (k + N + N) := by
      have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [twistAct_mk, LocMod.invShift_pow_mk, LocMod.smul_mk,
        show k + N + N = (k + N + j) + (N - j) by omega, ← map_smul, LocMod.mk_pow_add]
    rw [Finset.sum_congr rfl hterm]
    induction Finset.range (N + 1) using Finset.induction_on with
    | empty => simp [LocMod.mk_zero]
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ih, LocMod.mk_add_same]
  let D (t₁ t₂ : F) : M :=
    (T ^ (k + N + N)) (twistNum (K := K) f T N (t₁ + t₂) x m k) -
    (T ^ (k + N))
      (∑ j ∈ Finset.range (N + 1),
        (normAscPoch F j).eval t₂ •
          (T ^ (N - j))
            (twistNum (K := K) f T N t₁ (((LieAlgebra.ad K L f) ^ j) x) m k))
  suffices hD : D z₁ z₂ = 0 by
    rw [hsum_mk z₁ z₂, twistAct_mk, LocMod.mk_eq_iff]
    exact sub_eq_zero.mp hD
  have hstep1 (n₁ : ℕ) (hn₁ : k ≤ n₁) (t₂ : F) : D (-(n₁ : F)) t₂ = 0 := by
    let idx := Sum (Fin (N + 1)) (Fin (N + 1))
    let P : idx → Polynomial F := fun p ↦ match p with
      | Sum.inl i =>
          (normAscPoch F i.1).comp (Polynomial.X + Polynomial.C (-(n₁ : F) + (k : F)))
      | Sum.inr j => -(normAscPoch F j.1)
    let w : idx → M := fun p ↦ match p with
      | Sum.inl i =>
          (T ^ (k + N + N)) ((T ^ (N - i.1)) ⁅((LieAlgebra.ad K L f) ^ i.1) x, m⁆)
      | Sum.inr j =>
          (T ^ (k + N)) ((T ^ (N - j.1))
            (twistNum (K := K) f T N (-(n₁ : F)) (((LieAlgebra.ad K L f) ^ j.1) x) m k))
    have hcomb (t : F) : D (-(n₁ : F)) t = ∑ p : idx, (P p).eval t • w p := by
      rw [Fintype.sum_sum_type]
      simp only [D, P, w, Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
        twistNum, map_sum, map_smul]
      congr 1
      · rw [Fin.sum_univ_eq_sum_range (fun j ↦
            Polynomial.eval (t + (-(n₁ : F) + (k : F))) (normAscPoch F j) •
              (T ^ (k + N + N)) ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring
      · exact (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
    rw [hcomb t₂]
    refine eval_sum_smul_eq_zero_of_forall_neg_nat Finset.univ P w 0 (fun n₂ _ ↦ ?_) t₂
    rw [← hcomb, sub_eq_zero, ← LocMod.mk_eq_iff (hT := hT), ← hsum_mk (-(n₁ : F)) (-(n₂ : F)),
      ← twistAct_mk hFsmul f T hTdef hT N hN]
    have hsum_neg : -(n₁ : F) + -(n₂ : F) = -((n₁ + n₂ : ℕ) : F) := by push_cast; ring
    rw [hsum_neg, twistAct_neg_nat hFsmul f T hTdef hT N hN x m k (n₁ + n₂) (by omega)]
    have hterm_n (j : ℕ) (_ : j ∈ Finset.range (N + 1)) :
        (normAscPoch F j).eval (-(n₂ : F)) •
          ((LocMod.invShift hT) ^ j)
            (twistAct (K := K) hFsmul f T hTdef hT N hN (-(n₁ : F))
              (((LieAlgebra.ad K L f) ^ j) x) (LocMod.mk m k)) =
        (normAscPoch F j).eval (-(n₂ : F)) •
          LocMod.mk (hT := hT)
            ⁅((LieAlgebra.ad K L f) ^ j) x, (T ^ (n₁ - k)) m⁆ (n₁ + j) := by
      rw [twistAct_neg_nat hFsmul f T hTdef hT N hN _ m k n₁ hn₁, LocMod.invShift_pow_mk]
    rw [Finset.sum_congr rfl hterm_n]
    have hRHS_eq :
        ∑ j ∈ Finset.range (N + 1),
          (normAscPoch F j).eval (-(n₂ : F)) •
            LocMod.mk (hT := hT)
              ⁅((LieAlgebra.ad K L f) ^ j) x, (T ^ (n₁ - k)) m⁆ (n₁ + j) =
        LocMod.mk (hT := hT)
          (twistNum (K := K) f T N (-(n₂ : F)) x ((T ^ (n₁ - k)) m) 0) (n₁ + N) := by
      have hterm2 (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
          (normAscPoch F j).eval (-(n₂ : F)) •
            LocMod.mk (hT := hT)
              ⁅((LieAlgebra.ad K L f) ^ j) x, (T ^ (n₁ - k)) m⁆ (n₁ + j) =
          LocMod.mk (hT := hT)
            ((normAscPoch F j).eval (-(n₂ : F) + (0 : ℕ)) •
              (T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, (T ^ (n₁ - k)) m⁆) (n₁ + N) := by
        have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.cast_zero, add_zero, LocMod.smul_mk, show n₁ + N = (n₁ + j) + (N - j) by omega,
          ← map_smul, LocMod.mk_pow_add]
      rw [Finset.sum_congr rfl hterm2]
      change _ = LocMod.mk (hT := hT) (∑ j ∈ Finset.range (N + 1), _) (n₁ + N)
      induction Finset.range (N + 1) using Finset.induction_on with
      | empty => simp [LocMod.mk_zero]
      | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ih, LocMod.mk_add_same]
    rw [hRHS_eq]
    have hinv_n := congrArg ((LocMod.invShift hT) ^ n₁)
      (mk_twistNum_neg_nat hFsmul f T hTdef hT N hN x ((T ^ (n₁ - k)) m) 0 n₂ (Nat.zero_le _))
    simp only [LocMod.invShift_pow_mk, zero_add, Nat.sub_zero] at hinv_n
    rw [show n₁ + N = N + n₁ by omega, hinv_n, show n₂ + n₁ = n₁ + n₂ by omega,
      ← mul_apply_eq_comp, ← pow_add, show n₂ + (n₁ - k) = n₁ + n₂ - k by omega]
  let idx := Sum (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1))
  let P : idx → Polynomial F := fun p ↦ match p with
    | Sum.inl i => (normAscPoch F i.1).comp (Polynomial.X + Polynomial.C (z₂ + (k : F)))
    | Sum.inr (j, i) =>
        -(Polynomial.C ((normAscPoch F j.1).eval z₂) *
          (normAscPoch F i.1).comp (Polynomial.X + Polynomial.C (k : F)))
  let w : idx → M := fun p ↦ match p with
    | Sum.inl i =>
        (T ^ (k + N + N)) ((T ^ (N - i.1)) ⁅((LieAlgebra.ad K L f) ^ i.1) x, m⁆)
    | Sum.inr (j, i) =>
        (T ^ (k + N)) ((T ^ (N - j.1)) ((T ^ (N - i.1))
          ⁅((LieAlgebra.ad K L f) ^ i.1) (((LieAlgebra.ad K L f) ^ j.1) x), m⁆))
  have hcomb2 (t : F) : D t z₂ = ∑ p : idx, (P p).eval t • w p := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [D, P, w, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, twistNum, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    congr 1
    · rw [Fin.sum_univ_eq_sum_range (fun j ↦
          Polynomial.eval (t + (z₂ + (k : F))) (normAscPoch F j) •
            (T ^ (k + N + N)) ((T ^ (N - j)) ⁅((LieAlgebra.ad K L f) ^ j) x, m⁆))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring
    · rw [Fin.sum_univ_eq_sum_range (fun j ↦
          ∑ x_1 : Fin (N + 1),
            (Polynomial.eval z₂ (normAscPoch F j) *
              Polynomial.eval (t + (k : F)) (normAscPoch F x_1)) •
              (T ^ (k + N)) ((T ^ (N - j)) ((T ^ (N - x_1))
                ⁅((LieAlgebra.ad K L f) ^ (x_1 : ℕ)) (((LieAlgebra.ad K L f) ^ j) x), m⁆)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (Fin.sum_univ_eq_sum_range (fun i ↦
          (Polynomial.eval z₂ (normAscPoch F j) *
            Polynomial.eval (t + (k : F)) (normAscPoch F i)) •
            (T ^ (k + N)) ((T ^ (N - j)) ((T ^ (N - i))
              ⁅((LieAlgebra.ad K L f) ^ i) (((LieAlgebra.ad K L f) ^ j) x), m⁆)))
        (N + 1)).symm
  rw [hcomb2 z₁]
  refine eval_sum_smul_eq_zero_of_forall_neg_nat Finset.univ P w k (fun n₁ hn₁ ↦ ?_) z₁
  rw [← hcomb2]
  exact hstep1 n₁ hn₁ z₂

/-- Functoriality of `twistAct` under an `F`-linear `L`-module homomorphism `φ : M₁ → M₂`. -/
theorem LocMod.map_twistAct {F : Type*} [Field F] [CharZero F]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module F M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module F M₂] [LieRingModule L M₂]
    (hFsmul₁ : ∀ (a : F) (x : L) (m : M₁), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (hFsmul₂ : ∀ (a : F) (x : L) (m : M₂), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T₁ : Module.End F M₁) (hTdef₁ : ∀ v, T₁ v = ⁅f, v⁆) (hT₁ : Function.Injective T₁)
    (T₂ : Module.End F M₂) (hTdef₂ : ∀ v, T₂ v = ⁅f, v⁆) (hT₂ : Function.Injective T₂)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (φ : M₁ →ₗ[F] M₂) (hφL : ∀ (x : L) (m : M₁), φ ⁅x, m⁆ = ⁅x, φ m⁆)
    (z : F) (x : L) (v : LocMod T₁ hT₁) :
    have hcomm : ∀ m, φ (T₁ m) = T₂ (φ m) := fun m ↦ by rw [hTdef₁, hTdef₂, hφL]
    LocMod.map hT₁ hT₂ φ hcomm (twistAct (K := K) hFsmul₁ f T₁ hTdef₁ hT₁ N hN z x v) =
      twistAct (K := K) hFsmul₂ f T₂ hTdef₂ hT₂ N hN z x (LocMod.map hT₁ hT₂ φ hcomm v) := by
  intro hcomm
  have hpow (n : ℕ) (m : M₁) : φ ((T₁ ^ n) m) = (T₂ ^ n) (φ m) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm, ih]
  induction v using LocMod.ind with | h m k =>
  rw [twistAct_mk, LocMod.map_mk, LocMod.map_mk, twistAct_mk]
  congr 1
  simp only [twistNum, map_sum, map_smul, hpow, hφL]

/-- Wrapper type carrying the `(F ⊗[K] U(L))`-module structure on `LocMod T hT` defined by
`twistAct ... z`. -/
abbrev TwistedLoc {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    (T : Module.End F M) (hT : Function.Injective T) (_z : F) : Type _ :=
  LocMod T hT

/-- Bundled ring representation `F ⊗[K] U(L) →+* End_F(LocMod T hT)` together with its
action formulas on `1 ⊗ₜ ι(x)` and `a ⊗ₜ 1`. -/
private noncomputable def twistedLocRepBundle {F : Type*} [Field F] [CharZero F] [Algebra K F]
    {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    [LieRingModule L M] [LieModule K L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0) (z : F) :
    { rep : (F ⊗[K] _root_.UniversalEnvelopingAlgebra K L) →+* Module.End F (LocMod T hT) //
      (∀ (x : L) (v : LocMod T hT),
        rep ((1 : F) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) v =
          twistAct (K := K) hFsmul f T hTdef hT N hN z x v) ∧
      (∀ (a : F) (v : LocMod T hT),
        rep (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) v = a • v) } := by
  let _ : Algebra K (Module.End F (LocMod T hT)) :=
    Algebra.compHom (Module.End F (LocMod T hT)) (algebraMap K F)
  let _ : IsScalarTower K F (Module.End F (LocMod T hT)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : LieRing (Module.End F (LocMod T hT)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End F (LocMod T hT)) := LieAlgebra.ofAssociativeAlgebra
  let actLie : L →ₗ⁅K⁆ Module.End F (LocMod T hT) :=
    { toFun := twistAct (K := K) hFsmul f T hTdef hT N hN z
      map_add' := fun x y ↦ LinearMap.ext (twistAct_add_lie hFsmul f T hTdef hT N hN z x y)
      map_smul' := fun c x ↦ LinearMap.ext fun v ↦ by
        change twistAct (K := K) hFsmul f T hTdef hT N hN z (c • x) v =
          algebraMap K F c • twistAct (K := K) hFsmul f T hTdef hT N hN z x v
        exact twistAct_smul_lie hFsmul f T hTdef hT N hN z c x v
      map_lie' := fun {x y} ↦ LinearMap.ext (twistAct_lie hFsmul f T hTdef hT N hN z x y) }
  let actU : _root_.UniversalEnvelopingAlgebra K L →ₐ[K] Module.End F (LocMod T hT) :=
    _root_.UniversalEnvelopingAlgebra.lift K actLie
  let actF : F →ₐ[K] Module.End F (LocMod T hT) :=
    (Algebra.ofId F (Module.End F (LocMod T hT))).restrictScalars K
  let rep : (F ⊗[K] _root_.UniversalEnvelopingAlgebra K L) →ₐ[K] Module.End F (LocMod T hT) :=
    Algebra.TensorProduct.lift actF actU fun a u ↦ by
      change actF a * actU u = actU u * actF a
      ext v
      exact (map_smul (actU u) a v).symm
  refine ⟨rep.toRingHom, fun x v ↦ ?_, fun a v ↦ ?_⟩
  · change rep ((1 : F) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) v = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change (actU (_root_.UniversalEnvelopingAlgebra.ι K x)) v = _
    rw [show actU (_root_.UniversalEnvelopingAlgebra.ι K x) = actLie x by simp [actU]]; rfl
  · change rep (a ⊗ₜ[K] 1) v = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

/-- The `(F ⊗[K] U(L))`-module structure on `TwistedLoc T hT z`. -/
@[instance_reducible]
noncomputable def twistedLocModule {F : Type*} [Field F] [CharZero F] [Algebra K F]
    {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    [LieRingModule L M] [LieModule K L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) :
    Module (F ⊗[K] _root_.UniversalEnvelopingAlgebra K L) (TwistedLoc T hT z) :=
  Module.compHom (LocMod T hT) (twistedLocRepBundle (K := K) hFsmul f T hTdef hT N hN z).1

/-- Action of `1 ⊗ₜ ι(x)` under `twistedLocModule` equals `twistAct ... z x`. -/
theorem twistedLocModule_tmul_ι {F : Type*} [Field F] [CharZero F] [Algebra K F]
    {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    [LieRingModule L M] [LieModule K L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (x : L) (v : TwistedLoc T hT z) :
    let _ := twistedLocModule (K := K) hFsmul f T hTdef hT N hN z
    ((1 : F) ⊗ₜ[K] _root_.UniversalEnvelopingAlgebra.ι K x) • v =
      twistAct (K := K) hFsmul f T hTdef hT N hN z x v :=
  (twistedLocRepBundle (K := K) hFsmul f T hTdef hT N hN z).2.1 x v

/-- Action of `a ⊗ₜ 1` under `twistedLocModule` equals scalar multiplication by `a : F`. -/
theorem twistedLocModule_tmul_one {F : Type*} [Field F] [CharZero F] [Algebra K F]
    {M : Type*} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
    [LieRingModule L M] [LieModule K L M]
    (hFsmul : ∀ (a : F) (x : L) (m : M), ⁅x, a • m⁆ = a • ⁅x, m⁆)
    (f : L) (T : Module.End F M) (hTdef : ∀ v, T v = ⁅f, v⁆) (hT : Function.Injective T)
    (N : ℕ) (hN : ∀ y : L, ((LieAlgebra.ad K L f) ^ (N + 1)) y = 0)
    (z : F) (a : F) (v : TwistedLoc T hT z) :
    let _ := twistedLocModule (K := K) hFsmul f T hTdef hT N hN z
    (a ⊗ₜ[K] (1 : _root_.UniversalEnvelopingAlgebra K L)) • v = a • v :=
  (twistedLocRepBundle (K := K) hFsmul f T hTdef hT N hN z).2.2 a v

end MathieuFunctor

end LieModule
