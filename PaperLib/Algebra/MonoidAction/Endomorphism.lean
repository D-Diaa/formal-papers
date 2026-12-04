module

public import PaperLib.Algebra.MonoidAction.Congruence
public import PaperLib.Algebra.MonoidAction.Coherent

/-!
# Endomorphism Monoids and Power Congruences of Monoid Acts

This module develops the endomorphism monoid infrastructure and associated kernel and image-Rees
congruences for scalar and monoid actions (`[SMul S A]` and `[Monoid S] [MulAction S A]`,
specializing to right `S`-acts via `Sᵐᵒᵖ`):

- **Endomorphism monoids** (`MulActionEnd`): bundled `S`-equivariant self-maps `A →[S] A` with
  composition monoid structure, iteration formula `(f ^ n) a = f^[n] a`, conjugation isomorphism
  `MulActionEnd.congr : MulActionEnd S A ≃* MulActionEnd S B`, and the canonical monoid
  isomorphism `MulActionEnd.leftMulEquiv : S ≃* MulActionEnd Sᵐᵒᵖ S` identifying left
  multiplications with endomorphisms of the regular right act `S_S`.
- **Kernel and image-Rees congruences** (`MulActionEnd.kerCon`, `MulActionEnd.imReesCon`):
  ascending kernel congruence chains `(f ^ n).kerCon`, descending image subact and image-Rees
  congruence chains `(f ^ n).imReesCon`, injectivity/surjectivity characterizations, and the
  unconditional equivalence `(f ^ m).imReesCon = (f ^ n).imReesCon ↔ range (f ^ m) = range (f ^ n)`
  for `m ≤ n`.

## Main declarations

- `MulActionEnd`, `MulActionEnd.instFunLike`, `MulActionEnd.instMulActionHomClass`,
  `MulActionEnd.instMonoid`, `MulActionEnd.pow_apply`, `MulActionEnd.congr`.
- `MulActionEnd.leftMulEnd`, `MulActionEnd.leftMulEquiv`, `MulActionEnd.leftMulEnd_pow`,
  `MulActionEnd.ker_leftMulEnd`.
- `MulActionEnd.kerCon`, `MulActionEnd.kerCon_eq_bot_iff`, `MulActionEnd.kerCon_pow_mono`.
- `MulActionEnd.imReesCon`, `MulActionEnd.range_eq_top_iff`, `MulActionEnd.range_pow_antitone`,
  `MulActionEnd.imReesCon_pow_antitone`, `MulActionEnd.range_pow_eq_of_imReesCon_le`,
  `MulActionEnd.imReesCon_pow_eq_iff_range_eq`.
-/

public section

open PaperLib
open scoped PaperLib.MulActionEquiv

/-- Bundled `S`-equivariant endomorphism `A →[S] A` of a scalar act `A`. -/
structure MulActionEnd (S A : Type*) [SMul S A] where
  /-- Underlying `S`-equivariant map `A →[S] A`. -/
  toMulActionHom : A →[S] A

namespace MulActionEnd

section Basic

variable {S A : Type*} [SMul S A]

/-- `FunLike` instance coercing `MulActionEnd S A` to functions `A → A`. -/
@[macro_inline]
instance instFunLike : FunLike (MulActionEnd S A) A A where
  coe f := f.toMulActionHom
  coe_injective f g h := by
    cases f; cases g
    congr 1
    exact DFunLike.coe_injective h

/-- Equivariance typeclass instance for `MulActionEnd S A`. -/
instance instMulActionHomClass : MulActionHomClass (MulActionEnd S A) S A A where
  map_smulₛₗ f := f.toMulActionHom.map_smul'

/-- Extensionality for `MulActionEnd S A` by pointwise equality on `A`. -/
@[ext] theorem ext {f g : MulActionEnd S A} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Definitional unfolding of `MulActionEnd.toMulActionHom`. -/
theorem toMulActionHom_def (f : MulActionEnd S A) : (f.toMulActionHom : A → A) = f := by rfl

/-- Evaluating `f.toMulActionHom` agrees with evaluating `f`. -/
@[simp, grind =] theorem coe_toMulActionHom (f : MulActionEnd S A) (a : A) :
    f.toMulActionHom a = f a := by rfl

/-- Evaluating `MulActionEnd.mk φ` agrees with `φ`. -/
@[simp, grind =] theorem mk_apply (φ : A →[S] A) (a : A) :
    (⟨φ⟩ : MulActionEnd S A) a = φ a := by rfl

/-- Composition monoid structure on `MulActionEnd S A`. -/
instance instMonoid : Monoid (MulActionEnd S A) where
  one := ⟨MulActionHom.id S⟩
  mul f g := ⟨f.toMulActionHom.comp g.toMulActionHom⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Underlying `MulActionHom` of `1 : MulActionEnd S A` is `MulActionHom.id S`. -/
@[simp, grind =] theorem toMulActionHom_one :
    ((1 : MulActionEnd S A).toMulActionHom) = MulActionHom.id S := by rfl

/-- Underlying `MulActionHom` of `f * g` is `f.toMulActionHom.comp g.toMulActionHom`. -/
@[simp, grind =] theorem toMulActionHom_mul (f g : MulActionEnd S A) :
    (f * g).toMulActionHom = f.toMulActionHom.comp g.toMulActionHom := by rfl

/-- Applying `1 : MulActionEnd S A` returns the argument unchanged. -/
@[simp, grind =] theorem one_apply (a : A) : (1 : MulActionEnd S A) a = a := by rfl

/-- Applying `f * g : MulActionEnd S A` evaluates `f (g a)`. -/
@[simp, grind =] theorem mul_apply (f g : MulActionEnd S A) (a : A) :
    (f * g) a = f (g a) := by rfl

/-- Applying `f ^ n : MulActionEnd S A` coincides with the `n`-fold iterate `f^[n] a`. -/
@[simp, grind =] theorem pow_apply (f : MulActionEnd S A) (n : ℕ) (a : A) :
    (f ^ n) a = f^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, ih, Function.iterate_succ_apply']

/-- Evaluating `(f ^ (n + 1)) a` as `f ((f ^ n) a)`. -/
theorem pow_succ_apply (f : MulActionEnd S A) (n : ℕ) (a : A) :
    (f ^ (n + 1)) a = f ((f ^ n) a) := by
  rw [pow_succ', mul_apply]

/-- Evaluating `(f ^ (m + n)) a` as `(f ^ m) ((f ^ n) a)`. -/
theorem pow_add_apply (f : MulActionEnd S A) (m n : ℕ) (a : A) :
    (f ^ (m + n)) a = (f ^ m) ((f ^ n) a) := by
  rw [pow_add, mul_apply]

/-- Conjugating an endomorphism across an equivariant bijection `e : A ≃[S] B`. -/
def congr {B : Type*} [SMul S B] (e : A ≃[S] B) :
    MulActionEnd S A ≃* MulActionEnd S B where
  toFun f := ⟨(e.toMulActionHom.comp f.toMulActionHom).comp e.symm.toMulActionHom⟩
  invFun g := ⟨(e.symm.toMulActionHom.comp g.toMulActionHom).comp e.toMulActionHom⟩
  left_inv f := ext fun a ↦ by simp
  right_inv g := ext fun b ↦ by simp
  map_mul' f₁ f₂ := ext fun b ↦ by simp

/-- Definitional unfolding of `MulActionEnd.congr`. -/
theorem congr_def {B : Type*} [SMul S B] (e : A ≃[S] B) :
    (congr e : MulActionEnd S A → MulActionEnd S B) =
      fun f ↦ ⟨(e.toMulActionHom.comp f.toMulActionHom).comp e.symm.toMulActionHom⟩ := by rfl

/-- Evaluating `MulActionEnd.congr e f` on `b : B`. -/
@[simp, grind =] theorem congr_apply {B : Type*} [SMul S B] (e : A ≃[S] B)
    (f : MulActionEnd S A) (b : B) : congr e f b = e (f (e.symm b)) := by rfl

/-- Evaluating `(MulActionEnd.congr e).symm g` on `a : A`. -/
@[simp, grind =] theorem congr_symm_apply {B : Type*} [SMul S B] (e : A ≃[S] B)
    (g : MulActionEnd S B) (a : A) : (congr e).symm g a = e.symm (g (e a)) := by rfl

end Basic

section RegularRightAct

variable (S : Type*) [Monoid S]

/-- Left multiplication `x ↦ s * x` as a right `S`-act endomorphism `MulActionEnd Sᵐᵒᵖ S`. -/
def leftMulEnd (s : S) : MulActionEnd Sᵐᵒᵖ S where
  toMulActionHom :=
    { toFun := fun x ↦ s * x
      map_smul' := fun t x ↦ by
        induction t using MulOpposite.rec'
        exact (mul_assoc s x _).symm }

/-- Definitional unfolding of `MulActionEnd.leftMulEnd`. -/
theorem leftMulEnd_def (s : S) :
    leftMulEnd S s =
      ⟨⟨fun x ↦ s * x, fun t x ↦ by
        induction t using MulOpposite.rec'
        exact (mul_assoc s x _).symm⟩⟩ := by rfl

/-- Applying `MulActionEnd.leftMulEnd S s` to `x` returns `s * x`. -/
@[simp, grind =] theorem leftMulEnd_apply (s x : S) : leftMulEnd S s x = s * x := by rfl

/-- Canonical monoid isomorphism `S ≃* MulActionEnd Sᵐᵒᵖ S` sending `s ↦ (x ↦ s * x)` with
inverse `f ↦ f 1`. -/
def leftMulEquiv : S ≃* MulActionEnd Sᵐᵒᵖ S where
  toFun := leftMulEnd S
  invFun f := f 1
  left_inv s := mul_one s
  right_inv f := ext fun x ↦ by
    have hx : x = MulOpposite.op x • (1 : S) := (one_mul x).symm
    conv_rhs => rw [hx, map_smul]
    rfl
  map_mul' s t := ext fun x ↦ mul_assoc s t x

/-- Definitional unfolding of `MulActionEnd.leftMulEquiv`. -/
theorem leftMulEquiv_def :
    (leftMulEquiv S : S → MulActionEnd Sᵐᵒᵖ S) = leftMulEnd S := by rfl

/-- Evaluating `MulActionEnd.leftMulEquiv S` gives `leftMulEnd S`. -/
@[simp, grind =] theorem leftMulEquiv_apply (s : S) :
    leftMulEquiv S s = leftMulEnd S s := by rfl

/-- Evaluating `(MulActionEnd.leftMulEquiv S).symm` on `f` returns `f 1`. -/
@[simp, grind =] theorem leftMulEquiv_symm_apply (f : MulActionEnd Sᵐᵒᵖ S) :
    (leftMulEquiv S).symm f = f 1 := by rfl

/-- Powers of `leftMulEnd S s` correspond to powers of `s`. -/
@[simp, grind =] theorem leftMulEnd_pow (s : S) (n : ℕ) :
    leftMulEnd S (s ^ n) = (leftMulEnd S s) ^ n :=
  map_pow (leftMulEquiv S) s n

/-- In `MulActionEnd Sᵐᵒᵖ S`, `SMulCon.ker (leftMulEnd S s).toMulActionHom` coincides with
`MulAction.rightAnnihilatorCon S s`. -/
theorem ker_leftMulEnd (s : S) :
    SMulCon.ker (leftMulEnd S s).toMulActionHom = MulAction.rightAnnihilatorCon S s := by
  ext x y
  simp [MulAction.rightAnnihilatorCon_rel, MulOpposite.smul_eq_mul_unop]

end RegularRightAct

section PowerCongruences

variable {S A : Type*} [SMul S A]

/-- Kernel congruence `\mathcal{K}_f = \{(a, b) \mid f a = f b\}` of an endomorphism `f`. -/
def kerCon (f : MulActionEnd S A) : SMulCon S A := SMulCon.ker f.toMulActionHom

/-- Definitional unfolding of `MulActionEnd.kerCon`. -/
theorem kerCon_def (f : MulActionEnd S A) :
    kerCon f = SMulCon.ker f.toMulActionHom := by rfl

/-- `f.kerCon` relates `a` and `b` iff `f a = f b`. -/
@[simp, grind =] theorem kerCon_rel (f : MulActionEnd S A) (a b : A) :
    f.kerCon a b ↔ f a = f b := by rfl

/-- `f.kerCon = ⊥` holds iff `f` is injective. -/
theorem kerCon_eq_bot_iff (f : MulActionEnd S A) :
    f.kerCon = ⊥ ↔ Function.Injective f := by
  refine ⟨fun h _ _ hab ↦ (SMulCon.ext_iff.mp h _ _).mp hab,
    fun h ↦ SMulCon.ext fun _ _ ↦ ⟨fun hab ↦ h hab, fun hab ↦ hab ▸ rfl⟩⟩

/-- The kernel congruences `(f ^ n).kerCon` form a monotone ascending chain in `n : ℕ`. -/
theorem kerCon_pow_mono (f : MulActionEnd S A) :
    Monotone fun n : ℕ ↦ (f ^ n).kerCon := by
  intro m n hmn a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  change (f ^ (m + k)) a = (f ^ (m + k)) b
  rw [Nat.add_comm, pow_add_apply, pow_add_apply]
  exact congrArg (f ^ k) hab

/-- Image-Rees congruence `\mathcal{I}_f = (\mathrm{im}\, f \times \mathrm{im}\, f) \cup \Delta_A`
of an endomorphism `f`. -/
def imReesCon (f : MulActionEnd S A) : SMulCon S A :=
  (SubMulAction.range f.toMulActionHom).reesCon

/-- Definitional unfolding of `MulActionEnd.imReesCon`. -/
theorem imReesCon_def (f : MulActionEnd S A) :
    imReesCon f = (SubMulAction.range f.toMulActionHom).reesCon := by rfl

/-- `f.imReesCon` relates `a` and `b` iff `a = b` or both `a` and `b` lie in `Set.range f`. -/
@[simp, grind =] theorem imReesCon_rel (f : MulActionEnd S A) (a b : A) :
    f.imReesCon a b ↔ a = b ∨ a ∈ Set.range f ∧ b ∈ Set.range f := by rfl

/-- `SubMulAction.range f.toMulActionHom = ⊤` holds iff `f` is surjective. -/
theorem range_eq_top_iff (f : MulActionEnd S A) :
    SubMulAction.range f.toMulActionHom = ⊤ ↔ Function.Surjective f :=
  ⟨fun h b ↦ have hb : b ∈ SubMulAction.range f.toMulActionHom := h ▸ trivial; hb,
   fun h ↦ SubMulAction.ext fun b ↦ ⟨fun _ ↦ trivial, fun _ ↦ h b⟩⟩

/-- The image subacts `SubMulAction.range (f ^ n).toMulActionHom` form an antitone chain. -/
theorem range_pow_antitone (f : MulActionEnd S A) :
    Antitone fun n : ℕ ↦ SubMulAction.range (f ^ n).toMulActionHom := by
  rintro m n hmn _ ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact ⟨(f ^ k) a, (pow_add_apply f m k a).symm⟩

/-- The image-Rees congruences `(f ^ n).imReesCon` form an antitone descending chain. -/
theorem imReesCon_pow_antitone (f : MulActionEnd S A) :
    Antitone fun n : ℕ ↦ (f ^ n).imReesCon :=
  fun _ _ hmn ↦ SubMulAction.reesCon_mono (range_pow_antitone f hmn)

/-- Inclusion `(f ^ m).imReesCon ≤ (f ^ n).imReesCon` for `m ≤ n` forces equality of image
subacts `SubMulAction.range (f ^ m).toMulActionHom = SubMulAction.range (f ^ n).toMulActionHom`
unconditionally (even when the image is empty or a singleton). -/
theorem range_pow_eq_of_imReesCon_le (f : MulActionEnd S A) {m n : ℕ} (hmn : m ≤ n)
    (hle : (f ^ m).imReesCon ≤ (f ^ n).imReesCon) :
    SubMulAction.range (f ^ m).toMulActionHom = SubMulAction.range (f ^ n).toMulActionHom := by
  refine le_antisymm ?_ (range_pow_antitone f hmn)
  rintro y ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  by_cases hne : ∃ b : A, (f ^ m) b ≠ (f ^ m) a
  · obtain ⟨b, hb⟩ := hne
    have hrel : (f ^ (m + k)).imReesCon ((f ^ m) b) ((f ^ m) a) :=
      hle (Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩)
    exact (hrel.resolve_left hb).2
  · push Not at hne
    refine ⟨(f ^ k) a, ?_⟩
    change (f ^ (m + k)) ((f ^ k) a) = (f ^ m) a
    rw [pow_add_apply, hne]

/-- For `m ≤ n`, `(f ^ m).imReesCon = (f ^ n).imReesCon` holds iff
`SubMulAction.range (f ^ m).toMulActionHom = SubMulAction.range (f ^ n).toMulActionHom`. -/
theorem imReesCon_pow_eq_iff_range_eq (f : MulActionEnd S A) {m n : ℕ} (hmn : m ≤ n) :
    (f ^ m).imReesCon = (f ^ n).imReesCon ↔
      SubMulAction.range (f ^ m).toMulActionHom = SubMulAction.range (f ^ n).toMulActionHom :=
  ⟨fun h ↦ range_pow_eq_of_imReesCon_le f hmn h.le,
   fun h ↦ by simp only [imReesCon_def, h]⟩

end PowerCongruences

end MulActionEnd
