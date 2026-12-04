module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Sweedler Leg Embeddings and Partial Tensor Extensions

Over a commutative semiring $R$ and associative unital (not necessarily commutative) $R$-algebras
$A, B, C$, this module develops Sweedler's leg formalism on right-associated triple tensor products
$A \otimes_R (B \otimes_R C)$ under standard Lean axioms:

1. Single-leg $R$-algebra inclusions (`PaperLib.Algebra.TensorProduct.includeFirst`,
   `PaperLib.Algebra.TensorProduct.includeSecond`, `PaperLib.Algebra.TensorProduct.includeThird`)
   and Sweedler two-leg $R$-algebra inclusions (`PaperLib.Algebra.TensorProduct.include12`,
   `PaperLib.Algebra.TensorProduct.include23`, `PaperLib.Algebra.TensorProduct.include13`) into
   $A \otimes_R (B \otimes_R C)$, without commutativity hypotheses on $A$, $B$, or $C$.
2. Leg factorizations, pure-tensor product decompositions, multiplicative commutativity of all six
   disjoint leg pairs, the universal triple lift `PaperLib.Algebra.TensorProduct.liftThree`, and
   three-leg extensionality (`PaperLib.Algebra.TensorProduct.ext_three`,
   `PaperLib.Algebra.TensorProduct.ext_three_iff`).
3. Partial Sweedler leg extensions of binary $R$-algebra homomorphisms (`PaperLib.AlgHom.leg12`,
   `PaperLib.AlgHom.leg23`, `PaperLib.AlgHom.leg13`), equivalences (`PaperLib.AlgEquiv.leg12`,
   `PaperLib.AlgEquiv.leg23`, `PaperLib.AlgEquiv.leg13`), and bundled automorphism group
   homomorphisms (`PaperLib.AlgEquiv.leg12Hom`, `PaperLib.AlgEquiv.leg23Hom`,
   `PaperLib.AlgEquiv.leg13Hom`), together with functoriality, active-leg intertwining,
   complementary-leg fixing, and group-power laws.

## Main definitions

- `PaperLib.Algebra.TensorProduct.includeFirst`, `PaperLib.Algebra.TensorProduct.includeSecond`,
  `PaperLib.Algebra.TensorProduct.includeThird`: single-leg $R$-algebra inclusions into
  `A ⊗[R] (B ⊗[R] C)`.
- `PaperLib.Algebra.TensorProduct.include12`, `PaperLib.Algebra.TensorProduct.include23`,
  `PaperLib.Algebra.TensorProduct.include13`: Sweedler two-leg $R$-algebra inclusions into
  `A ⊗[R] (B ⊗[R] C)`.
- `PaperLib.Algebra.TensorProduct.liftThree`: universal triple $R$-algebra lift out of
  `A ⊗[R] (B ⊗[R] C)`.
- `PaperLib.AlgHom.leg12`, `PaperLib.AlgHom.leg23`, `PaperLib.AlgHom.leg13`,
  `PaperLib.AlgEquiv.leg12`, `PaperLib.AlgEquiv.leg23`, `PaperLib.AlgEquiv.leg13`,
  `PaperLib.AlgEquiv.leg12Hom`, `PaperLib.AlgEquiv.leg23Hom`, `PaperLib.AlgEquiv.leg13Hom`:
  partial Sweedler leg extensions on homomorphisms, equivalences, and automorphism groups.

## Main results

- `PaperLib.Algebra.TensorProduct.commute_includeFirst_include23`,
  `PaperLib.Algebra.TensorProduct.commute_include12_includeThird`,
  `PaperLib.Algebra.TensorProduct.commute_include13_includeSecond`: disjoint-leg commutativity in
  `A ⊗[R] (B ⊗[R] C)`.
- `PaperLib.Algebra.TensorProduct.ext_three`, `PaperLib.Algebra.TensorProduct.ext_three_iff`,
  `PaperLib.Algebra.TensorProduct.liftThree_unique`: three-leg extensionality and uniqueness of the
  universal triple lift.
- `PaperLib.AlgHom.leg12_comp_include12`, `PaperLib.AlgHom.leg12_comp_includeThird`,
  `PaperLib.AlgHom.leg23_comp_include23`, `PaperLib.AlgHom.leg23_comp_includeFirst`,
  `PaperLib.AlgHom.leg13_comp_include13`, `PaperLib.AlgHom.leg13_comp_includeSecond`: active-leg
  intertwining and complementary-leg fixing for partial leg extensions.
- `PaperLib.AlgHom.leg12_comp`, `PaperLib.AlgHom.leg23_comp`, `PaperLib.AlgHom.leg13_comp`,
  `PaperLib.AlgEquiv.leg12_trans`, `PaperLib.AlgEquiv.leg23_trans`,
  `PaperLib.AlgEquiv.leg13_trans`: functoriality and automorphism-group laws.
-/

public section

open TensorProduct

namespace PaperLib.Algebra.TensorProduct

open _root_.Algebra.TensorProduct

section LegInclusions

/-- First single-leg $R$-algebra inclusion $\iota_1 \colon A \to A \otimes_R (B \otimes_R C)$
sending $a \mapsto a \otimes (1 \otimes 1)$. -/
@[expose]
def includeFirst (R B C : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] : A →ₐ[R] A ⊗[R] (B ⊗[R] C) :=
  includeLeft

/-- Second single-leg $R$-algebra inclusion $\iota_2 \colon B \to A \otimes_R (B \otimes_R C)$
sending $b \mapsto 1 \otimes (b \otimes 1)$. -/
@[expose]
def includeSecond (R A C : Type*) {B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] : B →ₐ[R] A ⊗[R] (B ⊗[R] C) :=
  includeRight.comp includeLeft

/-- Third single-leg $R$-algebra inclusion $\iota_3 \colon C \to A \otimes_R (B \otimes_R C)$
sending $c \mapsto 1 \otimes (1 \otimes c)$. -/
@[expose]
def includeThird (R A B : Type*) {C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] : C →ₐ[R] A ⊗[R] (B ⊗[R] C) :=
  includeRight.comp includeRight

/-- Sweedler $(1, 2)$-leg $R$-algebra inclusion
$\iota_{12} \colon A \otimes_R B \to A \otimes_R (B \otimes_R C)$ sending
$a \otimes b \mapsto a \otimes (b \otimes 1)$. -/
@[expose]
def include12 (C : Type*) {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] : A ⊗[R] B →ₐ[R] A ⊗[R] (B ⊗[R] C) :=
  (_root_.Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeLeft

/-- Sweedler $(2, 3)$-leg $R$-algebra inclusion
$\iota_{23} \colon B \otimes_R C \to A \otimes_R (B \otimes_R C)$ sending
$b \otimes c \mapsto 1 \otimes (b \otimes c)$. -/
@[expose]
def include23 (A : Type*) {R B C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] : B ⊗[R] C →ₐ[R] A ⊗[R] (B ⊗[R] C) :=
  includeRight

/-- Sweedler $(1, 3)$-leg $R$-algebra inclusion
$\iota_{13} \colon A \otimes_R C \to A \otimes_R (B \otimes_R C)$ sending
$a \otimes c \mapsto a \otimes (1 \otimes c)$, defined as $\lambda_{B,A,C} \circ \iota_{\mathrm{R}}$
without commutativity assumptions on $A$, $B$, or $C$. -/
@[expose]
def include13 (B : Type*) {R A C : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] : A ⊗[R] C →ₐ[R] A ⊗[R] (B ⊗[R] C) :=
  (_root_.Algebra.TensorProduct.leftComm R B A C).toAlgHom.comp includeRight

end LegInclusions

section LegInclusionAPI

variable {R A B C T : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C] [Semiring T] [Algebra R T]

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.includeFirst`. -/
theorem includeFirst_def : includeFirst R B C (A := A) = includeLeft := rfl

/-- Evaluating `includeFirst` at $a \in A$ gives $a \otimes (1 \otimes 1)$. -/
@[simp, grind =]
theorem includeFirst_apply (a : A) : includeFirst R B C a = a ⊗ₜ[R] (1 ⊗ₜ[R] 1) := rfl

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.includeSecond`. -/
theorem includeSecond_def : includeSecond R A C (B := B) = includeRight.comp includeLeft := rfl

/-- Evaluating `includeSecond` at $b \in B$ gives $1 \otimes (b \otimes 1)$. -/
@[simp, grind =]
theorem includeSecond_apply (b : B) : includeSecond R A C b = 1 ⊗ₜ[R] (b ⊗ₜ[R] 1) := rfl

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.includeThird`. -/
theorem includeThird_def : includeThird R A B (C := C) = includeRight.comp includeRight := rfl

/-- Evaluating `includeThird` at $c \in C$ gives $1 \otimes (1 \otimes c)$. -/
@[simp, grind =]
theorem includeThird_apply (c : C) : includeThird R A B c = 1 ⊗ₜ[R] (1 ⊗ₜ[R] c) := rfl

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.include12`. -/
theorem include12_def :
    include12 C (R := R) (A := A) (B := B) =
      (_root_.Algebra.TensorProduct.assoc R R R A B C).toAlgHom.comp includeLeft := rfl

/-- Evaluating `include12` on a pure tensor $a \otimes b$ gives $a \otimes (b \otimes 1)$. -/
@[simp, grind =]
theorem include12_tmul (a : A) (b : B) : include12 C (a ⊗ₜ[R] b) = a ⊗ₜ[R] (b ⊗ₜ[R] 1) := rfl

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.include23`. -/
theorem include23_def : include23 A (R := R) (B := B) (C := C) = includeRight := rfl

/-- Evaluating `include23` on a pure tensor $b \otimes c$ gives $1 \otimes (b \otimes c)$. -/
@[simp, grind =]
theorem include23_tmul (b : B) (c : C) : include23 A (b ⊗ₜ[R] c) = 1 ⊗ₜ[R] (b ⊗ₜ[R] c) := rfl

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.include13`. -/
theorem include13_def :
    include13 B (R := R) (A := A) (C := C) =
      (_root_.Algebra.TensorProduct.leftComm R B A C).toAlgHom.comp includeRight := rfl

/-- Evaluating `include13` on a pure tensor $a \otimes c$ gives $a \otimes (1 \otimes c)$. -/
@[simp, grind =]
theorem include13_tmul (a : A) (c : C) : include13 B (a ⊗ₜ[R] c) = a ⊗ₜ[R] (1 ⊗ₜ[R] c) := rfl

/-- Restricting `include12` along `includeLeft` recovers `includeFirst`. -/
@[simp, grind =]
theorem include12_comp_includeLeft :
    (include12 C).comp (includeLeft : A →ₐ[R] A ⊗[R] B) = includeFirst R B C :=
  _root_.AlgHom.ext fun _ ↦ rfl

/-- Restricting `include12` along `includeRight` recovers `includeSecond`. -/
@[simp, grind =]
theorem include12_comp_includeRight :
    (include12 C).comp (includeRight : B →ₐ[R] A ⊗[R] B) = includeSecond R A C :=
  _root_.AlgHom.ext fun _ ↦ rfl

/-- Restricting `include23` along `includeLeft` recovers `includeSecond`. -/
@[simp, grind =]
theorem include23_comp_includeLeft :
    (include23 A).comp (includeLeft : B →ₐ[R] B ⊗[R] C) = includeSecond R A C :=
  _root_.AlgHom.ext fun _ ↦ rfl

/-- Restricting `include23` along `includeRight` recovers `includeThird`. -/
@[simp, grind =]
theorem include23_comp_includeRight :
    (include23 A).comp (includeRight : C →ₐ[R] B ⊗[R] C) = includeThird R A B :=
  _root_.AlgHom.ext fun _ ↦ rfl

/-- Restricting `include13` along `includeLeft` recovers `includeFirst`. -/
@[simp, grind =]
theorem include13_comp_includeLeft :
    (include13 B).comp (includeLeft : A →ₐ[R] A ⊗[R] C) = includeFirst R B C :=
  _root_.AlgHom.ext fun _ ↦ rfl

/-- Restricting `include13` along `includeRight` recovers `includeThird`. -/
@[simp, grind =]
theorem include13_comp_includeRight :
    (include13 B).comp (includeRight : C →ₐ[R] A ⊗[R] C) = includeThird R A B :=
  _root_.AlgHom.ext fun _ ↦ rfl

/-- Every pure tensor $a \otimes (b \otimes c)$ factors as $\iota_1(a)(\iota_2(b)\iota_3(c))$. -/
theorem tmul_tmul_eq_includeFirst_mul (a : A) (b : B) (c : C) :
    a ⊗ₜ[R] (b ⊗ₜ[R] c) =
      includeFirst R B C a * (includeSecond R A C b * includeThird R A B c) := by simp

/-- Every pure tensor $a \otimes (b \otimes c)$ factors as $\iota_{12}(a \otimes b)\iota_3(c)$. -/
theorem tmul_tmul_eq_include12_mul_includeThird (a : A) (b : B) (c : C) :
    a ⊗ₜ[R] (b ⊗ₜ[R] c) = include12 C (a ⊗ₜ[R] b) * includeThird R A B c := by simp

/-- Every pure tensor $a \otimes (b \otimes c)$ factors as $\iota_{13}(a \otimes c)\iota_2(b)$. -/
theorem tmul_tmul_eq_include13_mul_includeSecond (a : A) (b : B) (c : C) :
    a ⊗ₜ[R] (b ⊗ₜ[R] c) = include13 B (a ⊗ₜ[R] c) * includeSecond R A C b := by simp

/-- Every pure tensor $a \otimes (b \otimes c)$ factors as $\iota_1(a)\iota_{23}(b \otimes c)$. -/
theorem tmul_tmul_eq_includeFirst_mul_include23 (a : A) (b : B) (c : C) :
    a ⊗ₜ[R] (b ⊗ₜ[R] c) = includeFirst R B C a * include23 A (b ⊗ₜ[R] c) := by simp

/-- Images of `includeFirst` and `include23` commute in `A ⊗[R] (B ⊗[R] C)`. -/
theorem commute_includeFirst_include23 (a : A) (z : B ⊗[R] C) :
    Commute (includeFirst R B C a) (include23 A z) :=
  (Commute.one_right a).tmul (Commute.one_left z)

/-- Images of `includeFirst` and `includeSecond` commute in `A ⊗[R] (B ⊗[R] C)`. -/
theorem commute_includeFirst_includeSecond (a : A) (b : B) :
    Commute (includeFirst R B C a) (includeSecond R A C b) :=
  commute_includeFirst_include23 a ((includeLeft : B →ₐ[R] B ⊗[R] C) b)

/-- Images of `includeFirst` and `includeThird` commute in `A ⊗[R] (B ⊗[R] C)`. -/
theorem commute_includeFirst_includeThird (a : A) (c : C) :
    Commute (includeFirst R B C a) (includeThird R A B c) :=
  commute_includeFirst_include23 a ((includeRight : C →ₐ[R] B ⊗[R] C) c)

/-- Images of `includeSecond` and `includeThird` commute in `A ⊗[R] (B ⊗[R] C)`. -/
theorem commute_includeSecond_includeThird (b : B) (c : C) :
    Commute (includeSecond R A C b) (includeThird R A B c) :=
  ((Commute.one_right b).tmul (Commute.one_left c)).map (include23 A)

/-- Images of `include12` and `includeThird` commute in `A ⊗[R] (B ⊗[R] C)`. -/
theorem commute_include12_includeThird (x : A ⊗[R] B) (c : C) :
    Commute (include12 C x) (includeThird R A B c) :=
  ((Commute.one_right x).tmul (Commute.one_left c)).map
    (_root_.Algebra.TensorProduct.assoc R R R A B C).toAlgHom

/-- Images of `include13` and `includeSecond` commute in `A ⊗[R] (B ⊗[R] C)`. -/
theorem commute_include13_includeSecond (y : A ⊗[R] C) (b : B) :
    Commute (include13 B y) (includeSecond R A C b) :=
  ((Commute.one_left b).tmul (Commute.one_right y)).map
    (_root_.Algebra.TensorProduct.leftComm R B A C).toAlgHom

/-- Universal triple $R$-algebra lift out of `A ⊗[R] (B ⊗[R] C)` built from three $R$-algebra
homomorphisms $f_1, f_2, f_3$ into $T$ with pairwise commuting images. -/
@[expose]
def liftThree (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b))
    (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) : A ⊗[R] (B ⊗[R] C) →ₐ[R] T :=
  lift f₁ (lift f₂ f₃ h₂₃) fun a z ↦
    TensorProduct.inductionOn z (fun b c ↦ (h₁₂ a b).mul_right (h₁₃ a c))
      (fun _ _ hx hy ↦ by rw [map_add]; exact hx.add_right hy)

/-- Equational unfolding of `PaperLib.Algebra.TensorProduct.liftThree` via nested binary
`lift`s. -/
theorem liftThree_def (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b))
    (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) :
    liftThree f₁ f₂ f₃ h₁₂ h₁₃ h₂₃ =
      lift f₁ (lift f₂ f₃ h₂₃) fun a z ↦
        TensorProduct.inductionOn z (fun b c ↦ (h₁₂ a b).mul_right (h₁₃ a c))
          (fun _ _ hx hy ↦ by rw [map_add]; exact hx.add_right hy) := rfl

/-- Evaluating `liftThree` on $a \otimes (b \otimes c)$ yields $f_1(a)(f_2(b)f_3(c))$. -/
@[simp, grind =]
theorem liftThree_tmul (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b)) (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) (a : A) (b : B) (c : C) :
    liftThree f₁ f₂ f₃ h₁₂ h₁₃ h₂₃ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = f₁ a * (f₂ b * f₃ c) := rfl

/-- Restricting `liftThree` along `includeFirst` recovers $f_1$. -/
@[simp, grind =]
theorem liftThree_comp_includeFirst (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b)) (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) :
    (liftThree f₁ f₂ f₃ h₁₂ h₁₃ h₂₃).comp (includeFirst R B C) = f₁ :=
  lift_comp_includeLeft _ _ _

/-- Restricting `liftThree` along `includeSecond` recovers $f_2$. -/
@[simp, grind =]
theorem liftThree_comp_includeSecond (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b)) (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) :
    (liftThree f₁ f₂ f₃ h₁₂ h₁₃ h₂₃).comp (includeSecond R A C) = f₂ := by
  rw [includeSecond_def, ← _root_.AlgHom.comp_assoc, liftThree_def, lift_comp_includeRight',
    lift_comp_includeLeft]

/-- Restricting `liftThree` along `includeThird` recovers $f_3$. -/
@[simp, grind =]
theorem liftThree_comp_includeThird (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b)) (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) :
    (liftThree f₁ f₂ f₃ h₁₂ h₁₃ h₂₃).comp (includeThird R A B) = f₃ := by
  rw [includeThird_def, ← _root_.AlgHom.comp_assoc, liftThree_def, lift_comp_includeRight',
    lift_comp_includeRight']

/-- Three-leg extensionality for $R$-algebra homomorphisms out of `A ⊗[R] (B ⊗[R] C)`. -/
theorem ext_three {g h : A ⊗[R] (B ⊗[R] C) →ₐ[R] T}
    (h₁ : g.comp (includeFirst R B C) = h.comp (includeFirst R B C))
    (h₂ : g.comp (includeSecond R A C) = h.comp (includeSecond R A C))
    (h₃ : g.comp (includeThird R A B) = h.comp (includeThird R A B)) : g = h :=
  ext h₁ (ext h₂ h₃)

/-- Two $R$-algebra homomorphisms out of `A ⊗[R] (B ⊗[R] C)` are equal if and only if they agree on
all three single-leg inclusions. -/
theorem ext_three_iff {g h : A ⊗[R] (B ⊗[R] C) →ₐ[R] T} :
    g = h ↔
      g.comp (includeFirst R B C) = h.comp (includeFirst R B C) ∧
        g.comp (includeSecond R A C) = h.comp (includeSecond R A C) ∧
          g.comp (includeThird R A B) = h.comp (includeThird R A B) :=
  ⟨fun hgh ↦ hgh ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ext_three h₁ h₂ h₃⟩

/-- Uniqueness of `liftThree`: any $R$-algebra homomorphism agreeing with $f_1, f_2, f_3$ on the
three single-leg inclusions equals `liftThree`. -/
theorem liftThree_unique (f₁ : A →ₐ[R] T) (f₂ : B →ₐ[R] T) (f₃ : C →ₐ[R] T)
    (h₁₂ : ∀ a b, Commute (f₁ a) (f₂ b)) (h₁₃ : ∀ a c, Commute (f₁ a) (f₃ c))
    (h₂₃ : ∀ b c, Commute (f₂ b) (f₃ c)) {g : A ⊗[R] (B ⊗[R] C) →ₐ[R] T}
    (hg₁ : g.comp (includeFirst R B C) = f₁)
    (hg₂ : g.comp (includeSecond R A C) = f₂)
    (hg₃ : g.comp (includeThird R A B) = f₃) :
    g = liftThree f₁ f₂ f₃ h₁₂ h₁₃ h₂₃ :=
  ext_three (hg₁.trans (liftThree_comp_includeFirst ..).symm)
    (hg₂.trans (liftThree_comp_includeSecond ..).symm)
    (hg₃.trans (liftThree_comp_includeThird ..).symm)

end LegInclusionAPI

end PaperLib.Algebra.TensorProduct

namespace PaperLib.AlgHom

section LegExtensions

/-- Partial Sweedler $(1, 2)$-leg extension
$\Phi_{12} = \alpha_{A',B',C} \circ (\Phi \otimes_R \mathrm{id}_C) \circ \alpha_{A,B,C}^{-1}$
acting on the first two tensor factors of $A \otimes_R (B \otimes_R C)$. -/
@[expose]
def leg12 (C : Type*) {R A B A' B' : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B']
    [Semiring C] [Algebra R C] (Φ : A ⊗[R] B →ₐ[R] A' ⊗[R] B') :
    A ⊗[R] (B ⊗[R] C) →ₐ[R] A' ⊗[R] (B' ⊗[R] C) :=
  ((_root_.Algebra.TensorProduct.assoc R R R A' B' C).toAlgHom.comp
    (_root_.Algebra.TensorProduct.map Φ (_root_.AlgHom.id R C))).comp
    (_root_.Algebra.TensorProduct.assoc R R R A B C).symm.toAlgHom

/-- Partial Sweedler $(2, 3)$-leg extension $\Psi_{23} = \mathrm{id}_A \otimes_R \Psi$ acting on
the last two tensor factors of $A \otimes_R (B \otimes_R C)$. -/
@[expose]
def leg23 (A : Type*) {R B C B' C' : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring B'] [Algebra R B']
    [Semiring C'] [Algebra R C'] (Ψ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') :
    A ⊗[R] (B ⊗[R] C) →ₐ[R] A ⊗[R] (B' ⊗[R] C') :=
  _root_.Algebra.TensorProduct.map (_root_.AlgHom.id R A) Ψ

/-- Partial Sweedler $(1, 3)$-leg extension
$\Theta_{13} = \lambda_{B,A',C'} \circ (\mathrm{id}_B \otimes_R \Theta) \circ \lambda_{A,B,C}$
acting on the outer two tensor factors of $A \otimes_R (B \otimes_R C)$. -/
@[expose]
def leg13 (B : Type*) {R A C A' C' : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring A'] [Algebra R A']
    [Semiring C'] [Algebra R C'] (Θ : A ⊗[R] C →ₐ[R] A' ⊗[R] C') :
    A ⊗[R] (B ⊗[R] C) →ₐ[R] A' ⊗[R] (B ⊗[R] C') :=
  ((_root_.Algebra.TensorProduct.leftComm R B A' C').toAlgHom.comp
    (_root_.Algebra.TensorProduct.map (_root_.AlgHom.id R B) Θ)).comp
    (_root_.Algebra.TensorProduct.leftComm R A B C).toAlgHom

end LegExtensions

section LegHomProperties

variable {R A B C A' B' C' A'' B'' C'' : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B'] [Semiring C'] [Algebra R C']
  [Semiring A''] [Algebra R A''] [Semiring B''] [Algebra R B''] [Semiring C''] [Algebra R C'']

/-- Equational unfolding of `PaperLib.AlgHom.leg12`. -/
theorem leg12_def (Φ : A ⊗[R] B →ₐ[R] A' ⊗[R] B') :
    leg12 C Φ =
      ((_root_.Algebra.TensorProduct.assoc R R R A' B' C).toAlgHom.comp
        (_root_.Algebra.TensorProduct.map Φ (_root_.AlgHom.id R C))).comp
        (_root_.Algebra.TensorProduct.assoc R R R A B C).symm.toAlgHom := rfl

/-- Equational unfolding of `PaperLib.AlgHom.leg23`. -/
theorem leg23_def (Ψ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') :
    leg23 A Ψ = _root_.Algebra.TensorProduct.map (_root_.AlgHom.id R A) Ψ := rfl

/-- Equational unfolding of `PaperLib.AlgHom.leg13`. -/
theorem leg13_def (Θ : A ⊗[R] C →ₐ[R] A' ⊗[R] C') :
    leg13 B Θ =
      ((_root_.Algebra.TensorProduct.leftComm R B A' C').toAlgHom.comp
        (_root_.Algebra.TensorProduct.map (_root_.AlgHom.id R B) Θ)).comp
        (_root_.Algebra.TensorProduct.leftComm R A B C).toAlgHom := rfl

/-- Evaluating `PaperLib.AlgHom.leg12` on $a \otimes (b \otimes c)$ reassociates
$\Phi(a \otimes b) \otimes c$. -/
@[simp, grind =]
theorem leg12_tmul (Φ : A ⊗[R] B →ₐ[R] A' ⊗[R] B') (a : A) (b : B) (c : C) :
    leg12 C Φ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      _root_.Algebra.TensorProduct.assoc R R R A' B' C (Φ (a ⊗ₜ[R] b) ⊗ₜ[R] c) := rfl

/-- Evaluating `PaperLib.AlgHom.leg23` on $a \otimes z$ leaves $a$ fixed and applies $\Psi$ to
$z$. -/
@[simp, grind =]
theorem leg23_tmul_right (Ψ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') (a : A) (z : B ⊗[R] C) :
    leg23 A Ψ (a ⊗ₜ[R] z) = a ⊗ₜ[R] Ψ z := rfl

/-- Evaluating `PaperLib.AlgHom.leg23` on $a \otimes (b \otimes c)$ yields
$a \otimes \Psi(b \otimes c)$. -/
@[grind =]
theorem leg23_tmul (Ψ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') (a : A) (b : B) (c : C) :
    leg23 A Ψ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = a ⊗ₜ[R] Ψ (b ⊗ₜ[R] c) := rfl

/-- Evaluating `PaperLib.AlgHom.leg13` on $a \otimes (b \otimes c)$ applies $\Theta$ to
$a \otimes c$ via `Algebra.TensorProduct.leftComm`. -/
@[simp, grind =]
theorem leg13_tmul (Θ : A ⊗[R] C →ₐ[R] A' ⊗[R] C') (a : A) (b : B) (c : C) :
    leg13 B Θ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      _root_.Algebra.TensorProduct.leftComm R B A' C' (b ⊗ₜ[R] Θ (a ⊗ₜ[R] c)) := rfl

/-- Pure-tensor formula for `leg12` applied to `Algebra.TensorProduct.map f g`. -/
@[grind =]
theorem map_leg12_tmul (f : A →ₐ[R] A') (g : B →ₐ[R] B') (a : A) (b : B) (c : C) :
    leg12 C (_root_.Algebra.TensorProduct.map f g) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      f a ⊗ₜ[R] (g b ⊗ₜ[R] c) := rfl

/-- Pure-tensor formula for `leg23` applied to `Algebra.TensorProduct.map g h`. -/
@[grind =]
theorem map_leg23_tmul (g : B →ₐ[R] B') (h : C →ₐ[R] C') (a : A) (b : B) (c : C) :
    leg23 A (_root_.Algebra.TensorProduct.map g h) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      a ⊗ₜ[R] (g b ⊗ₜ[R] h c) := rfl

/-- Pure-tensor formula for `leg13` applied to `Algebra.TensorProduct.map f h`. -/
@[grind =]
theorem map_leg13_tmul (f : A →ₐ[R] A') (h : C →ₐ[R] C') (a : A) (b : B) (c : C) :
    leg13 B (_root_.Algebra.TensorProduct.map f h) (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      f a ⊗ₜ[R] (b ⊗ₜ[R] h c) := rfl

/-- `PaperLib.AlgHom.leg12` intertwines `PaperLib.Algebra.TensorProduct.include12`. -/
@[simp, grind =]
theorem leg12_comp_include12 (Φ : A ⊗[R] B →ₐ[R] A' ⊗[R] B') :
    (leg12 C Φ).comp (Algebra.TensorProduct.include12 C) =
      (Algebra.TensorProduct.include12 C).comp Φ :=
  _root_.Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- `PaperLib.AlgHom.leg12` fixes the complementary inclusion
`PaperLib.Algebra.TensorProduct.includeThird`. -/
@[simp, grind =]
theorem leg12_comp_includeThird (Φ : A ⊗[R] B →ₐ[R] A' ⊗[R] B') :
    (leg12 C Φ).comp (Algebra.TensorProduct.includeThird R A B) =
      Algebra.TensorProduct.includeThird R A' B' :=
  _root_.AlgHom.ext fun c ↦ by
    change _root_.Algebra.TensorProduct.assoc R R R A' B' C
      (Φ ((1 : A) ⊗ₜ[R] (1 : B)) ⊗ₜ[R] c) = 1 ⊗ₜ[R] (1 ⊗ₜ[R] c)
    rw [← _root_.Algebra.TensorProduct.one_def, map_one, _root_.Algebra.TensorProduct.one_def]
    rfl

/-- `PaperLib.AlgHom.leg23` intertwines `PaperLib.Algebra.TensorProduct.include23`. -/
@[simp, grind =]
theorem leg23_comp_include23 (Ψ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') :
    (leg23 A Ψ).comp (Algebra.TensorProduct.include23 A) =
      (Algebra.TensorProduct.include23 A).comp Ψ :=
  _root_.Algebra.TensorProduct.map_comp_includeRight _ Ψ

/-- `PaperLib.AlgHom.leg23` fixes the complementary inclusion
`PaperLib.Algebra.TensorProduct.includeFirst`. -/
@[simp, grind =]
theorem leg23_comp_includeFirst (Ψ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') :
    (leg23 A Ψ).comp (Algebra.TensorProduct.includeFirst R B C) =
      Algebra.TensorProduct.includeFirst R B' C' :=
  _root_.AlgHom.ext fun a ↦ by
    change a ⊗ₜ[R] Ψ ((1 : B) ⊗ₜ[R] (1 : C)) = a ⊗ₜ[R] (1 ⊗ₜ[R] 1)
    rw [← _root_.Algebra.TensorProduct.one_def, map_one, _root_.Algebra.TensorProduct.one_def]

/-- `PaperLib.AlgHom.leg13` intertwines `PaperLib.Algebra.TensorProduct.include13`. -/
@[simp, grind =]
theorem leg13_comp_include13 (Θ : A ⊗[R] C →ₐ[R] A' ⊗[R] C') :
    (leg13 B Θ).comp (Algebra.TensorProduct.include13 B) =
      (Algebra.TensorProduct.include13 B).comp Θ :=
  _root_.Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- `PaperLib.AlgHom.leg13` fixes the complementary inclusion
`PaperLib.Algebra.TensorProduct.includeSecond`. -/
@[simp, grind =]
theorem leg13_comp_includeSecond (Θ : A ⊗[R] C →ₐ[R] A' ⊗[R] C') :
    (leg13 B Θ).comp (Algebra.TensorProduct.includeSecond R A C) =
      Algebra.TensorProduct.includeSecond R A' C' :=
  _root_.AlgHom.ext fun b ↦ by
    change _root_.Algebra.TensorProduct.leftComm R B A' C'
      (b ⊗ₜ[R] Θ ((1 : A) ⊗ₜ[R] (1 : C))) = 1 ⊗ₜ[R] (b ⊗ₜ[R] 1)
    rw [← _root_.Algebra.TensorProduct.one_def, map_one, _root_.Algebra.TensorProduct.one_def]
    rfl

/-- Two $R$-algebra homomorphisms out of `A ⊗[R] (B ⊗[R] C)` are equal when they agree on
`PaperLib.Algebra.TensorProduct.include12` and `PaperLib.Algebra.TensorProduct.includeThird`. -/
theorem eq_of_comp_include12_and_includeThird {T : Type*} [Semiring T] [Algebra R T]
    {g h : A ⊗[R] (B ⊗[R] C) →ₐ[R] T}
    (h12 : g.comp (Algebra.TensorProduct.include12 C) =
      h.comp (Algebra.TensorProduct.include12 C))
    (h3 : g.comp (Algebra.TensorProduct.includeThird R A B) =
      h.comp (Algebra.TensorProduct.includeThird R A B)) : g = h := by
  refine Algebra.TensorProduct.ext_three ?_ ?_ h3
  · simpa only [_root_.AlgHom.comp_assoc, Algebra.TensorProduct.include12_comp_includeLeft] using
      congrArg (·.comp (_root_.Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)) h12
  · simpa only [_root_.AlgHom.comp_assoc, Algebra.TensorProduct.include12_comp_includeRight] using
      congrArg (·.comp (_root_.Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)) h12

/-- Two $R$-algebra homomorphisms out of `A ⊗[R] (B ⊗[R] C)` are equal when they agree on
`PaperLib.Algebra.TensorProduct.include13` and `PaperLib.Algebra.TensorProduct.includeSecond`. -/
theorem eq_of_comp_include13_and_includeSecond {T : Type*} [Semiring T] [Algebra R T]
    {g h : A ⊗[R] (B ⊗[R] C) →ₐ[R] T}
    (h13 : g.comp (Algebra.TensorProduct.include13 B) =
      h.comp (Algebra.TensorProduct.include13 B))
    (h2 : g.comp (Algebra.TensorProduct.includeSecond R A C) =
      h.comp (Algebra.TensorProduct.includeSecond R A C)) : g = h := by
  refine Algebra.TensorProduct.ext_three ?_ h2 ?_
  · simpa only [_root_.AlgHom.comp_assoc, Algebra.TensorProduct.include13_comp_includeLeft] using
      congrArg (·.comp (_root_.Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C)) h13
  · simpa only [_root_.AlgHom.comp_assoc, Algebra.TensorProduct.include13_comp_includeRight] using
      congrArg (·.comp (_root_.Algebra.TensorProduct.includeRight : C →ₐ[R] A ⊗[R] C)) h13

/-- `PaperLib.AlgHom.leg12` preserves the identity homomorphism. -/
@[simp, grind =]
theorem leg12_id : leg12 C (_root_.AlgHom.id R (A ⊗[R] B)) = _root_.AlgHom.id R _ :=
  eq_of_comp_include12_and_includeThird
    (by rw [leg12_comp_include12, _root_.AlgHom.comp_id, _root_.AlgHom.id_comp])
    (by rw [leg12_comp_includeThird, _root_.AlgHom.id_comp])

/-- `PaperLib.AlgHom.leg23` preserves the identity homomorphism. -/
@[simp, grind =]
theorem leg23_id : leg23 A (_root_.AlgHom.id R (B ⊗[R] C)) = _root_.AlgHom.id R _ :=
  _root_.Algebra.TensorProduct.map_id

/-- `PaperLib.AlgHom.leg13` preserves the identity homomorphism. -/
@[simp, grind =]
theorem leg13_id : leg13 B (_root_.AlgHom.id R (A ⊗[R] C)) = _root_.AlgHom.id R _ :=
  eq_of_comp_include13_and_includeSecond
    (by rw [leg13_comp_include13, _root_.AlgHom.comp_id, _root_.AlgHom.id_comp])
    (by rw [leg13_comp_includeSecond, _root_.AlgHom.id_comp])

/-- `PaperLib.AlgHom.leg12` preserves composition of $R$-algebra homomorphisms. -/
theorem leg12_comp (Φ₂ : A' ⊗[R] B' →ₐ[R] A'' ⊗[R] B'') (Φ₁ : A ⊗[R] B →ₐ[R] A' ⊗[R] B') :
    leg12 C (Φ₂.comp Φ₁) = (leg12 C Φ₂).comp (leg12 C Φ₁) := by
  refine eq_of_comp_include12_and_includeThird ?_ ?_
  · rw [leg12_comp_include12, _root_.AlgHom.comp_assoc, leg12_comp_include12,
      ← _root_.AlgHom.comp_assoc (leg12 C Φ₂), leg12_comp_include12, _root_.AlgHom.comp_assoc]
  · rw [leg12_comp_includeThird, _root_.AlgHom.comp_assoc, leg12_comp_includeThird,
      leg12_comp_includeThird]

/-- `PaperLib.AlgHom.leg23` preserves composition of $R$-algebra homomorphisms. -/
theorem leg23_comp (Ψ₂ : B' ⊗[R] C' →ₐ[R] B'' ⊗[R] C'') (Ψ₁ : B ⊗[R] C →ₐ[R] B' ⊗[R] C') :
    leg23 A (Ψ₂.comp Ψ₁) = (leg23 A Ψ₂).comp (leg23 A Ψ₁) :=
  _root_.Algebra.TensorProduct.map_id_comp Ψ₂ Ψ₁

/-- `PaperLib.AlgHom.leg13` preserves composition of $R$-algebra homomorphisms. -/
theorem leg13_comp (Θ₂ : A' ⊗[R] C' →ₐ[R] A'' ⊗[R] C'') (Θ₁ : A ⊗[R] C →ₐ[R] A' ⊗[R] C') :
    leg13 B (Θ₂.comp Θ₁) = (leg13 B Θ₂).comp (leg13 B Θ₁) := by
  refine eq_of_comp_include13_and_includeSecond ?_ ?_
  · rw [leg13_comp_include13, _root_.AlgHom.comp_assoc, leg13_comp_include13,
      ← _root_.AlgHom.comp_assoc (leg13 B Θ₂), leg13_comp_include13, _root_.AlgHom.comp_assoc]
  · rw [leg13_comp_includeSecond, _root_.AlgHom.comp_assoc, leg13_comp_includeSecond,
      leg13_comp_includeSecond]

end LegHomProperties

end PaperLib.AlgHom

namespace PaperLib.AlgEquiv

section LegEquivDefs

/-- Partial Sweedler $(1, 2)$-leg extension of an $R$-algebra isomorphism
$E \colon A \otimes_R B \xrightarrow{\sim} A' \otimes_R B'$ to $A \otimes_R (B \otimes_R C)$. -/
@[expose]
def leg12 (C : Type*) {R A B A' B' : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B']
    [Semiring C] [Algebra R C] (E : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') :
    A ⊗[R] (B ⊗[R] C) ≃ₐ[R] A' ⊗[R] (B' ⊗[R] C) :=
  ((_root_.Algebra.TensorProduct.assoc R R R A B C).symm.trans
    (_root_.Algebra.TensorProduct.congr E _root_.AlgEquiv.refl)).trans
    (_root_.Algebra.TensorProduct.assoc R R R A' B' C)

/-- Partial Sweedler $(2, 3)$-leg extension of an $R$-algebra isomorphism
$F \colon B \otimes_R C \xrightarrow{\sim} B' \otimes_R C'$ to $A \otimes_R (B \otimes_R C)$. -/
@[expose]
def leg23 (A : Type*) {R B C B' C' : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring B'] [Algebra R B']
    [Semiring C'] [Algebra R C'] (F : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') :
    A ⊗[R] (B ⊗[R] C) ≃ₐ[R] A ⊗[R] (B' ⊗[R] C') :=
  _root_.Algebra.TensorProduct.congr _root_.AlgEquiv.refl F

/-- Partial Sweedler $(1, 3)$-leg extension of an $R$-algebra isomorphism
$G \colon A \otimes_R C \xrightarrow{\sim} A' \otimes_R C'$ to $A \otimes_R (B \otimes_R C)$. -/
@[expose]
def leg13 (B : Type*) {R A C A' C' : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [Semiring C] [Algebra R C] [Semiring A'] [Algebra R A']
    [Semiring C'] [Algebra R C'] (G : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') :
    A ⊗[R] (B ⊗[R] C) ≃ₐ[R] A' ⊗[R] (B ⊗[R] C') :=
  ((_root_.Algebra.TensorProduct.leftComm R A B C).trans
    (_root_.Algebra.TensorProduct.congr _root_.AlgEquiv.refl G)).trans
    (_root_.Algebra.TensorProduct.leftComm R B A' C')

end LegEquivDefs

section LegEquivProperties

variable {R A B C A' B' C' A'' B'' C'' : Type*} [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B'] [Semiring C'] [Algebra R C']
  [Semiring A''] [Algebra R A''] [Semiring B''] [Algebra R B''] [Semiring C''] [Algebra R C'']

/-- Equational unfolding of `PaperLib.AlgEquiv.leg12`. -/
theorem leg12_def (E : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') :
    leg12 C E =
      ((_root_.Algebra.TensorProduct.assoc R R R A B C).symm.trans
        (_root_.Algebra.TensorProduct.congr E _root_.AlgEquiv.refl)).trans
        (_root_.Algebra.TensorProduct.assoc R R R A' B' C) := rfl

/-- Equational unfolding of `PaperLib.AlgEquiv.leg23`. -/
theorem leg23_def (F : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') :
    leg23 A F = _root_.Algebra.TensorProduct.congr _root_.AlgEquiv.refl F := rfl

/-- Equational unfolding of `PaperLib.AlgEquiv.leg13`. -/
theorem leg13_def (G : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') :
    leg13 B G =
      ((_root_.Algebra.TensorProduct.leftComm R A B C).trans
        (_root_.Algebra.TensorProduct.congr _root_.AlgEquiv.refl G)).trans
        (_root_.Algebra.TensorProduct.leftComm R B A' C') := rfl

/-- Underlying `AlgHom` of `PaperLib.AlgEquiv.leg12` equals `PaperLib.AlgHom.leg12` of
`E.toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_leg12 (E : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') :
    (leg12 C E).toAlgHom = AlgHom.leg12 C E.toAlgHom := rfl

/-- Underlying `AlgHom` of `PaperLib.AlgEquiv.leg23` equals `PaperLib.AlgHom.leg23` of
`F.toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_leg23 (F : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') :
    (leg23 A F).toAlgHom = AlgHom.leg23 A F.toAlgHom := rfl

/-- Underlying `AlgHom` of `PaperLib.AlgEquiv.leg13` equals `PaperLib.AlgHom.leg13` of
`G.toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_leg13 (G : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') :
    (leg13 B G).toAlgHom = AlgHom.leg13 B G.toAlgHom := rfl

/-- Pointwise evaluation of `PaperLib.AlgEquiv.leg12` agrees with `PaperLib.AlgHom.leg12` on
`E.toAlgHom`. -/
theorem leg12_apply (E : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') (x : A ⊗[R] (B ⊗[R] C)) :
    leg12 C E x = AlgHom.leg12 C E.toAlgHom x := rfl

/-- Pointwise evaluation of `PaperLib.AlgEquiv.leg23` agrees with `PaperLib.AlgHom.leg23` on
`F.toAlgHom`. -/
theorem leg23_apply (F : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') (x : A ⊗[R] (B ⊗[R] C)) :
    leg23 A F x = AlgHom.leg23 A F.toAlgHom x := rfl

/-- Pointwise evaluation of `PaperLib.AlgEquiv.leg13` agrees with `PaperLib.AlgHom.leg13` on
`G.toAlgHom`. -/
theorem leg13_apply (G : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') (x : A ⊗[R] (B ⊗[R] C)) :
    leg13 B G x = AlgHom.leg13 B G.toAlgHom x := rfl

/-- Evaluating `PaperLib.AlgEquiv.leg12` on $a \otimes (b \otimes c)$ reassociates
$E(a \otimes b) \otimes c$. -/
@[simp, grind =]
theorem leg12_tmul (E : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') (a : A) (b : B) (c : C) :
    leg12 C E (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      _root_.Algebra.TensorProduct.assoc R R R A' B' C (E (a ⊗ₜ[R] b) ⊗ₜ[R] c) := rfl

/-- Evaluating `PaperLib.AlgEquiv.leg23` on $a \otimes z$ leaves $a$ fixed and applies $F$ to
$z$. -/
@[simp, grind =]
theorem leg23_tmul_right (F : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') (a : A) (z : B ⊗[R] C) :
    leg23 A F (a ⊗ₜ[R] z) = a ⊗ₜ[R] F z := rfl

/-- Evaluating `PaperLib.AlgEquiv.leg13` on $a \otimes (b \otimes c)$ applies $G$ to $a \otimes c$
via `Algebra.TensorProduct.leftComm`. -/
@[simp, grind =]
theorem leg13_tmul (G : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') (a : A) (b : B) (c : C) :
    leg13 B G (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      _root_.Algebra.TensorProduct.leftComm R B A' C' (b ⊗ₜ[R] G (a ⊗ₜ[R] c)) := rfl

/-- `PaperLib.AlgEquiv.leg12` preserves `AlgEquiv.refl`. -/
@[simp, grind =]
theorem leg12_refl :
    leg12 C (_root_.AlgEquiv.refl : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) = _root_.AlgEquiv.refl :=
  _root_.AlgEquiv.coe_toAlgHom_injective AlgHom.leg12_id

/-- `PaperLib.AlgEquiv.leg23` preserves `AlgEquiv.refl`. -/
@[simp, grind =]
theorem leg23_refl :
    leg23 A (_root_.AlgEquiv.refl : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) = _root_.AlgEquiv.refl :=
  _root_.Algebra.TensorProduct.congr_refl

/-- `PaperLib.AlgEquiv.leg13` preserves `AlgEquiv.refl`. -/
@[simp, grind =]
theorem leg13_refl :
    leg13 B (_root_.AlgEquiv.refl : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) = _root_.AlgEquiv.refl :=
  _root_.AlgEquiv.coe_toAlgHom_injective AlgHom.leg13_id

/-- `PaperLib.AlgEquiv.leg12` commutes with `AlgEquiv.trans`. -/
@[simp, grind =]
theorem leg12_trans (E₁ : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') (E₂ : A' ⊗[R] B' ≃ₐ[R] A'' ⊗[R] B'') :
    leg12 C (E₁.trans E₂) = (leg12 C E₁).trans (leg12 C E₂) :=
  _root_.AlgEquiv.coe_toAlgHom_injective (AlgHom.leg12_comp E₂.toAlgHom E₁.toAlgHom)

/-- `PaperLib.AlgEquiv.leg23` commutes with `AlgEquiv.trans`. -/
@[simp, grind =]
theorem leg23_trans (F₁ : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') (F₂ : B' ⊗[R] C' ≃ₐ[R] B'' ⊗[R] C'') :
    leg23 A (F₁.trans F₂) = (leg23 A F₁).trans (leg23 A F₂) :=
  _root_.AlgEquiv.coe_toAlgHom_injective (AlgHom.leg23_comp F₂.toAlgHom F₁.toAlgHom)

/-- `PaperLib.AlgEquiv.leg13` commutes with `AlgEquiv.trans`. -/
@[simp, grind =]
theorem leg13_trans (G₁ : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') (G₂ : A' ⊗[R] C' ≃ₐ[R] A'' ⊗[R] C'') :
    leg13 B (G₁.trans G₂) = (leg13 B G₁).trans (leg13 B G₂) :=
  _root_.AlgEquiv.coe_toAlgHom_injective (AlgHom.leg13_comp G₂.toAlgHom G₁.toAlgHom)

/-- `PaperLib.AlgEquiv.leg12` commutes with `AlgEquiv.symm`. -/
@[simp, grind =]
theorem leg12_symm (E : A ⊗[R] B ≃ₐ[R] A' ⊗[R] B') : (leg12 C E).symm = leg12 C E.symm := rfl

/-- `PaperLib.AlgEquiv.leg23` commutes with `AlgEquiv.symm`. -/
@[simp, grind =]
theorem leg23_symm (F : B ⊗[R] C ≃ₐ[R] B' ⊗[R] C') : (leg23 A F).symm = leg23 A F.symm := rfl

/-- `PaperLib.AlgEquiv.leg13` commutes with `AlgEquiv.symm`. -/
@[simp, grind =]
theorem leg13_symm (G : A ⊗[R] C ≃ₐ[R] A' ⊗[R] C') : (leg13 B G).symm = leg13 B G.symm := by
  apply _root_.AlgEquiv.coe_toAlgHom_injective
  refine _root_.Algebra.TensorProduct.ext' fun _ bc' ↦ ?_
  induction bc' using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [tmul_add, map_add, hx, hy]

variable (R A B C) in
/-- Bundled automorphism group homomorphism sending
$E \in \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(A \otimes_R B)$ to
$E_{12} \in \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(A \otimes_R (B \otimes_R C))$. -/
@[expose]
def leg12Hom : (A ⊗[R] B ≃ₐ[R] A ⊗[R] B) →* (A ⊗[R] (B ⊗[R] C) ≃ₐ[R] A ⊗[R] (B ⊗[R] C)) where
  toFun := leg12 C
  map_one' := leg12_refl
  map_mul' E₁ E₂ := leg12_trans E₂ E₁

/-- Equational unfolding of `PaperLib.AlgEquiv.leg12Hom`. -/
theorem leg12Hom_def :
    leg12Hom R A B C =
      { toFun := leg12 C, map_one' := leg12_refl, map_mul' := fun E₁ E₂ ↦ leg12_trans E₂ E₁ } :=
  rfl

/-- Evaluating `PaperLib.AlgEquiv.leg12Hom` at $E$ gives `leg12 C E`. -/
@[simp, grind =]
theorem leg12Hom_apply (E : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) : leg12Hom R A B C E = leg12 C E := rfl

variable (R A B C) in
/-- Bundled automorphism group homomorphism sending
$F \in \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(B \otimes_R C)$ to
$F_{23} \in \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(A \otimes_R (B \otimes_R C))$. -/
@[expose]
def leg23Hom : (B ⊗[R] C ≃ₐ[R] B ⊗[R] C) →* (A ⊗[R] (B ⊗[R] C) ≃ₐ[R] A ⊗[R] (B ⊗[R] C)) where
  toFun := leg23 A
  map_one' := leg23_refl
  map_mul' F₁ F₂ := leg23_trans F₂ F₁

/-- Equational unfolding of `PaperLib.AlgEquiv.leg23Hom`. -/
theorem leg23Hom_def :
    leg23Hom R A B C =
      { toFun := leg23 A, map_one' := leg23_refl, map_mul' := fun F₁ F₂ ↦ leg23_trans F₂ F₁ } :=
  rfl

/-- Evaluating `PaperLib.AlgEquiv.leg23Hom` at $F$ gives `leg23 A F`. -/
@[simp, grind =]
theorem leg23Hom_apply (F : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) : leg23Hom R A B C F = leg23 A F := rfl

variable (R A B C) in
/-- Bundled automorphism group homomorphism sending
$G \in \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(A \otimes_R C)$ to
$G_{13} \in \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(A \otimes_R (B \otimes_R C))$. -/
@[expose]
def leg13Hom : (A ⊗[R] C ≃ₐ[R] A ⊗[R] C) →* (A ⊗[R] (B ⊗[R] C) ≃ₐ[R] A ⊗[R] (B ⊗[R] C)) where
  toFun := leg13 B
  map_one' := leg13_refl
  map_mul' G₁ G₂ := leg13_trans G₂ G₁

/-- Equational unfolding of `PaperLib.AlgEquiv.leg13Hom`. -/
theorem leg13Hom_def :
    leg13Hom R A B C =
      { toFun := leg13 B, map_one' := leg13_refl, map_mul' := fun G₁ G₂ ↦ leg13_trans G₂ G₁ } :=
  rfl

/-- Evaluating `PaperLib.AlgEquiv.leg13Hom` at $G$ gives `leg13 B G`. -/
@[simp, grind =]
theorem leg13Hom_apply (G : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) : leg13Hom R A B C G = leg13 B G := rfl

/-- `PaperLib.AlgEquiv.leg12` preserves $1$ in the automorphism group. -/
@[simp, grind =]
theorem leg12_one : leg12 C (1 : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) = 1 := map_one (leg12Hom R A B C)

/-- `PaperLib.AlgEquiv.leg23` preserves $1$ in the automorphism group. -/
@[simp, grind =]
theorem leg23_one : leg23 A (1 : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) = 1 := map_one (leg23Hom R A B C)

/-- `PaperLib.AlgEquiv.leg13` preserves $1$ in the automorphism group. -/
@[simp, grind =]
theorem leg13_one : leg13 B (1 : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) = 1 := map_one (leg13Hom R A B C)

/-- `PaperLib.AlgEquiv.leg12` preserves multiplication in the automorphism group. -/
@[simp, grind =]
theorem leg12_mul (E₁ E₂ : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) :
    leg12 C (E₁ * E₂) = leg12 C E₁ * leg12 C E₂ := map_mul (leg12Hom R A B C) E₁ E₂

/-- `PaperLib.AlgEquiv.leg23` preserves multiplication in the automorphism group. -/
@[simp, grind =]
theorem leg23_mul (F₁ F₂ : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) :
    leg23 A (F₁ * F₂) = leg23 A F₁ * leg23 A F₂ := map_mul (leg23Hom R A B C) F₁ F₂

/-- `PaperLib.AlgEquiv.leg13` preserves multiplication in the automorphism group. -/
@[simp, grind =]
theorem leg13_mul (G₁ G₂ : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) :
    leg13 B (G₁ * G₂) = leg13 B G₁ * leg13 B G₂ := map_mul (leg13Hom R A B C) G₁ G₂

/-- `PaperLib.AlgEquiv.leg12` commutes with group inversion. -/
@[simp, grind =]
theorem leg12_inv (E : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) : leg12 C (E⁻¹) = (leg12 C E)⁻¹ :=
  map_inv (leg12Hom R A B C) E

/-- `PaperLib.AlgEquiv.leg23` commutes with group inversion. -/
@[simp, grind =]
theorem leg23_inv (F : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) : leg23 A (F⁻¹) = (leg23 A F)⁻¹ :=
  map_inv (leg23Hom R A B C) F

/-- `PaperLib.AlgEquiv.leg13` commutes with group inversion. -/
@[simp, grind =]
theorem leg13_inv (G : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) : leg13 B (G⁻¹) = (leg13 B G)⁻¹ :=
  map_inv (leg13Hom R A B C) G

/-- `PaperLib.AlgEquiv.leg12` commutes with natural powers. -/
@[simp, grind =]
theorem leg12_pow (E : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) (n : ℕ) : leg12 C (E ^ n) = leg12 C E ^ n :=
  map_pow (leg12Hom R A B C) E n

/-- `PaperLib.AlgEquiv.leg23` commutes with natural powers. -/
@[simp, grind =]
theorem leg23_pow (F : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) (n : ℕ) : leg23 A (F ^ n) = leg23 A F ^ n :=
  map_pow (leg23Hom R A B C) F n

/-- `PaperLib.AlgEquiv.leg13` commutes with natural powers. -/
@[simp, grind =]
theorem leg13_pow (G : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) (n : ℕ) : leg13 B (G ^ n) = leg13 B G ^ n :=
  map_pow (leg13Hom R A B C) G n

/-- `PaperLib.AlgEquiv.leg12` commutes with integer powers. -/
@[simp, grind =]
theorem leg12_zpow (E : A ⊗[R] B ≃ₐ[R] A ⊗[R] B) (n : ℤ) : leg12 C (E ^ n) = leg12 C E ^ n :=
  map_zpow (leg12Hom R A B C) E n

/-- `PaperLib.AlgEquiv.leg23` commutes with integer powers. -/
@[simp, grind =]
theorem leg23_zpow (F : B ⊗[R] C ≃ₐ[R] B ⊗[R] C) (n : ℤ) : leg23 A (F ^ n) = leg23 A F ^ n :=
  map_zpow (leg23Hom R A B C) F n

/-- `PaperLib.AlgEquiv.leg13` commutes with integer powers. -/
@[simp, grind =]
theorem leg13_zpow (G : A ⊗[R] C ≃ₐ[R] A ⊗[R] C) (n : ℤ) : leg13 B (G ^ n) = leg13 B G ^ n :=
  map_zpow (leg13Hom R A B C) G n

end LegEquivProperties

end PaperLib.AlgEquiv
