module

public import PaperLib.Algebra.YangBaxter.SkewBrace
public import PaperLib.Algebra.SkewBrace.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Left Cancellative Left Semi-Braces, Decomposition, and Semidirect Products

This module develops the general theory of **left cancellative left semi-braces**
$(B, +, \cdot)$ introduced by Catino, Colazzo, and Stefanelli (2017) and further studied by
Catino, Cedó, and Stefanelli (2022). A left cancellative left semi-brace consists of a left
cancellative additive semigroup $(B, +)$ and a multiplicative group $(B, \cdot)$ sharing the same
carrier and satisfying the compatibility identity
$$a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$$
for all $a, b, c \in B$.

## Main declarations

- `LeftCancelLeftSemiBrace`, `LeftCancelLeftSemiBrace.one_add_one`,
  `LeftCancelLeftSemiBrace.one_add`, `LeftCancelLeftSemiBrace.IsAddIdempotent`,
  `LeftCancelLeftSemiBrace.isAddIdempotent_add_one`,
  `LeftCancelLeftSemiBrace.isAddIdempotent_add_left`: typeclass and basic additive/multiplicative
  identities.
- `SkewLeftBrace.toLeftCancelLeftSemiBrace`,
  `LeftCancelLeftSemiBrace.toSkewLeftBraceOfAddGroup`,
  `TrivialLeftSemiBrace`, `TrivialLeftSemiBrace.instLeftCancelLeftSemiBrace`,
  `LeftCancelLeftSemiBrace.IsTrivial`: bridges with skew left braces and trivial left semi-braces.
- `LeftCancelLeftSemiBrace.skewBraceSubgroup`, `LeftCancelLeftSemiBrace.SkewBraceCarrier`,
  `LeftCancelLeftSemiBrace.instSkewLeftBraceSkewBraceSubgroup`,
  `LeftCancelLeftSemiBrace.idempotentSubgroup`, `LeftCancelLeftSemiBrace.IdempotentCarrier`,
  `LeftCancelLeftSemiBrace.existsUnique_add_mem_skewBrace_idempotent`,
  `LeftCancelLeftSemiBrace.existsUnique_mul_mem_skewBrace_idempotent`: canonical skew left brace
  $G = B + 1$, additive idempotent subgroup $E$, additive direct sum $B = G + E$, and
  multiplicative factorization $B = G \cdot E$.
- `LeftCancelLeftSemiBrace.lambdaFun`, `LeftCancelLeftSemiBrace.lambdaAddAut`,
  `LeftCancelLeftSemiBrace.lambda`, `LeftCancelLeftSemiBrace.lambdaFun_mem_idempotents_iff`,
  `LeftCancelLeftSemiBrace.lambdaFun_one_eq_one_iff`, `LeftCancelLeftSemiBrace.lambdaIdem`: the
  $\lambda$-action homomorphism into $\mathrm{Aut}(B, +)$ and its restriction $\lambda|_E$ to
  additive idempotents.
- `LeftCancelLeftSemiBraceHom`, `LeftCancelLeftSemiBraceEquiv`,
  `LeftCancelLeftSemiBrace.IsIdeal`,
  `LeftCancelLeftSemiBrace.isIdeal_idempotentSubgroup_iff_normal`,
  `LeftCancelLeftSemiBrace.isIdeal_skewBraceSubgroup_iff_normal`: morphisms, isomorphisms, and
  ideals of left cancellative left semi-braces.
- `LeftCancelLeftSemiBrace.SemidirectProduct`,
  `LeftCancelLeftSemiBrace.equivSemidirectOfNormalIdempotent`,
  `LeftCancelLeftSemiBrace.isIdeal_idempotentSubgroup_iff_nonempty_equiv_semidirect`:
  semidirect products $B_1 \rtimes_\alpha B_2$ and the characterization of left cancellative left
  semi-braces whose additive idempotents form an ideal.
-/

@[expose] public section

universe u

section CoreClass

/-- A **left cancellative left semi-brace** is a type $B$ equipped with a left cancellative
additive semigroup structure $(B, +)$ and a multiplicative group structure $(B, \cdot)$ satisfying
$a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$ for all $a, b, c \in B$. -/
class LeftCancelLeftSemiBrace (B : Type*) extends AddLeftCancelSemigroup B, Group B where
  /-- Left semi-brace distributivity law $a \cdot (b + c) = a \cdot b + a \cdot (a^{-1} + c)$. -/
  mul_add : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)

namespace LeftCancelLeftSemiBrace

variable {B : Type*} [LeftCancelLeftSemiBrace B]

/-- In any left cancellative left semi-brace $B$, the multiplicative identity $1$ is an additive
idempotent: $1 + 1 = 1$. -/
theorem one_add_one : (1 : B) + 1 = 1 := by
  have h := mul_add (1 : B) 1 1
  simp only [one_mul, inv_one] at h
  exact (add_left_cancel h).symm

/-- In any left cancellative left semi-brace $B$, the multiplicative identity $1$ is a left
additive identity: $1 + b = b$ for all $b \in B$. -/
@[simp, grind =]
theorem one_add (b : B) : (1 : B) + b = b := by
  have h := mul_add (1 : B) 1 b
  simp only [one_mul, inv_one] at h
  exact (add_left_cancel h).symm

/-- Adding $1$ on the right twice is the same as adding $1$ once: $(b + 1) + 1 = b + 1$. -/
@[simp, grind =]
theorem add_one_add_one (b : B) : (b + 1) + 1 = b + 1 := by
  rw [add_assoc, one_add_one]

/-- Predicate asserting that $e \in B$ is an additive idempotent ($e + e = e$). -/
def IsAddIdempotent (e : B) : Prop := e + e = e

/-- Definitional equality for `LeftCancelLeftSemiBrace.IsAddIdempotent`. -/
theorem isAddIdempotent_def (e : B) : IsAddIdempotent e = (e + e = e) := rfl

/-- Unfolding characterization of `LeftCancelLeftSemiBrace.IsAddIdempotent`. -/
@[simp, grind =]
theorem isAddIdempotent_iff (e : B) : IsAddIdempotent e ↔ e + e = e := Iff.rfl

/-- The multiplicative identity $1$ is an additive idempotent. -/
theorem one_isAddIdempotent : IsAddIdempotent (1 : B) := one_add_one

/-- If $e \in B$ is an additive idempotent, then $e^{-1} + 1 = 1$. -/
theorem isAddIdempotent_inv_add_one {e : B} (he : IsAddIdempotent e) : e⁻¹ + 1 = 1 := by
  have h := mul_add e 1 1
  rw [one_add_one, mul_one] at h
  have h' : e + e = e + e * (e⁻¹ + 1) := he.trans h
  have heq : e = e * (e⁻¹ + 1) := add_left_cancel h'
  calc e⁻¹ + 1 = e⁻¹ * (e * (e⁻¹ + 1)) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = e⁻¹ * e := by rw [← heq]
    _ = 1 := inv_mul_cancel e

/-- If $e \in B$ is an additive idempotent, then $e^{-1}$ is also an additive idempotent. -/
theorem isAddIdempotent_inv {e : B} (he : IsAddIdempotent e) : IsAddIdempotent e⁻¹ := by
  have h1 := isAddIdempotent_inv_add_one he
  calc e⁻¹ + e⁻¹ = e⁻¹ + (1 + e⁻¹) := by rw [one_add]
    _ = (e⁻¹ + 1) + e⁻¹ := (add_assoc e⁻¹ 1 e⁻¹).symm
    _ = 1 + e⁻¹ := by rw [h1]
    _ = e⁻¹ := one_add e⁻¹

/-- If $e \in B$ is an additive idempotent, then $e + 1 = 1$. -/
theorem isAddIdempotent_add_one {e : B} (he : IsAddIdempotent e) : e + 1 = 1 := by
  simpa only [inv_inv] using isAddIdempotent_inv_add_one (isAddIdempotent_inv he)

/-- Every additive idempotent $e \in B$ is a left additive identity on all of $B$: $e + b = b$. -/
theorem isAddIdempotent_add_left {e : B} (he : IsAddIdempotent e) (b : B) : e + b = b := by
  calc e + b = e + (1 + b) := by rw [one_add]
    _ = (e + 1) + b := (add_assoc e 1 b).symm
    _ = 1 + b := by rw [isAddIdempotent_add_one he]
    _ = b := one_add b

/-- Conversely, if $e + 1 = 1$, then $e$ is an additive idempotent. -/
theorem isAddIdempotent_of_add_one_eq_one {e : B} (h : e + 1 = 1) : IsAddIdempotent e := by
  calc e + e = e + (1 + e) := by rw [one_add]
    _ = (e + 1) + e := (add_assoc e 1 e).symm
    _ = 1 + e := by rw [h]
    _ = e := one_add e

/-- An element $e \in B$ is an additive idempotent if and only if $e + 1 = 1$. -/
theorem isAddIdempotent_iff_add_one_eq_one (e : B) : IsAddIdempotent e ↔ e + 1 = 1 :=
  ⟨isAddIdempotent_add_one, isAddIdempotent_of_add_one_eq_one⟩

variable (B) in
/-- Predicate asserting that $B$ is a **trivial** left cancellative left semi-brace, i.e.,
$a + b = b$ for all $a, b \in B$. -/
def IsTrivial : Prop := ∀ a b : B, a + b = b

variable (B) in
/-- Definitional equality for `LeftCancelLeftSemiBrace.IsTrivial`. -/
theorem isTrivial_def : IsTrivial B = (∀ a b : B, a + b = b) := rfl

variable (B) in
/-- Unfolding characterization of `LeftCancelLeftSemiBrace.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff : IsTrivial B ↔ ∀ a b : B, a + b = b := Iff.rfl

/-- A left cancellative left semi-brace is trivial if and only if every element is an additive
idempotent. -/
theorem isTrivial_iff_forall_isAddIdempotent : IsTrivial B ↔ ∀ e : B, IsAddIdempotent e :=
  ⟨fun h e ↦ h e e, fun h a b ↦ isAddIdempotent_add_left (h a) b⟩

end LeftCancelLeftSemiBrace

/-- Reinterpret any `SkewLeftBrace` as a `LeftCancelLeftSemiBrace`. -/
@[instance_reducible]
def SkewLeftBrace.toLeftCancelLeftSemiBrace (A : Type*) [SkewLeftBrace A] :
    LeftCancelLeftSemiBrace A where
  mul_add a b c := by
    rw [SkewLeftBrace.mul_add, SkewLeftBrace.mul_add, mul_inv_cancel, SkewLeftBrace.one_eq_zero]
    simp only [sub_eq_add_neg, zero_add, add_assoc]

/-- If a `LeftCancelLeftSemiBrace` carrier also has a compatible `AddGroup` structure, it is a
`SkewLeftBrace`. -/
@[instance_reducible]
def LeftCancelLeftSemiBrace.toSkewLeftBraceOfAddGroup (B : Type*) [AddGroup B] [Group B]
    (hmul : ∀ a b c : B, a * (b + c) = a * b + a * (a⁻¹ + c)) : SkewLeftBrace B where
  mul_add a b c := by
    have hone : (1 : B) = 0 := by
      have h0 := hmul 1 0 0
      simp only [one_mul, inv_one, add_zero] at h0
      have h1 : (0 : B) + 0 = 0 + 1 := (add_zero 0).trans h0
      exact (add_left_cancel h1).symm
    have h := hmul a b c
    have h2 : a * (a⁻¹ + c) = -a + a * c := by
      have ha := hmul a 1 c
      rw [hone, zero_add, ← hone, mul_one] at ha
      exact eq_neg_add_of_add_eq ha.symm
    rw [h, h2, sub_eq_add_neg, add_assoc]

/-- Type wrapper equipping an arbitrary group $(G, \cdot)$ with the **trivial left semi-brace**
structure in which $a + b = b$ and multiplication is inherited from $G$. -/
structure TrivialLeftSemiBrace (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialLeftSemiBrace G`. -/
  ofMul ::
  /-- Extract the underlying element of $G$ from `TrivialLeftSemiBrace G`. -/
  toMul : G

namespace TrivialLeftSemiBrace

variable {G : Type*}

/-- Extensionality for `TrivialLeftSemiBrace G`. -/
@[ext]
theorem ext {x y : TrivialLeftSemiBrace G} (h : x.toMul = y.toMul) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Equivalence between `TrivialLeftSemiBrace G` and $G$. -/
def equiv : TrivialLeftSemiBrace G ≃ G := ⟨toMul, ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional equality for `TrivialLeftSemiBrace.equiv`. -/
theorem equiv_def : equiv G = ⟨toMul, ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : TrivialLeftSemiBrace G) : equiv G x = x.toMul := rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofMul g := rfl

/-- Left cancellative additive semigroup structure on `TrivialLeftSemiBrace G` ($x + y = y$). -/
instance instAddLeftCancelSemigroup : AddLeftCancelSemigroup (TrivialLeftSemiBrace G) where
  add _ y := y
  add_assoc _ _ _ := rfl
  add_left_cancel _ _ _ h := h

/-- Multiplicative group structure on `TrivialLeftSemiBrace G` inherited from $G$. -/
instance instGroup [Group G] : Group (TrivialLeftSemiBrace G) where
  one := ofMul 1
  mul x y := ofMul (x.toMul * y.toMul)
  inv x := ofMul x.toMul⁻¹
  mul_assoc x y z := ext (mul_assoc x.toMul y.toMul z.toMul)
  one_mul x := ext (one_mul x.toMul)
  mul_one x := ext (mul_one x.toMul)
  inv_mul_cancel x := ext (inv_mul_cancel x.toMul)

@[simp, grind =]
theorem toMul_add (x y : TrivialLeftSemiBrace G) : (x + y).toMul = y.toMul := rfl

@[simp, grind =]
theorem toMul_one [Group G] : (1 : TrivialLeftSemiBrace G).toMul = 1 := rfl

@[simp, grind =]
theorem toMul_mul [Group G] (x y : TrivialLeftSemiBrace G) :
    (x * y).toMul = x.toMul * y.toMul := rfl

@[simp, grind =]
theorem toMul_inv [Group G] (x : TrivialLeftSemiBrace G) : x⁻¹.toMul = x.toMul⁻¹ := rfl

/-- Any group $G$ becomes a left cancellative left semi-brace under $x + y = y$. -/
instance instLeftCancelLeftSemiBrace [Group G] :
    LeftCancelLeftSemiBrace (TrivialLeftSemiBrace G) where
  mul_add _ _ _ := rfl

/-- `TrivialLeftSemiBrace G` satisfies `LeftCancelLeftSemiBrace.IsTrivial`. -/
theorem isTrivial [Group G] : LeftCancelLeftSemiBrace.IsTrivial (TrivialLeftSemiBrace G) :=
  fun _ _ ↦ rfl

instance instNontrivial [Nontrivial G] : Nontrivial (TrivialLeftSemiBrace G) :=
  (equiv G).symm.injective.nontrivial

instance instFintype [Fintype G] : Fintype (TrivialLeftSemiBrace G) :=
  Fintype.ofEquiv G (equiv G).symm

instance instFinite [Finite G] : Finite (TrivialLeftSemiBrace G) :=
  Finite.of_equiv G (equiv G).symm

end TrivialLeftSemiBrace

end CoreClass

section DecompositionAndLambda

namespace LeftCancelLeftSemiBrace

variable {B : Type*} [LeftCancelLeftSemiBrace B]

/-! ### 1. Canonical Skew Left Brace $G = B + 1$ and Idempotent Subgroup $E$ -/

/-- If $g + 1 = g$, then $g^{-1} + 1 = g^{-1}$. -/
theorem inv_add_one_of_add_one {g : B} (hg : g + 1 = g) : g⁻¹ + 1 = g⁻¹ := by
  have h1 := mul_add g 1 1
  rw [one_add_one, mul_one] at h1
  have h2 : g + 1 = g + g * (g⁻¹ + 1) := hg.trans h1
  have h3 : 1 = g * (g⁻¹ + 1) := add_left_cancel h2
  calc g⁻¹ + 1 = g⁻¹ * (g * (g⁻¹ + 1)) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = g⁻¹ * 1 := by rw [← h3]
    _ = g⁻¹ := mul_one g⁻¹

variable (B) in
/-- The canonical subgroup $G = \{g \in B \mid g + 1 = g\} = B + 1$ of a left cancellative left
semi-brace $B$, which carries a skew left brace structure. -/
def skewBraceSubgroup : Subgroup B where
  carrier := {g : B | g + 1 = g}
  one_mem' := one_add_one
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    have h1 := mul_add g₁ g₂ 1
    rw [hg₂, inv_add_one_of_add_one hg₁, mul_inv_cancel] at h1
    exact h1.symm
  inv_mem' {_} hg := inv_add_one_of_add_one hg

@[simp, grind =]
theorem mem_skewBraceSubgroup_iff {g : B} : g ∈ skewBraceSubgroup B ↔ g + 1 = g := Iff.rfl

/-- For every $b \in B$, $b + 1$ belongs to `skewBraceSubgroup B`. -/
theorem add_one_mem_skewBraceSubgroup (b : B) : b + 1 ∈ skewBraceSubgroup B :=
  add_one_add_one b

/-- If $g_1, g_2 \in \text{skewBraceSubgroup } B$, then $g_1 + g_2 \in \text{skewBraceSubgroup } B$.
-/
theorem add_mem_skewBraceSubgroup {g₁ g₂ : B} (_hg₁ : g₁ ∈ skewBraceSubgroup B)
    (hg₂ : g₂ ∈ skewBraceSubgroup B) : g₁ + g₂ ∈ skewBraceSubgroup B := by
  rw [mem_skewBraceSubgroup_iff, add_assoc, hg₂]

/-- For every $g \in \text{skewBraceSubgroup } B$, $g + g \cdot (g^{-1} + g^{-1}) = 1$. -/
theorem add_mul_inv_add_inv_eq_one {g : B} (_hg : g ∈ skewBraceSubgroup B) :
    g + g * (g⁻¹ + g⁻¹) = 1 := by
  have h := mul_add g 1 g⁻¹
  rw [one_add, mul_inv_cancel, mul_one] at h
  exact h.symm

/-- For every $g \in \text{skewBraceSubgroup } B$, $g \cdot (g^{-1} + g^{-1}) \in G$. -/
theorem mul_inv_add_inv_mem_skewBraceSubgroup {g : B} (hg : g ∈ skewBraceSubgroup B) :
    g * (g⁻¹ + g⁻¹) ∈ skewBraceSubgroup B := by
  rw [mem_skewBraceSubgroup_iff]
  have h := mul_add g (g⁻¹ + g⁻¹) 1
  have hinv : g⁻¹ + 1 = g⁻¹ := (skewBraceSubgroup B).inv_mem hg
  rw [add_assoc, hinv, mul_inv_cancel] at h
  exact h.symm

/-- For every $g \in \text{skewBraceSubgroup } B$, $g \cdot (g^{-1} + g^{-1}) + g = 1$. -/
theorem mul_inv_add_inv_add_eq_one {g : B} (hg : g ∈ skewBraceSubgroup B) :
    g * (g⁻¹ + g⁻¹) + g = 1 := by
  have h : g + (g * (g⁻¹ + g⁻¹) + g) = g + 1 := by
    rw [← add_assoc, add_mul_inv_add_inv_eq_one hg, one_add, hg]
  exact add_left_cancel h

variable (B) in
/-- Type alias for `skewBraceSubgroup B` carrying the canonical `SkewLeftBrace` structure of a
left cancellative left semi-brace $B$. -/
abbrev SkewBraceCarrier := skewBraceSubgroup B

instance instZeroSkewBraceSubgroup : Zero (skewBraceSubgroup B) := ⟨⟨1, one_add_one⟩⟩

instance instAddSkewBraceSubgroup : Add (skewBraceSubgroup B) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, add_mem_skewBraceSubgroup x.2 y.2⟩⟩

instance instNegSkewBraceSubgroup : Neg (skewBraceSubgroup B) :=
  ⟨fun x ↦ ⟨x.1 * (x.1⁻¹ + x.1⁻¹), mul_inv_add_inv_mem_skewBraceSubgroup x.2⟩⟩

/-- Additive group structure on `skewBraceSubgroup B` with additive identity `1` and inverse
`g ↦ g * (g⁻¹ + g⁻¹)`. -/
instance instAddGroupSkewBraceSubgroup : AddGroup (skewBraceSubgroup B) where
  sub x y := ⟨x.1 + y.1 * (y.1⁻¹ + y.1⁻¹),
    add_mem_skewBraceSubgroup x.2 (mul_inv_add_inv_mem_skewBraceSubgroup y.2)⟩
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (one_add x.1)
  add_zero x := Subtype.ext x.2
  neg_add_cancel x := Subtype.ext (mul_inv_add_inv_add_eq_one x.2)
  sub_eq_add_neg _ _ := rfl

/-- The subgroup $G = B + 1$ of a left cancellative left semi-brace $B$ is canonically a
`SkewLeftBrace`. -/
instance instSkewLeftBraceSkewBraceSubgroup : SkewLeftBrace (skewBraceSubgroup B) where
  mul_add a b c := Subtype.ext (by
    rw [sub_eq_add_neg]
    change a.1 * (b.1 + c.1) = a.1 * b.1 + a.1 * (a.1⁻¹ + a.1⁻¹) + a.1 * c.1
    rw [LeftCancelLeftSemiBrace.mul_add, add_assoc]
    congr 1
    have h1 := LeftCancelLeftSemiBrace.mul_add a.1 1 c.1
    rw [one_add, mul_one] at h1
    calc a.1 * (a.1⁻¹ + c.1)
        = 1 + a.1 * (a.1⁻¹ + c.1) := (one_add _).symm
      _ = (a.1 * (a.1⁻¹ + a.1⁻¹) + a.1) + a.1 * (a.1⁻¹ + c.1) := by
          rw [mul_inv_add_inv_add_eq_one a.2]
      _ = a.1 * (a.1⁻¹ + a.1⁻¹) + (a.1 + a.1 * (a.1⁻¹ + c.1)) := add_assoc _ _ _
      _ = a.1 * (a.1⁻¹ + a.1⁻¹) + a.1 * c.1 := by rw [← h1])

instance instSkewLeftBraceSkewBraceCarrier : SkewLeftBrace (SkewBraceCarrier B) :=
  instSkewLeftBraceSkewBraceSubgroup

variable (B) in
/-- The canonical subgroup $E = \{e \in B \mid e + e = e\}$ of additive idempotents of a left
cancellative left semi-brace $B$. -/
def idempotentSubgroup : Subgroup B where
  carrier := {e : B | IsAddIdempotent e}
  one_mem' := one_isAddIdempotent
  mul_mem' {e₁ e₂} _ he₂ := by
    rw [Set.mem_ofPred_eq, isAddIdempotent_iff]
    have h := mul_add e₁ e₂ e₂
    rw [he₂, isAddIdempotent_add_left (isAddIdempotent_inv ‹_›) e₂] at h
    exact h.symm
  inv_mem' {_} he := isAddIdempotent_inv he

@[simp, grind =]
theorem mem_idempotentSubgroup_iff {e : B} : e ∈ idempotentSubgroup B ↔ e + e = e := Iff.rfl

variable (B) in
/-- Type alias for `idempotentSubgroup B` carrying the trivial left semi-brace structure. -/
abbrev IdempotentCarrier := idempotentSubgroup B

/-- Left cancellative additive semigroup structure on `idempotentSubgroup B` ($e_1 + e_2 = e_2$).
-/
instance instAddLeftCancelSemigroupIdempotentSubgroup :
    AddLeftCancelSemigroup (idempotentSubgroup B) where
  add _ y := y
  add_assoc _ _ _ := rfl
  add_left_cancel _ _ _ h := h

/-- The subgroup $E$ of additive idempotents is a trivial left cancellative left semi-brace. -/
instance instLeftCancelLeftSemiBraceIdempotentSubgroup :
    LeftCancelLeftSemiBrace (idempotentSubgroup B) where
  mul_add _ _ _ := rfl

instance instLeftCancelLeftSemiBraceIdempotentCarrier :
    LeftCancelLeftSemiBrace (IdempotentCarrier B) :=
  instLeftCancelLeftSemiBraceIdempotentSubgroup

/-- The induced `Add` on `idempotentSubgroup B` agrees with addition in $B$. -/
@[simp, grind =]
theorem coe_add_idempotentSubgroup (e₁ e₂ : idempotentSubgroup B) :
    ((e₁ + e₂ : idempotentSubgroup B) : B) = e₁.1 + e₂.1 :=
  (isAddIdempotent_add_left e₁.2 e₂.1).symm

/-- The subgroups $G = \text{skewBraceSubgroup } B$ and $E = \text{idempotentSubgroup } B$
intersect trivially. -/
theorem skewBraceSubgroup_inf_idempotentSubgroup :
    skewBraceSubgroup B ⊓ idempotentSubgroup B = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hg, he⟩
  rw [Subgroup.mem_bot]
  exact hg.symm.trans (isAddIdempotent_add_one he)

/-! ### 2. The $\lambda$-Action Homomorphism and Unique Decomposition -/

/-- The $\lambda$-map $\lambda_a(b) = a \cdot (a^{-1} + b)$ on a left cancellative left
semi-brace. -/
def lambdaFun (a b : B) : B := a * (a⁻¹ + b)

/-- Definitional equality for `LeftCancelLeftSemiBrace.lambdaFun`. -/
theorem lambdaFun_def (a : B) : lambdaFun a = fun b ↦ a * (a⁻¹ + b) := rfl

theorem lambdaFun_apply (a b : B) : lambdaFun a b = a * (a⁻¹ + b) := rfl

/-- Multiplicative expansion $a \cdot e = a + \lambda_a(e)$ for any $a \in B$ and
$e \in \text{idempotentSubgroup } B$. -/
theorem mul_eq_add_lambdaFun_of_mem_idempotents
    {a e : B} (_he : e ∈ idempotentSubgroup B) :
    a * e = a + lambdaFun a e := by
  have h := mul_add a 1 e
  rw [one_add, mul_one] at h
  exact h

/-- For every $a \in B$, $\lambda_a$ is an additive endomorphism of $(B, +)$. -/
theorem lambdaFun_add (a b c : B) : lambdaFun a (b + c) = lambdaFun a b + lambdaFun a c := by
  rw [lambdaFun_apply, lambdaFun_apply, lambdaFun_apply, ← add_assoc, mul_add]

/-- At $1 \in B$, $\lambda_1$ is the identity map. -/
@[simp, grind =]
theorem lambdaFun_one_left (b : B) : lambdaFun 1 b = b := by
  rw [lambdaFun_apply, inv_one, one_add, one_mul]

/-- Composition law $\lambda_{a \cdot b}(c) = \lambda_a(\lambda_b(c))$. -/
theorem lambdaFun_mul (a b c : B) : lambdaFun (a * b) c = lambdaFun a (lambdaFun b c) := by
  have hb : b * (b⁻¹ * a⁻¹ + c) = a⁻¹ + lambdaFun b c := by
    have h := mul_add b (b⁻¹ * a⁻¹) c
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h
    exact h
  calc lambdaFun (a * b) c = (a * b) * (b⁻¹ * a⁻¹ + c) := by rw [lambdaFun_apply, mul_inv_rev]
    _ = a * (b * (b⁻¹ * a⁻¹ + c)) := mul_assoc a b _
    _ = a * (a⁻¹ + lambdaFun b c) := by rw [hb]
    _ = lambdaFun a (lambdaFun b c) := rfl

/-- For every $a \in B$, $\lambda_a$ is an automorphism of the additive semigroup $(B, +)$. -/
def lambdaAddAut (a : B) : AddAut B where
  toFun := lambdaFun a
  invFun := lambdaFun a⁻¹
  left_inv b := by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one_left]
  right_inv b := by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one_left]
  map_add' := lambdaFun_add a

@[simp, grind =]
theorem lambdaAddAut_apply (a b : B) : lambdaAddAut a b = lambdaFun a b := rfl

@[simp, grind =]
theorem lambdaAddAut_symm_apply (a b : B) : (lambdaAddAut a).symm b = lambdaFun a⁻¹ b := rfl

/-- The group homomorphism $\lambda : (B, \cdot) \to \mathrm{Aut}(B, +)$ sending $a$ to
$\lambda_a$. -/
def lambda : B →* Multiplicative (AddAut B) where
  toFun a := Multiplicative.ofAdd (lambdaAddAut a)
  map_one' := by ext b; exact lambdaFun_one_left b
  map_mul' a b := by ext c; exact lambdaFun_mul a b c

@[simp, grind =]
theorem lambda_apply (a b : B) : (lambda a).toAdd b = lambdaFun a b := rfl

/-- For every $a \in B$, $\lambda_a$ preserves additive idempotents:
$\lambda_a(e) \in E \iff e \in E$. -/
theorem lambdaFun_mem_idempotents_iff (a b : B) :
    lambdaFun a b ∈ idempotentSubgroup B ↔ b ∈ idempotentSubgroup B := by
  constructor
  · intro h
    have h' : lambdaFun a⁻¹ (lambdaFun a b) = lambdaFun a⁻¹ (lambdaFun a b + lambdaFun a b) :=
      congrArg (lambdaFun a⁻¹) h.symm
    rw [lambdaFun_add, ← lambdaFun_mul, inv_mul_cancel, lambdaFun_one_left] at h'
    exact h'.symm
  · intro h
    rw [mem_idempotentSubgroup_iff, ← lambdaFun_add, h]

/-- For every $a \in B$, $\lambda_a(1) = 1 \iff a \in G$. -/
theorem lambdaFun_one_eq_one_iff (a : B) :
    lambdaFun a 1 = 1 ↔ a ∈ skewBraceSubgroup B := by
  constructor
  · intro h
    have h1 : a⁻¹ + 1 = a⁻¹ := by
      calc a⁻¹ + 1 = a⁻¹ * (a * (a⁻¹ + 1)) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = a⁻¹ * 1 := by rw [← lambdaFun_apply, h]
        _ = a⁻¹ := mul_one a⁻¹
    simpa only [inv_inv] using (skewBraceSubgroup B).inv_mem h1
  · intro ha
    have ha_inv : a⁻¹ + 1 = a⁻¹ := (skewBraceSubgroup B).inv_mem ha
    rw [lambdaFun_apply, ha_inv, mul_inv_cancel]

/-- **Unique additive decomposition** $B = G + E$: every $b \in B$ decomposes uniquely as
$b = g + e$ with $g \in G$ and $e \in E$. -/
theorem existsUnique_add_mem_skewBrace_idempotent (b : B) :
    ∃! p : skewBraceSubgroup B × idempotentSubgroup B, b = p.1.1 + p.2.1 := by
  let g : skewBraceSubgroup B := ⟨b + 1, add_one_mem_skewBraceSubgroup b⟩
  let e' : idempotentSubgroup B := ⟨g.1⁻¹ * b, by
    rw [mem_idempotentSubgroup_iff]
    apply isAddIdempotent_of_add_one_eq_one
    have h := mul_add g.1⁻¹ b 1
    rw [inv_inv, g.2, inv_mul_cancel] at h
    have h' : (1 : B) + (g.1⁻¹ * b + 1) = 1 + 1 := by
      rw [one_add, ← h, one_add_one]
    exact add_left_cancel h'⟩
  let e : idempotentSubgroup B :=
    ⟨lambdaFun g.1 e'.1, (lambdaFun_mem_idempotents_iff g.1 e'.1).mpr e'.2⟩
  refine ⟨(g, e), ?_, ?_⟩
  · have hmul : g.1 * e'.1 = g.1 + lambdaFun g.1 e'.1 :=
      mul_eq_add_lambdaFun_of_mem_idempotents e'.2
    have hge : g.1 * e'.1 = b := by
      change g.1 * (g.1⁻¹ * b) = b
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    exact hge.symm.trans hmul
  · rintro ⟨g', e''⟩ hbe
    have hg : g' = g := by
      apply Subtype.ext
      have h1 : b + 1 = (g'.1 + e''.1) + 1 := congrArg (· + 1) hbe
      rw [add_assoc, isAddIdempotent_add_one e''.2, g'.2] at h1
      exact h1.symm
    subst hg
    have he : e'' = e := by
      apply Subtype.ext
      have h0 : g.1 + e.1 = b := by
        have hmul := mul_eq_add_lambdaFun_of_mem_idempotents (a := g.1) e'.2
        have hge : g.1 * e'.1 = b := by
          change g.1 * (g.1⁻¹ * b) = b
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        exact hmul.symm.trans hge
      exact add_left_cancel (hbe.symm.trans h0.symm)
    exact Prod.ext rfl he

/-- **Unique multiplicative factorization** $B = G \cdot E$: every $b \in B$ factors uniquely as
$b = g \cdot e$ with $g \in G$ and $e \in E$. -/
theorem existsUnique_mul_mem_skewBrace_idempotent (b : B) :
    ∃! p : skewBraceSubgroup B × idempotentSubgroup B, b = p.1.1 * p.2.1 := by
  let g : skewBraceSubgroup B := ⟨b + 1, add_one_mem_skewBraceSubgroup b⟩
  let e : idempotentSubgroup B := ⟨g.1⁻¹ * b, by
    rw [mem_idempotentSubgroup_iff]
    apply isAddIdempotent_of_add_one_eq_one
    have h := mul_add g.1⁻¹ b 1
    rw [inv_inv, g.2, inv_mul_cancel] at h
    have h' : (1 : B) + (g.1⁻¹ * b + 1) = 1 + 1 := by
      rw [one_add, ← h, one_add_one]
    exact add_left_cancel h'⟩
  refine ⟨(g, e), ?_, ?_⟩
  · change b = g.1 * (g.1⁻¹ * b)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨g', e'⟩ hbe
    have hg : g' = g := by
      apply Subtype.ext
      have hmul : b = g'.1 + lambdaFun g'.1 e'.1 :=
        hbe.trans (mul_eq_add_lambdaFun_of_mem_idempotents e'.2)
      have h1 : b + 1 = (g'.1 + lambdaFun g'.1 e'.1) + 1 := congrArg (· + 1) hmul
      have hlam : lambdaFun g'.1 e'.1 ∈ idempotentSubgroup B :=
        (lambdaFun_mem_idempotents_iff g'.1 e'.1).mpr e'.2
      rw [add_assoc, isAddIdempotent_add_one hlam, g'.2] at h1
      exact h1.symm
    subst hg
    have he : e' = e := by
      apply Subtype.ext
      calc e'.1 = g.1⁻¹ * (g.1 * e'.1) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = g.1⁻¹ * b := by rw [← hbe]
    exact Prod.ext rfl he

variable (B) in
/-- The induced action homomorphism $\lambda|_E : (B, \cdot) \to \mathrm{Perm}(E)$ on the set of
additive idempotents. -/
def lambdaIdem :
    B →* Equiv.Perm (idempotentSubgroup B) where
  toFun a :=
    { toFun := fun e ↦ ⟨lambdaFun a e.1, (lambdaFun_mem_idempotents_iff a e.1).mpr e.2⟩
      invFun := fun e ↦ ⟨lambdaFun a⁻¹ e.1, (lambdaFun_mem_idempotents_iff a⁻¹ e.1).mpr e.2⟩
      left_inv := fun e ↦ Subtype.ext (by
        simp only [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one_left])
      right_inv := fun e ↦ Subtype.ext (by
        simp only [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one_left]) }
  map_one' := by
    ext e
    exact lambdaFun_one_left e.1
  map_mul' a b := by
    ext e
    exact lambdaFun_mul a b e.1

@[simp, grind =]
theorem coe_lambdaIdem_apply (a : B) (e : idempotentSubgroup B) :
    (lambdaIdem B a e : B) = lambdaFun a e.1 := rfl

end LeftCancelLeftSemiBrace

end DecompositionAndLambda

section MorphismsIdealsSemidirect

/-! ### 3. Morphisms, Ideals, and Semidirect Products -/

/-- A bundled homomorphism of left cancellative left semi-braces $B_1 \to B_2$ preserving both
addition and multiplication. -/
@[ext]
structure LeftCancelLeftSemiBraceHom (B₁ B₂ : Type*) [LeftCancelLeftSemiBrace B₁]
    [LeftCancelLeftSemiBrace B₂] where
  /-- Underlying function of the homomorphism. -/
  toFun : B₁ → B₂
  /-- Preservation of addition. -/
  map_add' : ∀ x y : B₁, toFun (x + y) = toFun x + toFun y
  /-- Preservation of the multiplicative identity. -/
  map_one' : toFun 1 = 1
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : B₁, toFun (x * y) = toFun x * toFun y

/-- A bundled isomorphism of left cancellative left semi-braces $B_1 \simeq B_2$ preserving both
addition and multiplication. -/
@[ext]
structure LeftCancelLeftSemiBraceEquiv (B₁ B₂ : Type*) [LeftCancelLeftSemiBrace B₁]
    [LeftCancelLeftSemiBrace B₂] extends B₁ ≃ B₂ where
  /-- Preservation of addition. -/
  map_add' : ∀ x y : B₁, toFun (x + y) = toFun x + toFun y
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : B₁, toFun (x * y) = toFun x * toFun y

namespace LeftCancelLeftSemiBraceHom

variable {B₁ B₂ B₃ : Type*} [LeftCancelLeftSemiBrace B₁] [LeftCancelLeftSemiBrace B₂]
  [LeftCancelLeftSemiBrace B₃]

instance instFunLike : FunLike (LeftCancelLeftSemiBraceHom B₁ B₂) B₁ B₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr

/-- Underlying additive semigroup homomorphism. -/
def toAddHom (f : LeftCancelLeftSemiBraceHom B₁ B₂) : AddHom B₁ B₂ where
  toFun := f.toFun
  map_add' := f.map_add'

/-- Underlying multiplicative monoid homomorphism. -/
def toMonoidHom (f : LeftCancelLeftSemiBraceHom B₁ B₂) : B₁ →* B₂ where
  toFun := f.toFun
  map_one' := f.map_one'
  map_mul' := f.map_mul'

@[simp, grind =]
theorem map_add (f : LeftCancelLeftSemiBraceHom B₁ B₂) (x y : B₁) :
    f (x + y) = f x + f y := f.map_add' x y

@[simp, grind =]
theorem map_mul (f : LeftCancelLeftSemiBraceHom B₁ B₂) (x y : B₁) :
    f (x * y) = f x * f y := f.map_mul' x y

@[simp, grind =]
theorem map_one (f : LeftCancelLeftSemiBraceHom B₁ B₂) : f 1 = 1 := f.map_one'

@[simp, grind =]
theorem map_inv (f : LeftCancelLeftSemiBraceHom B₁ B₂) (x : B₁) : f x⁻¹ = (f x)⁻¹ :=
  f.toMonoidHom.map_inv x

/-- Identity homomorphism of a left cancellative left semi-brace. -/
def id (B : Type*) [LeftCancelLeftSemiBrace B] : LeftCancelLeftSemiBraceHom B B where
  toFun x := x
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Composition of homomorphisms of left cancellative left semi-braces. -/
def comp (g : LeftCancelLeftSemiBraceHom B₂ B₃) (f : LeftCancelLeftSemiBraceHom B₁ B₂) :
    LeftCancelLeftSemiBraceHom B₁ B₃ where
  toFun x := g (f x)
  map_add' x y := by rw [f.map_add, g.map_add]
  map_one' := by rw [f.map_one, g.map_one]
  map_mul' x y := by rw [f.map_mul, g.map_mul]

end LeftCancelLeftSemiBraceHom

namespace LeftCancelLeftSemiBraceEquiv

variable {B₁ B₂ B₃ : Type*} [LeftCancelLeftSemiBrace B₁] [LeftCancelLeftSemiBrace B₂]
  [LeftCancelLeftSemiBrace B₃]

instance instEquivLike : EquivLike (LeftCancelLeftSemiBraceEquiv B₁ B₂) B₁ B₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h1 _ := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h1

/-- Extract the underlying multiplicative group isomorphism `B₁ ≃* B₂`. -/
def toMulEquiv (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) : B₁ ≃* B₂ where
  toEquiv := e.toEquiv
  map_mul' := e.map_mul'

@[simp, grind =]
theorem map_add (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) (x y : B₁) :
    e (x + y) = e x + e y := e.map_add' x y

@[simp, grind =]
theorem map_mul (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) (x y : B₁) :
    e (x * y) = e x * e y := e.map_mul' x y

@[simp, grind =]
theorem map_one (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) : e 1 = 1 :=
  e.toMulEquiv.map_one

@[simp, grind =]
theorem map_inv (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) (x : B₁) : e x⁻¹ = (e x)⁻¹ :=
  e.toMulEquiv.map_inv x

/-- Reinterpret a `LeftCancelLeftSemiBraceEquiv` as a `LeftCancelLeftSemiBraceHom`. -/
def toHom (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) : LeftCancelLeftSemiBraceHom B₁ B₂ where
  toFun := e
  map_add' := e.map_add'
  map_one' := e.toMulEquiv.map_one
  map_mul' := e.map_mul'

/-- Reflexivity of left cancellative left semi-brace isomorphisms. -/
def refl (B : Type*) [LeftCancelLeftSemiBrace B] : LeftCancelLeftSemiBraceEquiv B B where
  toEquiv := Equiv.refl B
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Symmetry of left cancellative left semi-brace isomorphisms. -/
def symm (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) : LeftCancelLeftSemiBraceEquiv B₂ B₁ where
  toEquiv := e.toEquiv.symm
  map_add' x y := e.injective (by
    have h1 : e (e.toEquiv.symm (x + y)) = x + y := e.toEquiv.apply_symm_apply (x + y)
    have h2 : e (e.toEquiv.symm x + e.toEquiv.symm y) = x + y := by
      rw [e.map_add]
      exact congrArg₂ (· + ·) (e.toEquiv.apply_symm_apply x) (e.toEquiv.apply_symm_apply y)
    exact h1.trans h2.symm)
  map_mul' x y := e.injective (by
    have h1 : e (e.toEquiv.symm (x * y)) = x * y := e.toEquiv.apply_symm_apply (x * y)
    have h2 : e (e.toEquiv.symm x * e.toEquiv.symm y) = x * y := by
      rw [e.map_mul]
      exact congrArg₂ (· * ·) (e.toEquiv.apply_symm_apply x) (e.toEquiv.apply_symm_apply y)
    exact h1.trans h2.symm)

/-- Transitivity of left cancellative left semi-brace isomorphisms. -/
def trans (e₁ : LeftCancelLeftSemiBraceEquiv B₁ B₂) (e₂ : LeftCancelLeftSemiBraceEquiv B₂ B₃) :
    LeftCancelLeftSemiBraceEquiv B₁ B₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_add' x y := by
    change e₂ (e₁ (x + y)) = e₂ (e₁ x) + e₂ (e₁ y)
    rw [e₁.map_add, e₂.map_add]
  map_mul' x y := by
    change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y)
    rw [e₁.map_mul, e₂.map_mul]

/-- Construct a `LeftCancelLeftSemiBraceEquiv` from a bijective `LeftCancelLeftSemiBraceHom`. -/
noncomputable def ofBijective (f : LeftCancelLeftSemiBraceHom B₁ B₂) (hf : Function.Bijective f) :
    LeftCancelLeftSemiBraceEquiv B₁ B₂ where
  toEquiv := Equiv.ofBijective f hf
  map_add' := f.map_add
  map_mul' := f.map_mul

/-- Induced `SkewLeftBraceEquiv` on `SkewBraceCarrier` from a `LeftCancelLeftSemiBraceEquiv`. -/
def skewBraceEquiv (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) :
    PaperLib.SkewLeftBraceEquiv (LeftCancelLeftSemiBrace.SkewBraceCarrier B₁)
      (LeftCancelLeftSemiBrace.SkewBraceCarrier B₂) :=
  let e' := LeftCancelLeftSemiBraceEquiv.symm e
  { toFun := fun x ↦ ⟨e x.1, by
      rw [LeftCancelLeftSemiBrace.mem_skewBraceSubgroup_iff, ← e.map_one, ← e.map_add, x.2]⟩
    invFun := fun y ↦ ⟨e' y.1, by
      rw [LeftCancelLeftSemiBrace.mem_skewBraceSubgroup_iff, ← e'.map_one, ← e'.map_add, y.2]⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
    map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.1 y.1) }

/-- Induced multiplicative isomorphism on `idempotentSubgroup` from a
`LeftCancelLeftSemiBraceEquiv`. -/
def idempotentMulEquiv (e : LeftCancelLeftSemiBraceEquiv B₁ B₂) :
    LeftCancelLeftSemiBrace.idempotentSubgroup B₁ ≃*
      LeftCancelLeftSemiBrace.idempotentSubgroup B₂ :=
  let e' := LeftCancelLeftSemiBraceEquiv.symm e
  { toFun := fun x ↦ ⟨e x.1, by
      rw [LeftCancelLeftSemiBrace.mem_idempotentSubgroup_iff, ← e.map_add, x.2]⟩
    invFun := fun y ↦ ⟨e' y.1, by
      rw [LeftCancelLeftSemiBrace.mem_idempotentSubgroup_iff, ← e'.map_add, y.2]⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.1 y.1) }

end LeftCancelLeftSemiBraceEquiv

namespace LeftCancelLeftSemiBrace

variable {B : Type*} [LeftCancelLeftSemiBrace B]

/-- An **ideal** of a left cancellative left semi-brace $B$ (Catino--Colazzo--Stefanelli 2017,
Definition 17) is a subset $I \subseteq B$ that is a normal subgroup of $(B, \cdot)$, such that
$I \cap G$ is a normal subgroup of $(G, +)$, $(n^- + b)^{-1} \cdot b \in I$ for all $b \in B$
and $n \in I \cap G$ (where $n^- = n \cdot (n^{-1} + n^{-1})$ is the additive inverse of $n$ in
$G$), and $\lambda_g(e) \in I$ for all $g \in G$ and $e \in I \cap E$. -/
structure IsIdeal (I : Set B) : Prop where
  /-- $I$ is closed under $1$. -/
  one_mem : (1 : B) ∈ I
  /-- $I$ is closed under multiplication. -/
  mul_mem : ∀ {a b : B}, a ∈ I → b ∈ I → a * b ∈ I
  /-- $I$ is closed under multiplicative inverses. -/
  inv_mem : ∀ {a : B}, a ∈ I → a⁻¹ ∈ I
  /-- $I$ is invariant under multiplicative conjugation. -/
  conj_mem : ∀ {a : B}, a ∈ I → ∀ b : B, b * a * b⁻¹ ∈ I
  /-- $I \cap G$ is a normal subgroup of $(G, +)$. -/
  add_normal_skew : ∀ {n : B}, n ∈ I → n ∈ skewBraceSubgroup B →
    ∀ g ∈ skewBraceSubgroup B, g + n + g * (g⁻¹ + g⁻¹) ∈ I
  /-- $(n^- + b)^{-1} \cdot b \in I$ for all $b \in B$ and $n \in I \cap G$. -/
  rho_mem : ∀ {n : B}, n ∈ I → n ∈ skewBraceSubgroup B → ∀ b : B,
    ((n * (n⁻¹ + n⁻¹)) + b)⁻¹ * b ∈ I
  /-- $\lambda_g(e) \in I$ for all $g \in G$ and $e \in I \cap E$. -/
  lambda_idem_mem : ∀ {e : B}, e ∈ I → e ∈ idempotentSubgroup B →
    ∀ g ∈ skewBraceSubgroup B, lambdaFun g e ∈ I

/-- The subgroup $E = \text{idempotentSubgroup } B$ of additive idempotents is an ideal of $B$ if
and only if $E$ is a normal subgroup of $(B, \cdot)$. -/
theorem isIdeal_idempotentSubgroup_iff_normal :
    IsIdeal (idempotentSubgroup B : Set B) ↔ (idempotentSubgroup B).Normal := by
  refine ⟨fun hI ↦ ⟨fun n hn b ↦ hI.conj_mem hn b⟩, fun hN ↦ ?_⟩
  refine
    { one_mem := (idempotentSubgroup B).one_mem
      mul_mem := fun ha hb ↦ (idempotentSubgroup B).mul_mem ha hb
      inv_mem := fun ha ↦ (idempotentSubgroup B).inv_mem ha
      conj_mem := fun ha b ↦ hN.conj_mem _ ha b
      add_normal_skew := fun {n} hn hg ↦ by
        have hbot : n ∈ (⊥ : Subgroup B) :=
          (@skewBraceSubgroup_inf_idempotentSubgroup B _) ▸ Subgroup.mem_inf.mpr ⟨hg, hn⟩
        rw [Subgroup.mem_bot.mp hbot]
        intro g hg'
        rw [hg', add_mul_inv_add_inv_eq_one hg']
        exact (idempotentSubgroup B).one_mem
      rho_mem := fun {n} hn hg ↦ by
        have hbot : n ∈ (⊥ : Subgroup B) :=
          (@skewBraceSubgroup_inf_idempotentSubgroup B _) ▸ Subgroup.mem_inf.mpr ⟨hg, hn⟩
        rw [Subgroup.mem_bot.mp hbot, inv_one, one_add_one, mul_one]
        intro b
        rw [one_add, inv_mul_cancel]
        exact (idempotentSubgroup B).one_mem
      lambda_idem_mem := fun he _ g _ ↦
        (lambdaFun_mem_idempotents_iff g _).mpr he }

/-- The subgroup $G = \text{skewBraceSubgroup } B$ is an ideal of $B$ if and only if $G$ is a
normal subgroup of $(B, \cdot)$. -/
theorem isIdeal_skewBraceSubgroup_iff_normal :
    IsIdeal (skewBraceSubgroup B : Set B) ↔ (skewBraceSubgroup B).Normal := by
  refine ⟨fun hI ↦ ⟨fun n hn b ↦ hI.conj_mem hn b⟩, fun hN ↦ ?_⟩
  have hfix : ∀ {h e : B}, h ∈ skewBraceSubgroup B → e ∈ idempotentSubgroup B →
      lambdaFun h e = e := by
    intro h e hh he
    have hconj : e⁻¹ * h * e + 1 = e⁻¹ * h * e := by
      rw [← mem_skewBraceSubgroup_iff]
      simpa only [inv_inv] using hN.conj_mem _ hh e⁻¹
    have hm := mul_add e⁻¹ h (lambdaFun h e)
    rw [inv_inv, isAddIdempotent_add_left he (lambdaFun h e)] at hm
    have heq1 : e⁻¹ * h * e = e⁻¹ * h + e⁻¹ * lambdaFun h e := by
      calc e⁻¹ * h * e = e⁻¹ * (h * e) := mul_assoc e⁻¹ h e
        _ = e⁻¹ * (h + lambdaFun h e) := by rw [mul_eq_add_lambdaFun_of_mem_idempotents he]
        _ = e⁻¹ * h + e⁻¹ * lambdaFun h e := hm
    have hlam_idem : e⁻¹ * lambdaFun h e ∈ idempotentSubgroup B :=
      (idempotentSubgroup B).mul_mem ((idempotentSubgroup B).inv_mem he)
        ((lambdaFun_mem_idempotents_iff h e).mpr he)
    have heq2 : e⁻¹ * h + e⁻¹ * lambdaFun h e = e⁻¹ * h + 1 := by
      calc e⁻¹ * h + e⁻¹ * lambdaFun h e
          = (e⁻¹ * h * e) + 1 := by rw [← heq1, hconj]
        _ = (e⁻¹ * h + e⁻¹ * lambdaFun h e) + 1 := by rw [heq1]
        _ = e⁻¹ * h + (e⁻¹ * lambdaFun h e + 1) := add_assoc _ _ _
        _ = e⁻¹ * h + 1 := by rw [isAddIdempotent_add_one hlam_idem]
    have h1 : e⁻¹ * lambdaFun h e = 1 := add_left_cancel heq2
    calc lambdaFun h e = e * (e⁻¹ * lambdaFun h e) := by
          rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = e * 1 := by rw [h1]
      _ = e := mul_one e
  refine
    { one_mem := (skewBraceSubgroup B).one_mem
      mul_mem := fun ha hb ↦ (skewBraceSubgroup B).mul_mem ha hb
      inv_mem := fun ha ↦ (skewBraceSubgroup B).inv_mem ha
      conj_mem := fun ha b ↦ hN.conj_mem _ ha b
      add_normal_skew := fun hn _ g hg ↦
        add_mem_skewBraceSubgroup (add_mem_skewBraceSubgroup hg hn)
          (mul_inv_add_inv_mem_skewBraceSubgroup hg)
      rho_mem := fun {n} hn _ b ↦ by
        rcases existsUnique_add_mem_skewBrace_idempotent b with ⟨⟨⟨g, hg⟩, ⟨e, he⟩⟩, hbe, _⟩
        set m : B := n * (n⁻¹ + n⁻¹)
        have hm : m ∈ skewBraceSubgroup B := mul_inv_add_inv_mem_skewBraceSubgroup hn
        have hmg : m + g ∈ skewBraceSubgroup B := add_mem_skewBraceSubgroup hm hg
        have hb_prod : b = g * e := by
          rw [hbe, mul_eq_add_lambdaFun_of_mem_idempotents he, hfix hg he]
        have hmb_prod : m + b = (m + g) * e := by
          rw [hbe, ← add_assoc, mul_eq_add_lambdaFun_of_mem_idempotents he, hfix hmg he]
        rw [hmb_prod, hb_prod, mul_inv_rev]
        have hquot : e⁻¹ * (m + g)⁻¹ * (g * e) = e⁻¹ * ((m + g)⁻¹ * g) * e := by
          simp only [mul_assoc]
        rw [hquot]
        have hmid : (m + g)⁻¹ * g ∈ skewBraceSubgroup B :=
          (skewBraceSubgroup B).mul_mem ((skewBraceSubgroup B).inv_mem hmg) hg
        simpa only [inv_inv, SetLike.mem_coe] using hN.conj_mem _ hmid e⁻¹
      lambda_idem_mem := fun {e} he hidem ↦ by
        have hbot : e ∈ (⊥ : Subgroup B) :=
          (@skewBraceSubgroup_inf_idempotentSubgroup B _) ▸ Subgroup.mem_inf.mpr ⟨he, hidem⟩
        rw [Subgroup.mem_bot.mp hbot]
        intro g hg
        change lambdaFun g 1 ∈ skewBraceSubgroup B
        rw [(lambdaFun_one_eq_one_iff g).mpr hg]
        exact (skewBraceSubgroup B).one_mem }

/-- The **semidirect product** $B_1 \rtimes_\varphi B_2$ along a multiplicative action
$\varphi : B_2 \to \mathrm{MulAut}(B_1)$. When $B_1, B_2$ are left cancellative left semi-braces
and each $\varphi_c$ preserves addition on $B_1$,
`SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd` equips $B_1 \rtimes_\varphi B_2$ with a left
cancellative left semi-brace structure. -/
@[ext]
structure SemidirectProduct (B₁ B₂ : Type*) [Mul B₁] (φ : B₂ → MulAut B₁) where
  /-- Left coordinate in $B_1$. -/
  left : B₁
  /-- Right coordinate in $B_2$. -/
  right : B₂

namespace SemidirectProduct

section Basic

variable {B₁ B₂ : Type*} [Mul B₁] {φ : B₂ → MulAut B₁}

/-- Equivalence between `SemidirectProduct B₁ B₂ φ` and `B₁ × B₂`. -/
def equivProd : SemidirectProduct B₁ B₂ φ ≃ B₁ × B₂ where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [Fintype B₁] [Fintype B₂] : Fintype (SemidirectProduct B₁ B₂ φ) :=
  Fintype.ofEquiv (B₁ × B₂) equivProd.symm

instance instFinite [Finite B₁] [Finite B₂] : Finite (SemidirectProduct B₁ B₂ φ) :=
  Finite.of_equiv (B₁ × B₂) equivProd.symm

instance instNontrivial [Nontrivial B₁] [Nonempty B₂] :
    Nontrivial (SemidirectProduct B₁ B₂ φ) :=
  equivProd.symm.injective.nontrivial

instance instAddLeftCancelSemigroup [AddLeftCancelSemigroup B₁] [AddLeftCancelSemigroup B₂] :
    AddLeftCancelSemigroup (SemidirectProduct B₁ B₂ φ) where
  add x y := ⟨x.left + y.left, x.right + y.right⟩
  add_assoc x y z :=
    SemidirectProduct.ext (add_assoc x.left y.left z.left) (add_assoc x.right y.right z.right)
  add_left_cancel x y z h := by
    have hl := congrArg SemidirectProduct.left h
    have hr := congrArg SemidirectProduct.right h
    exact SemidirectProduct.ext (add_left_cancel hl) (add_left_cancel hr)

@[simp, grind =]
theorem left_add [AddLeftCancelSemigroup B₁] [AddLeftCancelSemigroup B₂]
    (x y : SemidirectProduct B₁ B₂ φ) : (x + y).left = x.left + y.left := rfl

@[simp, grind =]
theorem right_add [AddLeftCancelSemigroup B₁] [AddLeftCancelSemigroup B₂]
    (x y : SemidirectProduct B₁ B₂ φ) : (x + y).right = x.right + y.right := rfl

end Basic

section GroupOps

variable {B₁ B₂ : Type*} [Group B₁] [Group B₂] {φ : B₂ → MulAut B₁}

/-- Multiplication on `SemidirectProduct B₁ B₂ φ`. -/
def mul (x y : SemidirectProduct B₁ B₂ φ) : SemidirectProduct B₁ B₂ φ :=
  ⟨x.left * φ x.right y.left, x.right * y.right⟩

/-- Multiplicative inverse on `SemidirectProduct B₁ B₂ φ`. -/
def inv (x : SemidirectProduct B₁ B₂ φ) : SemidirectProduct B₁ B₂ φ :=
  ⟨φ x.right⁻¹ x.left⁻¹, x.right⁻¹⟩

/-- Associativity of multiplication in `SemidirectProduct B₁ B₂ φ`. -/
theorem mul_assoc_of_hom (hφ_mul : ∀ c₁ c₂, φ (c₁ * c₂) = φ c₁ * φ c₂)
    (x y z : SemidirectProduct B₁ B₂ φ) :
    mul (mul x y) z = mul x (mul y z) :=
  SemidirectProduct.ext
    (by dsimp only [mul]; simp only [mul_assoc, hφ_mul, MulAut.mul_apply, map_mul])
    (mul_assoc x.right y.right z.right)

/-- Left identity law in `SemidirectProduct B₁ B₂ φ`. -/
theorem one_mul_of_hom (hφ_one : φ 1 = 1) (x : SemidirectProduct B₁ B₂ φ) :
    mul ⟨1, 1⟩ x = x :=
  SemidirectProduct.ext
    (by dsimp only [mul]; simp only [hφ_one, MulAut.one_apply, one_mul])
    (one_mul x.right)

/-- Right identity law in `SemidirectProduct B₁ B₂ φ`. -/
theorem mul_one_of_hom (x : SemidirectProduct B₁ B₂ φ) :
    mul x ⟨1, 1⟩ = x :=
  SemidirectProduct.ext
    (by dsimp only [mul]; simp only [map_one, mul_one])
    (mul_one x.right)

/-- Left inverse law in `SemidirectProduct B₁ B₂ φ`. -/
theorem inv_mul_cancel_of_hom (x : SemidirectProduct B₁ B₂ φ) :
    mul (inv x) x = ⟨1, 1⟩ :=
  SemidirectProduct.ext
    (by
      dsimp only [mul, inv]
      rw [← map_mul, inv_mul_cancel, map_one])
    (inv_mul_cancel x.right)

/-- Multiplicative group structure on `SemidirectProduct B₁ B₂ φ` given `φ 1 = 1` and
`φ (c₁ * c₂) = φ c₁ * φ c₂`. -/
@[instance_reducible]
def instGroupOfHom (hφ_one : φ 1 = 1) (hφ_mul : ∀ c₁ c₂, φ (c₁ * c₂) = φ c₁ * φ c₂) :
    Group (SemidirectProduct B₁ B₂ φ) where
  one := ⟨1, 1⟩
  mul := mul
  inv := inv
  mul_assoc := mul_assoc_of_hom hφ_mul
  one_mul := one_mul_of_hom hφ_one
  mul_one := mul_one_of_hom
  inv_mul_cancel := inv_mul_cancel_of_hom

/-- Multiplicative equivalence between `SemidirectProduct B₁ B₂ φ` and Mathlib's
`_root_.SemidirectProduct B₁ B₂ φ` for a `MonoidHom` `φ : B₂ →* MulAut B₁`. -/
def toMulSemidirectProductEquiv (φ : B₂ →* MulAut B₁) :
    @MulEquiv (LeftCancelLeftSemiBrace.SemidirectProduct B₁ B₂ φ) (B₁ ⋊[φ] B₂)
      (@SemidirectProduct.instGroupOfHom B₁ B₂ _ _ φ φ.map_one φ.map_mul).toMul
      (@_root_.SemidirectProduct.instGroup B₁ B₂ _ _
        φ).toDivInvMonoid.toMonoid.toMulOneClass.toMul :=
  @MulEquiv.mk (LeftCancelLeftSemiBrace.SemidirectProduct B₁ B₂ φ) (B₁ ⋊[φ] B₂)
    (@SemidirectProduct.instGroupOfHom B₁ B₂ _ _ φ φ.map_one φ.map_mul).toMul
    (@_root_.SemidirectProduct.instGroup B₁ B₂ _ _
      φ).toDivInvMonoid.toMonoid.toMulOneClass.toMul
    ⟨fun x ↦ ⟨x.left, x.right⟩, fun x ↦ ⟨x.left, x.right⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun _ _ ↦ rfl)

end GroupOps

/-- Left cancellative left semi-brace structure on `SemidirectProduct B₁ B₂ φ` when `φ` is a
multiplicative action preserving addition on $B_1$. -/
@[instance_reducible]
def instLeftCancelLeftSemiBraceOfAdd {B₁ B₂ : Type*} [LeftCancelLeftSemiBrace B₁]
    [LeftCancelLeftSemiBrace B₂] {φ : B₂ → MulAut B₁}
    (hφ_one : φ 1 = 1) (hφ_mul : ∀ c₁ c₂, φ (c₁ * c₂) = φ c₁ * φ c₂)
    (hφ_add : ∀ (c : B₂) (x y : B₁), φ c (x + y) = φ c x + φ c y) :
    LeftCancelLeftSemiBrace (SemidirectProduct B₁ B₂ φ) where
  toAddLeftCancelSemigroup := instAddLeftCancelSemigroup
  toGroup := @SemidirectProduct.instGroupOfHom B₁ B₂ _ _ φ hφ_one hφ_mul
  mul_add a b c := by
    apply SemidirectProduct.ext
    · change (mul a (b + c)).left = (mul a b).left + (mul a (inv a + c)).left
      dsimp only [mul, inv, left_add]
      rw [hφ_add, LeftCancelLeftSemiBrace.mul_add]
      congr 2
      rw [hφ_add]
      congr 1
      have h2 : (φ a.right * φ a.right⁻¹) a.left⁻¹ = a.left⁻¹ := by
        rw [← hφ_mul, mul_inv_cancel, hφ_one, MulAut.one_apply]
      exact h2.symm
    · exact LeftCancelLeftSemiBrace.mul_add a.right b.right c.right

end SemidirectProduct

/-- Conjugation action of `SkewBraceCarrier B` on `IdempotentCarrier B` when
`idempotentSubgroup B` is normal in $(B, \cdot)$. -/
def conjIdempotentAct (hN : (idempotentSubgroup B).Normal) (g : SkewBraceCarrier B) :
    MulAut (IdempotentCarrier B) where
  toFun e := ⟨g.1 * e.1 * g.1⁻¹, hN.conj_mem _ e.2 g.1⟩
  invFun e := ⟨g.1⁻¹ * e.1 * g.1, by
    simpa only [inv_inv] using hN.conj_mem _ e.2 g.1⁻¹⟩
  left_inv e := Subtype.ext (by simp [mul_assoc])
  right_inv e := Subtype.ext (by simp [mul_assoc])
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

theorem conjIdempotentAct_one (hN : (idempotentSubgroup B).Normal) :
    conjIdempotentAct hN (1 : SkewBraceCarrier B) = 1 := by
  ext e; change (1 : B) * e.1 * (1 : B)⁻¹ = e.1; simp

theorem conjIdempotentAct_mul (hN : (idempotentSubgroup B).Normal)
    (g₁ g₂ : SkewBraceCarrier B) :
    conjIdempotentAct hN (g₁ * g₂) = conjIdempotentAct hN g₁ * conjIdempotentAct hN g₂ := by
  ext e; simp [conjIdempotentAct, mul_assoc]

/-- The conjugation action on `IdempotentCarrier B` preserves addition (trivial semi-brace
addition). -/
theorem conjIdempotentAct_add (hN : (idempotentSubgroup B).Normal) (g : SkewBraceCarrier B)
    (e₁ e₂ : IdempotentCarrier B) :
    conjIdempotentAct hN g (e₁ + e₂) = conjIdempotentAct hN g e₁ + conjIdempotentAct hN g e₂ :=
  rfl

/-- Forward map of the decomposition $B \to E \rtimes_{\mathrm{conj}} G$ when $E$ is normal. -/
noncomputable def fwdSemidirectOfNormalIdempotent
    (hN : (idempotentSubgroup B).Normal) (b : B) :
    SemidirectProduct (IdempotentCarrier B) (SkewBraceCarrier B) (conjIdempotentAct hN) :=
  let p := Classical.choose (existsUnique_mul_mem_skewBrace_idempotent b)
  ⟨⟨p.1.1 * p.2.1 * p.1.1⁻¹, hN.conj_mem _ p.2.2 p.1.1⟩, p.1⟩

/-- Inverse map of the decomposition $E \rtimes_{\mathrm{conj}} G \to B$ when $E$ is normal. -/
def invSemidirectOfNormalIdempotent (hN : (idempotentSubgroup B).Normal)
    (x : SemidirectProduct (IdempotentCarrier B) (SkewBraceCarrier B) (conjIdempotentAct hN)) :
    B :=
  x.left.1 * x.right.1

/-- Left inverse identity for `equivSemidirectOfNormalIdempotent`. -/
theorem invSemidirect_fwd (hN : (idempotentSubgroup B).Normal) (b : B) :
    invSemidirectOfNormalIdempotent hN (fwdSemidirectOfNormalIdempotent hN b) = b := by
  dsimp only [invSemidirectOfNormalIdempotent, fwdSemidirectOfNormalIdempotent]
  have hp := (Classical.choose_spec (existsUnique_mul_mem_skewBrace_idempotent b)).1
  set p := Classical.choose (existsUnique_mul_mem_skewBrace_idempotent b)
  calc (p.1.1 * p.2.1 * p.1.1⁻¹) * p.1.1
      = p.1.1 * p.2.1 := by simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = b := hp.symm

/-- Right inverse identity for `equivSemidirectOfNormalIdempotent`. -/
theorem fwdSemidirect_inv (hN : (idempotentSubgroup B).Normal)
    (x : SemidirectProduct (IdempotentCarrier B) (SkewBraceCarrier B) (conjIdempotentAct hN)) :
    fwdSemidirectOfNormalIdempotent hN (invSemidirectOfNormalIdempotent hN x) = x := by
  dsimp only [fwdSemidirectOfNormalIdempotent, invSemidirectOfNormalIdempotent]
  have hunique := (Classical.choose_spec
    (existsUnique_mul_mem_skewBrace_idempotent (x.left.1 * x.right.1))).2
  have hfact : x.left.1 * x.right.1 =
      x.right.1 * (x.right.1⁻¹ * x.left.1 * x.right.1) := by
    simp only [mul_assoc, mul_inv_cancel_left]
  have heq := hunique (x.right, ⟨x.right.1⁻¹ * x.left.1 * x.right.1, by
    simpa only [inv_inv] using hN.conj_mem _ x.left.2 x.right.1⁻¹⟩) hfact
  have hp1 : (Classical.choose
      (existsUnique_mul_mem_skewBrace_idempotent (x.left.1 * x.right.1))).1 = x.right :=
    (congrArg Prod.fst heq).symm
  have hp2 : (Classical.choose
      (existsUnique_mul_mem_skewBrace_idempotent (x.left.1 * x.right.1))).2 =
      ⟨x.right.1⁻¹ * x.left.1 * x.right.1, by
        simpa only [inv_inv] using hN.conj_mem _ x.left.2 x.right.1⁻¹⟩ :=
    (congrArg Prod.snd heq).symm
  apply SemidirectProduct.ext
  · apply Subtype.ext
    dsimp only
    rw [hp1, hp2]
    dsimp only
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · exact hp1

private lemma invSemidirect_injective (hN : (idempotentSubgroup B).Normal) :
    Function.Injective (invSemidirectOfNormalIdempotent hN) := by
  intro u v huv
  calc u = fwdSemidirectOfNormalIdempotent hN (invSemidirectOfNormalIdempotent hN u) :=
        (fwdSemidirect_inv hN u).symm
    _ = fwdSemidirectOfNormalIdempotent hN (invSemidirectOfNormalIdempotent hN v) := by rw [huv]
    _ = v := fwdSemidirect_inv hN v

/-- Explicit left semi-brace isomorphism $B \simeq E \rtimes_{\mathrm{conj}} G$ whenever the
additive idempotent subgroup $E$ is normal in $(B, \cdot)$ (Catino--Cedó--Stefanelli 2022,
Theorem 16). -/
noncomputable def equivSemidirectOfNormalIdempotent (hN : (idempotentSubgroup B).Normal) :
    @LeftCancelLeftSemiBraceEquiv B
      (SemidirectProduct (IdempotentCarrier B) (SkewBraceCarrier B) (conjIdempotentAct hN)) _
      (@SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd (IdempotentCarrier B)
        (SkewBraceCarrier B) _ (SkewLeftBrace.toLeftCancelLeftSemiBrace _)
        (conjIdempotentAct hN)
        (by ext e; change (1 : B) * e.1 * (1 : B)⁻¹ = e.1; simp)
        (by intro g₁ g₂; ext e; change (g₁.1 * g₂.1) * e.1 * (g₁.1 * g₂.1)⁻¹ =
          g₁.1 * (g₂.1 * e.1 * g₂.1⁻¹) * g₁.1⁻¹; simp [mul_assoc])
        (conjIdempotentAct_add hN)) :=
  @LeftCancelLeftSemiBraceEquiv.mk B
    (SemidirectProduct (IdempotentCarrier B) (SkewBraceCarrier B) (conjIdempotentAct hN)) _
    (@SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd (IdempotentCarrier B)
      (SkewBraceCarrier B) _ (SkewLeftBrace.toLeftCancelLeftSemiBrace _)
      (conjIdempotentAct hN)
      (by ext e; change (1 : B) * e.1 * (1 : B)⁻¹ = e.1; simp)
      (by intro g₁ g₂; ext e; change (g₁.1 * g₂.1) * e.1 * (g₁.1 * g₂.1)⁻¹ =
        g₁.1 * (g₂.1 * e.1 * g₂.1⁻¹) * g₁.1⁻¹; simp [mul_assoc])
      (conjIdempotentAct_add hN))
    ⟨fwdSemidirectOfNormalIdempotent hN, invSemidirectOfNormalIdempotent hN,
      invSemidirect_fwd hN, fwdSemidirect_inv hN⟩
    (fun x y ↦ by
      let instSemi := @SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd (IdempotentCarrier B)
        (SkewBraceCarrier B) _ (SkewLeftBrace.toLeftCancelLeftSemiBrace _)
        (conjIdempotentAct hN)
        (by ext e; change (1 : B) * e.1 * (1 : B)⁻¹ = e.1; simp)
        (by intro g₁ g₂; ext e; change (g₁.1 * g₂.1) * e.1 * (g₁.1 * g₂.1)⁻¹ =
          g₁.1 * (g₂.1 * e.1 * g₂.1⁻¹) * g₁.1⁻¹; simp [mul_assoc])
        (conjIdempotentAct_add hN)
      apply invSemidirect_injective hN
      rw [invSemidirect_fwd]
      dsimp only [invSemidirectOfNormalIdempotent]
      change x + y = (fwdSemidirectOfNormalIdempotent hN y).left.1 *
          ((fwdSemidirectOfNormalIdempotent hN x).right.1 +
            (fwdSemidirectOfNormalIdempotent hN y).right.1)
      set u := fwdSemidirectOfNormalIdempotent hN x
      set v := fwdSemidirectOfNormalIdempotent hN y
      have hux : u.left.1 * u.right.1 = x := invSemidirect_fwd hN x
      have hvy : v.left.1 * v.right.1 = y := invSemidirect_fwd hN y
      have hu_decomp : u.left.1 * u.right.1 =
          u.right.1 + lambdaFun u.right.1 (u.right.1⁻¹ * u.left.1 * u.right.1) := by
        have h1 : u.left.1 * u.right.1 = u.right.1 * (u.right.1⁻¹ * u.left.1 * u.right.1) := by
          simp only [mul_assoc, mul_inv_cancel_left]
        rw [h1, mul_eq_add_lambdaFun_of_mem_idempotents (by
          simpa only [inv_inv] using hN.conj_mem _ u.left.2 u.right.1⁻¹)]
      have hv_decomp : v.left.1 * v.right.1 =
          v.right.1 + lambdaFun v.right.1 (v.right.1⁻¹ * v.left.1 * v.right.1) := by
        have h1 : v.left.1 * v.right.1 = v.right.1 * (v.right.1⁻¹ * v.left.1 * v.right.1) := by
          simp only [mul_assoc, mul_inv_cancel_left]
        rw [h1, mul_eq_add_lambdaFun_of_mem_idempotents (by
          simpa only [inv_inv] using hN.conj_mem _ v.left.2 v.right.1⁻¹)]
      set fu := lambdaFun u.right.1 (u.right.1⁻¹ * u.left.1 * u.right.1)
      have hfu : IsAddIdempotent fu :=
        (lambdaFun_mem_idempotents_iff u.right.1 _).mpr (by
          simpa only [inv_inv] using hN.conj_mem _ u.left.2 u.right.1⁻¹)
      have hrhs : x + y =
          (u.right.1 + v.right.1) + lambdaFun v.right.1 (v.right.1⁻¹ * v.left.1 * v.right.1) := by
        rw [← hux, ← hvy, hu_decomp, hv_decomp, ← add_assoc, add_assoc u.right.1 fu v.right.1,
          isAddIdempotent_add_left hfu v.right.1]
      have hlhs : v.left.1 * (u.right.1 + v.right.1) =
          (u.right.1 + v.right.1) + lambdaFun v.right.1 (v.right.1⁻¹ * v.left.1 * v.right.1) := by
        have hm := LeftCancelLeftSemiBrace.mul_add v.left.1 u.right.1 v.right.1
        rw [isAddIdempotent_add_left (isAddIdempotent_inv v.left.2) v.right.1, hv_decomp] at hm
        have hvu_decomp : v.left.1 * u.right.1 =
            u.right.1 + lambdaFun u.right.1 (u.right.1⁻¹ * v.left.1 * u.right.1) := by
          have h1 : v.left.1 * u.right.1 = u.right.1 * (u.right.1⁻¹ * v.left.1 * u.right.1) := by
            simp only [mul_assoc, mul_inv_cancel_left]
          rw [h1, mul_eq_add_lambdaFun_of_mem_idempotents (by
            simpa only [inv_inv] using hN.conj_mem _ v.left.2 u.right.1⁻¹)]
        set fvu := lambdaFun u.right.1 (u.right.1⁻¹ * v.left.1 * u.right.1)
        have hfvu : IsAddIdempotent fvu :=
          (lambdaFun_mem_idempotents_iff u.right.1 _).mpr (by
            simpa only [inv_inv] using hN.conj_mem _ v.left.2 u.right.1⁻¹)
        rw [hm, hvu_decomp, ← add_assoc, add_assoc u.right.1 fvu v.right.1,
          isAddIdempotent_add_left hfvu v.right.1]
      exact hrhs.trans hlhs.symm)
    (fun x y ↦ by
      apply invSemidirect_injective hN
      rw [invSemidirect_fwd]
      dsimp only [invSemidirectOfNormalIdempotent]
      set u := fwdSemidirectOfNormalIdempotent hN x
      set v := fwdSemidirectOfNormalIdempotent hN y
      change x * y = (u.left.1 * (u.right.1 * v.left.1 * u.right.1⁻¹)) * (u.right.1 * v.right.1)
      have hux : u.left.1 * u.right.1 = x := invSemidirect_fwd hN x
      have hvy : v.left.1 * v.right.1 = y := invSemidirect_fwd hN y
      calc x * y = (u.left.1 * u.right.1) * (v.left.1 * v.right.1) := by rw [hux, hvy]
        _ = (u.left.1 * (u.right.1 * v.left.1 * u.right.1⁻¹)) * (u.right.1 * v.right.1) := by
            simp only [mul_assoc, inv_mul_cancel_left])

omit [LeftCancelLeftSemiBrace B] in
private lemma normal_idempotentSubgroup_of_equiv_semidirect {B T A : Type u}
    [LeftCancelLeftSemiBrace B] [LeftCancelLeftSemiBrace T] [SkewLeftBrace A]
    {φ : A → MulAut T} (hφ_one : φ 1 = 1) (hφ_mul : ∀ a₁ a₂ : A, φ (a₁ * a₂) = φ a₁ * φ a₂)
    (hφ_add : ∀ (a : A) (x y : T), φ a (x + y) = φ a x + φ a y) (hT : IsTrivial T)
    (e : @LeftCancelLeftSemiBraceEquiv B (SemidirectProduct T A φ) _
      (@SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd T A _
        (SkewLeftBrace.toLeftCancelLeftSemiBrace A) φ hφ_one hφ_mul hφ_add)) :
    (idempotentSubgroup B).Normal := by
  let instSemi := @SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd T A _
    (SkewLeftBrace.toLeftCancelLeftSemiBrace A) φ hφ_one hφ_mul hφ_add
  have hN_semi : (@idempotentSubgroup (SemidirectProduct T A φ) instSemi).Normal := by
    refine ⟨fun x hx y ↦ ?_⟩
    rw [@mem_idempotentSubgroup_iff (SemidirectProduct T A φ) instSemi] at hx ⊢
    have hxr : x.right = 1 := by
      have hr : (x + x).right = x.right := congrArg SemidirectProduct.right hx
      rw [SemidirectProduct.right_add] at hr
      have h1 : x.right + (1 : A) = x.right := by
        rw [SkewLeftBrace.one_eq_zero, add_zero]
      exact add_left_cancel (a := x.right) (hr.trans h1.symm)
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.left_add]; exact hT _ _
    · rw [SemidirectProduct.right_add]
      change (y.right * x.right * y.right⁻¹) + (y.right * x.right * y.right⁻¹) =
        y.right * x.right * y.right⁻¹
      rw [hxr, mul_one, mul_inv_cancel, SkewLeftBrace.one_eq_zero, add_zero]
  refine ⟨fun x hx y ↦ ?_⟩
  have hex : e x ∈ @idempotentSubgroup (SemidirectProduct T A φ) instSemi := by
    rw [@mem_idempotentSubgroup_iff (SemidirectProduct T A φ) instSemi]
    rw [← e.map_add x x, hx]
  have hconj := hN_semi.conj_mem (e x) hex (e y)
  rw [@mem_idempotentSubgroup_iff (SemidirectProduct T A φ) instSemi] at hconj
  rw [← e.map_inv y, ← e.map_mul y x, ← e.map_mul (y * x) y⁻¹, ← e.map_add] at hconj
  rw [mem_idempotentSubgroup_iff]
  exact e.injective hconj

omit [LeftCancelLeftSemiBrace B] in
/-- Characterization of left cancellative left semi-braces whose additive idempotent subgroup $E$
is an ideal (Catino--Cedó--Stefanelli 2022, Theorem 16): $E$ is an ideal of $B$ if and only if
$B$ is isomorphic to a semidirect product $T \rtimes_\varphi A$ of a trivial left semi-brace $T$ by
a skew left brace $A$. -/
theorem isIdeal_idempotentSubgroup_iff_nonempty_equiv_semidirect {B : Type u}
    [LeftCancelLeftSemiBrace B] :
    IsIdeal (idempotentSubgroup B : Set B) ↔
      ∃ (T A : Type u) (_ : LeftCancelLeftSemiBrace T) (_ : SkewLeftBrace A)
        (φ : A → MulAut T) (hφ_one : φ 1 = 1)
        (hφ_mul : ∀ a₁ a₂ : A, φ (a₁ * a₂) = φ a₁ * φ a₂)
        (hφ_add : ∀ (a : A) (x y : T), φ a (x + y) = φ a x + φ a y),
        IsTrivial T ∧
          Nonempty (@LeftCancelLeftSemiBraceEquiv B (SemidirectProduct T A φ) _
            (@SemidirectProduct.instLeftCancelLeftSemiBraceOfAdd T A _
              (SkewLeftBrace.toLeftCancelLeftSemiBrace A) φ hφ_one hφ_mul hφ_add)) := by
  rw [isIdeal_idempotentSubgroup_iff_normal]
  constructor
  · intro hN
    refine ⟨IdempotentCarrier B, SkewBraceCarrier B, inferInstance, inferInstance,
      conjIdempotentAct hN,
      by ext e; change (1 : B) * e.1 * (1 : B)⁻¹ = e.1; simp,
      by intro g₁ g₂; ext e; change (g₁.1 * g₂.1) * e.1 * (g₁.1 * g₂.1)⁻¹ =
        g₁.1 * (g₂.1 * e.1 * g₂.1⁻¹) * g₁.1⁻¹; simp [mul_assoc],
      conjIdempotentAct_add hN, fun _ _ ↦ rfl,
      ⟨equivSemidirectOfNormalIdempotent hN⟩⟩
  · rintro ⟨T, A, _, _, φ, hφ_one, hφ_mul, hφ_add, hT, ⟨e⟩⟩
    exact normal_idempotentSubgroup_of_equiv_semidirect hφ_one hφ_mul hφ_add hT e

end LeftCancelLeftSemiBrace

end MorphismsIdealsSemidirect
