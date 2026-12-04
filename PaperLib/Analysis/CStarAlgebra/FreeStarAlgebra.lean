module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Free Unital Complex $\ast$-Algebras and Word-Length Norm Bounds

This module constructs the free unital complex $\ast$-algebra `CStarAlgebra.FreeStarAlgebra G`
($\mathbb{C}\langle G, G^*\rangle$) on an arbitrary generator type `G : Type u`, establishes its
universal property for unital $\ast$-algebra homomorphisms into arbitrary unital complex
$\ast$-algebras, proves generator injectivity and unconditional nontriviality, and develops the
explicit $\ell^1$-weighted word-length norm bound `CStarAlgebra.FreeStarAlgebra.normBound` for
homomorphisms into unital $C^*$-algebras.

## Main declarations

- `CStarAlgebra.FreeStarAlgebra`, `CStarAlgebra.FreeStarAlgebra.instRing`,
  `CStarAlgebra.FreeStarAlgebra.instAlgebra`, `CStarAlgebra.FreeStarAlgebra.instNontrivial`,
  `CStarAlgebra.FreeStarAlgebra.instStarRing`, `CStarAlgebra.FreeStarAlgebra.instStarModule`:
  the free unital complex $\ast$-algebra $\mathbb{C}\langle G, G^*\rangle$ realized over
  `FreeMonoid (G ⊕ G)` with word reversal and summand-swapping involution.
- `CStarAlgebra.FreeStarAlgebra.coeff`, `CStarAlgebra.FreeStarAlgebra.support`,
  `CStarAlgebra.FreeStarAlgebra.single`, `CStarAlgebra.FreeStarAlgebra.starWord`,
  `CStarAlgebra.FreeStarAlgebra.induction_linear`: word-coefficient API, monomials, word
  involution, and linear induction principle.
- `CStarAlgebra.FreeStarAlgebra.of`, `CStarAlgebra.FreeStarAlgebra.of_ne_zero`,
  `CStarAlgebra.FreeStarAlgebra.of_injective`, `CStarAlgebra.FreeStarAlgebra.lift`,
  `CStarAlgebra.FreeStarAlgebra.lift_of`, `CStarAlgebra.FreeStarAlgebra.lift_symm_apply`,
  `CStarAlgebra.FreeStarAlgebra.starAlgHom_ext`: canonical generator embedding, nondegeneracy, and
  universal property of `FreeStarAlgebra G`.
- `CStarAlgebra.FreeStarAlgebra.normBound`, `CStarAlgebra.FreeStarAlgebra.normBound_def`,
  `CStarAlgebra.FreeStarAlgebra.normBound_nonneg`,
  `CStarAlgebra.FreeStarAlgebra.norm_map_le_normBound`: explicit word-length $\ell^1$ norm bound
  for generator-bounded $\ast$-homomorphisms into unital $C^*$-algebras.
-/

public noncomputable section

namespace CStarAlgebra

universe u v

/-- The free unital complex $\ast$-algebra $\mathbb{C}\langle G, G^*\rangle$ on a generator type
`G : Type u`, realized as `MonoidAlgebra ℂ (FreeMonoid (G ⊕ G))` where `Sum.inl g` represents the
generator $g$ and `Sum.inr g` represents its formal adjoint $g^*$. -/
def FreeStarAlgebra (G : Type u) : Type u :=
  MonoidAlgebra ℂ (FreeMonoid (G ⊕ G))

namespace FreeStarAlgebra

section AlgebraStructure

variable {G : Type u}

/-- Ring structure on `FreeStarAlgebra G` inherited from `MonoidAlgebra ℂ (FreeMonoid (G ⊕ G))`. -/
instance instRing : Ring (FreeStarAlgebra G) :=
  inferInstanceAs (Ring (MonoidAlgebra ℂ (FreeMonoid (G ⊕ G))))

/-- Complex algebra structure on `FreeStarAlgebra G`. -/
instance instAlgebra : Algebra ℂ (FreeStarAlgebra G) :=
  inferInstanceAs (Algebra ℂ (MonoidAlgebra ℂ (FreeMonoid (G ⊕ G))))

/-- `FreeStarAlgebra G` is unconditionally nontrivial for every generator type `G` (since the empty
word supplies a nonzero identity element `1 ≠ 0`). -/
instance instNontrivial : Nontrivial (FreeStarAlgebra G) :=
  inferInstanceAs (Nontrivial (MonoidAlgebra ℂ (FreeMonoid (G ⊕ G))))

/-- The coefficient of a word `w : FreeMonoid (G ⊕ G)` in `a : FreeStarAlgebra G`. -/
def coeff (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) : ℂ :=
  MonoidAlgebra.coeff a w

/-- The finite support of `a : FreeStarAlgebra G` in `FreeMonoid (G ⊕ G)`. -/
def support (a : FreeStarAlgebra G) : Finset (FreeMonoid (G ⊕ G)) :=
  (MonoidAlgebra.coeff a).support

/-- The monomial `c • w` in `FreeStarAlgebra G`. -/
def single (w : FreeMonoid (G ⊕ G)) (c : ℂ) : FreeStarAlgebra G :=
  MonoidAlgebra.single w c

/-- Two elements of `FreeStarAlgebra G` are equal iff all their word coefficients agree. -/
@[ext]
theorem ext {a b : FreeStarAlgebra G} (h : ∀ w : FreeMonoid (G ⊕ G), a.coeff w = b.coeff w) :
    a = b :=
  MonoidAlgebra.ext (Finsupp.ext h)

@[simp]
theorem mem_support_iff {a : FreeStarAlgebra G} {w : FreeMonoid (G ⊕ G)} :
    w ∈ a.support ↔ a.coeff w ≠ 0 :=
  Finsupp.mem_support_iff

@[simp]
theorem support_zero : (0 : FreeStarAlgebra G).support = ∅ :=
  Finsupp.support_zero

@[simp]
theorem coeff_zero (w : FreeMonoid (G ⊕ G)) : (0 : FreeStarAlgebra G).coeff w = 0 :=
  congrArg (fun f : FreeMonoid (G ⊕ G) →₀ ℂ ↦ f w) MonoidAlgebra.coeff_zero

@[simp]
theorem coeff_add (a b : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (a + b).coeff w = a.coeff w + b.coeff w :=
  congrArg (fun f : FreeMonoid (G ⊕ G) →₀ ℂ ↦ f w) (MonoidAlgebra.coeff_add a b)

@[simp]
theorem coeff_neg (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (-a).coeff w = -a.coeff w :=
  congrArg (fun f : FreeMonoid (G ⊕ G) →₀ ℂ ↦ f w) (MonoidAlgebra.coeff_neg a)

@[simp]
theorem coeff_sub (a b : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (a - b).coeff w = a.coeff w - b.coeff w :=
  congrArg (fun f : FreeMonoid (G ⊕ G) →₀ ℂ ↦ f w) (MonoidAlgebra.coeff_sub a b)

@[simp]
theorem coeff_smul (c : ℂ) (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (c • a).coeff w = c * a.coeff w :=
  congrArg (fun f : FreeMonoid (G ⊕ G) →₀ ℂ ↦ f w) (MonoidAlgebra.coeff_smul c a)

@[simp]
theorem coeff_single_self (w : FreeMonoid (G ⊕ G)) (c : ℂ) :
    (single w c).coeff w = c := by
  change (Finsupp.single w c) w = c
  exact Finsupp.single_eq_same

/-- Off-diagonal word coefficients of a monomial `single w c` vanish. -/
theorem coeff_single_of_ne {w v : FreeMonoid (G ⊕ G)} (h : v ≠ w) (c : ℂ) :
    (single w c).coeff v = 0 :=
  Finsupp.single_eq_of_ne h

@[simp]
theorem single_zero (w : FreeMonoid (G ⊕ G)) : single w 0 = 0 :=
  MonoidAlgebra.single_zero w

@[simp]
theorem smul_single (c₁ c₂ : ℂ) (w : FreeMonoid (G ⊕ G)) :
    c₁ • single w c₂ = single w (c₁ * c₂) :=
  MonoidAlgebra.smul_single c₁ w c₂

@[simp]
theorem single_mul_single (w₁ w₂ : FreeMonoid (G ⊕ G)) (c₁ c₂ : ℂ) :
    single w₁ c₁ * single w₂ c₂ = single (w₁ * w₂) (c₁ * c₂) :=
  MonoidAlgebra.single_mul_single w₁ w₂ c₁ c₂

/-- The multiplicative identity of `FreeStarAlgebra G` is `single 1 1`. -/
theorem one_def : (1 : FreeStarAlgebra G) = single 1 1 :=
  MonoidAlgebra.one_def

/-- Expansion of any element of `FreeStarAlgebra G` over its finite word support. -/
theorem eq_sum_support_smul_single_one (a : FreeStarAlgebra G) :
    a = ∑ w ∈ a.support, a.coeff w • single w 1 := by
  have h1 : a = ∑ w ∈ a.support, single w (a.coeff w) :=
    (MonoidAlgebra.sum_coeff_single a).symm
  conv_lhs => rw [h1]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_single, mul_one]

/-- Linear induction principle on `FreeStarAlgebra G`. -/
@[elab_as_elim]
theorem induction_linear {P : FreeStarAlgebra G → Prop} (a : FreeStarAlgebra G)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (single_case : ∀ (w : FreeMonoid (G ⊕ G)) (c : ℂ), P (single w c)) : P a :=
  MonoidAlgebra.induction_linear a zero add single_case

private def starWordHom {G : Type u} : FreeMonoid (G ⊕ G) →* (FreeMonoid (G ⊕ G))ᵐᵒᵖ :=
  FreeMonoid.lift fun x ↦ MulOpposite.op (FreeMonoid.of (Sum.swap x))

/-- Word-reversal and `Sum.swap` involution on `FreeMonoid (G ⊕ G)`. -/
def starWord {G : Type u} (w : FreeMonoid (G ⊕ G)) : FreeMonoid (G ⊕ G) :=
  (starWordHom w).unop

@[simp]
theorem starWord_one : starWord (1 : FreeMonoid (G ⊕ G)) = 1 := by
  simp [starWord, starWordHom]

@[simp]
theorem starWord_of (x : G ⊕ G) :
    starWord (FreeMonoid.of x) = FreeMonoid.of (Sum.swap x) := by
  rfl

/-- `starWord` reverses multiplication on `FreeMonoid (G ⊕ G)`. -/
theorem starWord_mul (u v : FreeMonoid (G ⊕ G)) :
    starWord (u * v) = starWord v * starWord u := by
  simp [starWord, starWordHom]

/-- `starWord` is involutive on `FreeMonoid (G ⊕ G)`. -/
@[simp]
theorem starWord_involutive (w : FreeMonoid (G ⊕ G)) :
    starWord (starWord w) = w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of x => simp
  | mul u v hu hv => rw [starWord_mul, starWord_mul, hu, hv]

private lemma coeff_sum (s : Finset (FreeMonoid (G ⊕ G)))
    (f : FreeMonoid (G ⊕ G) → FreeStarAlgebra G) (v : FreeMonoid (G ⊕ G)) :
    (∑ w ∈ s, f w).coeff v = ∑ w ∈ s, (f w).coeff v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih => simp [Finset.sum_insert hu, ih]

/-- Involution on `FreeStarAlgebra G` reversing words, swapping `Sum.inl` with `Sum.inr`, and
conjugating complex coefficients. -/
instance instStar : Star (FreeStarAlgebra G) where
  star a := ∑ w ∈ a.support, single (starWord w) (star (a.coeff w))

@[simp]
theorem coeff_star (a : FreeStarAlgebra G) (w : FreeMonoid (G ⊕ G)) :
    (star a).coeff w = star (a.coeff (starWord w)) := by
  change (∑ u ∈ a.support, single (starWord u) (star (a.coeff u))).coeff w = _
  rw [coeff_sum, Finset.sum_eq_single (starWord w)]
  · rw [starWord_involutive, coeff_single_self]
  · intro u _ hu
    have hwu : w ≠ starWord u := fun h ↦ hu (by rw [h, starWord_involutive])
    exact coeff_single_of_ne hwu _
  · intro hnot
    rw [mem_support_iff, not_not] at hnot
    simp [hnot]

@[simp]
theorem star_single (w : FreeMonoid (G ⊕ G)) (c : ℂ) :
    star (single w c) = single (starWord w) (star c) := by
  ext v
  rw [coeff_star]
  by_cases hwv : v = starWord w
  · subst hwv
    rw [starWord_involutive, coeff_single_self, coeff_single_self]
  · have hvw : starWord v ≠ w := fun h ↦ hwv (by rw [← h, starWord_involutive])
    rw [coeff_single_of_ne hvw, coeff_single_of_ne hwv, star_zero]

private lemma free_star_zero : star (0 : FreeStarAlgebra G) = 0 := by
  ext w
  simp

private lemma free_star_add (a b : FreeStarAlgebra G) :
    star (a + b) = star a + star b := by
  ext w
  simp

/-- `StarRing` structure on `FreeStarAlgebra G`, reversing words, swapping `Sum.inl` with
`Sum.inr`, and conjugating complex coefficients. -/
instance instStarRing : StarRing (FreeStarAlgebra G) where
  star_involutive a := by ext w; simp
  star_add a b := by exact free_star_add a b
  star_mul a b := by
    induction a using induction_linear with
    | zero => rw [zero_mul, free_star_zero, mul_zero]
    | add x y hx hy => rw [add_mul, free_star_add, free_star_add, mul_add, hx, hy]
    | single_case u c₁ =>
      induction b using induction_linear with
      | zero => rw [mul_zero, free_star_zero, zero_mul]
      | add x y hx hy => rw [mul_add, free_star_add, free_star_add, add_mul, hx, hy]
      | single_case v c₂ => simp [single_mul_single, starWord_mul, mul_comm]

/-- Conjugate-linear `StarModule ℂ` structure on `FreeStarAlgebra G`. -/
instance instStarModule : StarModule ℂ (FreeStarAlgebra G) where
  star_smul c a := by ext w; simp

end AlgebraStructure

section GeneratorsAndLift

/-- Canonical embedding of a generator `g : G` into `FreeStarAlgebra G`. -/
def of {G : Type u} (g : G) : FreeStarAlgebra G :=
  single (FreeMonoid.of (Sum.inl g)) 1

/-- Definitional formula for `FreeStarAlgebra.of`. -/
theorem of_def {G : Type u} (g : G) :
    of g = single (FreeMonoid.of (Sum.inl g)) 1 := by
  rfl

/-- Evaluation of `FreeStarAlgebra.of g` at its defining generator word. -/
@[simp, grind =]
theorem coeff_of_self {G : Type u} (g : G) :
    (of g).coeff (FreeMonoid.of (Sum.inl g)) = 1 :=
  coeff_single_self _ _

/-- Off-diagonal word coefficients of `FreeStarAlgebra.of g` vanish. -/
theorem coeff_of_of_ne {G : Type u} {g : G} {w : FreeMonoid (G ⊕ G)}
    (hw : w ≠ FreeMonoid.of (Sum.inl g)) :
    (of g).coeff w = 0 :=
  coeff_single_of_ne hw 1

/-- The formal adjoint `star (of g)` corresponds to the singleton word `Sum.inr g`. -/
theorem star_of {G : Type u} (g : G) :
    star (of g) = single (FreeMonoid.of (Sum.inr g)) 1 := by
  rw [of_def, star_single, starWord_of, Sum.swap_inl, star_one]

/-- Every canonical generator `of g` in `FreeStarAlgebra G` is nonzero. -/
theorem of_ne_zero {G : Type u} (g : G) : of g ≠ 0 := fun h ↦ by
  have hc := congrArg (fun a : FreeStarAlgebra G ↦ a.coeff (FreeMonoid.of (Sum.inl g))) h
  simp at hc

/-- The canonical generator map `of : G → FreeStarAlgebra G` is injective. -/
theorem of_injective {G : Type u} : Function.Injective (of : G → FreeStarAlgebra G) := by
  intro g₁ g₂ h
  by_contra hne
  have hw : FreeMonoid.of (Sum.inl g₁ : G ⊕ G) ≠ FreeMonoid.of (Sum.inl g₂) := fun hof ↦
    hne (Sum.inl.inj (FreeMonoid.of_injective hof))
  have hc := congrArg (fun a : FreeStarAlgebra G ↦ a.coeff (FreeMonoid.of (Sum.inl g₁))) h
  rw [coeff_of_self, coeff_of_of_ne hw] at hc
  exact one_ne_zero hc

/-- Two unital $\ast$-algebra homomorphisms out of `FreeStarAlgebra G` agree if and only if they
agree on `FreeStarAlgebra.of g` for all `g : G`. -/
@[ext]
theorem starAlgHom_ext {G : Type u} {B : Type v} [Semiring B] [StarRing B] [Algebra ℂ B]
    ⦃φ ψ : FreeStarAlgebra G →⋆ₐ[ℂ] B⦄ (h : ∀ g : G, φ (of g) = ψ (of g)) : φ = ψ := by
  ext a
  induction a using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single_case w c =>
    rw [← mul_one c, ← smul_single, map_smul, map_smul]
    congr 1
    induction w using FreeMonoid.inductionOn with
    | one =>
      rw [← one_def]
      exact (map_one φ).trans (map_one ψ).symm
    | of x =>
      cases x with
      | inl g => exact h g
      | inr g => rw [← star_of, map_star, map_star, h g]
    | mul u v hu hv =>
      rw [← mul_one (1 : ℂ), ← single_mul_single, map_mul, map_mul, hu, hv]

private def liftMonoidHom {G : Type u} {B : Type v} [Ring B] [StarRing B] (f : G → B) :
    FreeMonoid (G ⊕ G) →* B :=
  FreeMonoid.lift (Sum.elim f (star ∘ f))

@[simp]
private lemma liftMonoidHom_of_inl {G : Type u} {B : Type v} [Ring B] [StarRing B]
    (f : G → B) (g : G) : liftMonoidHom f (FreeMonoid.of (Sum.inl g)) = f g :=
  rfl

@[simp]
private lemma liftMonoidHom_of_inr {G : Type u} {B : Type v} [Ring B] [StarRing B]
    (f : G → B) (g : G) : liftMonoidHom f (FreeMonoid.of (Sum.inr g)) = star (f g) :=
  rfl

private lemma liftMonoidHom_starWord {G : Type u} {B : Type v} [Ring B] [StarRing B]
    (f : G → B) (w : FreeMonoid (G ⊕ G)) :
    liftMonoidHom f (starWord w) = star (liftMonoidHom f w) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [liftMonoidHom]
  | of x => cases x <;> simp
  | mul u v hu hv => rw [starWord_mul, map_mul, map_mul, hu, hv, star_mul]

/-- Universal property of `FreeStarAlgebra G`: maps `f : G → B` into a unital complex
$\ast$-algebra `B` correspond bijectively to unital $\ast$-algebra homomorphisms
`FreeStarAlgebra G →⋆ₐ[ℂ] B`. -/
def lift {G : Type u} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] :
    (G → B) ≃ (FreeStarAlgebra G →⋆ₐ[ℂ] B) where
  toFun f :=
    let φ : FreeStarAlgebra G →ₐ[ℂ] B :=
      MonoidAlgebra.lift ℂ B (FreeMonoid (G ⊕ G)) (liftMonoidHom f)
    { φ with
      map_star' a := by
        induction a using induction_linear with
        | zero => simp
        | add x y hx hy =>
          change φ (star (x + y)) = star (φ (x + y))
          rw [star_add, map_add, map_add, star_add]
          exact congrArg₂ (· + ·) hx hy
        | single_case w c =>
          rw [star_single]
          change MonoidAlgebra.lift ℂ B (FreeMonoid (G ⊕ G)) (liftMonoidHom f)
              (MonoidAlgebra.single (starWord w) (star c)) =
            star (MonoidAlgebra.lift ℂ B (FreeMonoid (G ⊕ G)) (liftMonoidHom f)
              (MonoidAlgebra.single w c))
          simp [liftMonoidHom_starWord, star_smul] }
  invFun φ g := φ (of g)
  left_inv f := by
    ext g
    change MonoidAlgebra.lift ℂ B (FreeMonoid (G ⊕ G)) (liftMonoidHom f)
      (MonoidAlgebra.single (FreeMonoid.of (Sum.inl g)) 1) = f g
    simp
  right_inv φ := by
    ext g
    change MonoidAlgebra.lift ℂ B (FreeMonoid (G ⊕ G)) (liftMonoidHom fun x ↦ φ (of x))
      (MonoidAlgebra.single (FreeMonoid.of (Sum.inl g)) 1) = φ (of g)
    simp

/-- Evaluating `FreeStarAlgebra.lift f` on a generator `FreeStarAlgebra.of g` returns `f g`. -/
@[simp, grind =]
theorem lift_of {G : Type u} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (f : G → B) (g : G) : lift f (of g) = f g :=
  congrFun (lift.symm_apply_apply f) g

/-- Evaluating `(FreeStarAlgebra.lift).symm φ` on `g` returns `φ (FreeStarAlgebra.of g)`. -/
@[simp, grind =]
theorem lift_symm_apply {G : Type u} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (φ : FreeStarAlgebra G →⋆ₐ[ℂ] B) (g : G) :
    lift.symm φ g = φ (of g) := by
  rfl

end GeneratorsAndLift

section NormBound

private def wordBound {G : Type u} (bound : G → ℝ) (w : FreeMonoid (G ⊕ G)) : ℝ :=
  (w.toList.map (Sum.elim (fun g ↦ max (bound g) 0) (fun g ↦ max (bound g) 0))).prod

private lemma wordBound_nonneg {G : Type u} (bound : G → ℝ) (w : FreeMonoid (G ⊕ G)) :
    0 ≤ wordBound bound w := by
  refine List.prod_nonneg ?_
  intro r hr
  rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
  cases x <;> exact le_max_right _ 0

private lemma norm_one_le_of_cstar {B : Type v} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  have h1 : ‖(1 : B)‖ * ‖(1 : B)‖ = ‖(1 : B)‖ := by
    simpa using (CStarRing.norm_star_mul_self (x := (1 : B))).symm
  exact le_of_not_gt fun h ↦
    (ne_of_gt (lt_mul_of_one_lt_left (zero_lt_one.trans h) h)) h1

private lemma norm_map_single_one_le {G : Type u} {B : Type v} [CStarAlgebra B]
    (bound : G → ℝ) (π : FreeStarAlgebra G →⋆ₐ[ℂ] B)
    (hbound : ∀ g : G, ‖π (of g)‖ ≤ bound g) (w : FreeMonoid (G ⊕ G)) :
    ‖π (single w 1)‖ ≤ wordBound bound w := by
  induction w using FreeMonoid.inductionOn with
  | one =>
    rw [← one_def, map_one]
    simpa [wordBound] using norm_one_le_of_cstar (B := B)
  | of x =>
    have hword : wordBound bound (FreeMonoid.of x) =
        Sum.elim (fun g ↦ max (bound g) 0) (fun g ↦ max (bound g) 0) x := by
      simp [wordBound]
    rw [hword]
    cases x with
    | inl g => exact (hbound g).trans (le_max_left _ 0)
    | inr g =>
      rw [← star_of, map_star, norm_star]
      exact (hbound g).trans (le_max_left _ 0)
  | mul u v hu hv =>
    rw [← mul_one (1 : ℂ), ← single_mul_single, map_mul]
    have hword : wordBound bound (u * v) = wordBound bound u * wordBound bound v := by
      simp [wordBound]
    rw [hword]
    exact (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) (wordBound_nonneg bound u))

/-- Explicit $\ell^1$-weighted norm bound on `FreeStarAlgebra G` induced by generator bounds
`bound : G → ℝ`. -/
def normBound {G : Type u} (bound : G → ℝ) (a : FreeStarAlgebra G) : ℝ :=
  ∑ w ∈ a.support, ‖a.coeff w‖ * wordBound bound w

/-- Definitional formula for `FreeStarAlgebra.normBound`. -/
theorem normBound_def {G : Type u} (bound : G → ℝ) (a : FreeStarAlgebra G) :
    normBound bound a =
      ∑ w ∈ a.support, ‖a.coeff w‖ *
        (w.toList.map (Sum.elim (fun g ↦ max (bound g) 0) (fun g ↦ max (bound g) 0))).prod := by
  rfl

/-- `FreeStarAlgebra.normBound bound` vanishes at `0`. -/
@[simp]
theorem normBound_zero {G : Type u} (bound : G → ℝ) :
    normBound bound (0 : FreeStarAlgebra G) = 0 := by
  simp [normBound]

/-- `FreeStarAlgebra.normBound bound a` is always nonnegative. -/
theorem normBound_nonneg {G : Type u} (bound : G → ℝ) (a : FreeStarAlgebra G) :
    0 ≤ normBound bound a :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (norm_nonneg _) (wordBound_nonneg bound w)

/-- Every unital $\ast$-algebra homomorphism `π : FreeStarAlgebra G →⋆ₐ[ℂ] B` into a unital
$C^*$-algebra satisfying `∀ g, ‖π (of g)‖ ≤ bound g` satisfies `‖π a‖ ≤ normBound bound a`. -/
theorem norm_map_le_normBound {G : Type u} {B : Type v} [CStarAlgebra B]
    (bound : G → ℝ) (π : FreeStarAlgebra G →⋆ₐ[ℂ] B)
    (hbound : ∀ g : G, ‖π (of g)‖ ≤ bound g) (a : FreeStarAlgebra G) :
    ‖π a‖ ≤ normBound bound a := by
  conv_lhs => rw [eq_sum_support_smul_single_one a]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_map_single_one_le bound π hbound w) (norm_nonneg _)

end NormBound

end FreeStarAlgebra

end CStarAlgebra
