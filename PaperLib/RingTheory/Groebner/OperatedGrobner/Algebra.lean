module

public import PaperLib.RingTheory.Groebner.OperatedGrobner.Contexts
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Free Commutative Algebras with Multiple Linear Operators and Operator Ideals

This module constructs free commutative algebras with multiple linear operators $K[X; \Omega]$
under standard Lean axioms, together with their universal mapping property, linear and bilinear
context substitutions $s \mapsto u|_s$ and $(s_1, s_2) \mapsto \Pi|_{s_1, s_2}$, operator ideals
$\mathrm{Id}(S)$, and canonical quotient $\Omega$-algebras
$K[X; \Omega \mid S] = K[X; \Omega] / \mathrm{Id}(S)$.

## Main definitions

- `PaperLib.CommOmega.CommOmegaAlgebra`, `PaperLib.CommOmega.CommOmegaAlgHom`,
  `PaperLib.CommOmega.CommOmegaAlgHom.id`, `PaperLib.CommOmega.CommOmegaAlgHom.comp`:
  commutative (not necessarily unital) $K$-algebras equipped with a family of $t$-ary
  $K$-multilinear operations $\theta \in \Omega_t$ ($t \ge 1$), together with $\Omega$-algebra
  homomorphisms.
- `PaperLib.CommOmega.FreeCommOmegaAlgebra`, `PaperLib.CommOmega.FreeCommOmegaAlgebra.ofWord`,
  `PaperLib.CommOmega.FreeCommOmegaAlgebra.ofVar`, `PaperLib.CommOmega.FreeCommOmegaAlgebra.lift`,
  `PaperLib.CommOmega.FreeCommOmegaAlgebra.liftEquiv`: the semigroup $K$-algebra
  $K\mathcal{Q}(X)$ equipped with the $K$-multilinear extensions of $\theta \in \Omega_t$, and its
  universal mapping property.
- `PaperLib.CommOmega.CommOmegaContext.substPoly`,
  `PaperLib.CommOmega.CommOmegaBiContext.biSubstPoly`: linear and bilinear extensions of
  single-hole and disjoint two-hole context substitutions.
- `PaperLib.CommOmega.omegaIdeal`, `PaperLib.CommOmega.OmegaQuotient`,
  `PaperLib.CommOmega.OmegaQuotient.mk`, `PaperLib.CommOmega.OmegaQuotient.lift`,
  `PaperLib.CommOmega.OmegaQuotient.freeLift`: operator ideals $\mathrm{Id}(S)$ and quotient
  $\Omega$-algebras $K[X; \Omega \mid S]$.

## Main results

- `PaperLib.CommOmega.FreeCommOmegaAlgebra.hom_ext`,
  `PaperLib.CommOmega.FreeCommOmegaAlgebra.lift_unique`: uniqueness of $\Omega$-algebra morphisms
  out of $K[X; \Omega]$.
- `PaperLib.CommOmega.substPoly_injective`, `PaperLib.CommOmega.biSubstPoly_cross_sub`:
  injectivity of linear context substitution and the bilinear cross-difference identity.
- `PaperLib.CommOmega.mul_mem_omegaIdeal`, `PaperLib.CommOmega.op_mem_omegaIdeal`,
  `PaperLib.CommOmega.OmegaQuotient.freeLift_unique`: ideal closure under multiplication and
  multilinear operators and the universal property of $K[X; \Omega \mid S]$.

## References

- Jianjun Qiu, *Gröbner–Shirshov bases for commutative algebras with multiple operators and
  free commutative Rota–Baxter algebras*, Asian-European Journal of Mathematics (2014),
  DOI `10.1142/S1793557114500338`.
- L. A. Bokut, Yuqun Chen, and Jianjun Qiu, *Gröbner–Shirshov bases for associative algebras
  with multiple operators and free Rota–Baxter algebras*, Journal of Pure and Applied Algebra
  (2009), DOI `10.1016/j.jpaa.2009.05.005`.
-/

public section

namespace PaperLib.CommOmega

section CommOmegaAlgebraClass

/-- A commutative $K$-algebra (not necessarily unital) equipped with a family of $t$-ary
$K$-multilinear operators indexed by $\Omega : \mathbb{N}_+ \to \mathrm{Type}^*$. -/
class CommOmegaAlgebra (K : Type*) [CommSemiring K] (Ω : ℕ+ → Type*) (A : Type*)
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] where
  /-- Apply a $t$-ary operator $\theta \in \Omega_t$ as a $K$-multilinear map $A^t \to A$. -/
  op : ∀ {t : ℕ+}, Ω t → MultilinearMap (RingHom.id K) (fun _ : Fin t ↦ A) A

/-- Morphism of commutative $K$-algebras with multiple operators $\Omega$. -/
structure CommOmegaAlgHom (K : Type*) [CommSemiring K] (Ω : ℕ+ → Type*)
    (A : Type*) (B : Type*)
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalCommSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [CommOmegaAlgebra K Ω A] [CommOmegaAlgebra K Ω B] extends A →ₙₐ[K] B where
  /-- Compatibility with all operators $\theta \in \Omega_t$. -/
  map_op' : ∀ {t : ℕ+} (θ : Ω t) (x : Fin t → A),
    toFun (CommOmegaAlgebra.op (K := K) θ x) =
      CommOmegaAlgebra.op (K := K) θ (fun i ↦ toFun (x i))

namespace CommOmegaAlgHom

instance instFunLike {K : Type*} [CommSemiring K] {Ω : ℕ+ → Type*}
    {A : Type*} {B : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalCommSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [CommOmegaAlgebra K Ω A] [CommOmegaAlgebra K Ω B] :
    FunLike (CommOmegaAlgHom K Ω A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩
    rcases g with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩
    congr

instance instNonUnitalAlgHomClass {K : Type*} [CommSemiring K] {Ω : ℕ+ → Type*}
    {A : Type*} {B : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalCommSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [CommOmegaAlgebra K Ω A] [CommOmegaAlgebra K Ω B] :
    NonUnitalAlgHomClass (CommOmegaAlgHom K Ω A B) K A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  map_mul f := f.map_mul'
  map_smulₛₗ f := f.map_smul'

/-- Identity morphism of commutative $\Omega$-algebras. -/
def id (K : Type*) [CommSemiring K] (Ω : ℕ+ → Type*) (A : Type*)
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] : CommOmegaAlgHom K Ω A A where
  toNonUnitalAlgHom := NonUnitalAlgHom.id K A
  map_op' _ _ := rfl

@[simp]
lemma id_apply (K : Type*) [CommSemiring K] (Ω : ℕ+ → Type*) (A : Type*)
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (x : A) : id K Ω A x = x := by rfl

section HomOps

variable {K : Type*} [CommSemiring K] {Ω : ℕ+ → Type*}
  {A : Type*} {B : Type*}
  [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
  [NonUnitalCommSemiring B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
  [CommOmegaAlgebra K Ω A] [CommOmegaAlgebra K Ω B]

@[ext]
theorem ext {f g : CommOmegaAlgHom K Ω A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma toNonUnitalAlgHom_apply (f : CommOmegaAlgHom K Ω A B) (x : A) :
    f.toNonUnitalAlgHom x = f x := by rfl

@[simp]
theorem map_op (f : CommOmegaAlgHom K Ω A B) {t : ℕ+} (θ : Ω t) (x : Fin t → A) :
    f (CommOmegaAlgebra.op (K := K) θ x) =
      CommOmegaAlgebra.op (K := K) θ (fun i ↦ f (x i)) :=
  f.map_op' θ x

/-- Composition of morphisms of commutative $\Omega$-algebras. -/
def comp {C : Type*} [NonUnitalCommSemiring C] [Module K C]
    [IsScalarTower K C C] [SMulCommClass K C C] [CommOmegaAlgebra K Ω C]
    (g : CommOmegaAlgHom K Ω B C) (f : CommOmegaAlgHom K Ω A B) :
    CommOmegaAlgHom K Ω A C where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_op' θ x := by
    change g (f (CommOmegaAlgebra.op (K := K) θ x)) =
      CommOmegaAlgebra.op (K := K) θ (fun i ↦ g (f (x i)))
    rw [f.map_op, g.map_op]

@[simp]
lemma comp_apply {C : Type*} [NonUnitalCommSemiring C] [Module K C]
    [IsScalarTower K C C] [SMulCommClass K C C] [CommOmegaAlgebra K Ω C]
    (g : CommOmegaAlgHom K Ω B C) (f : CommOmegaAlgHom K Ω A B) (x : A) :
    g.comp f x = g (f x) := by rfl

end HomOps

end CommOmegaAlgHom

end CommOmegaAlgebraClass

section FreeCommOmegaAlgebra

/-- Extend a function `f : W → M` on basis elements `W` to a $K$-linear map
`MonoidAlgebra K W →ₗ[K] M`. -/
noncomputable def liftLinear (K : Type*) [CommSemiring K] {W M : Type*}
    [AddCommMonoid M] [Module K M] (f : W → M) : MonoidAlgebra K W →ₗ[K] M :=
  (Finsupp.linearCombination K f).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
lemma liftLinear_single (K : Type*) [CommSemiring K] {W M : Type*}
    [AddCommMonoid M] [Module K M] (f : W → M) (w : W) (c : K) :
    liftLinear K f (MonoidAlgebra.single w c) = c • f w := by
  simp [liftLinear]

lemma liftLinear_single_one (K : Type*) [CommSemiring K] {W M : Type*}
    [AddCommMonoid M] [Module K M] (f : W → M) (w : W) :
    liftLinear K f (MonoidAlgebra.single w (1 : K)) = f w := by
  simp

/-- Extensionality for $K$-linear maps out of `MonoidAlgebra K W` on unit basis elements. -/
lemma linearMap_ext_single {K : Type*} [CommSemiring K] {W M : Type*}
    [AddCommMonoid M] [Module K M] {f g : MonoidAlgebra K W →ₗ[K] M}
    (h : ∀ w, f (MonoidAlgebra.single w (1 : K)) = g (MonoidAlgebra.single w (1 : K))) :
    f = g := by
  apply MonoidAlgebra.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simpa using h w

/-- Construct a $K$-multilinear map on `(Fin n → MonoidAlgebra K W) → M` from its values on
tuple basis words `Fin n → W`. -/
noncomputable def monoidAlgebraMultilinear {K : Type*} [CommSemiring K] {W M : Type*}
    [AddCommMonoid M] [Module K M] :
    ∀ {n : ℕ}, ((Fin n → W) → M) →
      MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ MonoidAlgebra K W) M
  | 0, f => MultilinearMap.constOfIsEmpty (RingHom.id K) (fun _ : Fin 0 ↦ MonoidAlgebra K W)
      (f Fin.elim0)
  | n + 1, f =>
      let G : W → MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ MonoidAlgebra K W) M :=
        fun w₀ ↦ monoidAlgebraMultilinear (fun tail ↦ f (Fin.cons w₀ tail))
      let L : MonoidAlgebra K W →ₗ[K]
          MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ MonoidAlgebra K W) M :=
        liftLinear K G
      { toFun := fun x ↦ L (x 0) (Fin.tail x)
        map_update_add' := fun m i a b ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · have htail (y : MonoidAlgebra K W) :
                Fin.tail (Function.update m 0 y) = Fin.tail m :=
              funext fun k ↦ by
                change Function.update m 0 y k.succ = m k.succ
                exact Function.update_of_ne (Fin.succ_ne_zero k) y m
            simp only [Function.update_self, htail, map_add]
            rfl
          · have h0 (y : MonoidAlgebra K W) : Function.update m j.succ y 0 = m 0 :=
              Function.update_of_ne (Fin.succ_ne_zero j).symm y m
            have htl (y : MonoidAlgebra K W) :
                Fin.tail (Function.update m j.succ y) =
                  Function.update (Fin.tail m) j y := by
              refine funext fun k ↦ ?_
              by_cases hk : k = j
              · subst hk
                change Function.update m k.succ y k.succ = Function.update (Fin.tail m) k y k
                simp [Function.update]
              · have hne : k.succ ≠ j.succ := fun h ↦ hk (Fin.succ_inj.mp h)
                change Function.update m j.succ y k.succ = Function.update (Fin.tail m) j y k
                simp [Function.update, Fin.tail, hk, hne]
            simp only [h0, htl]
            exact (L (m 0)).map_update_add (Fin.tail m) j a b
        map_update_smul' := fun m i c a ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · have htail (y : MonoidAlgebra K W) :
                Fin.tail (Function.update m 0 y) = Fin.tail m :=
              funext fun k ↦ by
                change Function.update m 0 y k.succ = m k.succ
                exact Function.update_of_ne (Fin.succ_ne_zero k) y m
            simp only [Function.update_self, htail, map_smul]
            rfl
          · have h0 (y : MonoidAlgebra K W) : Function.update m j.succ y 0 = m 0 :=
              Function.update_of_ne (Fin.succ_ne_zero j).symm y m
            have htl (y : MonoidAlgebra K W) :
                Fin.tail (Function.update m j.succ y) =
                  Function.update (Fin.tail m) j y := by
              refine funext fun k ↦ ?_
              by_cases hk : k = j
              · subst hk
                change Function.update m k.succ y k.succ = Function.update (Fin.tail m) k y k
                simp [Function.update]
              · have hne : k.succ ≠ j.succ := fun h ↦ hk (Fin.succ_inj.mp h)
                change Function.update m j.succ y k.succ = Function.update (Fin.tail m) j y k
                simp [Function.update, Fin.tail, hk, hne]
            simp only [h0, htl]
            exact (L (m 0)).map_update_smul (Fin.tail m) j c a }

@[simp]
lemma monoidAlgebraMultilinear_single {K : Type*} [CommSemiring K] {W M : Type*}
    [AddCommMonoid M] [Module K M] :
    ∀ {n : ℕ} (f : (Fin n → W) → M) (w : Fin n → W),
      monoidAlgebraMultilinear (K := K) f (fun i ↦ MonoidAlgebra.single (w i) (1 : K)) = f w
  | 0, f, w => by
      have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
      subst hw
      rfl
  | n + 1, f, w => by
      change (liftLinear K
        (fun w₀ ↦ monoidAlgebraMultilinear (K := K) (fun tail ↦ f (Fin.cons w₀ tail)))
        (MonoidAlgebra.single (w 0) (1 : K)))
        (fun j ↦ MonoidAlgebra.single (w j.succ) (1 : K)) = f w
      rw [liftLinear_single_one]
      have h1 := monoidAlgebraMultilinear_single (K := K)
        (fun tail ↦ f (Fin.cons (w 0) tail)) (Fin.tail w)
      exact h1.trans (congrArg f (Fin.cons_self_tail w))

lemma monoidAlgebraMultilinear_comp {K : Type*} [CommSemiring K] {W A M : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid M] [Module K M]
    (g : MonoidAlgebra K W →ₗ[K] A) :
    ∀ {n : ℕ} (F : (Fin n → W) → M) (G : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) M),
      (∀ w : Fin n → W, F w = G (fun i ↦ g (MonoidAlgebra.single (w i) (1 : K)))) →
      ∀ x : Fin n → MonoidAlgebra K W,
        monoidAlgebraMultilinear F x = G (fun i ↦ g (x i))
  | 0, F, G, hF, x => by
      have hx1 : (fun i : Fin 0 ↦ g (x i)) =
          fun i ↦ g (MonoidAlgebra.single (Fin.elim0 i) (1 : K)) :=
        Subsingleton.elim _ _
      rw [hx1, ← hF Fin.elim0]
      rfl
  | n + 1, F, G, hF, x => by
      let L : MonoidAlgebra K W →ₗ[K]
          MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ MonoidAlgebra K W) M :=
        liftLinear K fun w₀ ↦ monoidAlgebraMultilinear (fun tail ↦ F (Fin.cons w₀ tail))
      let L₁ : MonoidAlgebra K W →ₗ[K] M :=
        { toFun := fun a ↦ L a (Fin.tail x)
          map_add' := fun a b ↦ by simp
          map_smul' := fun c a ↦ by simp }
      let L₂ : MonoidAlgebra K W →ₗ[K] M :=
        (G.toLinearMap (fun i ↦ g (x i)) 0).comp g
      have hL : L₁ = L₂ := by
        apply linearMap_ext_single
        intro w₀
        change (liftLinear K
          (fun w₀' ↦ monoidAlgebraMultilinear (fun tail ↦ F (Fin.cons w₀' tail)))
          (MonoidAlgebra.single w₀ (1 : K))) (Fin.tail x) =
          G (Function.update (fun i ↦ g (x i)) 0 (g (MonoidAlgebra.single w₀ (1 : K))))
        rw [liftLinear_single_one]
        have hcons [DecidableEq (Fin n)] (r : A) (tail : Fin n → A) (j : Fin n) (y : A) :
            Function.update (Fin.cons (α := fun _ ↦ A) r tail) j.succ y =
              Fin.cons (α := fun _ ↦ A) r (Function.update tail j y) := by
          refine funext fun k ↦ ?_
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp only [Fin.cons_zero, Function.update]
            split_ifs with h
            · exact absurd h (Fin.succ_ne_zero j).symm
            · rfl
          · by_cases hi : i = j
            · subst hi; simp [Function.update]
            · simp [Function.update, hi]
        let G' : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ A) M :=
          { toFun := fun tail ↦ G (Fin.cons (g (MonoidAlgebra.single w₀ (1 : K))) tail)
            map_update_add' := fun tail j a b ↦ by
              have ha := congrArg G (hcons (g (MonoidAlgebra.single w₀ (1 : K))) tail j (a + b))
              have hb := congrArg G (hcons (g (MonoidAlgebra.single w₀ (1 : K))) tail j a)
              have hc := congrArg G (hcons (g (MonoidAlgebra.single w₀ (1 : K))) tail j b)
              exact ha.symm.trans ((G.map_update_add
                (Fin.cons (g (MonoidAlgebra.single w₀ (1 : K))) tail) j.succ a b).trans
                (congrArg₂ (· + ·) hb hc))
            map_update_smul' := fun tail j c a ↦ by
              have ha := congrArg G (hcons (g (MonoidAlgebra.single w₀ (1 : K))) tail j (c • a))
              have hb := congrArg G (hcons (g (MonoidAlgebra.single w₀ (1 : K))) tail j a)
              exact ha.symm.trans ((G.map_update_smul
                (Fin.cons (g (MonoidAlgebra.single w₀ (1 : K))) tail) j.succ c a).trans
                (congrArg (c • ·) hb)) }
        have ih := monoidAlgebraMultilinear_comp g (fun tail ↦ F (Fin.cons w₀ tail)) G'
          (fun tail ↦ by
            change F (Fin.cons w₀ tail) =
              G (Fin.cons (g (MonoidAlgebra.single w₀ 1))
                (fun i ↦ g (MonoidAlgebra.single (tail i) 1)))
            rw [hF (Fin.cons w₀ tail)]
            congr 1
            refine funext fun i ↦ ?_
            refine Fin.cases rfl (fun _ ↦ rfl) i) (Fin.tail x)
        rw [ih]
        refine congrArg G (funext fun i ↦ ?_)
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Function.update]
        · simp [Function.update, Fin.tail]
      exact (DFunLike.congr_fun hL (x 0)).trans (by simp [L₂])

lemma map_monoidAlgebraMultilinear {K : Type*} [CommSemiring K] {W M N : Type*}
    [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    (h : M →ₗ[K] N) :
    ∀ {n : ℕ} (F : (Fin n → W) → M) (x : Fin n → MonoidAlgebra K W),
      h (monoidAlgebraMultilinear (K := K) F x) =
        monoidAlgebraMultilinear (K := K) (fun w ↦ h (F w)) x
  | 0, F, x => rfl
  | n + 1, F, x => by
      let L₁ : MonoidAlgebra K W →ₗ[K] N :=
        { toFun := fun a ↦
            h ((liftLinear K fun w₀ ↦ monoidAlgebraMultilinear (K := K)
              (fun tail ↦ F (Fin.cons w₀ tail))) a (Fin.tail x))
          map_add' := fun a b ↦ by simp
          map_smul' := fun c a ↦ by simp }
      let L₂ : MonoidAlgebra K W →ₗ[K] N :=
        { toFun := fun a ↦
            (liftLinear K fun w₀ ↦ monoidAlgebraMultilinear (K := K)
              (fun tail ↦ h (F (Fin.cons w₀ tail)))) a (Fin.tail x)
          map_add' := fun a b ↦ by simp
          map_smul' := fun c a ↦ by simp }
      have hL : L₁ = L₂ := by
        apply linearMap_ext_single
        intro w₀
        change h ((liftLinear K fun w₀' ↦ monoidAlgebraMultilinear (K := K)
          (fun tail ↦ F (Fin.cons w₀' tail))) (MonoidAlgebra.single w₀ (1 : K)) (Fin.tail x)) =
          (liftLinear K fun w₀' ↦ monoidAlgebraMultilinear (K := K)
            (fun tail ↦ h (F (Fin.cons w₀' tail)))) (MonoidAlgebra.single w₀ (1 : K)) (Fin.tail x)
        rw [liftLinear_single_one, liftLinear_single_one]
        exact map_monoidAlgebraMultilinear h (fun tail ↦ F (Fin.cons w₀ tail)) (Fin.tail x)
      exact DFunLike.congr_fun hL (x 0)

/-- Free commutative $K$-algebra $K[X; \Omega]$ with multiple operators $\Omega$ on set $X$,
constructed as the semigroup algebra $K\mathcal{Q}(X)$. -/
abbrev FreeCommOmegaAlgebra (K : Type*) [CommSemiring K] (X : Type*) (Ω : ℕ+ → Type*) :=
  MonoidAlgebra K (CommOmegaWord X Ω)

namespace FreeCommOmegaAlgebra

variable {K : Type*} [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}

/-- Embed a commutative $\Omega$-word $w \in \mathcal{Q}(X)$ as a basis element of
$K[X; \Omega]$. -/
noncomputable def ofWord (w : CommOmegaWord X Ω) : FreeCommOmegaAlgebra K X Ω :=
  MonoidAlgebra.single w (1 : K)

/-- Embed a generator $x \in X$ into $K[X; \Omega]$. -/
noncomputable def ofVar (x : X) : FreeCommOmegaAlgebra K X Ω :=
  ofWord (CommOmegaWord.var x)

lemma ofWord_injective [Nontrivial K] :
    Function.Injective (ofWord (K := K) (X := X) (Ω := Ω)) :=
  MonoidAlgebra.single_left_injective one_ne_zero

@[simp]
lemma ofWord_mul (u v : CommOmegaWord X Ω) :
    (ofWord u : FreeCommOmegaAlgebra K X Ω) * ofWord v = ofWord (u * v) := by
  simp [ofWord]

lemma single_eq_smul_ofWord (w : CommOmegaWord X Ω) (c : K) :
    (MonoidAlgebra.single w c : FreeCommOmegaAlgebra K X Ω) = c • ofWord w := by
  simp [ofWord, MonoidAlgebra.smul_single]

lemma eq_sum_ofWord (f : FreeCommOmegaAlgebra K X Ω) :
    f = ∑ w ∈ f.coeff.support, f.coeff w • ofWord w := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, single_eq_smul_ofWord]

/-- Canonical `CommOmegaAlgebra` structure on `FreeCommOmegaAlgebra K X Ω`. -/
noncomputable instance instCommOmegaAlgebra :
    CommOmegaAlgebra K Ω (FreeCommOmegaAlgebra K X Ω) where
  op {_} θ := monoidAlgebraMultilinear (fun w ↦ ofWord (CommOmegaWord.op θ w))

@[simp]
theorem op_ofWord {t : ℕ+} (θ : Ω t) (w : Fin t → CommOmegaWord X Ω) :
    CommOmegaAlgebra.op (K := K) θ (fun i ↦ (ofWord (w i) : FreeCommOmegaAlgebra K X Ω)) =
      ofWord (CommOmegaWord.op θ w) :=
  monoidAlgebraMultilinear_single (fun w' ↦ ofWord (CommOmegaWord.op θ w')) w

/-- Evaluate words in $\mathcal{Q}(X)$ into any commutative $\Omega$-algebra $A$
along $f : X \to A$. -/
noncomputable def evalWord {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) : CommOmegaWord X Ω → A :=
  @CommOmegaWord.foldWord X Ω A
    { mul := (· * ·), mul_assoc := mul_assoc, mul_comm := mul_comm }
    f (fun θ args ↦ CommOmegaAlgebra.op (K := K) θ args)

@[simp]
lemma evalWord_var {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) (x : X) :
    evalWord (K := K) (Ω := Ω) f (CommOmegaWord.var x) = f x :=
  @CommOmegaWord.foldWord_var X Ω A
    { mul := (· * ·), mul_assoc := mul_assoc, mul_comm := mul_comm }
    f (fun θ args ↦ CommOmegaAlgebra.op (K := K) θ args) x

@[simp]
lemma evalWord_op {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) {t : ℕ+} (θ : Ω t)
    (args : Fin t → CommOmegaWord X Ω) :
    evalWord (K := K) (Ω := Ω) f (CommOmegaWord.op θ args) =
      CommOmegaAlgebra.op (K := K) θ (fun i ↦ evalWord (K := K) (Ω := Ω) f (args i)) :=
  @CommOmegaWord.foldWord_op X Ω A
    { mul := (· * ·), mul_assoc := mul_assoc, mul_comm := mul_comm }
    f (fun θ args ↦ CommOmegaAlgebra.op (K := K) θ args) t θ args

@[simp]
lemma evalWord_mul {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) (u v : CommOmegaWord X Ω) :
    evalWord (K := K) (Ω := Ω) f (u * v) =
      evalWord (K := K) (Ω := Ω) f u * evalWord (K := K) (Ω := Ω) f v :=
  @CommOmegaWord.foldWord_mul X Ω A
    { mul := (· * ·), mul_assoc := mul_assoc, mul_comm := mul_comm }
    f (fun θ args ↦ CommOmegaAlgebra.op (K := K) θ args) u v

end FreeCommOmegaAlgebra

namespace FreeCommOmegaAlgebra

/-- Universal property of $K[X; \Omega]$: lift any map $f : X \to A$ into a commutative
$\Omega$-algebra $A$ to a `CommOmegaAlgHom`. -/
noncomputable def lift (K : Type*) [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}
    {A : Type*} [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) :
    CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A :=
  let L : FreeCommOmegaAlgebra K X Ω →ₗ[K] A := liftLinear K (evalWord (K := K) (Ω := Ω) f)
  { toFun := L
    map_zero' := L.map_zero
    map_add' := L.map_add
    map_smul' := L.map_smul
    map_mul' := fun a b ↦ by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y ihx ihy => simp [add_mul, map_add, ihx, ihy]
      | single u c =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add z w ihz ihw => simp [mul_add, map_add, ihz, ihw]
        | single v d =>
          simp only [L, MonoidAlgebra.single_mul_single, liftLinear_single,
            evalWord_mul, smul_mul_smul_comm]
    map_op' := fun θ x ↦ by
      change L (monoidAlgebraMultilinear (fun w ↦ ofWord (CommOmegaWord.op θ w)) x) =
        CommOmegaAlgebra.op (K := K) (A := A) θ (fun i ↦ L (x i))
      rw [map_monoidAlgebraMultilinear L]
      exact monoidAlgebraMultilinear_comp (K := K) L
        (fun w ↦ L (ofWord (CommOmegaWord.op θ w))) (CommOmegaAlgebra.op (K := K) (A := A) θ)
        (fun w ↦ by
          simp only [L, ofWord, liftLinear_single_one, evalWord_op]) x }

@[simp]
theorem lift_ofWord (K : Type*) [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}
    {A : Type*} [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) (w : CommOmegaWord X Ω) :
    lift (Ω := Ω) K f (ofWord w) = evalWord (K := K) (Ω := Ω) f w := by
  unfold lift
  exact liftLinear_single_one K (evalWord (K := K) (Ω := Ω) f) w

@[simp]
theorem lift_ofVar (K : Type*) [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}
    {A : Type*} [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] (f : X → A) (x : X) :
    lift (Ω := Ω) K f (ofVar x) = f x := by
  rw [ofVar, lift_ofWord, evalWord_var]

end FreeCommOmegaAlgebra

namespace FreeCommOmegaAlgebra

variable {K : Type*} [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}

/-- Two `CommOmegaAlgHom`s out of `FreeCommOmegaAlgebra K X Ω` agree if they agree on all
generators `ofVar x`. -/
@[ext]
theorem hom_ext {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    {φ₁ φ₂ : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A}
    (h : ∀ x : X, φ₁ (ofVar x) = φ₂ (ofVar x)) : φ₁ = φ₂ := by
  suffices hna : φ₁.toNonUnitalAlgHom = φ₂.toNonUnitalAlgHom from
    CommOmegaAlgHom.ext fun p ↦ DFunLike.congr_fun hna p
  apply MonoidAlgebra.nonUnitalAlgHom_ext K
  intro w
  induction w using CommOmegaWord.induction_on with
  | hvar x => exact h x
  | hop θ args ih =>
    have h1 := φ₁.map_op θ (fun i ↦ ofWord (args i))
    have h2 := φ₂.map_op θ (fun i ↦ ofWord (args i))
    rw [op_ofWord] at h1 h2
    change φ₁ (ofWord (CommOmegaWord.op θ args)) =
      (CommOmegaAlgebra.op (K := K) (A := A) θ) fun i ↦ φ₁ (ofWord (args i)) at h1
    change φ₂ (ofWord (CommOmegaWord.op θ args)) =
      (CommOmegaAlgebra.op (K := K) (A := A) θ) fun i ↦ φ₂ (ofWord (args i)) at h2
    change φ₁ (ofWord (CommOmegaWord.op θ args)) = φ₂ (ofWord (CommOmegaWord.op θ args))
    rw [h1, h2]
    exact congrArg (CommOmegaAlgebra.op (K := K) (A := A) θ) (funext ih)
  | hmul u v ihu ihv =>
    have h1 := φ₁.map_mul (ofWord u) (ofWord v)
    have h2 := φ₂.map_mul (ofWord u) (ofWord v)
    rw [ofWord_mul] at h1 h2
    change φ₁ (ofWord (u * v)) = φ₁ (ofWord u) * φ₁ (ofWord v) at h1
    change φ₂ (ofWord (u * v)) = φ₂ (ofWord u) * φ₂ (ofWord v) at h2
    change φ₁ (ofWord (u * v)) = φ₂ (ofWord (u * v))
    rw [h1, h2]
    exact congrArg₂ (· * ·) ihu ihv

/-- Uniqueness in the universal property of `FreeCommOmegaAlgebra`: any `CommOmegaAlgHom` extending
`f : X → A` on generators equals `lift K f`. -/
theorem lift_unique {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (f : X → A) (φ : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A)
    (h : ∀ x : X, φ (ofVar x) = f x) : φ = lift K f :=
  hom_ext fun x ↦ by rw [h, lift_ofVar]

end FreeCommOmegaAlgebra

namespace FreeCommOmegaAlgebra

/-- Canonical universal-property equivalence `CommOmegaAlgHom K Ω K[X; Ω] A ≃ (X → A)`. -/
noncomputable def liftEquiv (K : Type*) [CommSemiring K] (X : Type*) (Ω : ℕ+ → Type*)
    (A : Type*) [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A] :
    CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A ≃ (X → A) where
  toFun φ x := φ (ofVar x)
  invFun f := lift K f
  left_inv φ := hom_ext fun x ↦ lift_ofVar K (fun x ↦ φ (ofVar x)) x
  right_inv f := funext fun x ↦ lift_ofVar K f x

end FreeCommOmegaAlgebra

end FreeCommOmegaAlgebra

section ContextSubstitution

/-- $K$-linear extension $s \mapsto u|_s$ of a single-hole context $u \in \mathcal{Q}^\star(X)$
to $K[X; \Omega] \to_K K[X; \Omega]$. -/
noncomputable def CommOmegaContext.substPoly
    (K : Type*) [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}
    (u : CommOmegaContext X Ω) :
    FreeCommOmegaAlgebra K X Ω →ₗ[K] FreeCommOmegaAlgebra K X Ω :=
  MonoidAlgebra.mapDomainLinearMap K K u.subst

section SingleHoleSubstPoly

variable {K : Type*} [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}

@[simp]
theorem substPoly_ofWord (u : CommOmegaContext X Ω) (w : CommOmegaWord X Ω) :
    u.substPoly K (FreeCommOmegaAlgebra.ofWord w) =
      FreeCommOmegaAlgebra.ofWord (u.subst w) :=
  MonoidAlgebra.mapDomainLinearMap_single u.subst (1 : K) w

@[simp]
theorem substPoly_single (u : CommOmegaContext X Ω) (w : CommOmegaWord X Ω) (c : K) :
    u.substPoly K (MonoidAlgebra.single w c) = MonoidAlgebra.single (u.subst w) c :=
  MonoidAlgebra.mapDomainLinearMap_single u.subst c w

@[simp]
theorem substPoly_hole :
    (CommOmegaContext.hole : CommOmegaContext X Ω).substPoly K = LinearMap.id := by
  apply linearMap_ext_single
  intro w
  simp

/-- Left multiplication of a single-hole context by a word acts by left multiplication by `ofWord a`
on `FreeCommOmegaAlgebra`. -/
theorem substPoly_mulLeft (a : CommOmegaWord X Ω) (u : CommOmegaContext X Ω)
    (s : FreeCommOmegaAlgebra K X Ω) :
    (u.mulLeft a).substPoly K s = FreeCommOmegaAlgebra.ofWord a * u.substPoly K s := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [mul_add, ihx, ihy]
  | single w c =>
    rw [substPoly_single, substPoly_single, CommOmegaContext.subst_mulLeft,
      FreeCommOmegaAlgebra.single_eq_smul_ofWord, FreeCommOmegaAlgebra.single_eq_smul_ofWord,
      mul_smul_comm, FreeCommOmegaAlgebra.ofWord_mul]

@[simp]
theorem substPoly_comp (u₁ u₂ : CommOmegaContext X Ω) (s : FreeCommOmegaAlgebra K X Ω) :
    (u₁.comp u₂).substPoly K s = u₁.substPoly K (u₂.substPoly K s) := by
  have hcomp : (u₁.comp u₂).subst = u₁.subst ∘ u₂.subst :=
    funext (CommOmegaContext.subst_comp u₁ u₂)
  dsimp [CommOmegaContext.substPoly]
  rw [hcomp, MonoidAlgebra.mapDomainLinearMap_comp, LinearMap.comp_apply]

/-- Linear context substitution `u.substPoly K` is injective on `FreeCommOmegaAlgebra K X Ω`. -/
theorem substPoly_injective (u : CommOmegaContext X Ω) :
    Function.Injective (u.substPoly K) := by
  intro x y h
  ext w
  have hu := CommOmegaContext.subst_injective u
  have h1 := congrArg (fun p : FreeCommOmegaAlgebra K X Ω ↦ p.coeff (u.subst w)) h
  dsimp only [CommOmegaContext.substPoly] at h1
  rw [MonoidAlgebra.coeff_mapDomainLinearMap, MonoidAlgebra.coeff_mapDomainLinearMap] at h1
  have hsum (v : CommOmegaWord X Ω →₀ K) :
      (v.sum fun a m ↦ (Finsupp.single (u.subst a) m) (u.subst w)) = v w := by
    rw [Finsupp.sum]
    refine (Finset.sum_eq_single w ?_ ?_).trans ?_
    · intro a _ hne
      simp [hu.eq_iff, hne]
    · intro hw
      simp [Finsupp.notMem_support_iff.mp hw]
    · simp
  rw [Finsupp.mapDomain_apply, Finsupp.mapDomain_apply, hsum, hsum] at h1
  exact h1

/-- Linear context substitution for an operator wrapper `opWrap θ idx others inner` applies
`CommOmegaAlgebra.op θ` with `inner.substPoly K s` at slot `idx`. -/
theorem substPoly_opWrap {t : ℕ+} (θ : Ω t) (idx : Fin t)
    (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
    (inner : CommOmegaContext X Ω) (s : FreeCommOmegaAlgebra K X Ω) :
    (CommOmegaContext.opWrap θ idx others inner).substPoly K s =
      CommOmegaAlgebra.op (K := K) θ (fun j ↦
        if h : j = idx then inner.substPoly K s
        else FreeCommOmegaAlgebra.ofWord (others ⟨j, h⟩)) := by
  classical
  induction s using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero]
    symm
    refine MultilinearMap.map_coord_zero _ idx ?_
    simp
  | add a b iha ihb =>
    simp only [map_add, iha, ihb]
    symm
    have hadd : (fun j : Fin t ↦ if h : j = idx then inner.substPoly K a + inner.substPoly K b
        else FreeCommOmegaAlgebra.ofWord (others ⟨j, h⟩)) =
        Function.update
          (fun j : Fin t ↦ if h : j = idx then inner.substPoly K a
            else FreeCommOmegaAlgebra.ofWord (others ⟨j, h⟩))
          idx (inner.substPoly K a + inner.substPoly K b) := by
      ext j
      by_cases hj : j = idx
      · subst hj; simp
      · simp [hj]
    rw [hadd, (CommOmegaAlgebra.op (K := K) (A := FreeCommOmegaAlgebra K X Ω) θ).map_update_add]
    refine congrArg₂ (· + ·)
      (congrArg (CommOmegaAlgebra.op (K := K) (A := FreeCommOmegaAlgebra K X Ω) θ)
        (funext fun j ↦ by by_cases hj : j = idx <;> simp [hj]))
      (congrArg (CommOmegaAlgebra.op (K := K) (A := FreeCommOmegaAlgebra K X Ω) θ)
        (funext fun j ↦ by by_cases hj : j = idx <;> simp [hj]))
  | single w c =>
    rw [substPoly_single, CommOmegaContext.subst_opWrap,
      FreeCommOmegaAlgebra.single_eq_smul_ofWord, ← FreeCommOmegaAlgebra.op_ofWord]
    have hfun : (fun j : Fin t ↦ if h : j = idx then inner.substPoly K (MonoidAlgebra.single w c)
        else FreeCommOmegaAlgebra.ofWord (others ⟨j, h⟩)) =
        Function.update
          (fun j : Fin t ↦ if h : j = idx then FreeCommOmegaAlgebra.ofWord (inner.subst w)
            else FreeCommOmegaAlgebra.ofWord (others ⟨j, h⟩))
          idx (c • FreeCommOmegaAlgebra.ofWord (inner.subst w)) := by
      ext j
      by_cases hj : j = idx
      · subst hj
        simp [FreeCommOmegaAlgebra.single_eq_smul_ofWord]
      · simp [hj]
    rw [hfun, (CommOmegaAlgebra.op (K := K) (A := FreeCommOmegaAlgebra K X Ω) θ).map_update_smul]
    refine congrArg
      (fun z : Fin t → FreeCommOmegaAlgebra K X Ω ↦
        c • CommOmegaAlgebra.op (K := K) (A := FreeCommOmegaAlgebra K X Ω) θ z)
      (funext fun j ↦ ?_)
    by_cases hj : j = idx <;> simp [hj]

/-- Any `CommOmegaAlgHom` vanishing on `s` vanishes on every context substitution `u.substPoly K s`.
-/
theorem map_substPoly_eq_zero {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (φ : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A)
    {s : FreeCommOmegaAlgebra K X Ω} (hs : φ s = 0) :
    ∀ u : CommOmegaContext X Ω, φ (u.substPoly K s) = 0 := by
  intro u
  refine @CommOmegaContext.rec X Ω
    (motive_1 := fun p ↦ ∀ s, φ s = 0 → φ ((CommOmegaContext.prime p).substPoly K s) = 0)
    (motive_2 := fun u ↦ ∀ s, φ s = 0 → φ (u.substPoly K s) = 0)
    (fun s hs' ↦ by
      rw [← CommOmegaContext.hole_def, substPoly_hole, LinearMap.id_apply]
      exact hs')
    (fun θ idx others inner ih s hs' ↦ by
      rw [← CommOmegaContext.opWrap_def, substPoly_opWrap, φ.map_op]
      exact MultilinearMap.map_coord_zero _ idx (by simp [ih s hs']))
    (fun p ih s hs' ↦ ih s hs')
    (fun rest p ih s hs' ↦ by
      rw [← CommOmegaContext.mulLeft_prime, substPoly_mulLeft, map_mul φ, ih s hs', mul_zero])
    u s hs

end SingleHoleSubstPoly

/-- $K$-bilinear extension $(s_1, s_2) \mapsto \Pi|_{s_1, s_2}$ of a disjoint two-hole context
$\Pi \in \mathcal{Q}^{\star_1, \star_2}(X)$ to $K[X; \Omega]$. -/
noncomputable def CommOmegaBiContext.biSubstPoly
    (K : Type*) [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}
    (ctx : CommOmegaBiContext X Ω) :
    FreeCommOmegaAlgebra K X Ω →ₗ[K] FreeCommOmegaAlgebra K X Ω →ₗ[K]
      FreeCommOmegaAlgebra K X Ω :=
  liftLinear K fun w₁ ↦ liftLinear K fun w₂ ↦ FreeCommOmegaAlgebra.ofWord (ctx.biSubst w₁ w₂)

section BiSubstPolyProps

variable {K : Type*} [CommSemiring K] {X : Type*} {Ω : ℕ+ → Type*}

@[simp]
theorem biSubstPoly_ofWord (ctx : CommOmegaBiContext X Ω) (w₁ w₂ : CommOmegaWord X Ω) :
    ctx.biSubstPoly K (FreeCommOmegaAlgebra.ofWord w₁) (FreeCommOmegaAlgebra.ofWord w₂) =
      FreeCommOmegaAlgebra.ofWord (ctx.biSubst w₁ w₂) := by
  simp [CommOmegaBiContext.biSubstPoly, FreeCommOmegaAlgebra.ofWord]

/-- Specializing the second argument of `biSubstPoly` to a basis word `ofWord w₂` equals
single-hole polynomial substitution into `ctx.leftHole w₂`. -/
theorem biSubstPoly_ofWord_left (ctx : CommOmegaBiContext X Ω) (w₂ : CommOmegaWord X Ω)
    (s₁ : FreeCommOmegaAlgebra K X Ω) :
    ctx.biSubstPoly K s₁ (FreeCommOmegaAlgebra.ofWord w₂) = (ctx.leftHole w₂).substPoly K s₁ := by
  induction s₁ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single w₁ c =>
    rw [FreeCommOmegaAlgebra.single_eq_smul_ofWord, map_smul, LinearMap.smul_apply,
      biSubstPoly_ofWord, map_smul, substPoly_ofWord, CommOmegaBiContext.subst_leftHole]

/-- Specializing the first argument of `biSubstPoly` to a basis word `ofWord w₁` equals
single-hole polynomial substitution into `ctx.rightHole w₁`. -/
theorem biSubstPoly_ofWord_right (ctx : CommOmegaBiContext X Ω) (w₁ : CommOmegaWord X Ω)
    (s₂ : FreeCommOmegaAlgebra K X Ω) :
    ctx.biSubstPoly K (FreeCommOmegaAlgebra.ofWord w₁) s₂ = (ctx.rightHole w₁).substPoly K s₂ := by
  induction s₂ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single w₂ c =>
    rw [FreeCommOmegaAlgebra.single_eq_smul_ofWord, map_smul, biSubstPoly_ofWord,
      map_smul, substPoly_ofWord, CommOmegaBiContext.subst_rightHole]

end BiSubstPolyProps

/-- **Bilinear Cross-Difference Identity**:
for any disjoint bi-context $\Pi$, words $w_1, w_2$, and polynomials $s_1, s_2$,
$$\Pi|_{w_1, s_2} - \Pi|_{s_1, w_2} = -\Pi|_{s_1 - w_1, s_2} + \Pi|_{s_1, s_2 - w_2}.$$ -/
theorem biSubstPoly_cross_sub {K : Type*} [CommRing K] {X : Type*} {Ω : ℕ+ → Type*}
    (ctx : CommOmegaBiContext X Ω) (w₁ w₂ : CommOmegaWord X Ω)
    (s₁ s₂ : FreeCommOmegaAlgebra K X Ω) :
    ctx.biSubstPoly K (FreeCommOmegaAlgebra.ofWord w₁) s₂ -
        ctx.biSubstPoly K s₁ (FreeCommOmegaAlgebra.ofWord w₂) =
      - ctx.biSubstPoly K (s₁ - FreeCommOmegaAlgebra.ofWord w₁) s₂ +
        ctx.biSubstPoly K s₁ (s₂ - FreeCommOmegaAlgebra.ofWord w₂) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

end ContextSubstitution

section OmegaIdealAndQuotient

/-- Lift an $n$-ary $K$-multilinear map `F : MultilinearMap K (fun _ : Fin n ↦ R) M` together
with its quotient compatibility equation to `R ⧸ I`. -/
noncomputable def submoduleQuotientMultilinearAux {K : Type*} [CommRing K] {R M : Type*}
    [AddCommGroup R] [Module K R] [AddCommGroup M] [Module K M] (I : Submodule K R) :
    ∀ {n : ℕ} (F : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ R) M),
      (∀ (i : Fin n) (x : Fin n → R), x i ∈ I → F x = 0) →
      { Fq : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ R ⧸ I) M //
        ∀ x : Fin n → R, Fq (fun i ↦ Submodule.Quotient.mk (x i)) = F x }
  | n => Nat.rec
      (motive := fun m ↦
        ∀ (F : MultilinearMap (RingHom.id K) (fun _ : Fin m ↦ R) M),
          (∀ (i : Fin m) (x : Fin m → R), x i ∈ I → F x = 0) →
          { Fq : MultilinearMap (RingHom.id K) (fun _ : Fin m ↦ R ⧸ I) M //
            ∀ x : Fin m → R, Fq (fun i ↦ Submodule.Quotient.mk (x i)) = F x })
      (fun F _ ↦
        ⟨MultilinearMap.constOfIsEmpty (RingHom.id K) (fun _ : Fin 0 ↦ R ⧸ I) (F Fin.elim0),
          fun x ↦ by
          have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
          subst hx
          rfl⟩)
      (fun n ih F hI ↦ by
        classical
        have hcons [DecidableEq (Fin n)] (r : R) (tail : Fin n → R) (j : Fin n) (y : R) :
            Function.update (Fin.cons (α := fun _ ↦ R) r tail) j.succ y =
              Fin.cons (α := fun _ ↦ R) r (Function.update tail j y) := by
          refine funext fun k ↦ ?_
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · simp only [Fin.cons_zero, Function.update]
            split_ifs with h
            · exact absurd h (Fin.succ_ne_zero j).symm
            · rfl
          · by_cases hi : i = j
            · subst hi; simp [Function.update]
            · simp [Function.update, hi]
        have sub : (r : R) → { Fq : MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ R ⧸ I) M //
            ∀ tail : Fin n → R, Fq (fun j ↦ Submodule.Quotient.mk (tail j)) =
              F (Fin.cons r tail) } := fun r ↦
          ih
            { toFun := fun tail ↦ F (Fin.cons r tail)
              map_update_add' := fun tail j a b ↦ by
                have ha := congrArg F (hcons r tail j (a + b))
                have hb := congrArg F (hcons r tail j a)
                have hc := congrArg F (hcons r tail j b)
                exact ha.symm.trans ((F.map_update_add (Fin.cons r tail) j.succ a b).trans
                  (congrArg₂ (· + ·) hb hc))
              map_update_smul' := fun tail j c a ↦ by
                have ha := congrArg F (hcons r tail j (c • a))
                have hb := congrArg F (hcons r tail j a)
                exact ha.symm.trans ((F.map_update_smul (Fin.cons r tail) j.succ c a).trans
                  (congrArg (c • ·) hb)) }
            (fun j tail hj ↦ by
              simpa [Fin.cons] using hI j.succ (Fin.cons r tail) hj)
        let G : R → MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ R ⧸ I) M := fun r ↦ (sub r).1
        have hG : ∀ (r : R) (tail : Fin n → R),
            G r (fun j ↦ Submodule.Quotient.mk (tail j)) = F (Fin.cons r tail) :=
          fun r ↦ (sub r).2
        let Glin : R →ₗ[K] MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ R ⧸ I) M :=
          { toFun := G
            map_add' := fun r₁ r₂ ↦ by
              ext tailq
              let rawTail : Fin n → R := fun j ↦ Quotient.out (tailq j)
              have htail : (fun j ↦ Submodule.Quotient.mk (rawTail j)) = tailq :=
                funext fun j ↦ Quotient.out_eq (tailq j)
              rw [← htail]
              simp only [add_apply, hG]
              simpa [Function.update, Fin.cons] using
                F.map_update_add (Fin.cons 0 rawTail) 0 r₁ r₂
            map_smul' := fun c r ↦ by
              ext tailq
              let rawTail : Fin n → R := fun j ↦ Quotient.out (tailq j)
              have htail : (fun j ↦ Submodule.Quotient.mk (rawTail j)) = tailq :=
                funext fun j ↦ Quotient.out_eq (tailq j)
              rw [← htail]
              simp only [RingHom.id_apply, smul_apply, hG]
              simpa [Function.update, Fin.cons] using
                F.map_update_smul (Fin.cons 0 rawTail) 0 c r }
        have hker : I ≤ LinearMap.ker Glin := by
          intro r hr
          rw [LinearMap.mem_ker]
          ext tailq
          let rawTail : Fin n → R := fun j ↦ Quotient.out (tailq j)
          have htail : (fun j ↦ Submodule.Quotient.mk (rawTail j)) = tailq :=
            funext fun j ↦ Quotient.out_eq (tailq j)
          rw [← htail]
          change G r (fun j ↦ Submodule.Quotient.mk (rawTail j)) = 0
          rw [hG]
          exact hI 0 (Fin.cons r rawTail) hr
        let Q : (R ⧸ I) →ₗ[K] MultilinearMap (RingHom.id K) (fun _ : Fin n ↦ R ⧸ I) M :=
          I.liftQ Glin hker
        exact ⟨{ toFun := fun xq ↦ Q (xq 0) (Fin.tail xq)
                 map_update_add' := fun xq i a b ↦ by
                   refine Fin.cases ?_ (fun j ↦ ?_) i
                   · have htail (y : R ⧸ I) :
                         Fin.tail (Function.update xq 0 y) = Fin.tail xq := by
                       ext k
                       change Function.update xq 0 y k.succ = xq k.succ
                       exact Function.update_of_ne (Fin.succ_ne_zero k) y xq
                     simp only [Function.update_self, htail, map_add]
                     rfl
                   · have h0 (y : R ⧸ I) : Function.update xq j.succ y 0 = xq 0 :=
                       Function.update_of_ne (Fin.succ_ne_zero j).symm y xq
                     have htl (y : R ⧸ I) :
                         Fin.tail (Function.update xq j.succ y) =
                           Function.update (Fin.tail xq) j y := by
                       ext k
                       by_cases hk : k = j
                       · subst hk
                         change Function.update xq k.succ y k.succ =
                           Function.update (Fin.tail xq) k y k
                         simp [Function.update]
                       · have hne : k.succ ≠ j.succ := fun h ↦ hk (Fin.succ_inj.mp h)
                         change Function.update xq j.succ y k.succ =
                           Function.update (Fin.tail xq) j y k
                         simp [Function.update, Fin.tail, hk, hne]
                     simp only [h0, htl]
                     exact (Q (xq 0)).map_update_add (Fin.tail xq) j a b
                 map_update_smul' := fun xq i c a ↦ by
                   refine Fin.cases ?_ (fun j ↦ ?_) i
                   · have htail (y : R ⧸ I) :
                         Fin.tail (Function.update xq 0 y) = Fin.tail xq := by
                       ext k
                       change Function.update xq 0 y k.succ = xq k.succ
                       exact Function.update_of_ne (Fin.succ_ne_zero k) y xq
                     simp only [Function.update_self, htail, map_smul]
                     rfl
                   · have h0 (y : R ⧸ I) : Function.update xq j.succ y 0 = xq 0 :=
                       Function.update_of_ne (Fin.succ_ne_zero j).symm y xq
                     have htl (y : R ⧸ I) :
                         Fin.tail (Function.update xq j.succ y) =
                           Function.update (Fin.tail xq) j y := by
                       ext k
                       by_cases hk : k = j
                       · subst hk
                         change Function.update xq k.succ y k.succ =
                           Function.update (Fin.tail xq) k y k
                         simp [Function.update]
                       · have hne : k.succ ≠ j.succ := fun h ↦ hk (Fin.succ_inj.mp h)
                         change Function.update xq j.succ y k.succ =
                           Function.update (Fin.tail xq) j y k
                         simp [Function.update, Fin.tail, hk, hne]
                     simp only [h0, htl]
                     exact (Q (xq 0)).map_update_smul (Fin.tail xq) j c a },
               fun x ↦ by
                 change Q (Submodule.Quotient.mk (x 0))
                   (fun j ↦ Submodule.Quotient.mk (x j.succ)) = F x
                 have hq : Q (Submodule.Quotient.mk (x 0)) = G (x 0) := rfl
                 rw [hq, hG]
                 congr 1
                 exact Fin.cons_self_tail x⟩) n

/-- Operator ideal $\mathrm{Id}(S) \subseteq K[X; \Omega]$ generated by $S$: the $K$-span of all
substituted elements $\{u|_s : u \in \mathcal{Q}^\star(X),\, s \in S\}$. -/
noncomputable def omegaIdeal (K : Type*) [CommRing K] {X : Type*} {Ω : ℕ+ → Type*}
    (S : Set (FreeCommOmegaAlgebra K X Ω)) :
    Submodule K (FreeCommOmegaAlgebra K X Ω) :=
  Submodule.span K
    {g | ∃ (u : CommOmegaContext X Ω) (s : FreeCommOmegaAlgebra K X Ω),
      s ∈ S ∧ g = u.substPoly K s}

section OmegaIdealProps

variable {K : Type*} [CommRing K] {X : Type*} {Ω : ℕ+ → Type*}
  {S : Set (FreeCommOmegaAlgebra K X Ω)}

lemma substPoly_mem_omegaIdeal_of_mem (u : CommOmegaContext X Ω)
    {s : FreeCommOmegaAlgebra K X Ω} (hs : s ∈ S) :
    u.substPoly K s ∈ omegaIdeal K S :=
  Submodule.subset_span ⟨u, s, hs, rfl⟩

lemma mem_omegaIdeal_of_mem {s : FreeCommOmegaAlgebra K X Ω} (hs : s ∈ S) :
    s ∈ omegaIdeal K S := by
  simpa using substPoly_mem_omegaIdeal_of_mem (K := K) CommOmegaContext.hole hs

lemma substPoly_mem_omegaIdeal (u : CommOmegaContext X Ω)
    {g : FreeCommOmegaAlgebra K X Ω} (hg : g ∈ omegaIdeal K S) :
    u.substPoly K g ∈ omegaIdeal K S := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨v, s, hs, rfl⟩
    rw [← substPoly_comp]
    exact substPoly_mem_omegaIdeal_of_mem (u.comp v) hs
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ihx

lemma mul_mem_omegaIdeal (a : FreeCommOmegaAlgebra K X Ω)
    {g : FreeCommOmegaAlgebra K X Ω} (hg : g ∈ omegaIdeal K S) :
    a * g ∈ omegaIdeal K S := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, s, hs, rfl⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q ihp ihq =>
      rw [add_mul]
      exact Submodule.add_mem _ ihp ihq
    | single w c =>
      rw [FreeCommOmegaAlgebra.single_eq_smul_ofWord, smul_mul_assoc,
        ← substPoly_mulLeft]
      exact Submodule.smul_mem _ c (substPoly_mem_omegaIdeal_of_mem (u.mulLeft w) hs)
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [mul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c ihx

lemma op_mem_omegaIdeal {t : ℕ+} (θ : Ω t) (i : Fin t)
    (x : Fin t → FreeCommOmegaAlgebra K X Ω) (hx : x i ∈ omegaIdeal K S) :
    CommOmegaAlgebra.op (K := K) θ x ∈ omegaIdeal K S := by
  let L : FreeCommOmegaAlgebra K X Ω →ₗ[K] FreeCommOmegaAlgebra K X Ω :=
    (CommOmegaAlgebra.op (K := K) θ).toLinearMap x i
  have hL : L (x i) = CommOmegaAlgebra.op (K := K) θ x := by
    simp [L]
  rw [← hL]
  suffices hmem : ∀ g ∈ omegaIdeal K S, L g ∈ omegaIdeal K S from hmem (x i) hx
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨u, s, hs, rfl⟩
    change CommOmegaAlgebra.op (K := K) θ (Function.update x i (u.substPoly K s)) ∈ omegaIdeal K S
    suffices haux : ∀ (m : ℕ), m ≤ t →
        ∀ y : Fin t → FreeCommOmegaAlgebra K X Ω, y i = u.substPoly K s →
          (∀ j : Fin t, j ≠ i → j.1 ≥ m → ∃ w, y j = FreeCommOmegaAlgebra.ofWord w) →
          CommOmegaAlgebra.op (K := K) θ y ∈ omegaIdeal K S from
      haux t le_rfl (Function.update x i (u.substPoly K s)) (Function.update_self i _ x)
        (fun j _ hj ↦ (Nat.not_lt_of_ge hj j.2).elim)
    intro m
    induction m with
    | zero =>
      intro _ y hyi hyw
      choose others hothers using fun j : {j : Fin t // j ≠ i} ↦ hyw j.1 j.2 (Nat.zero_le _)
      have hy_eq : y = fun j ↦ if h : j = i then u.substPoly K s
          else FreeCommOmegaAlgebra.ofWord (others ⟨j, h⟩) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hyi]
        · simp [hj, hothers ⟨j, hj⟩]
      rw [hy_eq, ← substPoly_opWrap]
      exact substPoly_mem_omegaIdeal_of_mem (CommOmegaContext.opWrap θ i others u) hs
    | succ m ihm =>
      intro hm y hyi hyw
      have ihm' := ihm (Nat.le_of_succ_le hm)
      by_cases hmi : (⟨m, hm⟩ : Fin t) = i
      · apply ihm' y hyi
        intro j hj hjm
        apply hyw j hj
        by_cases heq : j.1 = m
        · exfalso
          exact hj (Fin.ext (heq.trans (congrArg Fin.val hmi)))
        · omega
      · let k : Fin t := ⟨m, hm⟩
        have hdecomp : y k = ∑ w ∈ (y k).coeff.support,
            (y k).coeff w • FreeCommOmegaAlgebra.ofWord w :=
          FreeCommOmegaAlgebra.eq_sum_ofWord (y k)
        have hy_upd : y = Function.update y k (∑ w ∈ (y k).coeff.support,
            (y k).coeff w • FreeCommOmegaAlgebra.ofWord w) := by
          rw [← hdecomp]
          exact (Function.update_eq_self k y).symm
        let Lk : FreeCommOmegaAlgebra K X Ω →ₗ[K] FreeCommOmegaAlgebra K X Ω :=
          (CommOmegaAlgebra.op (K := K) θ).toLinearMap y k
        rw [hy_upd]
        change Lk (∑ w ∈ (y k).coeff.support,
          (y k).coeff w • FreeCommOmegaAlgebra.ofWord w) ∈ omegaIdeal K S
        rw [map_sum]
        refine Submodule.sum_mem _ fun w _ ↦ ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        apply ihm' (Function.update y k (FreeCommOmegaAlgebra.ofWord w))
        · rw [Function.update_of_ne (Ne.symm hmi), hyi]
        · intro j hj hjm
          by_cases hjk : j = k
          · exact ⟨w, by subst hjk; simp⟩
          · rw [Function.update_of_ne hjk]
            apply hyw j hj
            have hval : j.1 ≠ m := fun hv ↦ hjk (Fin.ext hv)
            omega
  | zero => simp
  | add a b _ _ iha ihb =>
    rw [map_add]
    exact Submodule.add_mem _ iha ihb
  | smul c a _ iha =>
    rw [map_smul]
    exact Submodule.smul_mem _ c iha

lemma map_omegaIdeal_eq_zero {A : Type*}
    [NonUnitalCommSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (φ : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A)
    (hS : ∀ s ∈ S, φ s = 0) {g : FreeCommOmegaAlgebra K X Ω} (hg : g ∈ omegaIdeal K S) :
    φ g = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, s, hs, rfl⟩
    exact map_substPoly_eq_zero φ (hS s hs) u
  | zero => exact map_zero φ
  | add a b _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
  | smul c a _ iha => rw [map_smul, iha, smul_zero]

end OmegaIdealProps

/-- Quotient commutative $\Omega$-algebra $K[X; \Omega \mid S] = K[X; \Omega] / \mathrm{Id}(S)$. -/
@[expose]
def OmegaQuotient (K : Type*) [CommRing K] {X : Type*} {Ω : ℕ+ → Type*}
    (S : Set (FreeCommOmegaAlgebra K X Ω)) :=
  FreeCommOmegaAlgebra K X Ω ⧸ omegaIdeal K S

namespace OmegaQuotient

variable (K : Type*) [CommRing K] {X : Type*} {Ω : ℕ+ → Type*}
  (S : Set (FreeCommOmegaAlgebra K X Ω))

noncomputable instance instAddCommGroup : AddCommGroup (OmegaQuotient K S) :=
  inferInstanceAs (AddCommGroup (FreeCommOmegaAlgebra K X Ω ⧸ omegaIdeal K S))

noncomputable instance instModule : Module K (OmegaQuotient K S) :=
  inferInstanceAs (Module K (FreeCommOmegaAlgebra K X Ω ⧸ omegaIdeal K S))

/-- Canonical $K$-linear quotient map `FreeCommOmegaAlgebra K X Ω →ₗ[K] OmegaQuotient K S`. -/
noncomputable def mkLinear : FreeCommOmegaAlgebra K X Ω →ₗ[K] OmegaQuotient K S :=
  (omegaIdeal K S).mkQ

@[elab_as_elim]
lemma induction_on {motive : OmegaQuotient K S → Prop} (q : OmegaQuotient K S)
    (h : ∀ f : FreeCommOmegaAlgebra K X Ω, motive (mkLinear K S f)) : motive q :=
  Quotient.inductionOn q h

lemma mkLinear_eq {f g : FreeCommOmegaAlgebra K X Ω} :
    mkLinear K S f = mkLinear K S g ↔ f - g ∈ omegaIdeal K S :=
  Submodule.Quotient.eq (omegaIdeal K S)

lemma mkLinear_eq_zero {f : FreeCommOmegaAlgebra K X Ω} :
    mkLinear K S f = 0 ↔ f ∈ omegaIdeal K S :=
  Submodule.Quotient.mk_eq_zero (omegaIdeal K S)

/-- Multiplication on `OmegaQuotient K S` induced by `FreeCommOmegaAlgebra`. -/
noncomputable instance instMul : Mul (OmegaQuotient K S) where
  mul := Quotient.lift₂ (fun a b ↦ mkLinear K S (a * b)) fun a₁ b₁ a₂ b₂ ha hb ↦ by
    change Submodule.Quotient.mk (a₁ * b₁) = Submodule.Quotient.mk (a₂ * b₂)
    rw [Submodule.Quotient.eq]
    have ha' : a₁ - a₂ ∈ omegaIdeal K S := (Submodule.quotientRel_def (omegaIdeal K S)).mp ha
    have hb' : b₁ - b₂ ∈ omegaIdeal K S := (Submodule.quotientRel_def (omegaIdeal K S)).mp hb
    have hid : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + b₂ * (a₁ - a₂) := by
      calc a₁ * b₁ - a₂ * b₂ = a₁ * b₁ - a₁ * b₂ + (a₁ * b₂ - a₂ * b₂) :=
            (sub_add_sub_cancel _ _ _).symm
        _ = a₁ * (b₁ - b₂) + b₂ * (a₁ - a₂) := by
            rw [← mul_sub, ← sub_mul, mul_comm (a₁ - a₂) b₂]
    rw [hid]
    exact Submodule.add_mem _ (mul_mem_omegaIdeal a₁ hb') (mul_mem_omegaIdeal b₂ ha')

@[simp]
lemma mkLinear_mul (a b : FreeCommOmegaAlgebra K X Ω) :
    mkLinear K S a * mkLinear K S b = mkLinear K S (a * b) := by rfl

noncomputable instance instNonUnitalCommRing : NonUnitalCommRing (OmegaQuotient K S) where
  left_distrib a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact congrArg (mkLinear K S) (left_distrib _ _ _)
  right_distrib a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact congrArg (mkLinear K S) (right_distrib _ _ _)
  zero_mul a := by
    induction a using Quotient.ind
    exact congrArg (mkLinear K S) (zero_mul _)
  mul_zero a := by
    induction a using Quotient.ind
    exact congrArg (mkLinear K S) (mul_zero _)
  mul_assoc a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact congrArg (mkLinear K S) (mul_assoc _ _ _)
  mul_comm a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact congrArg (mkLinear K S) (mul_comm _ _)

instance instIsScalarTower : IsScalarTower K (OmegaQuotient K S) (OmegaQuotient K S) where
  smul_assoc c a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact congrArg (mkLinear K S) (smul_mul_assoc c _ _)

instance instSMulCommClass : SMulCommClass K (OmegaQuotient K S) (OmegaQuotient K S) where
  smul_comm c a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact congrArg (mkLinear K S) (mul_smul_comm c _ _).symm

noncomputable instance instCommOmegaAlgebra : CommOmegaAlgebra K Ω (OmegaQuotient K S) where
  op {_} θ :=
    (submoduleQuotientMultilinearAux (omegaIdeal K S)
      ((mkLinear K S).compMultilinearMap (CommOmegaAlgebra.op (K := K) θ))
      (fun i x hx ↦ by
        simp only [LinearMap.compMultilinearMap_apply, mkLinear_eq_zero]
        exact op_mem_omegaIdeal θ i x hx)).1

/-- Canonical quotient morphism `CommOmegaAlgHom K Ω K[X; Ω] K[X; Ω | S]`. -/
noncomputable def mk : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) (OmegaQuotient K S) where
  toFun := mkLinear K S
  map_zero' := rfl
  map_add' := (mkLinear K S).map_add
  map_smul' := (mkLinear K S).map_smul
  map_mul' _ _ := rfl
  map_op' θ x := by
    symm
    exact (submoduleQuotientMultilinearAux (omegaIdeal K S)
      ((mkLinear K S).compMultilinearMap (CommOmegaAlgebra.op (K := K) θ))
      (fun i y hy ↦ by
        simp only [LinearMap.compMultilinearMap_apply, mkLinear_eq_zero]
        exact op_mem_omegaIdeal θ i y hy)).2 x

lemma mk_surjective : Function.Surjective (mk K S) :=
  Quotient.mk_surjective

@[simp]
lemma mk_eq_zero_iff {f : FreeCommOmegaAlgebra K X Ω} :
    mk K S f = 0 ↔ f ∈ omegaIdeal K S :=
  Submodule.Quotient.mk_eq_zero (omegaIdeal K S)

@[simp]
lemma mk_eq_iff {f g : FreeCommOmegaAlgebra K X Ω} :
    mk K S f = mk K S g ↔ f - g ∈ omegaIdeal K S :=
  Submodule.Quotient.eq (omegaIdeal K S)

/-- Every generator `s ∈ S` maps to zero in `OmegaQuotient K S`. -/
theorem mk_mem_eq_zero {s : FreeCommOmegaAlgebra K X Ω} (hs : s ∈ S) :
    mk K S s = 0 :=
  (mk_eq_zero_iff K S).mpr (mem_omegaIdeal_of_mem hs)

/-- Universal property of $K[X; \Omega \mid S]$: any `CommOmegaAlgHom` from $K[X; \Omega]$
vanishing on $S$ descends uniquely through `OmegaQuotient K S`. -/
noncomputable def lift {A : Type*}
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (φ : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A)
    (hS : ∀ s ∈ S, φ s = 0) :
    CommOmegaAlgHom K Ω (OmegaQuotient K S) A :=
  let φLin : FreeCommOmegaAlgebra K X Ω →ₗ[K] A :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := φ.map_smul }
  let L : OmegaQuotient K S →ₗ[K] A :=
    (omegaIdeal K S).liftQ φLin fun g hg ↦
      LinearMap.mem_ker.mpr (map_omegaIdeal_eq_zero φ hS hg)
  { toFun := L
    map_zero' := L.map_zero
    map_add' := L.map_add
    map_smul' := L.map_smul
    map_mul' := fun a b ↦ by
      induction a using Quotient.ind with
      | _ a =>
        induction b using Quotient.ind with
        | _ b =>
          change φ (a * b) = φ a * φ b
          exact φ.map_mul a b
    map_op' := fun θ xq ↦ by
      let x : Fin _ → FreeCommOmegaAlgebra K X Ω := fun i ↦ Quotient.out (xq i)
      have hx : (fun i ↦ mk K S (x i)) = xq := funext fun i ↦ Quotient.out_eq (xq i)
      rw [← hx, ← (mk K S).map_op]
      change φ (CommOmegaAlgebra.op (K := K) θ x) =
        CommOmegaAlgebra.op (K := K) θ (fun i ↦ φ (x i))
      exact φ.map_op θ x }

@[simp]
theorem lift_mk {A : Type*}
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (φ : CommOmegaAlgHom K Ω (FreeCommOmegaAlgebra K X Ω) A)
    (hS : ∀ s ∈ S, φ s = 0) (f : FreeCommOmegaAlgebra K X Ω) :
    lift K S φ hS (mk K S f) = φ f := by rfl

/-- Two `CommOmegaAlgHom`s out of `OmegaQuotient K S` agree if their precompositions with
`mk K S` agree. -/
@[ext]
theorem hom_ext {A : Type*}
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    {ψ₁ ψ₂ : CommOmegaAlgHom K Ω (OmegaQuotient K S) A}
    (h : ψ₁.comp (mk K S) = ψ₂.comp (mk K S)) : ψ₁ = ψ₂ := by
  ext q
  rcases mk_surjective K S q with ⟨f, rfl⟩
  exact DFunLike.congr_fun h f

/-- Universal property of $K[X; \Omega \mid S]$ from generators $X$: any map $f : X \to A$
whose lift vanishes on $S$ extends uniquely to `OmegaQuotient K S → A`. -/
noncomputable def freeLift {A : Type*}
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (f : X → A) (hS : ∀ s ∈ S, FreeCommOmegaAlgebra.lift K f s = 0) :
    CommOmegaAlgHom K Ω (OmegaQuotient K S) A :=
  lift K S (FreeCommOmegaAlgebra.lift K f) hS

@[simp]
theorem freeLift_mk_ofVar {A : Type*}
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (f : X → A) (hS : ∀ s ∈ S, FreeCommOmegaAlgebra.lift K f s = 0) (x : X) :
    freeLift K S f hS (mk K S (FreeCommOmegaAlgebra.ofVar x)) = f x := by
  rw [freeLift, lift_mk, FreeCommOmegaAlgebra.lift_ofVar]

/-- Uniqueness in the universal property of `OmegaQuotient K S` from generators `X`. -/
theorem freeLift_unique {A : Type*}
    [NonUnitalCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [CommOmegaAlgebra K Ω A]
    (f : X → A) (hS : ∀ s ∈ S, FreeCommOmegaAlgebra.lift K f s = 0)
    (ψ : CommOmegaAlgHom K Ω (OmegaQuotient K S) A)
    (h : ∀ x : X, ψ (mk K S (FreeCommOmegaAlgebra.ofVar x)) = f x) :
    ψ = freeLift K S f hS := by
  apply hom_ext
  apply FreeCommOmegaAlgebra.hom_ext
  intro x
  change ψ (mk K S (FreeCommOmegaAlgebra.ofVar x)) =
    freeLift K S f hS (mk K S (FreeCommOmegaAlgebra.ofVar x))
  rw [h, freeLift_mk_ofVar]

end OmegaQuotient

end OmegaIdealAndQuotient

end PaperLib.CommOmega
