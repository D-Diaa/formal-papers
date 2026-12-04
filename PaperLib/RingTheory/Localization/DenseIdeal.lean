module

public import PaperLib.RingTheory.Localization.RationalExtension

import Mathlib.RingTheory.Ideal.Operations

/-!
# Dense Ideals, Dense Homomorphisms, and the Utumi Quotient Relation

This module develops dense ideals of commutative rings and the module of dense homomorphisms
underlying Utumi's complete ring of quotients $Q(A)$:

1. **Dense ideals (`Ideal.IsDenseIdeal`)**: an ideal $I \le A$ is *dense* if its annihilator in
   $A$ is $\{0\}$ (`Ideal.isDenseIdeal_iff_annihilator_eq_bot`). Dense ideals contain $\top$, are
   upward closed, and are closed under finite intersections and ideal products. Principal ideals
   `Ideal.span {s}` are dense iff `s ∈ nonZeroDivisors A`
   (`Ideal.isDenseIdeal_span_singleton_iff`), and two $A$-linear maps `I →ₗ[A] A` agreeing on a
   dense subideal `K ≤ I` coincide (`Ideal.linearMap_eq_of_eq_on_dense`). Over a reduced ring,
   dense ideals coincide with essential ideals (`Ideal.isDenseIdeal_iff_eq_bot_of_inf_eq_bot`) and
   `I ⊔ Submodule.annihilator (I : Submodule A A)` is always dense
   (`Ideal.sup_annihilator_isDenseIdeal`). Pushforwards along essential extensions preserve density
   (`Ideal.IsDenseIdeal.map_of_isEssentialExt`), and `Ideal.span {(2, 2)}` in `ℤ × ℤ` provides a
   proper dense witness (`Ideal.span_two_two_prod_int_ne_top`,
   `Ideal.isDenseIdeal_span_two_two_prod_int`).
2. **Dense homomorphisms and the Utumi quotient relation (`CommRing.DenseHom`)**: pairs `(I, f)`
   with $I$ dense and $f : I \to_A A$, preimages `CommRing.densePreimage` preserving density
   (`CommRing.isDenseIdeal_densePreimage`), algebraic operations (`DenseHom.ofElem`,
   `DenseHom.neg`, `DenseHom.add`, `DenseHom.sub`, `DenseHom.mul`), and the equivalence relation
   `CommRing.denseHomRel` and `CommRing.denseHomSetoid` of agreement on intersections.

## Main declarations

- `Ideal.IsDenseIdeal`, `Ideal.isDenseIdeal_def`, `Ideal.isDenseIdeal_iff`,
  `Ideal.isDenseIdeal_iff_annihilator_eq_bot`, `Ideal.isDenseIdeal_top`,
  `Ideal.IsDenseIdeal.mono`, `Ideal.IsDenseIdeal.inf`, `Ideal.IsDenseIdeal.mul`,
  `Ideal.isDenseIdeal_span_singleton_iff`, `Ideal.linearMap_eq_of_eq_on_dense`,
  `Ideal.isDenseIdeal_iff_eq_bot_of_inf_eq_bot`, `Ideal.sup_annihilator_isDenseIdeal`,
  `Ideal.IsDenseIdeal.map_of_isEssentialExt`
- `Ideal.span_two_two_prod_int_ne_top`, `Ideal.isDenseIdeal_span_two_two_prod_int`,
  `Ideal.not_isDenseIdeal_span_one_zero_prod_int`
- `CommRing.DenseHom`, `CommRing.densePreimage`, `CommRing.mem_densePreimage_iff`,
  `CommRing.densePreimage_le`, `CommRing.isDenseIdeal_densePreimage`,
  `CommRing.DenseHom.ofElem`, `CommRing.DenseHom.neg`, `CommRing.DenseHom.add`,
  `CommRing.DenseHom.sub`, `CommRing.DenseHom.mul`,
  `CommRing.denseHomRel`, `CommRing.denseHomRel_def`, `CommRing.denseHomRel_iff`,
  `CommRing.denseHomRel_iff_exists_dense`, `CommRing.denseHomRel_refl`,
  `CommRing.denseHomRel_symm`, `CommRing.denseHomRel_trans`, `CommRing.denseHomSetoid`
-/

public section

/-! ### 1. Dense ideals of commutative rings -/

namespace Ideal

section DenseIdeals

variable {A : Type*} [CommRing A]

/-- An ideal $I \le A$ is *dense* if its annihilator in $A$ is $\{0\}$, i.e.,
$(\forall x \in I,\; a x = 0) \implies a = 0$. -/
@[expose] def IsDenseIdeal (I : Ideal A) : Prop :=
  ∀ a : A, (∀ x ∈ I, a * x = 0) → a = 0

/-- Definitional expansion of `Ideal.IsDenseIdeal`. -/
theorem isDenseIdeal_def (I : Ideal A) :
    IsDenseIdeal I = ∀ a : A, (∀ x ∈ I, a * x = 0) → a = 0 :=
  rfl

/-- Equivalence characterization of `Ideal.IsDenseIdeal`. -/
theorem isDenseIdeal_iff {I : Ideal A} :
    IsDenseIdeal I ↔ ∀ a : A, (∀ x ∈ I, a * x = 0) → a = 0 :=
  Iff.rfl

/-- An ideal $I \le A$ is dense if and only if its annihilator in $A$ is $\perp$. -/
theorem isDenseIdeal_iff_annihilator_eq_bot {I : Ideal A} :
    IsDenseIdeal I ↔ Submodule.annihilator (I : Submodule A A) = ⊥ := by
  rw [isDenseIdeal_iff, eq_bot_iff]
  constructor
  · intro h a ha
    rw [Submodule.mem_annihilator] at ha
    rw [Submodule.mem_bot]
    exact h a fun x hx ↦ by simpa [smul_eq_mul] using ha x hx
  · intro h a ha
    have ha_ann : a ∈ Submodule.annihilator (I : Submodule A A) := by
      rw [Submodule.mem_annihilator]
      intro x hx
      simpa [smul_eq_mul] using ha x hx
    exact Ideal.mem_bot.mp (h ha_ann)

/-- The improper ideal $\top \le A$ is dense. -/
theorem isDenseIdeal_top : IsDenseIdeal (⊤ : Ideal A) := fun a ha ↦ by
  simpa using ha 1 Submodule.mem_top

/-- Any ideal containing a dense ideal is dense. -/
theorem IsDenseIdeal.mono {I J : Ideal A} (hI : IsDenseIdeal I) (hIJ : I ≤ J) :
    IsDenseIdeal J :=
  fun a ha ↦ hI a fun x hx ↦ ha x (hIJ hx)

/-- The intersection of two dense ideals is dense. -/
theorem IsDenseIdeal.inf {I J : Ideal A} (hI : IsDenseIdeal I) (hJ : IsDenseIdeal J) :
    IsDenseIdeal (I ⊓ J) := by
  intro a ha
  apply hI a
  intro x hxI
  apply hJ (a * x)
  intro y hyJ
  have hxy : x * y ∈ I ⊓ J := ⟨I.mul_mem_right y hxI, J.mul_mem_left x hyJ⟩
  have h0 : a * (x * y) = 0 := ha (x * y) hxy
  rw [← mul_assoc] at h0
  exact h0

/-- The product of two dense ideals is dense. -/
theorem IsDenseIdeal.mul {I J : Ideal A} (hI : IsDenseIdeal I) (hJ : IsDenseIdeal J) :
    IsDenseIdeal (I * J) := by
  intro a ha
  apply hI a
  intro x hxI
  apply hJ (a * x)
  intro y hyJ
  have h0 : a * (x * y) = 0 := ha (x * y) (Ideal.mul_mem_mul hxI hyJ)
  rw [← mul_assoc] at h0
  exact h0

/-- A principal ideal $\langle s \rangle \le A$ is dense if and only if
$s \in \mathrm{nonZeroDivisors}\; A$. -/
theorem isDenseIdeal_span_singleton_iff {s : A} :
    IsDenseIdeal (Ideal.span {s}) ↔ s ∈ nonZeroDivisors A := by
  rw [isDenseIdeal_iff, mem_nonZeroDivisors_iff]
  constructor
  · intro h
    suffices hright : ∀ a : A, a * s = 0 → a = 0 by
      exact ⟨fun a ha ↦ hright a (by rwa [mul_comm]), hright⟩
    intro a has
    apply h a
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    calc a * (s * r) = (a * s) * r := by ring
      _ = 0 := by rw [has, zero_mul]
  · intro ⟨_, hright⟩ a ha
    exact hright a (ha s (Ideal.mem_span_singleton_self s))

/-- If two $A$-linear maps $f, g : I \to_A A$ agree on a dense subideal $K \le I$, then
$f = g$ everywhere on $I$. -/
theorem linearMap_eq_of_eq_on_dense {I K : Ideal A} (hK : IsDenseIdeal K) (hKI : K ≤ I)
    {f g : I →ₗ[A] A} (heq : ∀ x (hx : x ∈ K), f ⟨x, hKI hx⟩ = g ⟨x, hKI hx⟩) :
    f = g := by
  ext ⟨x, hxI⟩
  have hsub : f ⟨x, hxI⟩ - g ⟨x, hxI⟩ = 0 := by
    apply hK _
    intro k hkK
    have hmul1 : f ⟨x * k, I.mul_mem_right k hxI⟩ = k * f ⟨x, hxI⟩ := by
      have h1 : (⟨x * k, I.mul_mem_right k hxI⟩ : I) = k • ⟨x, hxI⟩ := by
        apply Subtype.ext; change x * k = k * x; ring
      rw [h1, map_smul, smul_eq_mul]
    have hmul2 : g ⟨x * k, I.mul_mem_right k hxI⟩ = k * g ⟨x, hxI⟩ := by
      have h1 : (⟨x * k, I.mul_mem_right k hxI⟩ : I) = k • ⟨x, hxI⟩ := by
        apply Subtype.ext; change x * k = k * x; ring
      rw [h1, map_smul, smul_eq_mul]
    have hmul3 :
        f ⟨x * k, hKI (K.mul_mem_left x hkK)⟩ = g ⟨x * k, hKI (K.mul_mem_left x hkK)⟩ :=
      heq (x * k) (K.mul_mem_left x hkK)
    calc (f ⟨x, hxI⟩ - g ⟨x, hxI⟩) * k
        = k * f ⟨x, hxI⟩ - k * g ⟨x, hxI⟩ := by ring
      _ = f ⟨x * k, I.mul_mem_right k hxI⟩ - g ⟨x * k, I.mul_mem_right k hxI⟩ := by
            rw [← hmul1, ← hmul2]
      _ = 0 := sub_eq_zero.mpr hmul3
  exact sub_eq_zero.mp hsub

/-- Over a reduced commutative ring, an ideal $I \le A$ is dense iff it is essential as an ideal
($I \sqcap J = \perp \implies J = \perp$). -/
theorem isDenseIdeal_iff_eq_bot_of_inf_eq_bot [IsReduced A] {I : Ideal A} :
    IsDenseIdeal I ↔ ∀ J : Ideal A, I ⊓ J = ⊥ → J = ⊥ := by
  constructor
  · intro hI J hIJ
    rw [eq_bot_iff]
    intro a haJ
    rw [Ideal.mem_bot]
    apply hI a
    intro x hxI
    have hmem : a * x ∈ I ⊓ J := ⟨I.mul_mem_left a hxI, J.mul_mem_right x haJ⟩
    rw [hIJ, Ideal.mem_bot] at hmem
    exact hmem
  · intro hess a ha
    have hIJ : I ⊓ Ideal.span {a} = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hzI, hzspan⟩
      rw [Ideal.mem_bot]
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hzspan
      have hmul : (a * r) * (a * r) = 0 := by
        have har_eq : a * (a * r) = 0 := ha (a * r) hzI
        calc (a * r) * (a * r) = r * (a * (a * r)) := by ring
          _ = 0 := by rw [har_eq, mul_zero]
      exact IsReduced.eq_zero (a * r) ⟨2, by simpa [sq] using hmul⟩
    have hspan := hess (Ideal.span {a}) hIJ
    rw [eq_bot_iff] at hspan
    exact Ideal.mem_bot.mp (hspan (Ideal.mem_span_singleton_self a))

/-- In a reduced commutative ring $A$, the ideal $I \sqcup \mathrm{Ann}_A(I)$ is always dense. -/
theorem sup_annihilator_isDenseIdeal [IsReduced A] (I : Ideal A) :
    IsDenseIdeal (I ⊔ Submodule.annihilator (I : Submodule A A)) := by
  intro a ha
  have hmem_ann : a ∈ Submodule.annihilator (I : Submodule A A) := by
    rw [Submodule.mem_annihilator]
    intro x hxI
    rw [smul_eq_mul]
    exact ha x (Ideal.mem_sup_left hxI)
  have hsq : a * a = 0 := ha a (Ideal.mem_sup_right hmem_ann)
  exact IsReduced.eq_zero a ⟨2, by simpa [sq] using hsq⟩

end DenseIdeals

section DenseIdealPushforward

/-- Pushforward of a dense ideal along an essential extension of commutative rings is dense. -/
theorem IsDenseIdeal.map_of_isEssentialExt {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (h : PaperLib.Algebra.IsEssentialExt A B) {I : Ideal A} (hI : IsDenseIdeal I) :
    IsDenseIdeal (Ideal.map (algebraMap A B) I) := by
  intro b hb
  by_contra hb0
  obtain ⟨c, a₀, ha₀0, hcb⟩ := h.exists_mul_mem b hb0
  apply ha₀0
  apply hI a₀
  intro x hxI
  apply h.injective
  rw [map_mul, map_zero, ← hcb]
  have hbx : b * algebraMap A B x = 0 := hb _ (Ideal.mem_map_of_mem (algebraMap A B) hxI)
  calc (c * b) * algebraMap A B x = c * (b * algebraMap A B x) := by ring
    _ = 0 := by rw [hbx, mul_zero]

end DenseIdealPushforward

section DenseIdealWitnesses

/-- The principal ideal generated by $(2, 2)$ in $\mathbb{Z} \times \mathbb{Z}$ is proper. -/
theorem span_two_two_prod_int_ne_top :
    Ideal.span ({((2, 2) : ℤ × ℤ)} : Set (ℤ × ℤ)) ≠ ⊤ := by
  intro htop
  have hmem : ((1, 1) : ℤ × ℤ) ∈ Ideal.span ({((2, 2) : ℤ × ℤ)} : Set (ℤ × ℤ)) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have h1 : 2 * r.1 = 1 := (congrArg Prod.fst hr).symm
  omega

/-- Concrete non-trivial witness: the proper principal ideal generated by $(2, 2)$ in
$\mathbb{Z} \times \mathbb{Z}$ is dense. -/
theorem isDenseIdeal_span_two_two_prod_int :
    IsDenseIdeal (Ideal.span ({((2, 2) : ℤ × ℤ)} : Set (ℤ × ℤ))) := by
  intro a ha
  have hmul : a * ((2, 2) : ℤ × ℤ) = (0, 0) := ha (2, 2) (Ideal.mem_span_singleton_self _)
  have h1 : a.1 * 2 = 0 := congrArg Prod.fst hmul
  have h2 : a.2 * 2 = 0 := congrArg Prod.snd hmul
  change a = (0, 0)
  exact Prod.ext (by omega) (by omega)

/-- The principal ideal generated by $(1, 0)$ in $\mathbb{Z} \times \mathbb{Z}$ is not dense. -/
theorem not_isDenseIdeal_span_one_zero_prod_int :
    ¬ IsDenseIdeal (Ideal.span ({((1, 0) : ℤ × ℤ)} : Set (ℤ × ℤ))) := by
  intro hd
  have h0 : ((0, 1) : ℤ × ℤ) = 0 := by
    apply hd (0, 1)
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    ext <;> simp
  exact absurd (congrArg Prod.snd h0) (by decide)

end DenseIdealWitnesses

end Ideal

/-! ### 2. Dense homomorphisms and equivalence relation for the Utumi quotient ring -/

namespace CommRing

section DenseHomBasic

variable (A : Type*) [CommRing A]

/-- A dense ideal $I \le A$ together with an $A$-module homomorphism $f : I \to_A A$. -/
structure DenseHom : Type _ where
  /-- The dense domain ideal $I \le A$. -/
  ideal : Ideal A
  /-- Proof that `ideal` is dense in $A$. -/
  isDense : Ideal.IsDenseIdeal ideal
  /-- The $A$-linear map $I \to_A A$. -/
  toLinearMap : ideal →ₗ[A] A

variable {A}

/-- Pullback of an ideal $J$ along a dense homomorphism $p : I \to_A A$. -/
@[expose] def densePreimage (p : DenseHom A) (J : Ideal A) : Ideal A where
  carrier := { x : A | ∃ hx : x ∈ p.ideal, p.toLinearMap ⟨x, hx⟩ ∈ J }
  add_mem' := by
    rintro x y ⟨hx, hfx⟩ ⟨hy, hfy⟩
    refine ⟨p.ideal.add_mem hx hy, ?_⟩
    have hsub : (⟨x + y, p.ideal.add_mem hx hy⟩ : p.ideal) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hsub, map_add]
    exact J.add_mem hfx hfy
  zero_mem' := ⟨p.ideal.zero_mem, by
    have hz : (⟨0, p.ideal.zero_mem⟩ : p.ideal) = 0 := rfl
    rw [hz, map_zero]
    exact J.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨hx, hfx⟩
    refine ⟨p.ideal.smul_mem c hx, ?_⟩
    have hsm : (⟨c • x, p.ideal.smul_mem c hx⟩ : p.ideal) = c • ⟨x, hx⟩ := rfl
    rw [hsm, map_smul, smul_eq_mul]
    exact J.mul_mem_left c hfx

@[simp]
theorem mem_densePreimage_iff (p : DenseHom A) (J : Ideal A) {x : A} :
    x ∈ densePreimage p J ↔ ∃ hx : x ∈ p.ideal, p.toLinearMap ⟨x, hx⟩ ∈ J :=
  Iff.rfl

/-- The preimage `densePreimage p J` is contained in the domain `p.ideal`. -/
theorem densePreimage_le (p : DenseHom A) (J : Ideal A) :
    densePreimage p J ≤ p.ideal := fun _ hx ↦ hx.1

/-- The dense preimage of a dense ideal along any dense homomorphism is dense. -/
theorem isDenseIdeal_densePreimage (p : DenseHom A) {J : Ideal A} (hJ : Ideal.IsDenseIdeal J) :
    Ideal.IsDenseIdeal (densePreimage p J) := by
  intro a ha
  apply p.isDense a
  intro x hxI
  apply hJ (a * x)
  intro y hyJ
  have hxy : x * y ∈ densePreimage p J := by
    refine ⟨p.ideal.mul_mem_right y hxI, ?_⟩
    have hmul : (⟨x * y, p.ideal.mul_mem_right y hxI⟩ : p.ideal) = y • ⟨x, hxI⟩ := by
      apply Subtype.ext; change x * y = y * x; ring
    rw [hmul, map_smul, smul_eq_mul]
    exact J.mul_mem_right _ hyJ
  have h0 : a * (x * y) = 0 := ha (x * y) hxy
  rw [← mul_assoc] at h0
  exact h0

/-- The dense homomorphism given by multiplication by $a \in A$ on $\top$. -/
@[expose] def DenseHom.ofElem (a : A) : DenseHom A where
  ideal := ⊤
  isDense := Ideal.isDenseIdeal_top
  toLinearMap :=
    { toFun := fun x ↦ a * x.1
      map_add' := fun x y ↦ mul_add a x.1 y.1
      map_smul' := fun c x ↦ by
        change a * (c * x.1) = c * (a * x.1); ring }

@[simp]
theorem DenseHom.ofElem_ideal (a : A) : (DenseHom.ofElem a).ideal = ⊤ := rfl

/-- Evaluation of `DenseHom.ofElem a` on any element of `⊤`. -/
theorem DenseHom.ofElem_toLinearMap_apply (a : A) (x : (DenseHom.ofElem a).ideal) :
    (DenseHom.ofElem a).toLinearMap x = a * x.1 := rfl

/-- Pointwise negation of a dense homomorphism. -/
@[expose] def DenseHom.neg (p : DenseHom A) : DenseHom A where
  ideal := p.ideal
  isDense := p.isDense
  toLinearMap := -p.toLinearMap

@[simp]
theorem DenseHom.neg_ideal (p : DenseHom A) : p.neg.ideal = p.ideal := rfl

/-- Evaluation of `DenseHom.neg p`. -/
theorem DenseHom.neg_toLinearMap_apply (p : DenseHom A) (x : p.neg.ideal) :
    p.neg.toLinearMap x = -p.toLinearMap x := rfl

/-- Pointwise addition of dense homomorphisms on $p.\mathrm{ideal} \sqcap q.\mathrm{ideal}$. -/
@[expose] def DenseHom.add (p q : DenseHom A) : DenseHom A where
  ideal := p.ideal ⊓ q.ideal
  isDense := p.isDense.inf q.isDense
  toLinearMap :=
    p.toLinearMap.comp (Submodule.inclusion inf_le_left) +
    q.toLinearMap.comp (Submodule.inclusion inf_le_right)

@[simp]
theorem DenseHom.add_ideal (p q : DenseHom A) : (p.add q).ideal = p.ideal ⊓ q.ideal := rfl

/-- Evaluation of `DenseHom.add p q`. -/
theorem DenseHom.add_toLinearMap_apply (p q : DenseHom A) (x : (p.add q).ideal) :
    (p.add q).toLinearMap x = p.toLinearMap ⟨x.1, x.2.1⟩ + q.toLinearMap ⟨x.1, x.2.2⟩ := rfl

/-- Pointwise subtraction of dense homomorphisms on $p.\mathrm{ideal} \sqcap q.\mathrm{ideal}$. -/
@[expose] def DenseHom.sub (p q : DenseHom A) : DenseHom A where
  ideal := p.ideal ⊓ q.ideal
  isDense := p.isDense.inf q.isDense
  toLinearMap :=
    p.toLinearMap.comp (Submodule.inclusion inf_le_left) -
    q.toLinearMap.comp (Submodule.inclusion inf_le_right)

@[simp]
theorem DenseHom.sub_ideal (p q : DenseHom A) : (p.sub q).ideal = p.ideal ⊓ q.ideal := rfl

/-- Evaluation of `DenseHom.sub p q`. -/
theorem DenseHom.sub_toLinearMap_apply (p q : DenseHom A) (x : (p.sub q).ideal) :
    (p.sub q).toLinearMap x = p.toLinearMap ⟨x.1, x.2.1⟩ - q.toLinearMap ⟨x.1, x.2.2⟩ := rfl

/-- Composition (multiplication) of two dense homomorphisms. -/
@[expose] def DenseHom.mul (p q : DenseHom A) : DenseHom A where
  ideal := densePreimage q p.ideal
  isDense := isDenseIdeal_densePreimage q p.isDense
  toLinearMap :=
    { toFun := fun x ↦ p.toLinearMap ⟨q.toLinearMap ⟨x.1, x.2.1⟩, x.2.2⟩
      map_add' := fun x y ↦ by
        have hxy : (⟨(x + y).1, (x + y).2.1⟩ : q.ideal) = ⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩ := rfl
        have hlin : q.toLinearMap ⟨(x + y).1, (x + y).2.1⟩ =
            q.toLinearMap ⟨x.1, x.2.1⟩ + q.toLinearMap ⟨y.1, y.2.1⟩ := by
          rw [hxy, map_add]
        have hsub : (⟨q.toLinearMap ⟨(x + y).1, (x + y).2.1⟩, (x + y).2.2⟩ : p.ideal) =
            ⟨q.toLinearMap ⟨x.1, x.2.1⟩, x.2.2⟩ + ⟨q.toLinearMap ⟨y.1, y.2.1⟩, y.2.2⟩ := by
          apply Subtype.ext; exact hlin
        rw [hsub, map_add]
      map_smul' := fun c x ↦ by
        have hsm1 : (⟨(c • x).1, (c • x).2.1⟩ : q.ideal) = c • ⟨x.1, x.2.1⟩ := rfl
        have hlin : q.toLinearMap ⟨(c • x).1, (c • x).2.1⟩ = c • q.toLinearMap ⟨x.1, x.2.1⟩ := by
          rw [hsm1, map_smul]
        have hsub : (⟨q.toLinearMap ⟨(c • x).1, (c • x).2.1⟩, (c • x).2.2⟩ : p.ideal) =
            c • ⟨q.toLinearMap ⟨x.1, x.2.1⟩, x.2.2⟩ := by
          apply Subtype.ext; exact hlin
        rw [hsub, map_smul]; rfl }

@[simp]
theorem DenseHom.mul_ideal (p q : DenseHom A) :
    (p.mul q).ideal = densePreimage q p.ideal := rfl

/-- Evaluation of `DenseHom.mul p q`. -/
theorem DenseHom.mul_toLinearMap_apply (p q : DenseHom A) (x : (p.mul q).ideal) :
    (p.mul q).toLinearMap x = p.toLinearMap ⟨q.toLinearMap ⟨x.1, x.2.1⟩, x.2.2⟩ := rfl

/-- Two dense homomorphisms are equivalent iff they agree on
$p.\mathrm{ideal} \sqcap q.\mathrm{ideal}$. -/
@[expose] def denseHomRel (p q : DenseHom A) : Prop :=
  ∀ x (hx₁ : x ∈ p.ideal) (hx₂ : x ∈ q.ideal), p.toLinearMap ⟨x, hx₁⟩ = q.toLinearMap ⟨x, hx₂⟩

/-- Definitional expansion of `CommRing.denseHomRel`. -/
theorem denseHomRel_def (p q : DenseHom A) :
    denseHomRel p q =
      ∀ x (hx₁ : x ∈ p.ideal) (hx₂ : x ∈ q.ideal),
        p.toLinearMap ⟨x, hx₁⟩ = q.toLinearMap ⟨x, hx₂⟩ :=
  rfl

/-- Equivalence characterization of `CommRing.denseHomRel`. -/
theorem denseHomRel_iff (p q : DenseHom A) :
    denseHomRel p q ↔
      ∀ x (hx₁ : x ∈ p.ideal) (hx₂ : x ∈ q.ideal),
        p.toLinearMap ⟨x, hx₁⟩ = q.toLinearMap ⟨x, hx₂⟩ :=
  Iff.rfl

/-- Two dense homomorphisms are equivalent iff they agree on some common dense subideal. -/
theorem denseHomRel_iff_exists_dense (p q : DenseHom A) :
    denseHomRel p q ↔
      ∃ K : Ideal A, Ideal.IsDenseIdeal K ∧ ∃ hK₁ : K ≤ p.ideal, ∃ hK₂ : K ≤ q.ideal,
        ∀ x (hxK : x ∈ K), p.toLinearMap ⟨x, hK₁ hxK⟩ = q.toLinearMap ⟨x, hK₂ hxK⟩ := by
  constructor
  · intro h
    exact ⟨p.ideal ⊓ q.ideal, p.isDense.inf q.isDense, inf_le_left, inf_le_right,
      fun x hx ↦ h x hx.1 hx.2⟩
  · rintro ⟨K, hK, hK₁, hK₂, heq⟩ x hx₁ hx₂
    let I := p.ideal ⊓ q.ideal
    let f₁ : I →ₗ[A] A := p.toLinearMap.comp (Submodule.inclusion inf_le_left)
    let f₂ : I →ₗ[A] A := q.toLinearMap.comp (Submodule.inclusion inf_le_right)
    have hKI : K ≤ I := le_inf hK₁ hK₂
    have hfeq : f₁ = f₂ := Ideal.linearMap_eq_of_eq_on_dense hK hKI fun y hy ↦ heq y hy
    exact LinearMap.congr_fun hfeq ⟨x, hx₁, hx₂⟩

/-- Reflexivity of `CommRing.denseHomRel`. -/
theorem denseHomRel_refl (p : DenseHom A) : denseHomRel p p :=
  fun _ _ _ ↦ rfl

/-- Symmetry of `CommRing.denseHomRel`. -/
theorem denseHomRel_symm {p q : DenseHom A} (h : denseHomRel p q) : denseHomRel q p :=
  fun x hx₁ hx₂ ↦ (h x hx₂ hx₁).symm

/-- Transitivity of `CommRing.denseHomRel`. -/
theorem denseHomRel_trans {p q r : DenseHom A}
    (hpq : denseHomRel p q) (hqr : denseHomRel q r) : denseHomRel p r :=
  (denseHomRel_iff_exists_dense p r).mpr
    ⟨p.ideal ⊓ q.ideal ⊓ r.ideal, (p.isDense.inf q.isDense).inf r.isDense,
      inf_le_left.trans inf_le_left, inf_le_right,
      fun y hy ↦ (hpq y hy.1.1 hy.1.2).trans (hqr y hy.1.2 hy.2)⟩

variable (A) in
/-- Equivalence relation setoid on `DenseHom A` for a commutative ring $A$. -/
@[expose] def denseHomSetoid : Setoid (DenseHom A) where
  r := denseHomRel
  iseqv := ⟨denseHomRel_refl, denseHomRel_symm, denseHomRel_trans⟩

end DenseHomBasic

end CommRing
