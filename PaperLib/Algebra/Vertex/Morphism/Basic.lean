module

public import TauCeti.Algebra.Vertex.Axioms

/-!
# Morphisms, Equivalences, and Linear Transport of Formal Vertex Algebras

This module develops the morphism, equivalence, locality-intertwining, and linear-transport theory
of formal vertex algebras (`TauCeti.FormalVertexAxioms`) over an arbitrary commutative ring $R$:

- **Mode-level constructor and locality intertwining**:
  `PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff` constructs a vertex operator directly from its
  normalized modes $n \mapsto g_n$, and
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.of_surjective` /
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.of_injective` transport mutual locality
  along surjective and injective $R$-linear intertwiners.
- **Linear-map constructors**: `PaperLib.Algebra.Vertex.FormalVertexAxioms.ofInjectiveLinearMap`
  and `PaperLib.Algebra.Vertex.FormalVertexAxioms.ofSurjectiveLinearMap` construct formal vertex
  algebra structures on injective subspaces and surjective quotients from mode-intertwining linear
  maps.
- **Homomorphisms, equivalences, and linear transport**: `PaperLib.Algebra.Vertex.FormalVertexHom`
  and `PaperLib.Algebra.Vertex.FormalVertexEquiv` bundle $R$-linear maps and equivalences
  preserving the vacuum vector $\lvert 0 \rangle$ and all modes $a_{(n)} b$ ($n \in \mathbb{Z}$),
  automatically intertwining the translation operator $T$ via $T a = a_{(-2)} \lvert 0 \rangle$,
  with transport along any $e : V \simeq_R W$ (`PaperLib.Algebra.Vertex.FormalVertexAxioms.congr`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.congrEquiv`).

## Main declarations

- `PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff`,
  `PaperLib.Algebra.Vertex.VertexOperator.ncoeff_ofNcoeff`,
  `PaperLib.Algebra.Vertex.VertexOperator.map_localitySum_apply`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.of_surjective`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.of_injective`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.ofInjectiveLinearMap`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.ofSurjectiveLinearMap`.
- `PaperLib.Algebra.Vertex.FormalVertexHom`, `PaperLib.Algebra.Vertex.FormalVertexHom.id`,
  `PaperLib.Algebra.Vertex.FormalVertexHom.comp`, `PaperLib.Algebra.Vertex.FormalVertexEquiv`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.refl`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.symm`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.trans`,
  `PaperLib.Algebra.Vertex.FormalVertexEquiv.ofBijective`.
- `PaperLib.Algebra.Vertex.FormalVertexAxioms.congr`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.congrEquiv`,
  `PaperLib.Algebra.Vertex.FormalVertexAxioms.eq_congr`.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset TauCeti VertexOperator

namespace PaperLib.Algebra.Vertex

/-! ### Normalized-mode constructor and locality intertwining helpers -/

section Intertwining

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Construct a vertex operator on `W` from its normalized modes $n \mapsto g_n$ whenever every
vector is annihilated by sufficiently large modes. -/
def VertexOperator.ofNcoeff (g : ℤ → Module.End R W)
    (hg : ∀ w : W, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → g n w = 0) : VertexOperator R W :=
  VertexOperator.of_coeff (fun k ↦ g (-k - 1)) fun w ↦ by
    obtain ⟨N, hN⟩ := hg w
    refine ⟨-(N : ℤ), fun k hk ↦ ?_⟩
    by_contra! hlt
    exact hk (hN _ (by omega))

/-- The $n$-th normalized mode of `PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff g hg` is
`g n`. -/
@[simp, grind =] theorem VertexOperator.ncoeff_ofNcoeff (g : ℤ → Module.End R W)
    (hg : ∀ w : W, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → g n w = 0) (n : ℤ) :
    (VertexOperator.ofNcoeff g hg)[[n]] = g n := by
  simp [VertexOperator.ofNcoeff]

/-- Any $R$-linear map intertwining the normalized modes of two pairs of vertex operators
intertwines their order-$N$ locality sums. -/
theorem VertexOperator.map_localitySum_apply (f : V →ₗ[R] W)
    {A₁ A₂ : VertexOperator R V} {B₁ B₂ : VertexOperator R W}
    (h₁ : ∀ (n : ℤ) (v : V), f ((A₁[[n]]) v) = (B₁[[n]]) (f v))
    (h₂ : ∀ (n : ℤ) (v : V), f ((A₂[[n]]) v) = (B₂[[n]]) (f v))
    (N : ℕ) (m n : ℤ) (v : V) :
    f ((∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A₁[[m + ij.1]] * A₂[[n + ij.2]] - A₂[[n + ij.2]] * A₁[[m + ij.1]])) v) =
      (∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (B₁[[m + ij.1]] * B₂[[n + ij.2]] - B₂[[n + ij.2]] * B₁[[m + ij.1]])) (f v) := by
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_nsmul, map_zsmul,
    LinearMap.sub_apply, map_sub, mul_apply_eq_comp, h₁, h₂]

/-- Mutual locality of order $N$ descends along a surjective $R$-linear intertwiner. -/
theorem VertexOperator.IsLocalOfOrder.of_surjective {f : V →ₗ[R] W} (hf : Function.Surjective f)
    {A₁ A₂ : VertexOperator R V} {B₁ B₂ : VertexOperator R W}
    (h₁ : ∀ (n : ℤ) (v : V), f ((A₁[[n]]) v) = (B₁[[n]]) (f v))
    (h₂ : ∀ (n : ℤ) (v : V), f ((A₂[[n]]) v) = (B₂[[n]]) (f v))
    {N : ℕ} (hloc : A₁.IsLocalOfOrder A₂ N) : B₁.IsLocalOfOrder B₂ N := by
  rw [isLocalOfOrder_iff]
  intro m n
  ext w
  obtain ⟨v, rfl⟩ := hf w
  rw [← VertexOperator.map_localitySum_apply f h₁ h₂ N m n v, isLocalOfOrder_iff.mp hloc m n,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Mutual locality of order $N$ restricts along an injective $R$-linear intertwiner. -/
theorem VertexOperator.IsLocalOfOrder.of_injective {i : W →ₗ[R] V} (hi : Function.Injective i)
    {A₁ A₂ : VertexOperator R V} {B₁ B₂ : VertexOperator R W}
    (h₁ : ∀ (n : ℤ) (w : W), i ((B₁[[n]]) w) = (A₁[[n]]) (i w))
    (h₂ : ∀ (n : ℤ) (w : W), i ((B₂[[n]]) w) = (A₂[[n]]) (i w))
    {N : ℕ} (hloc : A₁.IsLocalOfOrder A₂ N) : B₁.IsLocalOfOrder B₂ N := by
  rw [isLocalOfOrder_iff]
  intro m n
  ext w
  apply hi
  rw [VertexOperator.map_localitySum_apply i h₁ h₂ N m n w, isLocalOfOrder_iff.mp hloc m n,
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Intertwining

/-! ### Linear-map constructors for formal vertex algebras -/

section Constructors

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Construct a formal vertex algebra structure on `W` by pulling back `A` along an injective
$R$-linear map $i : W \to_R V$ that intertwines the vacuum vector, translation operator, and all
normalized field modes. -/
def FormalVertexAxioms.ofInjectiveLinearMap (A : FormalVertexAxioms R V)
    (i : W →ₗ[R] V) (hi : Function.Injective i)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : i vacW = A.vacuum)
    (htrans : ∀ w : W, i (transW w) = A.translation (i w))
    (hncoeff : ∀ (a b : W) (n : ℤ), i (((fieldW a)[[n]]) b) = ((A.field (i a))[[n]]) (i b)) :
    FormalVertexAxioms R W where
  field := fieldW
  vacuum := vacW
  translation := transW
  translation_vacuum := hi (by rw [htrans, hvac, A.translation_vacuum, map_zero])
  ncoeff_field_vacuum n := LinearMap.ext fun w ↦ hi <| by
    rw [hncoeff, hvac, A.ncoeff_field_vacuum]
    split_ifs <;> simp
  ncoeff_field_apply_vacuum_of_nonneg a n hn := hi <| by
    rw [hncoeff, hvac, A.ncoeff_field_apply_vacuum_of_nonneg (i a) n hn, map_zero]
  ncoeff_neg_one_field_apply_vacuum a := hi <| by
    rw [hncoeff, hvac, A.ncoeff_neg_one_field_apply_vacuum]
  field_translation a := ext_ncoeff fun n ↦ LinearMap.ext fun b ↦ hi <| by
    rw [hncoeff, htrans, A.ncoeff_field_translation, ncoeff_derivative, LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul, hncoeff]
  lie_translation_ncoeff a n := LinearMap.ext fun b ↦ hi <| by
    have hlie := LinearMap.congr_fun (A.lie_translation_ncoeff (i a) n) (i b)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      ncoeff_derivative, LinearMap.smul_apply] at hlie ⊢
    rw [map_sub, htrans, hncoeff, hncoeff, htrans, hlie, map_zsmul, hncoeff]
  exists_isLocalOfOrder a b := by
    obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder (i a) (i b)
    exact ⟨N, VertexOperator.IsLocalOfOrder.of_injective hi (fun n w ↦ hncoeff a w n)
      (fun n w ↦ hncoeff b w n) hN⟩

/-- The state-field map of `ofInjectiveLinearMap` is the prescribed `fieldW`. -/
@[simp, grind =] theorem FormalVertexAxioms.ofInjectiveLinearMap_field (A : FormalVertexAxioms R V)
    (i : W →ₗ[R] V) (hi : Function.Injective i)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : i vacW = A.vacuum)
    (htrans : ∀ w : W, i (transW w) = A.translation (i w))
    (hncoeff : ∀ (a b : W) (n : ℤ), i (((fieldW a)[[n]]) b) = ((A.field (i a))[[n]]) (i b)) :
    (FormalVertexAxioms.ofInjectiveLinearMap A i hi fieldW vacW transW
      hvac htrans hncoeff).field = fieldW := by rfl

/-- The vacuum vector of `ofInjectiveLinearMap` is the prescribed `vacW`. -/
@[simp, grind =] theorem FormalVertexAxioms.ofInjectiveLinearMap_vacuum
    (A : FormalVertexAxioms R V) (i : W →ₗ[R] V) (hi : Function.Injective i)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : i vacW = A.vacuum)
    (htrans : ∀ w : W, i (transW w) = A.translation (i w))
    (hncoeff : ∀ (a b : W) (n : ℤ), i (((fieldW a)[[n]]) b) = ((A.field (i a))[[n]]) (i b)) :
    (FormalVertexAxioms.ofInjectiveLinearMap A i hi fieldW vacW transW
      hvac htrans hncoeff).vacuum = vacW := by rfl

/-- The translation operator of `ofInjectiveLinearMap` is the prescribed `transW`. -/
@[simp, grind =] theorem FormalVertexAxioms.ofInjectiveLinearMap_translation
    (A : FormalVertexAxioms R V) (i : W →ₗ[R] V) (hi : Function.Injective i)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : i vacW = A.vacuum)
    (htrans : ∀ w : W, i (transW w) = A.translation (i w))
    (hncoeff : ∀ (a b : W) (n : ℤ), i (((fieldW a)[[n]]) b) = ((A.field (i a))[[n]]) (i b)) :
    (FormalVertexAxioms.ofInjectiveLinearMap A i hi fieldW vacW transW
      hvac htrans hncoeff).translation = transW := by rfl

/-- Construct a formal vertex algebra structure on `W` by descending `A` along a surjective
$R$-linear map $q : V \to_R W$ that intertwines the vacuum vector, translation operator, and all
normalized field modes. -/
def FormalVertexAxioms.ofSurjectiveLinearMap (A : FormalVertexAxioms R V)
    (q : V →ₗ[R] W) (hq : Function.Surjective q)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : vacW = q A.vacuum)
    (htrans : ∀ v : V, transW (q v) = q (A.translation v))
    (hncoeff : ∀ (a b : V) (n : ℤ), ((fieldW (q a))[[n]]) (q b) = q (((A.field a)[[n]]) b)) :
    FormalVertexAxioms R W where
  field := fieldW
  vacuum := vacW
  translation := transW
  translation_vacuum := by rw [hvac, htrans, A.translation_vacuum, map_zero]
  ncoeff_field_vacuum n := LinearMap.ext fun w ↦ by
    obtain ⟨v, rfl⟩ := hq w
    rw [hvac, hncoeff, A.ncoeff_field_vacuum]
    split_ifs <;> simp
  ncoeff_field_apply_vacuum_of_nonneg x n hn := by
    obtain ⟨a, rfl⟩ := hq x
    rw [hvac, hncoeff, A.ncoeff_field_apply_vacuum_of_nonneg a n hn, map_zero]
  ncoeff_neg_one_field_apply_vacuum x := by
    obtain ⟨a, rfl⟩ := hq x
    rw [hvac, hncoeff, A.ncoeff_neg_one_field_apply_vacuum]
  field_translation x := by
    obtain ⟨a, rfl⟩ := hq x
    refine ext_ncoeff fun n ↦ LinearMap.ext fun y ↦ ?_
    obtain ⟨b, rfl⟩ := hq y
    rw [htrans, hncoeff, A.ncoeff_field_translation, ncoeff_derivative, LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul, hncoeff]
  lie_translation_ncoeff x n := by
    obtain ⟨a, rfl⟩ := hq x
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨b, rfl⟩ := hq y
    have hlie := LinearMap.congr_fun (A.lie_translation_ncoeff a n) b
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      ncoeff_derivative, LinearMap.smul_apply] at hlie ⊢
    rw [hncoeff, htrans, htrans, hncoeff, ← map_sub, hlie, map_zsmul, hncoeff]
  exists_isLocalOfOrder x y := by
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a b
    exact ⟨N, VertexOperator.IsLocalOfOrder.of_surjective hq (fun n v ↦ (hncoeff a v n).symm)
      (fun n v ↦ (hncoeff b v n).symm) hN⟩

/-- The state-field map of `ofSurjectiveLinearMap` is the prescribed `fieldW`. -/
@[simp, grind =] theorem FormalVertexAxioms.ofSurjectiveLinearMap_field
    (A : FormalVertexAxioms R V) (q : V →ₗ[R] W) (hq : Function.Surjective q)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : vacW = q A.vacuum)
    (htrans : ∀ v : V, transW (q v) = q (A.translation v))
    (hncoeff : ∀ (a b : V) (n : ℤ), ((fieldW (q a))[[n]]) (q b) = q (((A.field a)[[n]]) b)) :
    (FormalVertexAxioms.ofSurjectiveLinearMap A q hq fieldW vacW transW
      hvac htrans hncoeff).field = fieldW := by rfl

/-- The vacuum vector of `ofSurjectiveLinearMap` is the prescribed `vacW`. -/
@[simp, grind =] theorem FormalVertexAxioms.ofSurjectiveLinearMap_vacuum
    (A : FormalVertexAxioms R V) (q : V →ₗ[R] W) (hq : Function.Surjective q)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : vacW = q A.vacuum)
    (htrans : ∀ v : V, transW (q v) = q (A.translation v))
    (hncoeff : ∀ (a b : V) (n : ℤ), ((fieldW (q a))[[n]]) (q b) = q (((A.field a)[[n]]) b)) :
    (FormalVertexAxioms.ofSurjectiveLinearMap A q hq fieldW vacW transW
      hvac htrans hncoeff).vacuum = vacW := by rfl

/-- The translation operator of `ofSurjectiveLinearMap` is the prescribed `transW`. -/
@[simp, grind =] theorem FormalVertexAxioms.ofSurjectiveLinearMap_translation
    (A : FormalVertexAxioms R V) (q : V →ₗ[R] W) (hq : Function.Surjective q)
    (fieldW : W →ₗ[R] VertexOperator R W) (vacW : W) (transW : Module.End R W)
    (hvac : vacW = q A.vacuum)
    (htrans : ∀ v : V, transW (q v) = q (A.translation v))
    (hncoeff : ∀ (a b : V) (n : ℤ), ((fieldW (q a))[[n]]) (q b) = q (((A.field a)[[n]]) b)) :
    (FormalVertexAxioms.ofSurjectiveLinearMap A q hq fieldW vacW transW
      hvac htrans hncoeff).translation = transW := by rfl

end Constructors

/-! ### Homomorphisms of formal vertex algebras -/

/-- An $R$-linear homomorphism between formal vertex algebras $A$ on $V$ and $B$ on $W$, preserving
the vacuum vector and all normalized field modes $a_{(n)} b$ ($n \in \mathbb{Z}$). Preservation of
the translation operator is automatic from $T a = a_{(-2)} \lvert 0 \rangle$. -/
structure FormalVertexHom {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (A : FormalVertexAxioms R V)
    (B : FormalVertexAxioms R W) extends V →ₗ[R] W where
  /-- A formal vertex algebra homomorphism maps the source vacuum to the target vacuum. -/
  map_vacuum' : toLinearMap A.vacuum = B.vacuum
  /-- A formal vertex algebra homomorphism intertwines all normalized field modes $a_{(n)} b$. -/
  map_ncoeff' : ∀ (a b : V) (n : ℤ),
    toLinearMap (((A.field a)[[n]]) b) = ((B.field (toLinearMap a))[[n]]) (toLinearMap b)

namespace FormalVertexHom

section Basic

variable {R V W U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W} {C : FormalVertexAxioms R U}

/-- Coercion of a `PaperLib.Algebra.Vertex.FormalVertexHom` to a function on underlying state
spaces. -/
instance instFunLike : FunLike (FormalVertexHom A B) V W where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `R`-linearity class instance for `PaperLib.Algebra.Vertex.FormalVertexHom`. -/
instance instLinearMapClass : LinearMapClass (FormalVertexHom A B) R V W where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercing `f.toLinearMap` to a function agrees with coercing `f`. -/
@[simp, grind =] theorem coe_toLinearMap (f : FormalVertexHom A B) : ⇑f.toLinearMap = f := by rfl

/-- The underlying linear map `f.toLinearMap` equals the coercion `(f : V →ₗ[R] W)`. -/
theorem toLinearMap_eq_coe (f : FormalVertexHom A B) : f.toLinearMap = (f : V →ₗ[R] W) := by rfl

/-- Coercing a `PaperLib.Algebra.Vertex.FormalVertexHom` built from a linear map returns that
linear map. -/
@[simp, grind =] theorem coe_mk (f : V →ₗ[R] W) (hvac : f A.vacuum = B.vacuum)
    (hnc : ∀ (a b : V) (n : ℤ), f (((A.field a)[[n]]) b) = ((B.field (f a))[[n]]) (f b)) :
    ⇑(⟨f, hvac, hnc⟩ : FormalVertexHom A B) = f := by rfl

/-- Two formal vertex algebra homomorphisms with the same underlying linear map are equal. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : FormalVertexHom A B → V →ₗ[R] W) :=
  fun _ _ h ↦ DFunLike.ext _ _ (LinearMap.congr_fun h)

/-- Extensionality for `PaperLib.Algebra.Vertex.FormalVertexHom`: homomorphisms agreeing
pointwise are equal. -/
@[ext] theorem ext {f g : FormalVertexHom A B} (h : ∀ a : V, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- A formal vertex algebra homomorphism maps the vacuum vector of $A$ to that of $B$. -/
@[simp, grind =] theorem map_vacuum (f : FormalVertexHom A B) : f A.vacuum = B.vacuum :=
  f.map_vacuum'

/-- A formal vertex algebra homomorphism intertwines all normalized field modes $a_{(n)} b$. -/
@[simp, grind =] theorem map_ncoeff (f : FormalVertexHom A B) (a b : V) (n : ℤ) :
    f (((A.field a)[[n]]) b) = ((B.field (f a))[[n]]) (f b) :=
  f.map_ncoeff' a b n

/-- Every homomorphism of formal vertex algebras automatically intertwines the translation
operators $T_V$ and $T_W$, since $T a = a_{(-2)} \lvert 0 \rangle$. -/
@[simp, grind =] theorem map_translation (f : FormalVertexHom A B) (a : V) :
    f (A.translation a) = B.translation (f a) := by
  rw [A.translation_apply, B.translation_apply, f.map_ncoeff, f.map_vacuum]

/-- Linear-map composition form of mode intertwining for a formal vertex algebra homomorphism. -/
theorem toLinearMap_comp_ncoeff (f : FormalVertexHom A B) (a : V) (n : ℤ) :
    f.toLinearMap ∘ₗ (A.field a)[[n]] = (B.field (f a))[[n]] ∘ₗ f.toLinearMap := by
  ext b
  exact f.map_ncoeff a b n

variable (A) in
/-- The identity homomorphism on a formal vertex algebra $A$. -/
def id : FormalVertexHom A A where
  toLinearMap := LinearMap.id
  map_vacuum' := rfl
  map_ncoeff' _ _ _ := rfl

/-- The underlying linear map of `FormalVertexHom.id A` is `LinearMap.id`. -/
lemma id_def (A : FormalVertexAxioms R V) :
    (FormalVertexHom.id A).toLinearMap = LinearMap.id := by rfl

/-- Evaluating `FormalVertexHom.id A` on $a \in V$ returns $a$. -/
@[simp, grind =] theorem id_apply (a : V) : FormalVertexHom.id A a = a := by rfl

/-- Composition of formal vertex algebra homomorphisms. -/
def comp (g : FormalVertexHom B C) (f : FormalVertexHom A B) : FormalVertexHom A C where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_vacuum' := by simp
  map_ncoeff' a b n := by simp

/-- The underlying linear map of `g.comp f` is `g.toLinearMap ∘ₗ f.toLinearMap`. -/
lemma comp_def (g : FormalVertexHom B C) (f : FormalVertexHom A B) :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := by rfl

/-- Evaluating `g.comp f` at $a \in V$ yields `g (f a)`. -/
@[simp, grind =] theorem comp_apply (g : FormalVertexHom B C) (f : FormalVertexHom A B) (a : V) :
    g.comp f a = g (f a) := by rfl

/-- Right identity law for composition of formal vertex algebra homomorphisms. -/
@[simp] theorem comp_id (f : FormalVertexHom A B) : f.comp (FormalVertexHom.id A) = f := by
  ext a; rfl

/-- Left identity law for composition of formal vertex algebra homomorphisms. -/
@[simp] theorem id_comp (f : FormalVertexHom A B) : (FormalVertexHom.id B).comp f = f := by
  ext a; rfl

/-- Composition of formal vertex algebra homomorphisms is associative. -/
theorem comp_assoc {D_alg : Type*} [AddCommGroup D_alg] [Module R D_alg]
    {D : FormalVertexAxioms R D_alg} (h : FormalVertexHom C D) (g : FormalVertexHom B C)
    (f : FormalVertexHom A B) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext a; rfl

end Basic

end FormalVertexHom

/-! ### Equivalences of formal vertex algebras -/

/-- An $R$-linear isomorphism between formal vertex algebras $A$ on $V$ and $B$ on $W$, preserving
the vacuum vector and all normalized field modes $a_{(n)} b$ ($n \in \mathbb{Z}$). -/
structure FormalVertexEquiv {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (A : FormalVertexAxioms R V)
    (B : FormalVertexAxioms R W) extends V ≃ₗ[R] W where
  /-- A formal vertex algebra equivalence maps the source vacuum to the target vacuum. -/
  map_vacuum' : toLinearEquiv A.vacuum = B.vacuum
  /-- A formal vertex algebra equivalence intertwines all normalized field modes $a_{(n)} b$. -/
  map_ncoeff' : ∀ (a b : V) (n : ℤ),
    toLinearEquiv (((A.field a)[[n]]) b) = ((B.field (toLinearEquiv a))[[n]]) (toLinearEquiv b)

namespace FormalVertexEquiv

section Basic

variable {R V W U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W} {C : FormalVertexAxioms R U}

/-- `EquivLike` instance for `PaperLib.Algebra.Vertex.FormalVertexEquiv`. -/
instance instEquivLike : EquivLike (FormalVertexEquiv A B) V W where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h

/-- `R`-linear equivalence class instance for `PaperLib.Algebra.Vertex.FormalVertexEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (FormalVertexEquiv A B) R V W where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- Coercing `e.toLinearEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toLinearEquiv (e : FormalVertexEquiv A B) :
    ⇑e.toLinearEquiv = e := by rfl

/-- Coercing a `PaperLib.Algebra.Vertex.FormalVertexEquiv` built from a linear equivalence returns
that map. -/
@[simp, grind =] theorem coe_mk (e : V ≃ₗ[R] W) (hvac : e A.vacuum = B.vacuum)
    (hnc : ∀ (a b : V) (n : ℤ), e (((A.field a)[[n]]) b) = ((B.field (e a))[[n]]) (e b)) :
    ⇑(⟨e, hvac, hnc⟩ : FormalVertexEquiv A B) = e := by rfl

/-- Two formal vertex algebra equivalences with the same underlying linear equivalence are equal. -/
theorem toLinearEquiv_injective :
    Function.Injective (toLinearEquiv : FormalVertexEquiv A B → V ≃ₗ[R] W) :=
  fun _ _ h ↦ DFunLike.ext _ _ (LinearEquiv.congr_fun h)

/-- Extensionality for `PaperLib.Algebra.Vertex.FormalVertexEquiv`: equivalences agreeing
pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : FormalVertexEquiv A B} (h : ∀ a : V, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- View a formal vertex algebra equivalence as a `PaperLib.Algebra.Vertex.FormalVertexHom`. -/
def toFormalVertexHom (e : FormalVertexEquiv A B) : FormalVertexHom A B where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_vacuum' := e.map_vacuum'
  map_ncoeff' := e.map_ncoeff'

/-- The underlying linear map of `e.toFormalVertexHom` is `e.toLinearEquiv.toLinearMap`. -/
lemma toFormalVertexHom_def (e : FormalVertexEquiv A B) :
    e.toFormalVertexHom.toLinearMap = e.toLinearEquiv.toLinearMap := by rfl

/-- Coercing `e.toFormalVertexHom` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toFormalVertexHom (e : FormalVertexEquiv A B) :
    ⇑e.toFormalVertexHom = e := by rfl

/-- Converting a `PaperLib.Algebra.Vertex.FormalVertexEquiv` to
`PaperLib.Algebra.Vertex.FormalVertexHom` is injective. -/
theorem toFormalVertexHom_injective :
    Function.Injective (toFormalVertexHom : FormalVertexEquiv A B → FormalVertexHom A B) := by
  intro e₁ e₂ h
  ext a
  simpa using DFunLike.congr_fun h a

/-- A formal vertex algebra equivalence maps the vacuum vector of $A$ to that of $B$. -/
@[simp, grind =] theorem map_vacuum (e : FormalVertexEquiv A B) : e A.vacuum = B.vacuum :=
  e.map_vacuum'

/-- A formal vertex algebra equivalence intertwines all normalized field modes $a_{(n)} b$. -/
@[simp, grind =] theorem map_ncoeff (e : FormalVertexEquiv A B) (a b : V) (n : ℤ) :
    e (((A.field a)[[n]]) b) = ((B.field (e a))[[n]]) (e b) :=
  e.map_ncoeff' a b n

/-- Every equivalence of formal vertex algebras intertwines the translation operators. -/
@[simp, grind =] theorem map_translation (e : FormalVertexEquiv A B) (a : V) :
    e (A.translation a) = B.translation (e a) :=
  e.toFormalVertexHom.map_translation a

variable (A) in
/-- The identity equivalence on a formal vertex algebra $A$. -/
def refl : FormalVertexEquiv A A where
  toLinearEquiv := LinearEquiv.refl R V
  map_vacuum' := rfl
  map_ncoeff' _ _ _ := rfl

/-- The underlying linear equivalence of `FormalVertexEquiv.refl A` is `LinearEquiv.refl R V`. -/
lemma refl_def (A : FormalVertexAxioms R V) :
    (FormalVertexEquiv.refl A).toLinearEquiv = LinearEquiv.refl R V := by rfl

/-- Evaluating `FormalVertexEquiv.refl A` on $a \in V$ returns $a$. -/
@[simp, grind =] theorem refl_apply (a : V) : FormalVertexEquiv.refl A a = a := by rfl

/-- The inverse of a formal vertex algebra equivalence. -/
def symm (e : FormalVertexEquiv A B) : FormalVertexEquiv B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_vacuum' := e.toLinearEquiv.injective (by simp)
  map_ncoeff' a b n := e.toLinearEquiv.injective <| by
    rw [LinearEquiv.apply_symm_apply, coe_toLinearEquiv, e.map_ncoeff,
      ← coe_toLinearEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The underlying linear equivalence of `e.symm` is `e.toLinearEquiv.symm`. -/
lemma symm_def (e : FormalVertexEquiv A B) : e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

/-- Left inverse cancellation for a formal vertex algebra equivalence. -/
@[simp, grind =] theorem symm_apply_apply (e : FormalVertexEquiv A B) (a : V) :
    e.symm (e a) = a := e.toLinearEquiv.symm_apply_apply a

/-- Right inverse cancellation for a formal vertex algebra equivalence. -/
@[simp, grind =] theorem apply_symm_apply (e : FormalVertexEquiv A B) (b : W) :
    e (e.symm b) = b := e.toLinearEquiv.apply_symm_apply b

/-- Taking the inverse of a formal vertex algebra equivalence twice recovers the original. -/
@[simp] theorem symm_symm (e : FormalVertexEquiv A B) : e.symm.symm = e := by ext a; rfl

/-- The inverse of the identity formal vertex algebra equivalence is itself. -/
@[simp] theorem symm_refl : (FormalVertexEquiv.refl A).symm = FormalVertexEquiv.refl A := by
  ext a; rfl

/-- Composition of formal vertex algebra equivalences in diagrammatic order. -/
def trans (e₁ : FormalVertexEquiv A B) (e₂ : FormalVertexEquiv B C) : FormalVertexEquiv A C where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_vacuum' := by simp
  map_ncoeff' a b n := by simp

/-- The underlying linear equivalence of `e₁.trans e₂` is
`e₁.toLinearEquiv.trans e₂.toLinearEquiv`. -/
lemma trans_def (e₁ : FormalVertexEquiv A B) (e₂ : FormalVertexEquiv B C) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl

/-- Evaluating `e₁.trans e₂` at $a \in V$ yields `e₂ (e₁ a)`. -/
@[simp, grind =] theorem trans_apply (e₁ : FormalVertexEquiv A B) (e₂ : FormalVertexEquiv B C)
    (a : V) : e₁.trans e₂ a = e₂ (e₁ a) := by rfl

/-- Left identity law for diagrammatic composition of formal vertex algebra equivalences. -/
@[simp] theorem refl_trans (e : FormalVertexEquiv A B) :
    (FormalVertexEquiv.refl A).trans e = e := by ext a; rfl

/-- Right identity law for diagrammatic composition of formal vertex algebra equivalences. -/
@[simp] theorem trans_refl (e : FormalVertexEquiv A B) :
    e.trans (FormalVertexEquiv.refl B) = e := by ext a; rfl

/-- Composition of formal vertex algebra equivalences is associative. -/
theorem trans_assoc {D_alg : Type*} [AddCommGroup D_alg] [Module R D_alg]
    {D : FormalVertexAxioms R D_alg} (e₁ : FormalVertexEquiv A B) (e₂ : FormalVertexEquiv B C)
    (e₃ : FormalVertexEquiv C D) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by
  ext a; rfl

/-- Composing a formal vertex algebra equivalence with its inverse yields the identity. -/
@[simp] theorem self_trans_symm (e : FormalVertexEquiv A B) :
    e.trans e.symm = FormalVertexEquiv.refl A := by ext a; simp

/-- Composing the inverse of a formal vertex algebra equivalence with itself yields the identity. -/
@[simp] theorem symm_trans_self (e : FormalVertexEquiv A B) :
    e.symm.trans e = FormalVertexEquiv.refl B := by ext b; simp

/-- Upgrade a bijective `PaperLib.Algebra.Vertex.FormalVertexHom` to a
`PaperLib.Algebra.Vertex.FormalVertexEquiv`. -/
noncomputable def ofBijective (f : FormalVertexHom A B) (hf : Function.Bijective f) :
    FormalVertexEquiv A B where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_vacuum' := f.map_vacuum
  map_ncoeff' := f.map_ncoeff

/-- The underlying linear equivalence of `ofBijective f hf` is
`LinearEquiv.ofBijective f.toLinearMap hf`. -/
lemma ofBijective_def (f : FormalVertexHom A B) (hf : Function.Bijective f) :
    (ofBijective f hf).toLinearEquiv = LinearEquiv.ofBijective f.toLinearMap hf := by rfl

/-- Applying `ofBijective f hf` agrees pointwise with `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : FormalVertexHom A B) (hf : Function.Bijective f)
    (a : V) : ofBijective f hf a = f a := by rfl

/-- Forgetting invertibility of `ofBijective f hf` recovers `f`. -/
@[simp] theorem toFormalVertexHom_ofBijective (f : FormalVertexHom A B)
    (hf : Function.Bijective f) : (ofBijective f hf).toFormalVertexHom = f := by ext a; rfl

/-- Left inverse cancellation for `ofBijective f hf`. -/
@[simp, grind =] theorem ofBijective_symm_apply_apply (f : FormalVertexHom A B)
    (hf : Function.Bijective f) (a : V) : (ofBijective f hf).symm (f a) = a :=
  (ofBijective f hf).symm_apply_apply a

/-- Right inverse cancellation for `ofBijective f hf`. -/
@[simp, grind =] theorem apply_ofBijective_symm_apply (f : FormalVertexHom A B)
    (hf : Function.Bijective f) (b : W) : f ((ofBijective f hf).symm b) = b :=
  (ofBijective f hf).apply_symm_apply b

end Basic

end FormalVertexEquiv

/-! ### Transport along an `R`-linear equivalence -/

section Congr

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private def congrFieldAux (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W) (w : W) :
    VertexOperator R W :=
  VertexOperator.ofNcoeff
    (fun n ↦ e.toLinearMap ∘ₗ (A.field (e.symm w))[[n]] ∘ₗ e.symm.toLinearMap) fun w₂ ↦ by
      obtain ⟨N, hN⟩ := (A.field (e.symm w)).exists_forall_ncoeff_apply_eq_zero (e.symm w₂)
      exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

private def congrFieldLinear (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    W →ₗ[R] VertexOperator R W where
  toFun := congrFieldAux A e
  map_add' w₁ w₂ := ext_ncoeff fun n ↦ by ext w; simp [congrFieldAux]
  map_smul' r w₁ := ext_ncoeff fun n ↦ by ext w; simp [congrFieldAux]

/-- Transport a formal vertex algebra structure on $V$ across an $R$-linear equivalence
$e : V \simeq_R W$, conjugating every field mode and the translation operator by $e$ and mapping
the vacuum to $e(\lvert 0 \rangle)$. -/
def FormalVertexAxioms.congr (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    FormalVertexAxioms R W :=
  FormalVertexAxioms.ofSurjectiveLinearMap A e.toLinearMap e.surjective (congrFieldLinear A e)
    (e A.vacuum) (e.toLinearMap ∘ₗ A.translation ∘ₗ e.symm.toLinearMap) rfl
    (fun v ↦ by simp) (fun a b n ↦ by simp [congrFieldLinear, congrFieldAux])

/-- Definitional vacuum and translation formulas for the transported formal vertex algebra
`PaperLib.Algebra.Vertex.FormalVertexAxioms.congr A e`. -/
lemma FormalVertexAxioms.congr_def (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    (FormalVertexAxioms.congr A e).vacuum = e A.vacuum ∧
      (FormalVertexAxioms.congr A e).translation =
        e.toLinearMap ∘ₗ A.translation ∘ₗ e.symm.toLinearMap :=
  ⟨rfl, rfl⟩

/-- The vacuum vector of `FormalVertexAxioms.congr A e` is `e A.vacuum`. -/
@[simp, grind =] theorem FormalVertexAxioms.congr_vacuum (A : FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) : (FormalVertexAxioms.congr A e).vacuum = e A.vacuum := by rfl

/-- The translation operator of `FormalVertexAxioms.congr A e` conjugates `A.translation` by
`e`. -/
@[simp, grind =] theorem FormalVertexAxioms.congr_translation_apply (A : FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (w : W) :
    (FormalVertexAxioms.congr A e).translation w = e (A.translation (e.symm w)) := by rfl

/-- Normalized field modes of `FormalVertexAxioms.congr A e` conjugate those of $A$ by `e`. -/
@[simp, grind =] theorem FormalVertexAxioms.ncoeff_congr_field_apply (A : FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (w₁ w₂ : W) (n : ℤ) :
    (((FormalVertexAxioms.congr A e).field w₁)[[n]]) w₂ =
      e (((A.field (e.symm w₁))[[n]]) (e.symm w₂)) := by
  change (((congrFieldLinear A e) w₁)[[n]]) w₂ = _
  simp [congrFieldLinear, congrFieldAux]

/-- The canonical isomorphism `PaperLib.Algebra.Vertex.FormalVertexEquiv` between $A$ and its
transport `FormalVertexAxioms.congr A e` along $e : V \simeq_R W$. -/
def FormalVertexAxioms.congrEquiv (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    FormalVertexEquiv A (FormalVertexAxioms.congr A e) where
  toLinearEquiv := e
  map_vacuum' := rfl
  map_ncoeff' a b n := by simp

/-- The underlying linear equivalence of `FormalVertexAxioms.congrEquiv A e` is `e`. -/
lemma FormalVertexAxioms.congrEquiv_def (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W) :
    (FormalVertexAxioms.congrEquiv A e).toLinearEquiv = e := by rfl

/-- Applying `FormalVertexAxioms.congrEquiv A e` to $a \in V$ returns `e a`. -/
@[simp, grind =] theorem FormalVertexAxioms.congrEquiv_apply (A : FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (a : V) : FormalVertexAxioms.congrEquiv A e a = e a := by rfl

/-- Applying `(FormalVertexAxioms.congrEquiv A e).symm` to $w \in W$ returns `e.symm w`. -/
@[simp, grind =] theorem FormalVertexAxioms.congrEquiv_symm_apply (A : FormalVertexAxioms R V)
    (e : V ≃ₗ[R] W) (w : W) : (FormalVertexAxioms.congrEquiv A e).symm w = e.symm w := by rfl

/-- Uniqueness of transported formal vertex algebra structure: `FormalVertexAxioms.congr A e` is
the unique formal vertex algebra structure on $W$ for which $e : V \simeq_R W$ intertwines all
field modes. -/
theorem FormalVertexAxioms.eq_congr (A : FormalVertexAxioms R V) (e : V ≃ₗ[R] W)
    {B : FormalVertexAxioms R W}
    (hnc : ∀ (a b : V) (n : ℤ), e (((A.field a)[[n]]) b) = ((B.field (e a))[[n]]) (e b)) :
    B = FormalVertexAxioms.congr A e :=
  TauCeti.FormalVertexAxioms.ext <| LinearMap.ext fun w₁ ↦
    ext_ncoeff fun n ↦ LinearMap.ext fun w₂ ↦ by
      rw [FormalVertexAxioms.ncoeff_congr_field_apply A e w₁ w₂ n,
        hnc (e.symm w₁) (e.symm w₂) n, e.apply_symm_apply, e.apply_symm_apply]

end Congr

end PaperLib.Algebra.Vertex
