module

public import Mathlib.Algebra.Polynomial.Derivation
public import PaperLib.Algebra.Vertex.Morphism.Subalgebra

/-!
# Vertex Ideals, Quotients, First Isomorphism Theorem, and Simplicity

This module develops two-sided vertex ideals, quotient formal vertex algebras, the First
Isomorphism Theorem, simplicity characterizations, and polynomial differential separation witnesses
for formal vertex algebras (`TauCeti.FormalVertexAxioms`) over an arbitrary commutative ring $R$:

- **Two-sided vertex ideals and quotients**: `TauCeti.FormalVertexAxioms.IsVertexIdeal` equips
  mode-absorbing $R$-submodules $I \le V$ with a quotient formal vertex algebra
  (`TauCeti.FormalVertexAxioms.IsVertexIdeal.quotient`), canonical quotient morphism
  (`TauCeti.FormalVertexAxioms.IsVertexIdeal.mkHom`), and universal lift
  (`TauCeti.FormalVertexAxioms.IsVertexIdeal.lift`).
- **First Isomorphism Theorem**: `TauCeti.FormalVertexHom.quotientKerEquivRange` and
  `TauCeti.FormalVertexHom.quotientKerEquivOfSurjective` establish canonical isomorphisms
  $A / \ker f \simeq \mathrm{im}(f)$ and $A / \ker f \simeq B$ for surjective homomorphisms.
- **Simplicity and polynomial witnesses**: `TauCeti.FormalVertexAxioms.IsSimple` is characterized by
  injectivity of homomorphisms into nontrivial targets and by quotient dichotomy, and is separated
  on $\mathbb{Q}[X]$ between $D = 0$ and $\mathrm{d}/\mathrm{d}X$.

## Main declarations

- `TauCeti.FormalVertexAxioms.IsVertexIdeal`,
  `TauCeti.FormalVertexAxioms.IsVertexIdeal.vacuum_mem_iff_eq_top`,
  `TauCeti.FormalVertexAxioms.IsVertexIdeal.quotient`,
  `TauCeti.FormalVertexAxioms.IsVertexIdeal.mkHom`,
  `TauCeti.FormalVertexAxioms.IsVertexIdeal.lift`,
  `TauCeti.FormalVertexAxioms.IsVertexIdeal.ker_lift`.
- `TauCeti.FormalVertexHom.quotientKerEquivRange`,
  `TauCeti.FormalVertexHom.quotientKerEquivOfSurjective`,
  `TauCeti.FormalVertexEquiv.isVertexIdeal_map_iff`.
- `TauCeti.FormalVertexAxioms.IsSimple`,
  `TauCeti.FormalVertexAxioms.isSimple_iff_quotient_subsingleton_or_bijective`,
  `TauCeti.FormalVertexAxioms.isSimple_iff_forall_hom_injective`,
  `TauCeti.FormalVertexAxioms.not_isSimple_zero_derivation_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.not_isVertexIdeal_span_X_derivative_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.isSimple_derivative_polynomial_rat`,
  `TauCeti.FormalVertexAxioms.isVertexSubalgebra_range_C_derivative_polynomial_rat`.
-/

public section

noncomputable section

open scoped VertexOperator
open VertexOperator PaperLib.Algebra.Vertex

namespace TauCeti

namespace FormalVertexAxioms

/-! ### Two-sided vertex ideals, quotients, and the First Isomorphism Theorem -/

section IdealAndQuotient

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- An $R$-submodule $I \le V$ is a two-sided vertex ideal of $A$ if for all $a \in V$, $x \in I$,
and $n \in \mathbb{Z}$, both $a_{(n)} x \in I$ and $x_{(n)} a \in I$. Stability under $T$ follows
automatically from $T x = x_{(-2)} \lvert 0 \rangle$. -/
def IsVertexIdeal (A : FormalVertexAxioms R V) (I : Submodule R V) : Prop :=
  ∀ (a : V) ⦃x : V⦄, x ∈ I → ∀ (n : ℤ), ((A.field a)[[n]]) x ∈ I ∧ ((A.field x)[[n]]) a ∈ I

/-- Definitional unfolding of `TauCeti.FormalVertexAxioms.IsVertexIdeal`. -/
lemma isVertexIdeal_def (A : FormalVertexAxioms R V) (I : Submodule R V) :
    A.IsVertexIdeal I =
      (∀ (a : V) ⦃x : V⦄, x ∈ I → ∀ (n : ℤ),
        ((A.field a)[[n]]) x ∈ I ∧ ((A.field x)[[n]]) a ∈ I) := by rfl

/-- Characterization of `TauCeti.FormalVertexAxioms.IsVertexIdeal` by left and right mode
absorption. -/
@[simp, grind =] theorem isVertexIdeal_iff {A : FormalVertexAxioms R V} {I : Submodule R V} :
    A.IsVertexIdeal I ↔
      ∀ (a : V) ⦃x : V⦄, x ∈ I → ∀ (n : ℤ),
        ((A.field a)[[n]]) x ∈ I ∧ ((A.field x)[[n]]) a ∈ I := by rfl

/-- The zero submodule $\bot$ is a vertex ideal of every formal vertex algebra. -/
theorem isVertexIdeal_bot (A : FormalVertexAxioms R V) :
    A.IsVertexIdeal (⊥ : Submodule R V) := by
  intro a x hx n
  rw [Submodule.mem_bot] at hx
  subst hx
  simp

/-- The full module $\top$ is a vertex ideal of every formal vertex algebra. -/
theorem isVertexIdeal_top (A : FormalVertexAxioms R V) :
    A.IsVertexIdeal (⊤ : Submodule R V) :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- Arbitrary intersections of vertex ideals are vertex ideals. -/
theorem isVertexIdeal_sInf {A : FormalVertexAxioms R V} {ℐ : Set (Submodule R V)}
    (hℐ : ∀ I ∈ ℐ, A.IsVertexIdeal I) : A.IsVertexIdeal (sInf ℐ) :=
  fun a _ hx n ↦
    ⟨Submodule.mem_sInf.mpr fun I hI ↦ (hℐ I hI a (Submodule.mem_sInf.mp hx I hI) n).1,
      Submodule.mem_sInf.mpr fun I hI ↦ (hℐ I hI a (Submodule.mem_sInf.mp hx I hI) n).2⟩

/-- Indexed intersections of vertex ideals are vertex ideals. -/
theorem isVertexIdeal_iInf {ι : Sort*} {A : FormalVertexAxioms R V}
    {I : ι → Submodule R V} (hI : ∀ i, A.IsVertexIdeal (I i)) :
    A.IsVertexIdeal (⨅ i, I i) := by
  intro a x hx n
  simp only [Submodule.mem_iInf] at hx ⊢
  exact ⟨fun i ↦ (hI i a (hx i) n).1, fun i ↦ (hI i a (hx i) n).2⟩

namespace IsVertexIdeal

variable {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W} {I J : Submodule R V}

/-- Right absorption for a vertex ideal: $a_{(n)} x \in I$ whenever $x \in I$. -/
theorem ncoeff_right_mem (hI : A.IsVertexIdeal I) (a : V) {x : V} (hx : x ∈ I) (n : ℤ) :
    ((A.field a)[[n]]) x ∈ I := (hI a hx n).1

/-- Left absorption for a vertex ideal: $x_{(n)} a \in I$ whenever $x \in I$. -/
theorem ncoeff_left_mem (hI : A.IsVertexIdeal I) {x : V} (hx : x ∈ I) (a : V) (n : ℤ) :
    ((A.field x)[[n]]) a ∈ I := (hI a hx n).2

/-- Every vertex ideal is automatically invariant under the translation operator $T$, since
$T x = x_{(-2)} \lvert 0 \rangle$. -/
theorem translation_mem (hI : A.IsVertexIdeal I) {x : V} (hx : x ∈ I) :
    A.translation x ∈ I := by
  rw [A.translation_apply]
  exact hI.ncoeff_left_mem hx A.vacuum (-2)

/-- The sum $I \sqcup J$ of two vertex ideals is a vertex ideal. -/
theorem sup (hI : A.IsVertexIdeal I) (hJ : A.IsVertexIdeal J) : A.IsVertexIdeal (I ⊔ J) := by
  intro a x hx n
  rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [map_add]
    exact Submodule.add_mem_sup (hI.ncoeff_right_mem a hy n) (hJ.ncoeff_right_mem a hz n)
  · rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply]
    exact Submodule.add_mem_sup (hI.ncoeff_left_mem hy a n) (hJ.ncoeff_left_mem hz a n)

/-- The intersection $I \sqcap J$ of two vertex ideals is a vertex ideal. -/
theorem inf (hI : A.IsVertexIdeal I) (hJ : A.IsVertexIdeal J) : A.IsVertexIdeal (I ⊓ J) :=
  fun a _ hx n ↦
    ⟨⟨hI.ncoeff_right_mem a hx.1 n, hJ.ncoeff_right_mem a hx.2 n⟩,
      ⟨hI.ncoeff_left_mem hx.1 a n, hJ.ncoeff_left_mem hx.2 a n⟩⟩

/-- A vertex ideal equals $\top$ if and only if it contains the vacuum vector $\lvert 0 \rangle$,
since every $a \in V$ satisfies $a = a_{(-1)} \lvert 0 \rangle$. -/
theorem vacuum_mem_iff_eq_top (hI : A.IsVertexIdeal I) : A.vacuum ∈ I ↔ I = ⊤ := by
  refine ⟨fun hvac ↦ ?_, ?_⟩
  · rw [eq_top_iff]
    intro a _
    rw [← A.ncoeff_neg_one_field_apply_vacuum a]
    exact hI.ncoeff_right_mem a hvac (-1)
  · rintro rfl; trivial

private def quotientFieldAux (hI : A.IsVertexIdeal I) (a : V) : VertexOperator R (V ⧸ I) :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff
    (fun n ↦ Submodule.mapQ I I ((A.field a)[[n]]) fun _ hx ↦ hI.ncoeff_right_mem a hx n)
    fun q ↦ by
      refine Submodule.Quotient.induction_on I q fun b ↦ ?_
      obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
      refine ⟨N, fun n hn ↦ ?_⟩
      change Submodule.Quotient.mk (((A.field a)[[n]]) b) = 0
      rw [hN n hn, Submodule.Quotient.mk_zero]

private def quotientFieldLinear (hI : A.IsVertexIdeal I) : V →ₗ[R] VertexOperator R (V ⧸ I) where
  toFun := quotientFieldAux hI
  map_add' a₁ a₂ := ext_ncoeff fun n ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on I q fun b ↦ by simp [quotientFieldAux]
  map_smul' r a := ext_ncoeff fun n ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on I q fun b ↦ by simp [quotientFieldAux]

private lemma le_ker_quotientFieldLinear (hI : A.IsVertexIdeal I) :
    I ≤ LinearMap.ker (quotientFieldLinear hI) := by
  intro x hx
  rw [LinearMap.mem_ker]
  refine ext_ncoeff fun n ↦ LinearMap.ext fun q ↦
    Submodule.Quotient.induction_on I q fun b ↦ ?_
  simp only [quotientFieldLinear, LinearMap.coe_mk, AddHom.coe_mk, quotientFieldAux,
    PaperLib.Algebra.Vertex.VertexOperator.ncoeff_ofNcoeff, Submodule.mapQ_apply]
  exact (Submodule.Quotient.mk_eq_zero I).mpr (hI.ncoeff_left_mem hx b n)

/-- The quotient formal vertex algebra structure on $V / I$ induced by a two-sided vertex ideal
$I \le V$. -/
def quotient (hI : A.IsVertexIdeal I) : FormalVertexAxioms R (V ⧸ I) :=
  PaperLib.Algebra.Vertex.FormalVertexAxioms.ofSurjectiveLinearMap A
    I.mkQ (Submodule.mkQ_surjective I)
    (I.liftQ (quotientFieldLinear hI) (le_ker_quotientFieldLinear hI))
    (Submodule.Quotient.mk A.vacuum)
    (Submodule.mapQ I I A.translation fun _ hx ↦ hI.translation_mem hx)
    (I.mkQ_apply A.vacuum).symm
    (fun v ↦ by rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply])
    fun a b n ↦ by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply]
      simp [quotientFieldLinear, quotientFieldAux]

/-- The vacuum vector of the quotient formal vertex algebra is the coset of `A.vacuum`. -/
@[simp, grind =] theorem quotient_vacuum (hI : A.IsVertexIdeal I) :
    hI.quotient.vacuum = Submodule.Quotient.mk A.vacuum := by
  simp [quotient]

/-- The translation operator of the quotient formal vertex algebra acts on cosets via
`A.translation`. -/
@[simp, grind =] theorem quotient_translation_mk (hI : A.IsVertexIdeal I) (a : V) :
    hI.quotient.translation (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (A.translation a) := by
  simp [quotient]

/-- Normalized field modes of the quotient formal vertex algebra act on cosets via those of $A$. -/
@[simp, grind =] theorem ncoeff_quotient_field_mk (hI : A.IsVertexIdeal I) (a b : V) (n : ℤ) :
    ((hI.quotient.field (Submodule.Quotient.mk a))[[n]]) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (((A.field a)[[n]]) b) := by
  simp [quotient, quotientFieldLinear, quotientFieldAux]

/-- The canonical surjective formal vertex algebra homomorphism $A \to A / I$. -/
def mkHom (hI : A.IsVertexIdeal I) : FormalVertexHom A hI.quotient where
  toLinearMap := I.mkQ
  map_vacuum' := by simp
  map_ncoeff' a b n := (hI.ncoeff_quotient_field_mk a b n).symm

/-- The underlying linear map of `hI.mkHom` is `I.mkQ`. -/
lemma mkHom_def (hI : A.IsVertexIdeal I) : hI.mkHom.toLinearMap = I.mkQ := by rfl

/-- Applying `hI.mkHom` to $a \in V$ yields the coset `Submodule.Quotient.mk a`. -/
@[simp, grind =] theorem mkHom_apply (hI : A.IsVertexIdeal I) (a : V) :
    hI.mkHom a = Submodule.Quotient.mk a := by rfl

/-- The canonical quotient morphism `hI.mkHom` onto $V / I$ is surjective. -/
theorem mkHom_surjective (hI : A.IsVertexIdeal I) : Function.Surjective hI.mkHom :=
  Submodule.Quotient.mk_surjective I

/-- The kernel of the canonical quotient homomorphism `hI.mkHom` is $I$. -/
@[simp] theorem ker_mkHom (hI : A.IsVertexIdeal I) : LinearMap.ker hI.mkHom.toLinearMap = I :=
  Submodule.ker_mkQ I

/-- Universal property of the quotient formal vertex algebra: a homomorphism $f : A \to B$ whose
kernel contains $I$ descends to a homomorphism $A / I \to B$. -/
def lift (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) : FormalVertexHom hI.quotient B where
  toLinearMap := I.liftQ f.toLinearMap hf
  map_vacuum' := by simp
  map_ncoeff' x y n := by
    refine Submodule.Quotient.induction_on I x fun a ↦ ?_
    refine Submodule.Quotient.induction_on I y fun b ↦ ?_
    rw [hI.ncoeff_quotient_field_mk]
    exact f.map_ncoeff a b n

/-- The underlying linear map of `hI.lift f hf` is `I.liftQ f.toLinearMap hf`. -/
lemma lift_def (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) :
    (hI.lift f hf).toLinearMap = I.liftQ f.toLinearMap hf := by rfl

/-- Evaluating the descended morphism `hI.lift f hf` on a coset yields `f a`. -/
@[simp, grind =] theorem lift_mk (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) (a : V) :
    hI.lift f hf (Submodule.Quotient.mk a) = f a := by rfl

/-- Composing the descended morphism `hI.lift f hf` with `hI.mkHom` recovers `f`. -/
@[simp] theorem lift_comp_mkHom (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) : (hI.lift f hf).comp hI.mkHom = f := by
  ext a; simp

/-- Uniqueness of the universal quotient morphism `hI.lift`: any homomorphism $g : A / I \to B$
factoring $f$ through `hI.mkHom` equals `hI.lift f hf`. -/
theorem lift_unique (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) {g : FormalVertexHom hI.quotient B}
    (hg : g.comp hI.mkHom = f) : g = hI.lift f hf := by
  ext q
  refine Submodule.Quotient.induction_on I q fun a ↦ ?_
  simpa using DFunLike.congr_fun hg a

/-- The descended morphism `hI.lift f hf` is injective if and only if $\ker f = I$. -/
theorem injective_lift_iff (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) :
    Function.Injective (hI.lift f hf) ↔ LinearMap.ker f.toLinearMap = I := by
  refine ⟨fun hinj ↦ le_antisymm (fun a ha ↦ ?_) hf, fun heq q₁ q₂ ↦ ?_⟩
  · rw [LinearMap.mem_ker, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap] at ha
    have h0 : hI.lift f hf (Submodule.Quotient.mk a) = hI.lift f hf 0 := by simp [ha]
    exact (Submodule.Quotient.mk_eq_zero I).mp (hinj h0)
  · refine Submodule.Quotient.induction_on I q₁ fun a₁ ↦ ?_
    refine Submodule.Quotient.induction_on I q₂ fun a₂ hq ↦ ?_
    have hsub : a₁ - a₂ ∈ LinearMap.ker f.toLinearMap := by
      rw [LinearMap.mem_ker, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
        map_sub, sub_eq_zero]
      simpa using hq
    rw [heq] at hsub
    exact (Submodule.Quotient.eq I).mpr hsub

/-- Kernel of the descended quotient homomorphism: $\ker \overline{f} = (\ker f) / I$, expressed
as the image of $\ker f$ under `hI.mkHom`. -/
theorem ker_lift (hI : A.IsVertexIdeal I) (f : FormalVertexHom A B)
    (hf : I ≤ LinearMap.ker f.toLinearMap) :
    LinearMap.ker (hI.lift f hf).toLinearMap =
      (LinearMap.ker f.toLinearMap).map hI.mkHom.toLinearMap := by
  ext q; refine Submodule.Quotient.induction_on I q fun a ↦ ?_
  simp only [LinearMap.mem_ker, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
    hI.lift_mk, Submodule.mem_map, hI.mkHom_apply]
  refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, ?_⟩
  rintro ⟨b, hb, hba⟩
  have h0 : f (b - a) = 0 := hf ((Submodule.Quotient.eq I).mp hba)
  rwa [map_sub, hb, zero_sub, neg_eq_zero] at h0

end IsVertexIdeal

end IdealAndQuotient

end FormalVertexAxioms

namespace FormalVertexHom

section FirstIso

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

/-- The preimage of a vertex ideal under a formal vertex algebra homomorphism is a vertex ideal. -/
theorem isVertexIdeal_comap (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) {J : Submodule R W}
    (hJ : B.IsVertexIdeal J) : A.IsVertexIdeal (J.comap f.toLinearMap) := by
  intro a x hx n
  simp only [Submodule.mem_comap, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
    f.map_ncoeff] at hx ⊢
  exact ⟨hJ.ncoeff_right_mem (f a) hx n, hJ.ncoeff_left_mem hx (f a) n⟩

/-- The kernel of every formal vertex algebra homomorphism is a two-sided vertex ideal. -/
theorem isVertexIdeal_ker (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) :
    A.IsVertexIdeal (LinearMap.ker f.toLinearMap) :=
  TauCeti.FormalVertexHom.isVertexIdeal_comap f B.isVertexIdeal_bot

/-- **First Isomorphism Theorem for formal vertex algebras**: for every homomorphism
$f : A \to B$, the quotient $A / \ker f$ is canonically isomorphic to the image vertex subalgebra
$\mathrm{im}(f) \le B$. -/
noncomputable def quotientKerEquivRange (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) :
    PaperLib.Algebra.Vertex.FormalVertexEquiv
      (TauCeti.FormalVertexHom.isVertexIdeal_ker f).quotient
      (PaperLib.Algebra.Vertex.FormalVertexHom.isVertexSubalgebra_range f).formalVertexAxioms
    where
  toLinearEquiv := f.toLinearMap.quotKerEquivRange
  map_vacuum' := Subtype.ext (by simp)
  map_ncoeff' x y n := by
    refine Submodule.Quotient.induction_on _ x fun a ↦ ?_
    refine Submodule.Quotient.induction_on _ y fun b ↦ ?_
    apply Subtype.ext
    rw [(TauCeti.FormalVertexHom.isVertexIdeal_ker f).ncoeff_quotient_field_mk]
    simp

/-- The underlying linear equivalence of `f.quotientKerEquivRange` is
`f.toLinearMap.quotKerEquivRange`. -/
lemma quotientKerEquivRange_def (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) :
    (TauCeti.FormalVertexHom.quotientKerEquivRange f).toLinearEquiv =
      f.toLinearMap.quotKerEquivRange := by rfl

/-- Applying `f.quotientKerEquivRange` to a coset gives
`PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict f a`. -/
@[simp, grind =] theorem quotientKerEquivRange_mk
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) (a : V) :
    TauCeti.FormalVertexHom.quotientKerEquivRange f (Submodule.Quotient.mk a) =
      PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict f a :=
  Subtype.ext (by simp [quotientKerEquivRange])

/-- Evaluating `f.quotientKerEquivRange` on a coset representative yields `f a` in $W$. -/
@[grind =] theorem coe_quotientKerEquivRange_mk
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) (a : V) :
    (TauCeti.FormalVertexHom.quotientKerEquivRange f (Submodule.Quotient.mk a) : W) =
      f a := by rfl

/-- Applying the inverse of `f.quotientKerEquivRange` to
`PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict f a` returns the coset of $a$. -/
@[simp] theorem quotientKerEquivRange_symm_rangeRestrict
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) (a : V) :
    (TauCeti.FormalVertexHom.quotientKerEquivRange f).symm
      (PaperLib.Algebra.Vertex.FormalVertexHom.rangeRestrict f a) = Submodule.Quotient.mk a := by
  rw [← quotientKerEquivRange_mk]
  exact (TauCeti.FormalVertexHom.quotientKerEquivRange f).symm_apply_apply
    (Submodule.Quotient.mk a)

/-- **First Isomorphism Theorem for surjective formal vertex algebra homomorphisms**: if
$f : A \to B$ is surjective, then $A / \ker f \simeq B$ as formal vertex algebras. -/
noncomputable def quotientKerEquivOfSurjective
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) (hf : Function.Surjective f) :
    PaperLib.Algebra.Vertex.FormalVertexEquiv
      (TauCeti.FormalVertexHom.isVertexIdeal_ker f).quotient B where
  toLinearEquiv := f.toLinearMap.quotKerEquivOfSurjective hf
  map_vacuum' := by simp
  map_ncoeff' x y n := by
    refine Submodule.Quotient.induction_on _ x fun a ↦ ?_
    refine Submodule.Quotient.induction_on _ y fun b ↦ ?_
    rw [(TauCeti.FormalVertexHom.isVertexIdeal_ker f).ncoeff_quotient_field_mk]
    exact f.map_ncoeff a b n

/-- The underlying linear equivalence of `f.quotientKerEquivOfSurjective hf` is
`f.toLinearMap.quotKerEquivOfSurjective hf`. -/
lemma quotientKerEquivOfSurjective_def (f : PaperLib.Algebra.Vertex.FormalVertexHom A B)
    (hf : Function.Surjective f) :
    (TauCeti.FormalVertexHom.quotientKerEquivOfSurjective f hf).toLinearEquiv =
      f.toLinearMap.quotKerEquivOfSurjective hf := by rfl

/-- Applying `f.quotientKerEquivOfSurjective hf` to a coset returns `f a`. -/
@[simp, grind =] theorem quotientKerEquivOfSurjective_mk
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) (hf : Function.Surjective f) (a : V) :
    TauCeti.FormalVertexHom.quotientKerEquivOfSurjective f hf (Submodule.Quotient.mk a) =
      f a := by rfl

/-- Applying the inverse of `f.quotientKerEquivOfSurjective hf` to `f a` returns the coset of
$a$. -/
@[simp, grind =] theorem quotientKerEquivOfSurjective_symm_apply
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) (hf : Function.Surjective f) (a : V) :
    (TauCeti.FormalVertexHom.quotientKerEquivOfSurjective f hf).symm (f a) =
      Submodule.Quotient.mk a :=
  (TauCeti.FormalVertexHom.quotientKerEquivOfSurjective f hf).symm_apply_apply
    (Submodule.Quotient.mk a)

end FirstIso

end FormalVertexHom

namespace FormalVertexEquiv

section Ideal

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

/-- Formal vertex algebra equivalences preserve and reflect two-sided vertex ideals under submodule
pushforward. -/
theorem isVertexIdeal_map_iff (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B)
    {I : Submodule R V} :
    B.IsVertexIdeal (I.map e.toLinearEquiv.toLinearMap) ↔ A.IsVertexIdeal I := by
  refine ⟨fun h ↦ ?_, fun h b ↦ ?_⟩
  · have hcomap := TauCeti.FormalVertexHom.isVertexIdeal_comap e.toFormalVertexHom h
    rw [PaperLib.Algebra.Vertex.FormalVertexEquiv.toFormalVertexHom_def,
      Submodule.comap_map_eq_of_injective e.injective] at hcomap
    exact hcomap
  · obtain ⟨a, rfl⟩ := EquivLike.surjective e b
    rintro _ ⟨x, hx, rfl⟩ n
    exact ⟨⟨((A.field a)[[n]]) x, h.ncoeff_right_mem a hx n, e.map_ncoeff a x n⟩,
      ⟨((A.field x)[[n]]) a, h.ncoeff_left_mem hx a n, e.map_ncoeff x a n⟩⟩

end Ideal

end FormalVertexEquiv

namespace FormalVertexAxioms

/-! ### Simple formal vertex algebras -/

section Simple

universe u v

variable {R : Type*} {V : Type u} {W : Type v} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- On any nontrivial state space $V$, the vacuum vector of a formal vertex algebra is nonzero,
since every state $a \in V$ is recovered as $a = a_{(-1)} \lvert 0 \rangle$. -/
@[simp] theorem vacuum_ne_zero [Nontrivial V] (A : FormalVertexAxioms R V) : A.vacuum ≠ 0 := by
  intro hvac
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  apply ha
  rw [← A.ncoeff_neg_one_field_apply_vacuum a, hvac, map_zero]

/-- There is no formal vertex algebra homomorphism from a subsingleton formal vertex algebra into a
nontrivial formal vertex algebra, since $f(\lvert 0 \rangle_A) = \lvert 0 \rangle_B \ne 0$. -/
theorem _root_.TauCeti.FormalVertexHom.isEmpty_of_subsingleton [Subsingleton V] [Nontrivial W]
    (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W) :
    IsEmpty (PaperLib.Algebra.Vertex.FormalVertexHom A B) :=
  ⟨fun f ↦ B.vacuum_ne_zero (by rw [← f.map_vacuum, Subsingleton.elim A.vacuum 0, map_zero])⟩

/-- A formal vertex algebra $A$ on $V$ is simple if $V$ is nontrivial and its only two-sided vertex
ideals are $\bot$ and $\top$. -/
def IsSimple (A : FormalVertexAxioms R V) : Prop :=
  Nontrivial V ∧ ∀ I : Submodule R V, A.IsVertexIdeal I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `TauCeti.FormalVertexAxioms.IsSimple`. -/
lemma isSimple_def (A : FormalVertexAxioms R V) :
    A.IsSimple = (Nontrivial V ∧ ∀ I : Submodule R V, A.IsVertexIdeal I → I = ⊥ ∨ I = ⊤) := by rfl

/-- Characterization of `TauCeti.FormalVertexAxioms.IsSimple` by nontriviality and absence of
proper nonzero vertex ideals. -/
@[simp, grind =] theorem isSimple_iff {A : FormalVertexAxioms R V} :
    A.IsSimple ↔ Nontrivial V ∧ ∀ I : Submodule R V, A.IsVertexIdeal I → I = ⊥ ∨ I = ⊤ := by rfl

/-- No formal vertex algebra on a subsingleton module is simple. -/
theorem not_isSimple_of_subsingleton [Subsingleton V] (A : FormalVertexAxioms R V) :
    ¬ A.IsSimple := by
  intro h
  have : Nontrivial V := h.1
  exact false_of_nontrivial_of_subsingleton V

namespace IsSimple

variable {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}

/-- The underlying state space of a simple formal vertex algebra is nontrivial. -/
theorem nontrivial (hA : A.IsSimple) : Nontrivial V := hA.1

/-- Every vertex ideal of a simple formal vertex algebra is either $\bot$ or $\top$. -/
theorem eq_bot_or_eq_top (hA : A.IsSimple) {I : Submodule R V} (hI : A.IsVertexIdeal I) :
    I = ⊥ ∨ I = ⊤ := hA.2 I hI

/-- Every formal vertex algebra homomorphism from a simple formal vertex algebra into a nontrivial
formal vertex algebra (in any universe) is injective. -/
theorem hom_injective (hA : A.IsSimple) [Nontrivial W] {B : FormalVertexAxioms R W}
    (f : PaperLib.Algebra.Vertex.FormalVertexHom A B) : Function.Injective f := by
  rw [← PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap, ← LinearMap.ker_eq_bot]
  rcases hA.eq_bot_or_eq_top (TauCeti.FormalVertexHom.isVertexIdeal_ker f) with hbot | htop
  · exact hbot
  · exfalso
    have hvac : A.vacuum ∈ LinearMap.ker f.toLinearMap := by simp [htop]
    rw [LinearMap.mem_ker, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
      f.map_vacuum] at hvac
    exact B.vacuum_ne_zero hvac

end IsSimple

private lemma isSimple_of_equiv {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
    (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B) (hA : A.IsSimple) : B.IsSimple := by
  have : Nontrivial V := hA.nontrivial
  refine ⟨e.symm.toEquiv.nontrivial, fun J hJ ↦ ?_⟩
  rcases hA.eq_bot_or_eq_top
      (TauCeti.FormalVertexHom.isVertexIdeal_comap e.toFormalVertexHom hJ) with hbot | htop
  · left
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    have hx : x ∈ (⊥ : Submodule R V) := by
      rw [← hbot, Submodule.mem_comap, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
        PaperLib.Algebra.Vertex.FormalVertexEquiv.coe_toFormalVertexHom]
      exact hy
    rw [Submodule.mem_bot] at hx ⊢
    simp [hx]
  · right
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    have hx : x ∈ (⊤ : Submodule R V) := trivial
    rw [← htop, Submodule.mem_comap, PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
      PaperLib.Algebra.Vertex.FormalVertexEquiv.coe_toFormalVertexHom] at hx
    exact hx

/-- Formal vertex algebra equivalences preserve and reflect simplicity. -/
theorem _root_.TauCeti.FormalVertexEquiv.isSimple_iff {A : FormalVertexAxioms R V}
    {B : FormalVertexAxioms R W} (e : PaperLib.Algebra.Vertex.FormalVertexEquiv A B) :
    A.IsSimple ↔ B.IsSimple :=
  ⟨isSimple_of_equiv e, isSimple_of_equiv e.symm⟩

/-- Characterization of simplicity for a nontrivial formal vertex algebra $A$: $A$ is simple if and
only if every homomorphism from $A$ into a nontrivial formal vertex algebra is injective. The
reverse direction applies the hypothesis to `hI.mkHom : A → A / I` whenever $I \ne \top$. -/
theorem isSimple_iff_forall_hom_injective [Nontrivial V] (A : FormalVertexAxioms R V) :
    A.IsSimple ↔
      ∀ {U : Type u} [AddCommGroup U] [Module R U] [Nontrivial U]
        (B : FormalVertexAxioms R U) (f : PaperLib.Algebra.Vertex.FormalVertexHom A B),
        Function.Injective f := by
  refine ⟨fun hA _ _ _ _ _ f ↦ hA.hom_injective f, fun h ↦ ⟨‹Nontrivial V›, fun I hI ↦ ?_⟩⟩
  rw [or_iff_not_imp_right]
  intro hItop
  have hquot_nontriv : Nontrivial (V ⧸ I) := (Submodule.Quotient.nontrivial_iff).mpr hItop
  have hinj : Function.Injective hI.mkHom := h hI.quotient hI.mkHom
  rw [← hI.ker_mkHom, LinearMap.ker_eq_bot]
  exact hinj

/-- Quotient characterization of simplicity: a nontrivial formal vertex algebra $A$ on $V$ is
simple if and only if for every two-sided vertex ideal $I \le V$, either $V / I$ is a subsingleton
or the canonical quotient homomorphism `hI.mkHom : A → A / I` is bijective (i.e. a formal vertex
algebra isomorphism via `FormalVertexEquiv.ofBijective`). -/
theorem isSimple_iff_quotient_subsingleton_or_bijective [Nontrivial V]
    (A : FormalVertexAxioms R V) :
    A.IsSimple ↔ ∀ (I : Submodule R V) (hI : A.IsVertexIdeal I),
      Subsingleton (V ⧸ I) ∨ Function.Bijective hI.mkHom := by
  refine ⟨fun hA I hI ↦ ?_, fun h ↦ ⟨‹Nontrivial V›, fun I hI ↦ ?_⟩⟩
  · rcases hA.eq_bot_or_eq_top hI with rfl | rfl
    · right; refine ⟨?_, hI.mkHom_surjective⟩
      rw [← PaperLib.Algebra.Vertex.FormalVertexHom.coe_toLinearMap,
        ← LinearMap.ker_eq_bot, hI.ker_mkHom]
    · left; exact Submodule.Quotient.subsingleton_iff.mpr rfl
  · rcases h I hI with hsub | hbij
    · right; exact Submodule.Quotient.subsingleton_iff.mp hsub
    · left; rw [← hI.ker_mkHom, LinearMap.ker_eq_bot]; exact hbij.1

end Simple

/-! ### Non-vacuity and separation witnesses on polynomial differential vertex algebras -/

section PolynomialWitnesses

open Polynomial

/-- In the differential vertex algebra on $\mathbb{Q}[X]$ associated with the zero derivation
$D = 0$, the ideal $(X) \triangleleft \mathbb{Q}[X]$ is a proper nonzero two-sided vertex
ideal. -/
theorem isVertexIdeal_span_X_zero_derivation_rat :
    (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).IsVertexIdeal
      ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) := by
  intro a p hp n
  rcases le_or_gt 0 n with hn | hn
  · simp [Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn]
  · rcases (Int.le_sub_one_iff.mpr hn).eq_or_lt with hneg1 | hlt
    · have hn1 : n = -1 := by omega
      subst hn1
      simp only [Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply,
        Submodule.restrictScalars_mem] at hp ⊢
      exact ⟨Ideal.mul_mem_left _ a hp, Ideal.mul_mem_right a _ hp⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) - 1 := ⟨(-n - 2).toNat, by omega⟩
      rw [Derivation.ncoeff_formalVertexAxioms_field_neg,
        Derivation.ncoeff_formalVertexAxioms_field_neg]
      simp [pow_succ]

/-- Concrete separation witness over $\mathbb{Q}[X]$: the commutative formal vertex algebra
associated with the zero derivation $0 : \mathrm{Derivation}\ \mathbb{Q}\ \mathbb{Q}[X]\
\mathbb{Q}[X]$ is not simple, witnessed by the proper nonzero vertex ideal $(X)$. -/
theorem not_isSimple_zero_derivation_polynomial_rat :
    ¬ (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).IsSimple := by
  intro hS
  rcases hS.eq_bot_or_eq_top isVertexIdeal_span_X_zero_derivation_rat with hbot | htop
  · have hXmem : (X : ℚ[X]) ∈ ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) :=
      Ideal.subset_span (Set.mem_singleton X)
    rw [hbot, Submodule.mem_bot] at hXmem
    exact X_ne_zero hXmem
  · have h1mem : (1 : ℚ[X]) ∈ ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) := by
      rw [htop]
      trivial
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at h1mem
    rcases h1mem with ⟨q, hq⟩
    have heval := congrArg (Polynomial.eval 0) hq
    simp at heval

/-- In the differential vertex algebra on $\mathbb{Q}[X]$ associated with $\mathrm{d}/\mathrm{d}X$,
the ring ideal $(X) \triangleleft \mathbb{Q}[X]$ is not a two-sided vertex ideal, since
$X \in (X)$ whereas $T(X) = 1 \notin (X)$. -/
theorem not_isVertexIdeal_span_X_derivative_polynomial_rat :
    ¬ (Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])).IsVertexIdeal
      ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) := by
  intro hI
  have hX : (X : ℚ[X]) ∈ ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) :=
    Ideal.subset_span (Set.mem_singleton X)
  have h1 : (1 : ℚ[X]) ∈ ((Ideal.span ({X} : Set ℚ[X])).restrictScalars ℚ) := by
    simpa [Derivation.formalVertexAxioms_translation] using hI.translation_mem hX
  rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨q, hq⟩
  have heval := congrArg (Polynomial.eval 0) hq
  simp at heval

private lemma iterate_derivative_mem_of_isVertexIdeal {I : Submodule ℚ ℚ[X]}
    (hI : (Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])).IsVertexIdeal I)
    {p : ℚ[X]} (hp : p ∈ I) : ∀ k : ℕ, Polynomial.derivative^[k] p ∈ I
  | 0 => hp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    simpa [Derivation.formalVertexAxioms_translation] using
      hI.translation_mem (iterate_derivative_mem_of_isVertexIdeal hI hp k)

/-- Concrete simplicity witness over $\mathbb{Q}[X]$: the commutative formal vertex algebra
`(Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).formalVertexAxioms` is simple. Iterating
$T = \mathrm{d}/\mathrm{d}X$ on any nonzero $p \in I$ $\deg(p)$ times produces a nonzero rational
constant in $I$, hence $1 \in I$ and $I = \top$. -/
theorem isSimple_derivative_polynomial_rat :
    (Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])).IsSimple := by
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  rw [or_iff_not_imp_left]
  intro hIbot
  obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
  let k := p.natDegree
  let q := Polynomial.derivative^[k] p
  have hqI : q ∈ I := iterate_derivative_mem_of_isVertexIdeal hI hpI k
  have hq_deg : q.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p k).trans (by simp [k]))
  let c : ℚ := q.coeff 0
  have hq_eq : q = C c := eq_C_of_natDegree_eq_zero hq_deg
  have hcoeff : c = k.factorial • p.leadingCoeff := by
    change (Polynomial.derivative^[k] p).coeff 0 = _
    rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, coeff_natDegree]
  have hc_ne : c ≠ 0 := by
    rw [hcoeff, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero) (leadingCoeff_ne_zero.mpr hp0)
  have hsmul : q = c • (1 : ℚ[X]) := by rw [hq_eq, smul_eq_C_mul, mul_one]
  have h1mem : (1 : ℚ[X]) ∈ I := by
    have hmem := I.smul_mem c⁻¹ hqI
    rwa [hsmul, inv_smul_smul₀ hc_ne] at hmem
  have hvac : (derivative' : Derivation ℚ ℚ[X] ℚ[X]).formalVertexAxioms.vacuum = 1 :=
    Derivation.formalVertexAxioms_vacuum _
  rw [← hvac] at h1mem
  exact hI.vacuum_mem_iff_eq_top.mp h1mem

/-- The constant polynomials $\mathrm{im}(C) \le \mathbb{Q}[X]$ form a proper nontrivial vertex
subalgebra of $(\mathbb{Q}[X], \mathrm{d}/\mathrm{d}X)$, whereas $\mathbb{Q} \cdot X$ is not a
vertex subalgebra. -/
theorem isVertexSubalgebra_range_C_derivative_polynomial_rat :
    let A := Derivation.formalVertexAxioms (derivative' : Derivation ℚ ℚ[X] ℚ[X])
    let S := LinearMap.range (Algebra.linearMap ℚ ℚ[X])
    PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra A S ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧
      ¬ PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra A
          (Submodule.span ℚ ({X} : Set ℚ[X])) := by
  intro A S
  refine ⟨PaperLib.Algebra.Vertex.FormalVertexAxioms.isVertexSubalgebra_iff.mpr
    ⟨⟨1, by simp [A]⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ n
    rcases le_or_gt 0 n with hn | hn
    · simp [A, Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn]
    · rcases (Int.le_sub_one_iff.mpr hn).eq_or_lt with hneg1 | hlt
      · have hn1 : n = -1 := by omega
        subst hn1
        exact ⟨r * s, by simp [A]⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) - 1 := ⟨(-n - 2).toNat, by omega⟩
        have hzero : (((derivative' : Derivation ℚ ℚ[X] ℚ[X]) : Module.End ℚ ℚ[X]) ^ (k + 1))
            (Algebra.linearMap ℚ ℚ[X] r) = 0 := by
          rw [pow_succ, mul_apply_eq_comp, Algebra.linearMap_apply]
          simp
        dsimp only [A]
        rw [Derivation.ncoeff_formalVertexAxioms_field_neg, hzero]
        simp
  · intro hbot
    have h1 : (1 : ℚ[X]) ∈ S := ⟨1, by simp⟩
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro htop
    have hX : (X : ℚ[X]) ∈ S := by rw [htop]; trivial
    rcases hX with ⟨r, hr⟩
    have hdeg := congrArg Polynomial.natDegree hr
    simp [Algebra.linearMap_apply] at hdeg
  · intro hspan
    have hvac : (1 : ℚ[X]) ∈ Submodule.span ℚ ({X} : Set ℚ[X]) := by
      simpa [A] using hspan.vacuum_mem
    rw [Submodule.mem_span_singleton] at hvac
    rcases hvac with ⟨r, hr⟩
    have heval := congrArg (Polynomial.eval 0) hr
    simp at heval

end PolynomialWitnesses

end FormalVertexAxioms

end TauCeti
