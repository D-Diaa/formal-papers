module

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.RepresentationTheory.Rep.MinimalFaithful.Defs
public import PaperLib.RepresentationTheory.Rep.MinimalFaithful.SplitExtension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.BaseChange

import PaperLib.RepresentationTheory.Rep.MinimalFaithful.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Decorated Signed Permutation Embeddings for Real Split Extensions

This module develops the real representation theory of split extensions $A \rtimes_\varphi H$
with $A$ finite commutative and $\varphi : H \hookrightarrow \mathrm{Aut}(A)$ injective. It
introduces complex conjugation on complex linear characters, constructs the decorated signed
permutation groups $(\mathbb{Z}/2\mathbb{Z})^q \rtimes (S_p \times S_q)$ together with their
projections and coordinate embeddings, proves that every faithful finite-dimensional real
representation of $A \rtimes_\varphi H$ induces a faithful decorated signed-permutation action of
$H$ constrained by the invariant-factor counts of $A$, characterizes the determinant sign of
intertwining maps on $2$-dimensional real rotation pieces by preservation of character orientation,
and deduces factor-projection injectivity and real dimension lower bounds for symmetric-group split
extensions $A \rtimes_\varphi S_m$ ($m \notin \{2, 4\}$).

## Main declarations

- `PaperLib.Representation.conjChar`, `PaperLib.Representation.conjChar_def`,
  `PaperLib.Representation.conjChar_apply`, `PaperLib.Representation.conjChar_conjChar`,
  `PaperLib.Representation.conjChar_smulChar`, `PaperLib.Representation.conjChar_injective`:
  complex conjugation on complex linear characters.
- `PaperLib.Representation.decoratedSignedPermAction`,
  `PaperLib.Representation.decoratedSignedPermAction_def`,
  `PaperLib.Representation.decoratedSignedPermAction_apply`,
  `PaperLib.Representation.DecoratedSignedPerm`,
  `PaperLib.Representation.DecoratedSignedPerm.pairHom`,
  `PaperLib.Representation.DecoratedSignedPerm.pairHom_def`,
  `PaperLib.Representation.DecoratedSignedPerm.pairHom_apply`,
  `PaperLib.Representation.DecoratedSignedPerm.fstHom`,
  `PaperLib.Representation.DecoratedSignedPerm.fstHom_def`,
  `PaperLib.Representation.DecoratedSignedPerm.fstHom_apply`,
  `PaperLib.Representation.DecoratedSignedPerm.sndHom`,
  `PaperLib.Representation.DecoratedSignedPerm.sndHom_def`,
  `PaperLib.Representation.DecoratedSignedPerm.sndHom_apply`,
  `PaperLib.Representation.DecoratedSignedPerm.ker_pairHom_eq_inf`,
  `PaperLib.Representation.DecoratedSignedPerm.sq_eq_one_of_mem_ker_pairHom`,
  `PaperLib.Representation.DecoratedSignedPerm.commute_of_mem_ker_pairHom`,
  `PaperLib.Representation.DecoratedSignedPerm.castLE`,
  `PaperLib.Representation.DecoratedSignedPerm.castLE_right`,
  `PaperLib.Representation.DecoratedSignedPerm.castLE_injective`,
  `PaperLib.Representation.DecoratedSignedPerm.pairHom_castLE`,
  `PaperLib.Representation.DecoratedSignedPerm.fstHom_castLE`,
  `PaperLib.Representation.DecoratedSignedPerm.sndHom_castLE`,
  `PaperLib.Representation.DecoratedSignedPerm.ker_pairHom_comp_castLE`,
  `PaperLib.Representation.DecoratedSignedPerm.ker_fstHom_comp_castLE`,
  `PaperLib.Representation.DecoratedSignedPerm.ker_sndHom_comp_castLE`: decorated signed
  permutation groups $(\mathbb{Z}/2\mathbb{Z})^q \rtimes (S_p \times S_q)$, their canonical
  projections, kernel structure, and coordinate-extension embeddings.
- `PaperLib.Representation.baseChange_complex_injective`,
  `PaperLib.Representation.exists_injective_decoratedSignedPerm_of_semidirect_real`:
  complexification faithfulness and decorated signed-permutation embeddings for faithful
  finite-dimensional real representations of $A \rtimes_\varphi H$.
- `PaperLib.Representation.exists_eigenbasis_of_finrank_two`,
  `PaperLib.Representation.det_toMatrix_pos_iff_preserves_char_orientation`,
  `PaperLib.Representation.det_pos_iff_preserves_char_orientation`: eigenbases and geometric
  orientation determinant-sign characterization on $2$-dimensional real representations.
- `PaperLib.Representation.injective_pairHom_of_semidirect_perm_real`,
  `PaperLib.Representation.le_or_le_of_semidirect_perm_real`,
  `PaperLib.Representation.le_minFaithfulDim_real_of_semidirect_perm`,
  `PaperLib.Representation.le_minFaithfulDim_real_of_semidirect_perm_of_nontrivial`:
  factor-projection injectivity and real minimal faithful dimension lower bounds for
  $A \rtimes_\varphi S_m$ ($m \notin \{2, 4\}$).
-/

public section

open Module
open scoped DirectSum TensorProduct

/-! ### 1. Complex Conjugation of Linear Characters -/

namespace PaperLib.Representation

open _root_.Representation

section ConjChar

variable {A : Type*} [Monoid A]

/-- The **complex conjugate linear character** $\overline{\chi} : A \to \mathbb{C}^\times$
defined pointwise by $\overline{\chi}(a) = \overline{\chi(a)}$. -/
def conjChar (χ : A →* ℂˣ) : A →* ℂˣ :=
  (Units.map (starRingEnd ℂ).toMonoidHom).comp χ

/-- Definitional unfolding of `PaperLib.Representation.conjChar`. -/
theorem conjChar_def (χ : A →* ℂˣ) :
    conjChar χ = (Units.map (starRingEnd ℂ).toMonoidHom).comp χ := by rfl

/-- Evaluation of `PaperLib.Representation.conjChar` as a complex number. -/
@[simp]
theorem conjChar_apply (χ : A →* ℂˣ) (a : A) :
    (conjChar χ a : ℂ) = (starRingEnd ℂ) (χ a : ℂ) := by rfl

/-- Complex conjugation on linear characters is an involution. -/
@[simp]
theorem conjChar_conjChar (χ : A →* ℂˣ) : conjChar (conjChar χ) = χ := by
  ext a; simp

/-- Complex conjugation of linear characters commutes with the dual action
`PaperLib.Representation.smulChar`. -/
@[simp]
theorem conjChar_smulChar {H : Type*} [Group H] (φ : H →* MulAut A) (h : H) (χ : A →* ℂˣ) :
    conjChar (smulChar φ h χ) = smulChar φ h (conjChar χ) := by
  ext a; simp

/-- Complex conjugation on linear characters is injective. -/
theorem conjChar_injective : Function.Injective (conjChar (A := A)) :=
  Function.Involutive.injective conjChar_conjChar

end ConjChar

/-! ### 2. Decorated Signed Permutation Group -/

section DecoratedSignedPerm

/-- The action of $S_p \times S_q$ by group automorphisms on $(\mathbb{Z}/2\mathbb{Z})^q$ in which
$S_p$ acts trivially and $\pi \in S_q$ permutes coordinates via $(\pi \cdot f)(j) = f(\pi^{-1} j)$.
-/
def decoratedSignedPermAction (p q : ℕ) :
    (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) →* MulAut (Fin q → Multiplicative (ZMod 2)) where
  toFun g :=
    { toFun := fun f j ↦ f (g.2⁻¹ j)
      invFun := fun f j ↦ f (g.2 j)
      left_inv := fun f ↦ funext fun j ↦ by simp
      right_inv := fun f ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext f j; simp
  map_mul' g₁ g₂ := by ext f j; simp [mul_inv_rev]

/-- Definitional unfolding of `PaperLib.Representation.decoratedSignedPermAction`. -/
theorem decoratedSignedPermAction_def (p q : ℕ)
    (g : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (f : Fin q → Multiplicative (ZMod 2)) :
    decoratedSignedPermAction p q g f = fun j ↦ f (g.2⁻¹ j) := by rfl

/-- Pointwise evaluation of `PaperLib.Representation.decoratedSignedPermAction`. -/
@[simp]
theorem decoratedSignedPermAction_apply (p q : ℕ)
    (g : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (f : Fin q → Multiplicative (ZMod 2)) (j : Fin q) :
    decoratedSignedPermAction p q g f j = f (g.2⁻¹ j) := by rfl

/-- The **decorated signed permutation group**
$(\mathbb{Z}/2\mathbb{Z})^q \rtimes (S_p \times S_q)$, combining an unsigned permutation on $p$
real coordinates with a signed permutation on $q$ complex conjugate-pair coordinates. -/
abbrev DecoratedSignedPerm (p q : ℕ) :=
  (Fin q → Multiplicative (ZMod 2)) ⋊[decoratedSignedPermAction p q]
    (Equiv.Perm (Fin p) × Equiv.Perm (Fin q))

namespace DecoratedSignedPerm

/-- Canonical projection $\mathrm{DecoratedSignedPerm}(p, q) \to S_p \times S_q$ forgetting the
orientation-sign coordinates. -/
def pairHom (p q : ℕ) : DecoratedSignedPerm p q →* Equiv.Perm (Fin p) × Equiv.Perm (Fin q) :=
  SemidirectProduct.rightHom

/-- Definitional unfolding of `PaperLib.Representation.DecoratedSignedPerm.pairHom`. -/
theorem pairHom_def (p q : ℕ) : pairHom p q = SemidirectProduct.rightHom := by rfl

/-- Evaluation of `PaperLib.Representation.DecoratedSignedPerm.pairHom`. -/
@[simp]
theorem pairHom_apply {p q : ℕ} (x : DecoratedSignedPerm p q) : pairHom p q x = x.right := by rfl

/-- Canonical projection $\mathrm{DecoratedSignedPerm}(p, q) \to S_p$ onto the unsigned
permutation factor. -/
def fstHom (p q : ℕ) : DecoratedSignedPerm p q →* Equiv.Perm (Fin p) :=
  (MonoidHom.fst (Equiv.Perm (Fin p)) (Equiv.Perm (Fin q))).comp (pairHom p q)

/-- Definitional unfolding of `PaperLib.Representation.DecoratedSignedPerm.fstHom`. -/
theorem fstHom_def (p q : ℕ) :
    fstHom p q = (MonoidHom.fst (Equiv.Perm (Fin p)) (Equiv.Perm (Fin q))).comp (pairHom p q) := by
  rfl

/-- Evaluation of `PaperLib.Representation.DecoratedSignedPerm.fstHom`. -/
@[simp]
theorem fstHom_apply {p q : ℕ} (x : DecoratedSignedPerm p q) : fstHom p q x = x.right.1 := by rfl

/-- Canonical projection $\mathrm{DecoratedSignedPerm}(p, q) \to S_q$ onto the signed
coordinate-permutation factor. -/
def sndHom (p q : ℕ) : DecoratedSignedPerm p q →* Equiv.Perm (Fin q) :=
  (MonoidHom.snd (Equiv.Perm (Fin p)) (Equiv.Perm (Fin q))).comp (pairHom p q)

/-- Definitional unfolding of `PaperLib.Representation.DecoratedSignedPerm.sndHom`. -/
theorem sndHom_def (p q : ℕ) :
    sndHom p q = (MonoidHom.snd (Equiv.Perm (Fin p)) (Equiv.Perm (Fin q))).comp (pairHom p q) := by
  rfl

/-- Evaluation of `PaperLib.Representation.DecoratedSignedPerm.sndHom`. -/
@[simp]
theorem sndHom_apply {p q : ℕ} (x : DecoratedSignedPerm p q) : sndHom p q x = x.right.2 := by rfl

/-- The kernel of `pairHom` is the intersection of the kernels of `fstHom` and `sndHom`. -/
theorem ker_pairHom_eq_inf (p q : ℕ) :
    (pairHom p q).ker = (fstHom p q).ker ⊓ (sndHom p q).ker := by
  ext x; simp [MonoidHom.mem_ker, Prod.ext_iff]

/-- Every element in the kernel of `PaperLib.Representation.DecoratedSignedPerm.pairHom`
satisfies $x^2 = 1$. -/
theorem sq_eq_one_of_mem_ker_pairHom {p q : ℕ} {x : DecoratedSignedPerm p q}
    (hx : x ∈ (pairHom p q).ker) :
    x ^ 2 = 1 := by
  have hr : x.right = 1 := MonoidHom.mem_ker.mp hx
  rw [pow_two]
  refine SemidirectProduct.ext (funext fun j ↦ ?_) (by simp [hr])
  simp only [SemidirectProduct.mul_left, SemidirectProduct.one_left, Pi.mul_apply, Pi.one_apply,
    hr, map_one]
  change x.left j * x.left j = 1
  have hsq : ∀ b : Multiplicative (ZMod 2), b * b = 1 := by decide
  exact hsq (x.left j)

/-- Elements in the kernel of `PaperLib.Representation.DecoratedSignedPerm.pairHom` pairwise
commute. -/
theorem commute_of_mem_ker_pairHom {p q : ℕ} {x y : DecoratedSignedPerm p q}
    (hx : x ∈ (pairHom p q).ker) (hy : y ∈ (pairHom p q).ker) :
    Commute x y := by
  have hxr : x.right = 1 := MonoidHom.mem_ker.mp hx
  have hyr : y.right = 1 := MonoidHom.mem_ker.mp hy
  exact SemidirectProduct.ext (funext fun j ↦ by simp [hxr, hyr, mul_comm]) (by simp [hxr, hyr])

private def extendSigns (q₀ q : ℕ) :
    (Fin q₀ → Multiplicative (ZMod 2)) →* (Fin q → Multiplicative (ZMod 2)) where
  toFun f j := if hj : j.1 < q₀ then f ⟨j.1, hj⟩ else 1
  map_one' := funext fun j ↦ by by_cases hj : j.1 < q₀ <;> simp [hj]
  map_mul' f₁ f₂ := funext fun j ↦ by by_cases hj : j.1 < q₀ <;> simp [hj]

private lemma extendSigns_injective {q₀ q : ℕ} (hq : q₀ ≤ q) :
    Function.Injective (extendSigns q₀ q) := fun f₁ f₂ h ↦ funext fun i ↦ by
  simpa [extendSigns, i.2] using congrFun h (Fin.castLE hq i)

private def extendPermPair {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q) :
    Equiv.Perm (Fin p₀) × Equiv.Perm (Fin q₀) →* Equiv.Perm (Fin p) × Equiv.Perm (Fin q) :=
  MonoidHom.prodMap
    (Equiv.Perm.extendDomainHom (Fin.castLEEmb hp).toEquivRange)
    (Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange)

/-- Order-preserving group embedding
$\mathrm{DecoratedSignedPerm}(p_0, q_0) \hookrightarrow \mathrm{DecoratedSignedPerm}(p, q)$
for $p_0 \le p$ and $q_0 \le q$, extending permutations and signs by the identity on the added
coordinates. -/
def castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q) :
    DecoratedSignedPerm p₀ q₀ →* DecoratedSignedPerm p q :=
  SemidirectProduct.map (extendSigns q₀ q) (extendPermPair hp hq) fun g ↦
    MonoidHom.ext fun f ↦ funext fun j ↦ by
      change extendSigns q₀ q (decoratedSignedPermAction p₀ q₀ g f) j =
        extendSigns q₀ q f ((Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange g.2)⁻¹ j)
      rw [← map_inv]
      by_cases hj : j.1 < q₀
      · let i : Fin q₀ := ⟨j.1, hj⟩
        have hj_eq : j = ((Fin.castLEEmb hq).toEquivRange i : Fin q) := Fin.ext rfl
        have happly : Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange g.2⁻¹ j =
            Fin.castLEEmb hq (g.2⁻¹ i) := by
          rw [hj_eq]
          exact Equiv.Perm.extendDomain_apply_image (e := g.2⁻¹)
            (f := (Fin.castLEEmb hq).toEquivRange) i
        rw [happly]
        have hlt : (Fin.castLEEmb hq (g.2⁻¹ i)).1 < q₀ := (g.2⁻¹ i).2
        simp only [extendSigns, MonoidHom.coe_mk, OneHom.coe_mk, dite_eq_left hj, dite_eq_left hlt,
          decoratedSignedPermAction_apply]
        rfl
      · have hnotmem : j ∉ Set.range (Fin.castLEEmb hq) := by rintro ⟨i, rfl⟩; exact hj i.2
        have happly : Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange g.2⁻¹ j = j :=
          Equiv.Perm.extendDomain_apply_not_subtype g.2⁻¹ (Fin.castLEEmb hq).toEquivRange hnotmem
        rw [happly]
        simp [extendSigns, hj]

/-- Right-component evaluation of `PaperLib.Representation.DecoratedSignedPerm.castLE`. -/
@[simp]
theorem castLE_right {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (x : DecoratedSignedPerm p₀ q₀) :
    (castLE hp hq x).right =
      (Equiv.Perm.extendDomainHom (Fin.castLEEmb hp).toEquivRange x.right.1,
        Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange x.right.2) := by rfl

/-- `PaperLib.Representation.DecoratedSignedPerm.castLE` is injective. -/
theorem castLE_injective {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q) :
    Function.Injective (castLE hp hq) := fun _ _ hxy ↦
  SemidirectProduct.ext
    (extendSigns_injective hq (congrArg SemidirectProduct.left hxy))
    (Prod.ext
      (Equiv.Perm.extendDomainHom_injective _ (congrArg (fun z ↦ z.right.1) hxy))
      (Equiv.Perm.extendDomainHom_injective _ (congrArg (fun z ↦ z.right.2) hxy)))

/-- Compatibility of `pairHom` with `castLE`. -/
theorem pairHom_castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (x : DecoratedSignedPerm p₀ q₀) :
    pairHom p q (castLE hp hq x) =
      (Equiv.Perm.extendDomainHom (Fin.castLEEmb hp).toEquivRange (fstHom p₀ q₀ x),
        Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange (sndHom p₀ q₀ x)) := by rfl

/-- Compatibility of `fstHom` with `castLE`. -/
theorem fstHom_castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (x : DecoratedSignedPerm p₀ q₀) :
    fstHom p q (castLE hp hq x) =
      Equiv.Perm.extendDomainHom (Fin.castLEEmb hp).toEquivRange (fstHom p₀ q₀ x) := by rfl

/-- Compatibility of `sndHom` with `castLE`. -/
theorem sndHom_castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (x : DecoratedSignedPerm p₀ q₀) :
    sndHom p q (castLE hp hq x) =
      Equiv.Perm.extendDomainHom (Fin.castLEEmb hq).toEquivRange (sndHom p₀ q₀ x) := by rfl

/-- Precomposing `pairHom` with `castLE` preserves the kernel. -/
@[simp]
theorem ker_pairHom_comp_castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q) :
    ((pairHom p q).comp (castLE hp hq)).ker = (pairHom p₀ q₀).ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, pairHom_apply, castLE_right, Prod.ext_iff,
    Prod.fst_one, Prod.snd_one]
  exact and_congr
    ((Equiv.Perm.extendDomainHom_injective _).eq_iff' (map_one _))
    ((Equiv.Perm.extendDomainHom_injective _).eq_iff' (map_one _))

/-- Precomposing `fstHom` with `castLE` preserves the kernel. -/
@[simp]
theorem ker_fstHom_comp_castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q) :
    ((fstHom p q).comp (castLE hp hq)).ker = (fstHom p₀ q₀).ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, fstHom_apply, castLE_right]
  exact (Equiv.Perm.extendDomainHom_injective _).eq_iff' (map_one _)

/-- Precomposing `sndHom` with `castLE` preserves the kernel. -/
@[simp]
theorem ker_sndHom_comp_castLE {p₀ p q₀ q : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q) :
    ((sndHom p q).comp (castLE hp hq)).ker = (sndHom p₀ q₀).ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, sndHom_apply, castLE_right]
  exact (Equiv.Perm.extendDomainHom_injective _).eq_iff' (map_one _)

end DecoratedSignedPerm

end DecoratedSignedPerm

/-! ### 3. Real Split-Extension Embedding and 2D Orientation Sign -/

section RealSemidirect

/-- Complexification preserves faithfulness of real representations. -/
theorem baseChange_complex_injective {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ G V} (hρ : Function.Injective ρ) :
    Function.Injective (Representation.baseChange ℂ ρ) := fun _ _ hg ↦ hρ <| LinearMap.ext fun v ↦
  by simpa [Representation.baseChange_apply, TauCeti.realPart_baseChange, TauCeti.realPart_one_tmul]
    using congrArg (fun f : Module.End ℂ (ℂ ⊗[ℝ] V) ↦ TauCeti.realPart V (f (1 ⊗ₜ[ℝ] v))) hg

private lemma iSupIndep_characterSubspace {A U : Type*} [CommGroup A] [AddCommGroup U]
    [Module ℂ U] (σ : Representation ℂ A U) :
    iSupIndep (fun χ : A →* ℂˣ ↦ characterSubspace σ χ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hv0
  induction s using Finset.induction generalizing v with
  | empty => simp
  | insert χ₀ t hχ₀ ih =>
    rw [Finset.sum_insert hχ₀] at hv0
    have hterm : ∀ a : A, ∀ χ ∈ t, ((χ a : ℂ) - (χ₀ a : ℂ)) • v χ = 0 := fun a ↦
      ih (fun χ ↦ ((χ a : ℂ) - (χ₀ a : ℂ)) • v χ)
        (fun χ hχ ↦ (characterSubspace σ χ).smul_mem _ (hv χ (Finset.mem_insert_of_mem hχ))) <| by
        have hmap := congrArg (σ a) hv0
        rw [map_zero, map_add, map_sum,
          (mem_characterSubspace.mp (hv χ₀ (Finset.mem_insert_self χ₀ t))) a] at hmap
        have hsmul := congrArg (fun x : U ↦ (χ₀ a : ℂ) • x) hv0
        rw [smul_zero, smul_add, Finset.smul_sum] at hsmul
        have hsub := congrArg₂ (· - ·) hmap hsmul
        rw [sub_self, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
        refine (Finset.sum_congr rfl fun χ hχ ↦ ?_).trans hsub
        rw [(mem_characterSubspace.mp (hv χ (Finset.mem_insert_of_mem hχ))) a, sub_smul]
    have ht : ∀ χ ∈ t, v χ = 0 := fun χ hχ ↦ by
      have hne : χ ≠ χ₀ := fun heq ↦ hχ₀ (heq ▸ hχ)
      obtain ⟨a, ha⟩ : ∃ a : A, (χ a : ℂ) ≠ (χ₀ a : ℂ) := by
        by_contra! hall; exact hne (MonoidHom.ext fun a ↦ Units.ext (hall a))
      exact (smul_eq_zero.mp (hterm a χ hχ)).resolve_left (sub_ne_zero.mpr ha)
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχt
    · rw [Finset.sum_eq_zero ht, add_zero] at hv0; exact hv0
    · exact ht χ hχt

private lemma exists_finset_characterSubspace_eq_top.{u, v} {A : Type u} [CommGroup A]
    [Finite A] :
    ∀ (n : ℕ) (U : Type v) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = n →
      ∀ (σ : Representation ℂ A U),
        ∃ S : Finset (A →* ℂˣ),
          (∀ χ ∈ S, characterSubspace σ χ ≠ ⊥) ∧ ⨆ χ ∈ S, characterSubspace σ χ = ⊤ := by
  classical
  intro n
  refine @Nat.strong_induction_on
    (fun n ↦ ∀ (U : Type v) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = n →
      ∀ (σ : Representation ℂ A U),
        ∃ S : Finset (A →* ℂˣ),
          (∀ χ ∈ S, characterSubspace σ χ ≠ ⊥) ∧ ⨆ χ ∈ S, characterSubspace σ χ = ⊤)
    n fun n ih U _ _ _ hdim σ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton U := Module.finrank_zero_iff.mp hdim
    exact ⟨∅, by simp, eq_top_iff.mpr fun x _ ↦ Subsingleton.elim x 0 ▸ zero_mem _⟩
  · have : Nontrivial U := Module.finrank_pos_iff.mp (hdim ▸ hn)
    have : NeZero (Nat.card A : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨τ₁, -, hτ₁_irr⟩ := exists_isIrreducible_subrepresentation σ
    obtain ⟨τ₂, hcompl⟩ := exists_isCompl τ₁
    have hcompl_sub : IsCompl τ₁.toSubmodule τ₂.toSubmodule :=
      Subrepresentation.isCompl_toSubmodule.mpr hcompl
    have : Nontrivial τ₁.toSubmodule := hτ₁_irr.nontrivial
    have hdim₁ : 0 < Module.finrank ℂ τ₁.toSubmodule := hτ₁_irr.finrank_pos
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl_sub
    choose c hc using fun a : A ↦
      hτ₁_irr.exists_forall_apply_eq_smul (τ₁.toRepresentation a) fun b w ↦ by
        rw [← mul_apply_eq_comp, ← map_mul, mul_comm a b, map_mul, mul_apply_eq_comp]
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : τ₁.toSubmodule)
    have hone : c 1 = 1 := smul_left_injective ℂ hw₀ (by simpa using (hc 1 w₀).symm)
    have hmul : ∀ a b : A, c (a * b) = c a * c b := fun a b ↦ smul_left_injective ℂ hw₀ <| by
      dsimp only; rw [← hc, map_mul, mul_apply_eq_comp, hc b, map_smul, hc a, smul_smul, mul_comm]
    let χ₀ : A →* ℂˣ := MonoidHom.toHomUnits { toFun := c, map_one' := hone, map_mul' := hmul }
    have hτ₁_le : τ₁.toSubmodule ≤ characterSubspace σ χ₀ := fun v hv ↦
      mem_characterSubspace.mpr fun a ↦ by
        simpa [χ₀, Subrepresentation.toRepresentation_apply] using
          congrArg Subtype.val (hc a ⟨v, hv⟩)
    have hχ₀_ne : characterSubspace σ χ₀ ≠ ⊥ := fun hbot ↦
      hw₀ (Subtype.ext (show w₀.1 ∈ (⊥ : Submodule ℂ U) from hbot ▸ hτ₁_le w₀.2))
    obtain ⟨S', hS'_ne, hS'_top⟩ :=
      ih (Module.finrank ℂ τ₂.toSubmodule) (by omega) τ₂.toSubmodule rfl τ₂.toRepresentation
    have hS'_ne_U : ∀ χ ∈ S', characterSubspace σ χ ≠ ⊥ := fun χ hχ hbot ↦
      hS'_ne χ hχ <| eq_bot_iff.mpr fun w hw ↦ by
        have hwU : w.1 ∈ characterSubspace σ χ := mem_characterSubspace.mpr fun a ↦ by
          simpa [Subrepresentation.toRepresentation_apply] using
            congrArg Subtype.val (mem_characterSubspace.mp hw a)
        rw [hbot] at hwU
        exact Subtype.ext hwU
    refine ⟨insert χ₀ S', fun χ hχ ↦ (Finset.mem_insert.mp hχ).elim (· ▸ hχ₀_ne) (hS'_ne_U χ),
      eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (hcompl_sub.sup_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U)))
    have hv_mem := le_biSup (fun χ ↦ characterSubspace σ χ)
      (Finset.mem_insert_self χ₀ S') (hτ₁_le hv)
    have hsub_le : (⨆ χ ∈ S', characterSubspace τ₂.toRepresentation χ).map
        τ₂.toSubmodule.subtype ≤ ⨆ χ ∈ insert χ₀ S', characterSubspace σ χ := by
      rw [Submodule.map_iSup]
      refine iSup_le fun χ ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hχ ↦ le_trans ?_
        (le_biSup (fun ψ ↦ characterSubspace σ ψ) (Finset.mem_insert_of_mem hχ))
      rintro _ ⟨y, hy, rfl⟩
      exact mem_characterSubspace.mpr fun a ↦ by
        simpa [Subrepresentation.toRepresentation_apply] using
          congrArg Subtype.val (mem_characterSubspace.mp hy a)
    have hw_sub : (⟨w, hw⟩ : τ₂.toSubmodule) ∈
        ⨆ χ ∈ S', characterSubspace τ₂.toRepresentation χ := hS'_top ▸ Submodule.mem_top
    exact add_mem hv_mem (hsub_le (Submodule.mem_map_of_mem hw_sub))

private lemma characterSubspace_finset_spec {A U : Type*} [CommGroup A] [Finite A]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (σ : Representation ℂ A U) :
    ∃ S : Finset (A →* ℂˣ),
      (∀ χ, χ ∈ S ↔ characterSubspace σ χ ≠ ⊥) ∧
      (⨆ χ ∈ S, characterSubspace σ χ = ⊤) ∧
      Module.finrank ℂ U = ∑ χ ∈ S, Module.finrank ℂ (characterSubspace σ χ) := by
  classical
  obtain ⟨S, hS_ne, hS_top⟩ := exists_finset_characterSubspace_eq_top (Module.finrank ℂ U) U rfl σ
  have hIndepAll := iSupIndep_characterSubspace σ
  have hInt : DirectSum.IsInternal (fun χ : S ↦ characterSubspace σ χ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (hIndepAll.comp Subtype.coe_injective) (by simpa [iSup_subtype] using hS_top)
  have hfin : Module.finrank ℂ U = ∑ χ ∈ S, Module.finrank ℂ (characterSubspace σ χ) := by
    have h1 := (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (fun χ : S ↦ characterSubspace σ χ.1)) hInt).finrank_eq
    rw [Module.finrank_directSum, Finset.univ_eq_attach,
      Finset.sum_attach S (fun χ ↦ Module.finrank ℂ (characterSubspace σ χ))] at h1
    exact h1.symm
  refine ⟨S, fun χ ↦ ⟨hS_ne χ, fun hne ↦ ?_⟩, hS_top, hfin⟩
  by_contra hnot
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact hv_ne (Submodule.disjoint_def.mp (hIndepAll.disjoint_biSup hnot) v hv_mem
    (hS_top ▸ Submodule.mem_top))

private lemma tmulConj_mem_characterSubspace {A V : Type*} [CommGroup A] [AddCommGroup V]
    [Module ℝ V] (σ : Representation ℝ A V) (χ : A →* ℂˣ) {u : ℂ ⊗[ℝ] V}
    (hu : u ∈ characterSubspace (Representation.baseChange ℂ σ) χ) :
    TauCeti.tmulConj V u ∈ characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) :=
  mem_characterSubspace.mpr fun a ↦ by
    rw [Representation.baseChange_apply, ← TauCeti.tmulConj_baseChange,
      ← Representation.baseChange_apply, mem_characterSubspace.mp hu a, map_smulₛₗ, conjChar_apply]

private lemma finrank_characterSubspace_conjChar {A V : Type*} [CommGroup A] [AddCommGroup V]
    [Module ℝ V] (σ : Representation ℝ A V) (χ : A →* ℂˣ) :
    Module.finrank ℂ (characterSubspace (Representation.baseChange ℂ σ) (conjChar χ)) =
      Module.finrank ℂ (characterSubspace (Representation.baseChange ℂ σ) χ) := by
  let e : characterSubspace (Representation.baseChange ℂ σ) χ ≃ₛₗ[starRingEnd ℂ]
      characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) :=
    { toFun := fun u ↦ ⟨TauCeti.tmulConj V u.1, tmulConj_mem_characterSubspace σ χ u.2⟩
      invFun := fun w ↦ ⟨TauCeti.tmulConj V w.1, by
        have hw := tmulConj_mem_characterSubspace σ (conjChar χ) w.2
        rwa [conjChar_conjChar] at hw⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (TauCeti.tmulConj V) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smulₛₗ (TauCeti.tmulConj V) c u.1)
      left_inv := fun u ↦ Subtype.ext (TauCeti.tmulConj_tmulConj V u.1)
      right_inv := fun w ↦ Subtype.ext (TauCeti.tmulConj_tmulConj V w.1) }
  exact e.symm.finrank_eqₛₗ

private lemma eq_one_of_forall_char_apply_eq_one {A H V : Type*} [CommGroup A] [Group H]
    {φ : H →* MulAut A} (hφ : Function.Injective φ) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (A ⋊[φ] H) V) (hρ : Function.Injective ρ) (S : Finset (A →* ℂˣ))
    (hS_top : ⨆ χ ∈ S, characterSubspace (ρ.comp SemidirectProduct.inl) χ = ⊤)
    (h : H) (hfix : ∀ χ ∈ S, smulChar φ h χ = χ) : h = 1 := by
  have htriv : ∀ a : A, ρ (SemidirectProduct.inl ((φ h⁻¹) a * a⁻¹)) = 1 := fun a ↦ by
    set b : A := (φ h⁻¹) a * a⁻¹
    have htop_le : (⊤ : Submodule ℂ V) ≤
        LinearMap.ker (ρ (SemidirectProduct.inl b) - LinearMap.id) := by
      rw [← hS_top]
      refine iSup₂_le fun χ hχ v hv ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      have hcb : χ b = 1 := by
        have h1 : χ ((φ h⁻¹) a) = χ a := by
          simpa [smulChar_apply] using DFunLike.congr_fun (hfix χ hχ) a
        rw [map_mul, h1, map_inv, mul_inv_cancel]
      simpa [hcb] using mem_characterSubspace.mp hv b
    ext v
    have hv := htop_le (Submodule.mem_top (x := v))
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
  have hφ_eq : φ h⁻¹ = 1 := MulEquiv.ext fun a ↦
    mul_inv_eq_one.mp (SemidirectProduct.inl_injective
      ((hρ ((htriv a).trans (map_one ρ).symm)).trans (map_one _).symm))
  exact inv_eq_one.mp (hφ (hφ_eq.trans (map_one φ).symm))

private lemma gtTwoCount_le_length_invariantFactors_sq {A : Type*} [CommGroup A] [Finite A] :
    CommGroup.gtTwoCount A ≤
      (CommGroup.invariantFactors (powMonoidHom (α := A) 2).range).length := by
  let d := CommGroup.invariantFactors A
  have hd : AddCommGroup.IsInvariantFactorChain d :=
    CommGroup.isInvariantFactorChain_invariantFactors A
  let s := CommGroup.twoCount A
  let t := CommGroup.gtTwoCount A
  have hst : s + t = d.length := CommGroup.twoCount_add_gtTwoCount A
  have hd_gt2 : ∀ j : Fin t, 2 < d[s + j.1] := fun j ↦ by
    by_contra hle
    have h1 : 1 < d[s + j.1] := hd.one_lt (List.getElem_mem _)
    have heq2 : d[s + j.1] = 2 := by omega
    have htake : d.take (s + j.1 + 1) = List.replicate (s + j.1 + 1) 2 := by
      refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
      rw [List.getElem_take, List.getElem_replicate]
      have hk_le : k ≤ s + j.1 := by simp only [List.length_take] at hk₁; omega
      have hkdvd : d[k] ∣ d[s + j.1] :=
        hd.dvd_of_le (i := ⟨k, by omega⟩) (j := ⟨s + j.1, by omega⟩) (Fin.mk_le_mk.mpr hk_le)
      have hk1 : 1 < d[k] := hd.one_lt (List.getElem_mem _)
      have hk2 : d[k] ≤ 2 := Nat.le_of_dvd (by decide) (heq2 ▸ hkdvd)
      omega
    have hcnt := (List.take_prefix (s + j.1 + 1) d).count_le 2
    rw [htake, List.count_replicate_self, ← CommGroup.twoCount_def A] at hcnt
    omega
  let L : List ℕ := List.ofFn fun j : Fin t ↦ d[s + j.1] / Nat.gcd (d[s + j.1]) 2
  have hL_len : L.length = t := List.length_ofFn
  have hL_chain : AddCommGroup.IsInvariantFactorChain L := by
    rw [AddCommGroup.isInvariantFactorChain_iff]
    refine ⟨fun x hx ↦ ?_, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hgt : 2 < d[s + j.1] := hd_gt2 j
      have hg_le : Nat.gcd (d[s + j.1]) 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ 2)
      have hg_pos : 0 < Nat.gcd (d[s + j.1]) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
      rcases lt_or_eq_of_le hg_le with hg1 | hg2
      · rw [show Nat.gcd (d[s + j.1]) 2 = 1 by omega, Nat.div_one]; omega
      · have h2dvd : 2 ∣ d[s + j.1] := by rw [← hg2]; exact Nat.gcd_dvd_left _ 2
        obtain ⟨k, hk⟩ := h2dvd
        rw [hg2, hk, Nat.mul_div_cancel_left _ (by decide)]
        omega
    · have _hi1 : i < t := by rw [← hL_len]; omega
      have _hi2 : i + 1 < t := by rw [← hL_len]; omega
      simp only [L, List.getElem_ofFn]
      set a := d[s + i]
      set b := d[s + (i + 1)]
      have hab : a ∣ b := hd.dvd_of_le (i := ⟨s + i, by omega⟩) (j := ⟨s + (i + 1), by omega⟩)
        (Fin.mk_le_mk.mpr (by omega))
      have hga_pos : 0 < Nat.gcd a 2 := Nat.gcd_pos_of_pos_right _ (by decide)
      have hga_le : Nat.gcd a 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right a 2)
      have hga_dvd_gb : Nat.gcd a 2 ∣ Nat.gcd b 2 :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left a 2).trans hab) (Nat.gcd_dvd_right a 2)
      rcases lt_or_eq_of_le hga_le with hga1 | hga2
      · have hga1' : Nat.gcd a 2 = 1 := by omega
        rw [hga1', Nat.div_one]
        have hcop : Nat.Coprime a (Nat.gcd b 2) :=
          Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right b 2) hga1'
        have hmul : a ∣ b / Nat.gcd b 2 * Nat.gcd b 2 := by
          rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left b 2)]
        exact hcop.dvd_of_dvd_mul_right hmul
      · have hgb2 : Nat.gcd b 2 = 2 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right b 2) (by rwa [hga2] at hga_dvd_gb)
        rw [hga2, hgb2]
        obtain ⟨k, hk⟩ := hab
        obtain ⟨u, hu⟩ : 2 ∣ a := by rw [← hga2]; exact Nat.gcd_dvd_left a 2
        exact ⟨k, by rw [hk, hu, mul_assoc, Nat.mul_div_cancel_left _ (by decide),
          Nat.mul_div_cancel_left _ (by decide)]⟩
  obtain ⟨e⟩ : Nonempty (A ≃* ∀ i : Fin d.length, Multiplicative (ZMod d[i])) :=
    CommGroup.nonempty_mulEquiv_invariantFactors A
  have hdvd_L : ∀ j : Fin L.length, L[j] ∣ d[s + j.1]'(by omega) := fun j ↦ by
    have hj : j.1 < t := by omega
    change L[j.1] ∣ d[s + j.1]
    simp only [L, List.getElem_ofFn]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ 2)
  have hne_L : ∀ j : Fin L.length, NeZero L[j] := fun j ↦
    ⟨(hL_chain.pos (List.getElem_mem j.2)).ne'⟩
  have hne_d : ∀ j : Fin L.length, NeZero (d[s + j.1]'(by omega)) := fun j ↦
    ⟨(hd.pos (List.getElem_mem (by omega))).ne'⟩
  let g : A →* (∀ j : Fin L.length, Multiplicative (ZMod L[j])) :=
    { toFun := fun a j ↦
        (ZMod.castHom (hdvd_L j) (ZMod L[j])).toAddMonoidHom.toMultiplicative
          (e a ⟨s + j.1, by omega⟩)
      map_one' := funext fun j ↦ by simp
      map_mul' := fun a b ↦ funext fun j ↦ by
        simp only [map_mul, Pi.mul_apply] }
  have hg_surj : Function.Surjective g := fun y ↦ by
    have hsurj_j : ∀ j : Fin L.length,
        ∃ z : Multiplicative (ZMod (d[s + j.1]'(by omega))),
          (ZMod.castHom (hdvd_L j) (ZMod L[j])).toAddMonoidHom.toMultiplicative z = y j :=
      fun j ↦ by
        obtain ⟨u, hu⟩ := ZMod.ringHom_surjective (ZMod.castHom (hdvd_L j) (ZMod L[j]))
          (Multiplicative.toAdd (y j))
        exact ⟨Multiplicative.ofAdd u, by simpa using congrArg Multiplicative.ofAdd hu⟩
    choose z hz using hsurj_j
    let x : ∀ i : Fin d.length, Multiplicative (ZMod d[i]) := fun i ↦
      if hi : s ≤ i.1 then
        (ZMod.ringEquivCongr (show d[s + (i.1 - s)]'(by omega) = d[i] by
          congr 1; omega)).toAddEquiv.toMultiplicative (z ⟨i.1 - s, by omega⟩)
      else 1
    refine ⟨e.symm x, funext fun j ↦ ?_⟩
    have hj_s : s ≤ (⟨s + j.1, by omega⟩ : Fin d.length).1 := Nat.le_add_right s j.1
    have hidx : (⟨(⟨s + j.1, by omega⟩ : Fin d.length).1 - s, by omega⟩ : Fin L.length) = j :=
      Fin.ext (by simp)
    have hcast : ∀ (j' : Fin L.length) (hj' : j' = j)
        (h : d[s + j'.1]'(by omega) = d[s + j.1]'(by omega)),
        (ZMod.ringEquivCongr h).toAddEquiv.toMultiplicative (z j') = z j := by
      rintro j' rfl h
      exact congrArg Multiplicative.ofAdd (ZMod.ringEquivCongr_refl_apply _)
    calc g (e.symm x) j
        = (ZMod.castHom (hdvd_L j) (ZMod L[j])).toAddMonoidHom.toMultiplicative
            (x ⟨s + j.1, by omega⟩) := by simp [g]
      _ = (ZMod.castHom (hdvd_L j) (ZMod L[j])).toAddMonoidHom.toMultiplicative (z j) := by
            rw [show x ⟨s + j.1, by omega⟩ =
                (ZMod.ringEquivCongr _).toAddEquiv.toMultiplicative (z ⟨s + j.1 - s, by omega⟩)
              from dite_eq_left hj_s, hcast ⟨s + j.1 - s, by omega⟩ hidx]
      _ = y j := hz j
  have hker : (powMonoidHom (α := A) 2).ker ≤ g.ker := fun a ha ↦ by
    rw [MonoidHom.mem_ker] at ha ⊢
    funext j
    have hj_t : j.1 < t := by omega
    set k := d[s + j.1]'(by omega)
    have : NeZero k := hne_d j
    have hpow : e (a ^ 2) ⟨s + j.1, by omega⟩ = 1 := by
      change e ((powMonoidHom (α := A) 2) a) ⟨s + j.1, by omega⟩ = 1
      rw [ha, map_one]; rfl
    set x : ZMod k := Multiplicative.toAdd (e a ⟨s + j.1, by omega⟩)
    have h2x : ((2 * x.val : ℕ) : ZMod k) = 0 := by
      have hadd : x + x = 0 := by
        have := congrArg Multiplicative.toAdd hpow
        simpa [pow_two, x] using this
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_mul, hadd]
    have hk_dvd : k ∣ 2 * x.val := (ZMod.natCast_eq_zero_iff (2 * x.val) k).mp h2x
    have hgcd_pos : 0 < Nat.gcd k 2 := Nat.gcd_pos_of_pos_right k (by decide)
    have hq_dvd_mul : k / Nat.gcd k 2 ∣ 2 / Nat.gcd k 2 * x.val := by
      have h1 : k / Nat.gcd k 2 * Nat.gcd k 2 ∣ 2 / Nat.gcd k 2 * x.val * Nat.gcd k 2 := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left k 2), mul_right_comm,
          Nat.div_mul_cancel (Nat.gcd_dvd_right k 2)]
        exact hk_dvd
      exact (Nat.mul_dvd_mul_iff_right hgcd_pos).mp h1
    have hq_dvd : k / Nat.gcd k 2 ∣ x.val :=
      (Nat.coprime_div_gcd_div_gcd hgcd_pos).dvd_of_dvd_mul_left hq_dvd_mul
    have hcast0 : ZMod.castHom (hdvd_L j) (ZMod L[j]) x = 0 := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      have hLj : L[j] = k / Nat.gcd k 2 := by simp [L, k]
      rwa [hLj]
    simpa [g, x] using congrArg Multiplicative.ofAdd hcast0
  let qHom : (powMonoidHom (α := A) 2).range →* (∀ j : Fin L.length, Multiplicative (ZMod L[j])) :=
    (QuotientGroup.lift _ g hker).comp
      (QuotientGroup.quotientKerEquivRange (powMonoidHom (α := A) 2)).symm.toMonoidHom
  have hq_surj : Function.Surjective qHom := fun y ↦ by
    obtain ⟨a, rfl⟩ := hg_surj y
    refine ⟨⟨a ^ 2, a, rfl⟩, ?_⟩
    simp only [qHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hsymm : (QuotientGroup.quotientKerEquivRange (powMonoidHom (α := A) 2)).symm
        ⟨a ^ 2, a, rfl⟩ = QuotientGroup.mk a := by
      apply (QuotientGroup.quotientKerEquivRange (powMonoidHom (α := A) 2)).injective
      rw [MulEquiv.apply_symm_apply]; rfl
    rw [hsymm]; rfl
  have hlen := CommGroup.invariantFactors_length_le_of_surjective qHom hq_surj
  have hinv_L : CommGroup.invariantFactors (∀ j : Fin L.length, Multiplicative (ZMod L[j])) = L :=
    CommGroup.invariantFactors_eq_iff.mpr ⟨hL_chain, ⟨MulEquiv.refl _⟩⟩
  rw [hinv_L, hL_len] at hlen
  exact hlen

private def applyCharSign {A : Type*} [Monoid A] (b : Multiplicative (ZMod 2)) (χ : A →* ℂˣ) :
    A →* ℂˣ :=
  if b = 1 then χ else conjChar χ

private lemma applyCharSign_mul {A : Type*} [Monoid A] (b₁ b₂ : Multiplicative (ZMod 2))
    (χ : A →* ℂˣ) :
    applyCharSign (b₁ * b₂) χ = applyCharSign b₁ (applyCharSign b₂ χ) := by
  have hcases : ∀ b : Multiplicative (ZMod 2), b = 1 ∨ b = Multiplicative.ofAdd 1 := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  rcases hcases b₁ with rfl | rfl <;> rcases hcases b₂ with rfl | rfl
  · simp [applyCharSign]
  · simp [applyCharSign, hne]
  · simp [applyCharSign, hne]
  · simp [applyCharSign, h11, hne]

private lemma smulChar_applyCharSign {A H : Type*} [Monoid A] [Group H] (φ : H →* MulAut A)
    (h : H) (b : Multiplicative (ZMod 2)) (χ : A →* ℂˣ) :
    smulChar φ h (applyCharSign b χ) = applyCharSign b (smulChar φ h χ) := by
  unfold applyCharSign; split_ifs <;> simp

private lemma applyCharSign_injective_of_ne {A : Type*} [Monoid A] {χ : A →* ℂˣ}
    (hχ : conjChar χ ≠ χ) :
    Function.Injective (fun b : Multiplicative (ZMod 2) ↦ applyCharSign b χ) := by
  have hcases : ∀ b : Multiplicative (ZMod 2), b = 1 ∨ b = Multiplicative.ofAdd 1 := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  intro b₁ b₂ h
  rcases hcases b₁ with rfl | rfl <;> rcases hcases b₂ with rfl | rfl
  · rfl
  · simp only [applyCharSign, ↓reduceIte, hne] at h; exact absurd h.symm hχ
  · simp only [applyCharSign, ↓reduceIte, hne] at h; exact absurd h hχ
  · rfl

private def diagCharRep {A ι : Type*} [CommGroup A] (f : ι → (A →* ℂˣ)) :
    Representation ℂ A (ι → ℂ) where
  toFun a :=
    { toFun := fun v i ↦ (f i a : ℂ) * v i
      map_add' := fun u v ↦ funext fun i ↦ mul_add _ (u i) (v i)
      map_smul' := fun c v ↦ funext fun i ↦ by
        change (f i a : ℂ) * (c * v i) = c * ((f i a : ℂ) * v i); ring }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by simp
  map_mul' a b := LinearMap.ext fun v ↦ funext fun i ↦ by
    change (f i (a * b) : ℂ) * v i = (f i a : ℂ) * ((f i b : ℂ) * v i)
    rw [map_mul, Units.val_mul, mul_assoc]

private lemma diagCharRep_eq_one_iff {A ι : Type*} [CommGroup A] (f : ι → (A →* ℂˣ)) (a : A) :
    diagCharRep f a = 1 ↔ ∀ i : ι, f i a = 1 := by
  classical
  constructor
  · intro h i
    have hi := congrArg (fun g : Module.End ℂ (ι → ℂ) ↦ g (Pi.single i 1) i) h
    have hi' : (f i a : ℂ) * (Pi.single i (1 : ℂ) : ι → ℂ) i =
        (Pi.single i (1 : ℂ) : ι → ℂ) i := hi
    rw [Pi.single_eq_same, mul_one] at hi'
    exact Units.ext hi'
  · intro hall
    ext v i
    change (f i a : ℂ) * v i = v i
    rw [hall i, Units.val_one, one_mul]

/-- **Real split-extension decorated signed-permutation embedding**: if $A$ is a finite commutative
group, $H$ acts faithfully on $A$ via $\varphi : H \hookrightarrow \mathrm{Aut}(A)$, and
$\rho : A \rtimes_\varphi H \to \mathrm{GL}_{\mathbb{R}}(V)$ is a faithful finite-dimensional real
representation, then there exist $p, q \in \mathbb{N}$ and an injective homomorphism
$\psi : H \hookrightarrow \mathrm{DecoratedSignedPerm}(p, q)$ such that
$\dim_{\mathbb{R}} V = p + 2q$, $c_2(A) + c_{>2}(A) \le p + q$, and $c_{>2}(A) \le q$. -/
theorem exists_injective_decoratedSignedPerm_of_semidirect_real
    {A H : Type*} [CommGroup A] [Group H] [Finite A]
    {φ : H →* MulAut A} (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ (A ⋊[φ] H) V) (hρ : Function.Injective ρ) :
    ∃ (p q : ℕ) (ψ : H →* DecoratedSignedPerm p q),
      Function.Injective ψ ∧
      Module.finrank ℝ V = p + 2 * q ∧
      CommGroup.twoCount A + CommGroup.gtTwoCount A ≤ p + q ∧
      CommGroup.gtTwoCount A ≤ q := by
  classical
  let ρC : Representation ℂ (A ⋊[φ] H) (ℂ ⊗[ℝ] V) := Representation.baseChange ℂ ρ
  have hρC : Function.Injective ρC := baseChange_complex_injective hρ
  let σ : Representation ℝ A V := ρ.comp SemidirectProduct.inl
  let σC : Representation ℂ A (ℂ ⊗[ℝ] V) := ρC.comp SemidirectProduct.inl
  have hσC_eq : σC = Representation.baseChange ℂ σ := (Representation.baseChange_comp ρ _).symm
  obtain ⟨S, hS_mem, hS_top, hS_fin⟩ := characterSubspace_finset_spec σC
  have hconj_dim : ∀ χ : A →* ℂˣ,
      Module.finrank ℂ (characterSubspace σC (conjChar χ)) =
        Module.finrank ℂ (characterSubspace σC χ) := fun χ ↦ by
    rw [hσC_eq]; exact finrank_characterSubspace_conjChar σ χ
  have hconj_mem : ∀ χ : A →* ℂˣ, conjChar χ ∈ S ↔ χ ∈ S := fun χ ↦ by
    rw [hS_mem, hS_mem, ← not_iff_not]
    simp only [not_not, ← Submodule.finrank_eq_zero (R := ℂ)]
    exact (hconj_dim χ).congr_left
  have hsmul_mem : ∀ (h : H) (χ : A →* ℂˣ), smulChar φ h χ ∈ S ↔ χ ∈ S := fun h χ ↦ by
    rw [hS_mem, hS_mem, ← not_iff_not]
    simp only [not_not, ← Submodule.finrank_eq_zero (R := ℂ)]
    exact (finrank_characterSubspace_smulChar ρC h χ).congr_left
  let S₁ : Finset (A →* ℂˣ) := S.filter (fun χ ↦ conjChar χ = χ)
  let S₂ : Finset (A →* ℂˣ) := S.filter (fun χ ↦ conjChar χ ≠ χ)
  let U₂ : Finset (Sym2 (A →* ℂˣ)) := S₂.image (fun χ ↦ s(χ, conjChar χ))
  have hS₂_conj : ∀ {χ : A →* ℂˣ}, χ ∈ S₂ → conjChar χ ∈ S₂ := fun {χ} hχ ↦ by
    simp only [S₂, Finset.mem_filter] at hχ ⊢
    exact ⟨(hconj_mem χ).mpr hχ.1, by rw [conjChar_conjChar]; exact hχ.2.symm⟩
  let rep : U₂ → (A →* ℂˣ) := fun u ↦ Classical.choose (Finset.mem_image.mp u.2)
  have hrep_mem : ∀ u : U₂, rep u ∈ S₂ := fun u ↦
    (Classical.choose_spec (Finset.mem_image.mp u.2)).1
  have hrep_mk : ∀ u : U₂, s(rep u, conjChar (rep u)) = u.1 := fun u ↦
    (Classical.choose_spec (Finset.mem_image.mp u.2)).2
  have hrep_ne : ∀ u : U₂, conjChar (rep u) ≠ rep u := fun u ↦ (Finset.mem_filter.mp (hrep_mem u)).2
  have hrep_S : ∀ u : U₂, rep u ∈ S := fun u ↦ (Finset.mem_filter.mp (hrep_mem u)).1
  have hdim_VC : Module.finrank ℂ (ℂ ⊗[ℝ] V) = Module.finrank ℝ V := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
  let p₀ : ℕ := S₁.card
  let q₀ : ℕ := U₂.card
  let p : ℕ := ∑ χ ∈ S₁, Module.finrank ℂ (characterSubspace σC χ)
  let q : ℕ := ∑ u : U₂, Module.finrank ℂ (characterSubspace σC (rep u))
  have hp₀_le : p₀ ≤ p := by
    have hpos : ∀ χ ∈ S₁, 1 ≤ Module.finrank ℂ (characterSubspace σC χ) := fun χ hχ ↦
      have : Nontrivial (characterSubspace σC χ) :=
        Submodule.nontrivial_iff_ne_bot.mpr ((hS_mem χ).mp (Finset.mem_filter.mp hχ).1)
      Module.finrank_pos
    simpa [p₀, p] using Finset.sum_le_sum hpos
  have hq₀_le : q₀ ≤ q := by
    have hpos : ∀ u ∈ (Finset.univ : Finset U₂),
        1 ≤ Module.finrank ℂ (characterSubspace σC (rep u)) := fun u _ ↦
      have : Nontrivial (characterSubspace σC (rep u)) :=
        Submodule.nontrivial_iff_ne_bot.mpr ((hS_mem (rep u)).mp (hrep_S u))
      Module.finrank_pos
    simpa [q₀, q] using Finset.sum_le_sum hpos
  have hsum_S₂ : ∑ χ ∈ S₂, Module.finrank ℂ (characterSubspace σC χ) = 2 * q := by
    have hfib : ∑ χ ∈ S₂, Module.finrank ℂ (characterSubspace σC χ) =
        ∑ u ∈ U₂, ∑ χ ∈ S₂.filter (fun χ ↦ s(χ, conjChar χ) = u),
          Module.finrank ℂ (characterSubspace σC χ) :=
      (Finset.sum_fiberwise_of_maps_to (fun χ hχ ↦ Finset.mem_image_of_mem _ hχ) _).symm
    rw [hfib, ← Finset.sum_attach U₂, two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpair : S₂.filter (fun χ ↦ s(χ, conjChar χ) = u.1) = {rep u, conjChar (rep u)} := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hmk⟩
        rw [← hrep_mk u, Sym2.eq_iff] at hmk
        rcases hmk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨hrep_mem u, hrep_mk u⟩
        · exact ⟨hS₂_conj (hrep_mem u), by rw [conjChar_conjChar, Sym2.eq_swap, hrep_mk u]⟩
    rw [hpair, Finset.sum_pair (hrep_ne u).symm, hconj_dim]
  have hdim_eq : Module.finrank ℝ V = p + 2 * q := by
    rw [← hdim_VC, hS_fin, ← Finset.sum_filter_add_sum_filter_not S (fun χ ↦ conjChar χ = χ)]
    exact congrArg (p + ·) hsum_S₂
  have hS₁_smul : ∀ (h : H) (χ : A →* ℂˣ), smulChar φ h χ ∈ S₁ ↔ χ ∈ S₁ := fun h χ ↦ by
    simp only [S₁, Finset.mem_filter, hsmul_mem, and_congr_right_iff]
    intro _; rw [conjChar_smulChar]; exact (smulChar_injective φ h).eq_iff
  have hS₂_smul : ∀ (h : H) (χ : A →* ℂˣ), smulChar φ h χ ∈ S₂ ↔ χ ∈ S₂ := fun h χ ↦ by
    simp only [S₂, Finset.mem_filter, hsmul_mem, and_congr_right_iff]
    intro _; rw [conjChar_smulChar]; exact not_congr (smulChar_injective φ h).eq_iff
  have hU₂_smul : ∀ (h : H) (u : U₂), Sym2.map (smulChar φ h) u.1 ∈ U₂ := fun h u ↦ by
    rw [← hrep_mk u, Sym2.map_mk, ← conjChar_smulChar]
    exact Finset.mem_image_of_mem _ ((hS₂_smul h (rep u)).mpr (hrep_mem u))
  let actU₂ : H → U₂ → U₂ := fun h u ↦ ⟨Sym2.map (smulChar φ h) u.1, hU₂_smul h u⟩
  have hactU₂_one : ∀ u : U₂, actU₂ 1 u = u := fun u ↦ Subtype.ext <| by
    change Sym2.map (smulChar φ 1) u.1 = u.1
    rw [show smulChar (k := ℂ) φ 1 = id from funext (smulChar_one φ), Sym2.map_id]
    rfl
  have hactU₂_mul : ∀ (h₁ h₂ : H) (u : U₂), actU₂ (h₁ * h₂) u = actU₂ h₁ (actU₂ h₂ u) :=
    fun h₁ h₂ u ↦ Subtype.ext <| by
      change Sym2.map (smulChar φ (h₁ * h₂)) u.1 =
        Sym2.map (smulChar φ h₁) (Sym2.map (smulChar φ h₂) u.1)
      rw [show smulChar (k := ℂ) φ (h₁ * h₂) = smulChar φ h₁ ∘ smulChar φ h₂ from
        funext (smulChar_mul φ h₁ h₂), Sym2.map_map]
  let orient : H → U₂ → Multiplicative (ZMod 2) := fun h v ↦
    if smulChar φ h (rep (actU₂ h⁻¹ v)) = rep v then 1 else Multiplicative.ofAdd 1
  have horient_spec : ∀ (h : H) (v : U₂),
      smulChar φ h (rep (actU₂ h⁻¹ v)) = applyCharSign (orient h v) (rep v) := fun h v ↦ by
    have hmk : s(smulChar φ h (rep (actU₂ h⁻¹ v)),
        conjChar (smulChar φ h (rep (actU₂ h⁻¹ v)))) = s(rep v, conjChar (rep v)) := by
      rw [hrep_mk v, conjChar_smulChar, ← Sym2.map_mk (smulChar φ h), hrep_mk (actU₂ h⁻¹ v)]
      have hact := congrArg Subtype.val (hactU₂_mul h h⁻¹ v)
      rw [mul_inv_cancel, hactU₂_one] at hact
      exact hact.symm
    rw [Sym2.eq_iff] at hmk
    by_cases heq : smulChar φ h (rep (actU₂ h⁻¹ v)) = rep v
    · simp [orient, heq, applyCharSign]
    · have hconj : smulChar φ h (rep (actU₂ h⁻¹ v)) = conjChar (rep v) :=
        hmk.elim (fun h1 ↦ absurd h1.1 heq) fun h2 ↦ h2.1
      have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp only [orient, ite_eq_right heq, applyCharSign, ite_eq_right hne1, hconj]
  have horient_one : ∀ v : U₂, orient 1 v = 1 := fun v ↦ by
    simp [orient, inv_one, hactU₂_one, smulChar_one]
  have horient_mul : ∀ (h₁ h₂ : H) (v : U₂),
      orient (h₁ * h₂) v = orient h₁ v * orient h₂ (actU₂ h₁⁻¹ v) := fun h₁ h₂ v ↦ by
    apply applyCharSign_injective_of_ne (hrep_ne v)
    change applyCharSign (orient (h₁ * h₂) v) (rep v) =
      applyCharSign (orient h₁ v * orient h₂ (actU₂ h₁⁻¹ v)) (rep v)
    rw [← horient_spec (h₁ * h₂) v, mul_inv_rev, hactU₂_mul h₂⁻¹ h₁⁻¹ v, smulChar_mul,
      horient_spec h₂ (actU₂ h₁⁻¹ v), smulChar_applyCharSign, horient_spec h₁ v,
      ← applyCharSign_mul, mul_comm]
  let e₁ : S₁ ≃ Fin p₀ := (Fintype.equivFin S₁).trans (finCongr (Fintype.card_coe S₁))
  let e₂ : U₂ ≃ Fin q₀ := (Fintype.equivFin U₂).trans (finCongr (Fintype.card_coe U₂))
  let permS₁ : H →* Equiv.Perm S₁ :=
    { toFun := fun h ↦
        { toFun := fun χ ↦ ⟨smulChar φ h χ.1, (hS₁_smul h χ.1).mpr χ.2⟩
          invFun := fun χ ↦ ⟨smulChar φ h⁻¹ χ.1, (hS₁_smul h⁻¹ χ.1).mpr χ.2⟩
          left_inv := fun χ ↦ Subtype.ext (by simp [← smulChar_mul])
          right_inv := fun χ ↦ Subtype.ext (by simp [← smulChar_mul]) }
      map_one' := by ext χ; simp
      map_mul' := fun h₁ h₂ ↦ by ext χ; simp }
  let permU₂ : H →* Equiv.Perm U₂ :=
    { toFun := fun h ↦
        { toFun := actU₂ h, invFun := actU₂ h⁻¹
          left_inv := fun u ↦ by rw [← hactU₂_mul, inv_mul_cancel, hactU₂_one]
          right_inv := fun u ↦ by rw [← hactU₂_mul, mul_inv_cancel, hactU₂_one] }
      map_one' := Equiv.Perm.ext fun u ↦ hactU₂_one u
      map_mul' := fun h₁ h₂ ↦ Equiv.Perm.ext fun u ↦ hactU₂_mul h₁ h₂ u }
  let perm₁ : H →* Equiv.Perm (Fin p₀) := e₁.permCongrHom.toMonoidHom.comp permS₁
  let perm₂ : H →* Equiv.Perm (Fin q₀) := e₂.permCongrHom.toMonoidHom.comp permU₂
  let ψ₀ : H →* DecoratedSignedPerm p₀ q₀ :=
    { toFun := fun h ↦ ⟨fun j ↦ orient h (e₂.symm j), (perm₁ h, perm₂ h)⟩
      map_one' := SemidirectProduct.ext (funext fun j ↦ horient_one (e₂.symm j))
        (Prod.ext (map_one perm₁) (map_one perm₂))
      map_mul' := fun h₁ h₂ ↦ SemidirectProduct.ext (funext fun j ↦ by
        simp only [SemidirectProduct.mul_left, Pi.mul_apply, decoratedSignedPermAction_apply]
        have hinv : e₂.symm ((perm₂ h₁)⁻¹ j) = actU₂ h₁⁻¹ (e₂.symm j) := by
          rw [← map_inv]; exact e₂.symm_apply_apply _
        rw [hinv]
        exact horient_mul h₁ h₂ (e₂.symm j))
        (Prod.ext (map_mul perm₁ h₁ h₂) (map_mul perm₂ h₁ h₂)) }
  have hψ₀_inj : Function.Injective ψ₀ := by
    rw [injective_iff_map_eq_one]
    intro h hh
    refine eq_one_of_forall_char_apply_eq_one hφ ρC hρC S hS_top h fun χ hχ ↦ ?_
    by_cases hreal : conjChar χ = χ
    · have hpS1 : permS₁ h = 1 :=
        e₁.permCongrHom.injective
          ((congrArg (fun x : DecoratedSignedPerm p₀ q₀ ↦ x.right.1) hh).trans (map_one _).symm)
      exact congrArg Subtype.val (DFunLike.congr_fun hpS1 ⟨χ, Finset.mem_filter.mpr ⟨hχ, hreal⟩⟩)
    · let u : U₂ :=
        ⟨s(χ, conjChar χ), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hχ, hreal⟩)⟩
      have hpU2 : permU₂ h = 1 :=
        e₂.permCongrHom.injective
          ((congrArg (fun x : DecoratedSignedPerm p₀ q₀ ↦ x.right.2) hh).trans (map_one _).symm)
      have hact_u : actU₂ h⁻¹ u = u := by
        have hpU2_inv : permU₂ h⁻¹ = 1 := by rw [map_inv, hpU2, inv_one]
        exact DFunLike.congr_fun hpU2_inv u
      have hor_u : orient h u = 1 := by
        have hl := congrFun (congrArg SemidirectProduct.left hh) (e₂ u)
        simpa [ψ₀] using hl
      have hfix_rep : smulChar φ h (rep u) = rep u := by
        have hs := horient_spec h u
        rw [hact_u, hor_u] at hs
        exact hs
      rcases Sym2.eq_iff.mp (hrep_mk u).symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact hfix_rep
      · rw [h1, ← conjChar_smulChar, hfix_rep]
  have ha_eq_one_of_chars : ∀ a : A, (∀ χ ∈ S, χ a = 1) → a = 1 := fun a hall ↦ by
    have hσa : σC a = 1 := by
      have htop_le : (⊤ : Submodule ℂ (ℂ ⊗[ℝ] V)) ≤ LinearMap.ker (σC a - LinearMap.id) := by
        rw [← hS_top]
        refine iSup₂_le fun χ hχ v hv ↦ ?_
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        simpa [hall χ hχ] using mem_characterSubspace.mp hv a
      refine LinearMap.ext fun v ↦ ?_
      have hv := htop_le (Submodule.mem_top (x := v))
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact SemidirectProduct.inl_injective
      ((hρC (hσa.trans (map_one ρC).symm)).trans (map_one _).symm)
  have hsum_bound : CommGroup.twoCount A + CommGroup.gtTwoCount A ≤ p₀ + q₀ := by
    let f : (S₁ ⊕ U₂) → (A →* ℂˣ) := Sum.elim Subtype.val rep
    have hinj : Function.Injective (diagCharRep f) := by
      rw [injective_iff_map_eq_one]
      intro a ha
      rw [diagCharRep_eq_one_iff] at ha
      refine ha_eq_one_of_chars a fun χ hχ ↦ ?_
      by_cases hreal : conjChar χ = χ
      · exact ha (Sum.inl ⟨χ, Finset.mem_filter.mpr ⟨hχ, hreal⟩⟩)
      · let u : U₂ :=
          ⟨s(χ, conjChar χ), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hχ, hreal⟩)⟩
        have hrep1 : rep u a = 1 := ha (Sum.inr u)
        rcases Sym2.eq_iff.mp (hrep_mk u).symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact hrep1
        · rw [h1]; ext; rw [conjChar_apply, hrep1, Units.val_one, map_one]
    have hle := length_invariantFactors_le_finrank_of_faithful_complex (diagCharRep f) hinj
    rw [← CommGroup.twoCount_add_gtTwoCount A, Module.finrank_pi_fintype,
      Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one, Finset.card_univ,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hle
    exact hle
  have hq_bound : CommGroup.gtTwoCount A ≤ q₀ := by
    let A2 := (powMonoidHom (α := A) 2).range
    let f₂ : U₂ → (A2 →* ℂˣ) := fun u ↦ (rep u).comp A2.subtype
    have hchi_sq : ∀ (χ : S₁) (a : A), (χ.1 a) ^ 2 = 1 := fun χ a ↦ by
      have hm_pos : 0 < Monoid.exponent A := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
      have hpow_m : (χ.1 a : ℂ) ^ Monoid.exponent A = 1 := by
        have h1 : (χ.1 a) ^ Monoid.exponent A = 1 := by
          rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
        rw [← Units.val_one, ← Units.val_pow_eq_pow_val, h1]
      have hnorm := Complex.norm_eq_one_of_pow_eq_one hpow_m hm_pos.ne'
      have hconj_eq : (starRingEnd ℂ) (χ.1 a : ℂ) = (χ.1 a : ℂ) := by
        simpa [conjChar_apply] using congrArg (fun ψ : A →* ℂˣ ↦ (ψ a : ℂ))
          (Finset.mem_filter.mp χ.2).2
      have him : (χ.1 a : ℂ).im = 0 := by
        have := congrArg Complex.im hconj_eq; simp only [Complex.conj_im] at this; linarith
      have hcoe : (χ.1 a : ℂ) = ((χ.1 a : ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
      have habs : |(χ.1 a : ℂ).re| = 1 := by
        rw [hcoe, Complex.norm_real, Real.norm_eq_abs] at hnorm
        exact hnorm
      have hsq : (χ.1 a : ℂ).re ^ 2 = 1 := by
        rw [← sq_abs, habs, one_pow]
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hcoe, ← Complex.ofReal_pow,
        hsq, Complex.ofReal_one]
    have hinj₂ : Function.Injective (diagCharRep f₂) := by
      rw [injective_iff_map_eq_one]
      rintro ⟨b, a, rfl⟩ hb
      rw [diagCharRep_eq_one_iff] at hb
      refine Subtype.ext (ha_eq_one_of_chars (a ^ 2) fun χ hχ ↦ ?_)
      by_cases hreal : conjChar χ = χ
      · rw [map_pow]; exact hchi_sq ⟨χ, Finset.mem_filter.mpr ⟨hχ, hreal⟩⟩ a
      · let u : U₂ :=
          ⟨s(χ, conjChar χ), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hχ, hreal⟩)⟩
        have hrep1 : rep u (a ^ 2) = 1 := hb u
        rcases Sym2.eq_iff.mp (hrep_mk u).symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact hrep1
        · rw [h1]; ext; rw [conjChar_apply, hrep1, Units.val_one, map_one]
    have hle := (gtTwoCount_le_length_invariantFactors_sq (A := A)).trans
      (length_invariantFactors_le_finrank_of_faithful_complex (diagCharRep f₂) hinj₂)
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
      Finset.card_univ, Fintype.card_coe] at hle
    exact hle
  refine ⟨p, q, (DecoratedSignedPerm.castLE hp₀_le hq₀_le).comp ψ₀,
    (DecoratedSignedPerm.castLE_injective hp₀_le hq₀_le).comp hψ₀_inj,
    hdim_eq, by omega, by omega⟩

/-! ### 4. Geometric Orientation Sign for Two-Dimensional Real Representations -/

section TwoDimOrientation

/-- Every $2$-dimensional real representation $\sigma$ of a commutative group $A$ whose
complexification admits a nontrivial eigenspace for a non-real character $\chi$ admits a real
basis $(b_0, b_1)$ such that $1 \otimes b_0 + i \otimes b_1$ is a $\chi$-eigenvector. -/
theorem exists_eigenbasis_of_finrank_two {A W : Type*} [CommGroup A] [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 2)
    (σ : Representation ℝ A W) (χ : A →* ℂˣ) (hχ : conjChar χ ≠ χ)
    (hne : characterSubspace (Representation.baseChange ℂ σ) χ ≠ ⊥) :
    ∃ b : Basis (Fin 2) ℝ W,
      (1 : ℂ) ⊗ₜ[ℝ] b 0 + Complex.I ⊗ₜ[ℝ] b 1 ∈
        characterSubspace (Representation.baseChange ℂ σ) χ := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let e₀ : W := TauCeti.realPart W v
  let e₁ : W := TauCeti.imaginaryPart W v
  have hv_eq := TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart W v
  have hli : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let z : ℂ := ⟨c 0, -c 1⟩
    have hre : TauCeti.realPart W (z • v) = 0 := by
      rw [TauCeti.realPart_smul]
      change c 0 • e₀ - (-c 1) • e₁ = 0
      rw [neg_smul, sub_neg_eq_add]
      simpa [Fin.sum_univ_two] using hc
    have hconj : TauCeti.tmulConj W (z • v) = -(z • v) := by
      rw [TauCeti.tmulConj_eq_one_tmul_sub_I_tmul, hre, TensorProduct.tmul_zero, zero_sub]
      have hdecomp := TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart W (z • v)
      rw [hre, TensorProduct.tmul_zero, zero_add] at hdecomp
      rw [hdecomp]
    have hmem1 : z • v ∈ characterSubspace (Representation.baseChange ℂ σ) χ :=
      Submodule.smul_mem _ z hv_mem
    have hmem2 : z • v ∈ characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) := by
      have h := tmulConj_mem_characterSubspace σ χ hmem1
      rw [hconj] at h
      simpa using Submodule.neg_mem _ h
    have hdisj := (iSupIndep_characterSubspace (Representation.baseChange ℂ σ)).pairwiseDisjoint
      hχ.symm
    have hz0 : z = 0 :=
      (smul_eq_zero.mp (Submodule.disjoint_def.mp hdisj (z • v) hmem1 hmem2)).resolve_right hv_ne
    intro i
    fin_cases i
    · simpa [z] using congrArg Complex.re hz0
    · have him0 : -c 1 = 0 := by simpa [z] using congrArg Complex.im hz0
      exact neg_eq_zero.mp him0
  let b : Basis (Fin 2) ℝ W := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  refine ⟨b, ?_⟩
  have hb0 : b 0 = e₀ := by simp [b]
  have hb1 : b 1 = e₁ := by simp [b]
  rw [hb0, hb1]
  exact hv_eq.symm ▸ hv_mem

private lemma characterSubspace_eq_span_of_finrank_two {A W : Type*} [CommGroup A] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (b : Basis (Fin 2) ℝ W)
    (σ : Representation ℝ A W) (χ : A →* ℂˣ) (hχ : conjChar χ ≠ χ)
    (hv : (1 : ℂ) ⊗ₜ[ℝ] b 0 + Complex.I ⊗ₜ[ℝ] b 1 ∈
      characterSubspace (Representation.baseChange ℂ σ) χ) :
    characterSubspace (Representation.baseChange ℂ σ) χ =
      ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] b 0 + Complex.I ⊗ₜ[ℝ] b 1) ∧
    characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) =
      ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] b 0 - Complex.I ⊗ₜ[ℝ] b 1) ∧
    characterSubspace (Representation.baseChange ℂ σ) χ ⊔
      characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) = ⊤ := by
  let v : ℂ ⊗[ℝ] W := (1 : ℂ) ⊗ₜ[ℝ] b 0 + Complex.I ⊗ₜ[ℝ] b 1
  let v' : ℂ ⊗[ℝ] W := (1 : ℂ) ⊗ₜ[ℝ] b 0 - Complex.I ⊗ₜ[ℝ] b 1
  have hv'_eq : TauCeti.tmulConj W v = v' := by
    simp [v, v', map_add, TauCeti.tmulConj_tmul, sub_eq_add_neg, TensorProduct.neg_tmul]
  have hv' : v' ∈ characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) :=
    hv'_eq ▸ tmulConj_mem_characterSubspace σ χ hv
  have hv_ne : v ≠ 0 := fun h0 ↦
    b.ne_zero 0 (by simpa [v, TauCeti.realPart_tmul] using congrArg (TauCeti.realPart W) h0)
  have hv'_ne : v' ≠ 0 := fun h0 ↦
    b.ne_zero 0 (by simpa [v', TauCeti.realPart_tmul] using congrArg (TauCeti.realPart W) h0)
  have hdimC : Module.finrank ℂ (ℂ ⊗[ℝ] W) = 2 := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdisj := (iSupIndep_characterSubspace (Representation.baseChange ℂ σ)).pairwiseDisjoint
    hχ.symm
  have hdim_eq := finrank_characterSubspace_conjChar σ χ
  have hdim_sum : Module.finrank ℂ (characterSubspace (Representation.baseChange ℂ σ) χ) +
      Module.finrank ℂ (characterSubspace (Representation.baseChange ℂ σ) (conjChar χ)) =
      Module.finrank ℂ (characterSubspace (Representation.baseChange ℂ σ) χ ⊔
        characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) : Submodule ℂ (ℂ ⊗[ℝ] W)) :=
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).symm.trans (by simp [hdisj.eq_bot])
  have hdim_le : Module.finrank ℂ
      (characterSubspace (Representation.baseChange ℂ σ) χ ⊔
        characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) :
          Submodule ℂ (ℂ ⊗[ℝ] W)) ≤ 2 :=
    hdimC ▸ Submodule.finrank_le _
  have hdim_pos : 0 < Module.finrank ℂ (characterSubspace (Representation.baseChange ℂ σ) χ) := by
    have : Nontrivial (characterSubspace (Representation.baseChange ℂ σ) χ) :=
      ⟨⟨⟨v, hv⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hspan1 : (ℂ ∙ v) = characterSubspace (Representation.baseChange ℂ σ) χ :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      (by rw [finrank_span_singleton hv_ne]; omega)
  have hspan2 : (ℂ ∙ v') = characterSubspace (Representation.baseChange ℂ σ) (conjChar χ) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv')
      (by rw [finrank_span_singleton hv'_ne]; omega)
  exact ⟨hspan1.symm, hspan2.symm, Submodule.eq_top_of_finrank_eq (by omega)⟩

private lemma det_toMatrix_of_tmul_smul {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] (b₁ : Basis (Fin 2) ℝ W₁) (b₂ : Basis (Fin 2) ℝ W₂)
    (T : W₁ →ₗ[ℝ] W₂) (c : ℂ) (s : ℝ)
    (h : T.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] b₁ 0 + Complex.I ⊗ₜ[ℝ] b₁ 1) =
      c • ((1 : ℂ) ⊗ₜ[ℝ] b₂ 0 + Complex.I ⊗ₜ[ℝ] (s • b₂ 1))) :
    (LinearMap.toMatrix b₁ b₂ T).det = s * (c.re ^ 2 + c.im ^ 2) := by
  have htmul : (1 : ℂ) ⊗ₜ[ℝ] T (b₁ 0) + Complex.I ⊗ₜ[ℝ] T (b₁ 1) =
      (1 : ℂ) ⊗ₜ[ℝ] (c.re • b₂ 0 - c.im • (s • b₂ 1)) +
        Complex.I ⊗ₜ[ℝ] (c.re • (s • b₂ 1) + c.im • b₂ 0) := by
    rw [← TauCeti.smul_one_tmul_add_I_tmul W₂ c (b₂ 0) (s • b₂ 1), ← h, map_add,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  obtain ⟨hT0, hT1⟩ := (TauCeti.one_tmul_add_I_tmul_inj W₂).mp htmul
  have h00 : LinearMap.toMatrix b₁ b₂ T 0 0 = c.re := by
    simpa [LinearMap.toMatrix_apply, map_sub, map_smul] using congrArg (fun x ↦ b₂.repr x 0) hT0
  have h10 : LinearMap.toMatrix b₁ b₂ T 1 0 = -(c.im * s) := by
    simpa [LinearMap.toMatrix_apply, map_sub, map_smul] using congrArg (fun x ↦ b₂.repr x 1) hT0
  have h01 : LinearMap.toMatrix b₁ b₂ T 0 1 = c.im := by
    simpa [LinearMap.toMatrix_apply, map_add, map_smul] using congrArg (fun x ↦ b₂.repr x 0) hT1
  have h11 : LinearMap.toMatrix b₁ b₂ T 1 1 = c.re * s := by
    simpa [LinearMap.toMatrix_apply, map_add, map_smul] using congrArg (fun x ↦ b₂.repr x 1) hT1
  rw [Matrix.det_fin_two, h00, h11, h01, h10]
  ring

/-- **Geometric orientation-sign theorem (two-space matrix form)**: let $(\sigma_1, W_1)$ and
$(\sigma_2, W_2)$ be $2$-dimensional real representations of a commutative group $A$ with ordered
bases $b_1, b_2$ whose complex eigenvectors $1 \otimes b_j(0) + i \otimes b_j(1)$ lie in the
$\chi_j$-character subspaces (with $\overline{\chi_2} \neq \chi_2$). For any $\mathbb{R}$-linear
isomorphism $T : W_1 \xrightarrow{\sim} W_2$ intertwining $\sigma_1$ and $\sigma_2 \circ \alpha$
for an automorphism $\alpha \in \mathrm{Aut}(A)$, the matrix determinant
$\det(\mathrm{toMatrix}_{b_1, b_2}(T))$ is positive if and only if the complexification
$T_{\mathbb{C}}$ maps the $\chi_1$-character subspace onto the $\chi_2$-character subspace. -/
theorem det_toMatrix_pos_iff_preserves_char_orientation
    {A W₁ W₂ : Type*} [CommGroup A] [AddCommGroup W₁] [Module ℝ W₁] [FiniteDimensional ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] [FiniteDimensional ℝ W₂]
    (b₁ : Basis (Fin 2) ℝ W₁) (b₂ : Basis (Fin 2) ℝ W₂)
    (σ₁ : Representation ℝ A W₁) (σ₂ : Representation ℝ A W₂)
    (χ₁ χ₂ : A →* ℂˣ) (hχ₂ : conjChar χ₂ ≠ χ₂)
    (hv₁ : (1 : ℂ) ⊗ₜ[ℝ] b₁ 0 + Complex.I ⊗ₜ[ℝ] b₁ 1 ∈
      characterSubspace (Representation.baseChange ℂ σ₁) χ₁)
    (hv₂ : (1 : ℂ) ⊗ₜ[ℝ] b₂ 0 + Complex.I ⊗ₜ[ℝ] b₂ 1 ∈
      characterSubspace (Representation.baseChange ℂ σ₂) χ₂)
    (α : MulAut A) (T : W₁ ≃ₗ[ℝ] W₂)
    (hT : ∀ (a : A) (w : W₁), T (σ₁ a w) = σ₂ (α a) (T w)) :
    0 < (LinearMap.toMatrix b₁ b₂ T.toLinearMap).det ↔
      (characterSubspace (Representation.baseChange ℂ σ₁) χ₁).map
        (T.toLinearMap.baseChange ℂ) =
      characterSubspace (Representation.baseChange ℂ σ₂) χ₂ := by
  let v₁ : ℂ ⊗[ℝ] W₁ := (1 : ℂ) ⊗ₜ[ℝ] b₁ 0 + Complex.I ⊗ₜ[ℝ] b₁ 1
  let v₂ : ℂ ⊗[ℝ] W₂ := (1 : ℂ) ⊗ₜ[ℝ] b₂ 0 + Complex.I ⊗ₜ[ℝ] b₂ 1
  let v₂' : ℂ ⊗[ℝ] W₂ := (1 : ℂ) ⊗ₜ[ℝ] b₂ 0 - Complex.I ⊗ₜ[ℝ] b₂ 1
  let w : ℂ ⊗[ℝ] W₂ := T.toLinearMap.baseChange ℂ v₁
  have hw_eq : w = (1 : ℂ) ⊗ₜ[ℝ] T (b₁ 0) + Complex.I ⊗ₜ[ℝ] T (b₁ 1) := by
    simp [w, v₁, map_add, LinearMap.baseChange_tmul]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hre : T (b₁ 0) = 0 := by
      simpa [hw_eq, TauCeti.realPart_tmul] using congrArg (TauCeti.realPart W₂) h0
    exact b₁.ne_zero 0 (T.injective (hre.trans (map_zero T).symm))
  let χ' : A →* ℂˣ := χ₁.comp α.symm.toMonoidHom
  have hw_mem : w ∈ characterSubspace (Representation.baseChange ℂ σ₂) χ' :=
    mem_characterSubspace.mpr fun a ↦ by
      have hinter : σ₂ a ∘ₗ T.toLinearMap = T.toLinearMap ∘ₗ σ₁ (α.symm a) :=
        LinearMap.ext fun u ↦ by simpa using (hT (α.symm a) u).symm
      calc
        Representation.baseChange ℂ σ₂ a w
            = (σ₂ a ∘ₗ T.toLinearMap).baseChange ℂ v₁ := by
              rw [Representation.baseChange_apply, LinearMap.baseChange_comp]; rfl
        _ = (T.toLinearMap ∘ₗ σ₁ (α.symm a)).baseChange ℂ v₁ := by rw [hinter]
        _ = T.toLinearMap.baseChange ℂ (Representation.baseChange ℂ σ₁ (α.symm a) v₁) := by
              rw [LinearMap.baseChange_comp, Representation.baseChange_apply]; rfl
        _ = T.toLinearMap.baseChange ℂ ((χ₁ (α.symm a) : ℂ) • v₁) := by
              rw [mem_characterSubspace.mp hv₁ (α.symm a)]
        _ = (χ' a : ℂ) • w := by rw [map_smul]; rfl
  obtain ⟨hspan₂, hspan₂', hsup₂⟩ := characterSubspace_eq_span_of_finrank_two b₂ σ₂ χ₂ hχ₂ hv₂
  have hχ'_cases : χ' = χ₂ ∨ χ' = conjChar χ₂ := by
    by_contra hnot
    push Not at hnot
    have hnotmem : χ' ∉ ({χ₂, conjChar χ₂} : Set (A →* ℂˣ)) := by
      simp [hnot.1, hnot.2]
    have hdisj := (iSupIndep_characterSubspace (Representation.baseChange ℂ σ₂)).disjoint_biSup
      hnotmem
    have hsup_set : (⨆ ψ ∈ ({χ₂, conjChar χ₂} : Set (A →* ℂˣ)),
        characterSubspace (Representation.baseChange ℂ σ₂) ψ) = ⊤ := by
      rw [iSup_pair]; exact hsup₂
    exact hw_ne (Submodule.disjoint_def.mp hdisj w hw_mem (hsup_set ▸ Submodule.mem_top))
  have hχ₁_ne : conjChar χ₁ ≠ χ₁ := fun heq ↦ by
    have hχ'_real : conjChar χ' = χ' := MonoidHom.ext fun a ↦ Units.ext <| by
      simpa [χ', conjChar_apply] using congrArg (fun ψ : A →* ℂˣ ↦ (ψ (α.symm a) : ℂ)) heq
    rcases hχ'_cases with h_eq | h_eq
    · rw [h_eq] at hχ'_real; exact hχ₂ hχ'_real
    · rw [h_eq, conjChar_conjChar] at hχ'_real; exact hχ₂ hχ'_real.symm
  obtain ⟨hspan₁, -, -⟩ := characterSubspace_eq_span_of_finrank_two b₁ σ₁ χ₁ hχ₁_ne hv₁
  have hmap_eq : (characterSubspace (Representation.baseChange ℂ σ₁) χ₁).map
      (T.toLinearMap.baseChange ℂ) = ℂ ∙ w := by
    rw [hspan₁, Submodule.map_span, Set.image_singleton]
  have hnorm_pos : ∀ c : ℂ, c ≠ 0 → 0 < c.re ^ 2 + c.im ^ 2 := fun c hc ↦ by
    have hsum_nn : 0 ≤ c.re ^ 2 + c.im ^ 2 := add_nonneg (sq_nonneg c.re) (sq_nonneg c.im)
    refine lt_of_le_of_ne hsum_nn (fun h0 ↦ hc ?_)
    have hre0 : c.re = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg c.im])
      (sq_nonneg c.re))
    have him0 : c.im = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg c.re])
      (sq_nonneg c.im))
    exact Complex.ext hre0 him0
  rcases hχ'_cases with hpos_case | hneg_case
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show w ∈ ℂ ∙ v₂ by rwa [← hspan₂, ← hpos_case])
    have hc_ne : c ≠ 0 := fun hc0 ↦ hw_ne (by rw [← hc, hc0, zero_smul])
    have hdet := det_toMatrix_of_tmul_smul b₁ b₂ T.toLinearMap c 1
      (by simpa [v₁, v₂, w] using hc.symm)
    have hmap_pos : (characterSubspace (Representation.baseChange ℂ σ₁) χ₁).map
        (T.toLinearMap.baseChange ℂ) = characterSubspace (Representation.baseChange ℂ σ₂) χ₂ := by
      rw [hmap_eq, hspan₂, ← hc, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc_ne)]
    exact iff_of_true (by rw [hdet, one_mul]; exact hnorm_pos c hc_ne) hmap_pos
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show w ∈ ℂ ∙ v₂' by rwa [← hspan₂', ← hneg_case])
    have hc_ne : c ≠ 0 := fun hc0 ↦ hw_ne (by rw [← hc, hc0, zero_smul])
    have hv₂'_eq : v₂' = (1 : ℂ) ⊗ₜ[ℝ] b₂ 0 + Complex.I ⊗ₜ[ℝ] ((-1 : ℝ) • b₂ 1) := by
      simp [v₂', sub_eq_add_neg, TensorProduct.tmul_neg]
    have hdet := det_toMatrix_of_tmul_smul b₁ b₂ T.toLinearMap c (-1)
      (by simpa [v₁, hv₂'_eq, w] using hc.symm)
    have hnot_pos : ¬ 0 < (LinearMap.toMatrix b₁ b₂ T.toLinearMap).det := by
      rw [hdet]; linarith [hnorm_pos c hc_ne]
    have hnot_map : (characterSubspace (Representation.baseChange ℂ σ₁) χ₁).map
        (T.toLinearMap.baseChange ℂ) ≠ characterSubspace (Representation.baseChange ℂ σ₂) χ₂ := by
      intro hEq
      have hw2 : w ∈ characterSubspace (Representation.baseChange ℂ σ₂) χ₂ := by
        rw [← hEq, hmap_eq]; exact Submodule.mem_span_singleton_self w
      have hdisj := (iSupIndep_characterSubspace (Representation.baseChange ℂ σ₂)).pairwiseDisjoint
        hχ₂.symm
      exact hw_ne (Submodule.disjoint_def.mp hdisj w hw2 (hneg_case ▸ hw_mem))
    exact iff_of_false hnot_pos hnot_map

/-- **Basis-independent geometric orientation-sign theorem**: on a $2$-dimensional real
representation $(\sigma, W)$ of a commutative group $A$ with a non-real eigencharacter $\chi$,
an $\mathbb{R}$-linear automorphism $T : W \xrightarrow{\sim} W$ intertwining $\sigma$ and
$\sigma \circ \alpha$ has positive determinant if and only if its complexification preserves the
$\chi$-character subspace. -/
theorem det_pos_iff_preserves_char_orientation
    {A W : Type*} [CommGroup A] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 2)
    (σ : Representation ℝ A W) (χ : A →* ℂˣ) (hχ : conjChar χ ≠ χ)
    (hne : characterSubspace (Representation.baseChange ℂ σ) χ ≠ ⊥)
    (α : MulAut A) (T : W ≃ₗ[ℝ] W)
    (hT : ∀ (a : A) (w : W), T (σ a w) = σ (α a) (T w)) :
    0 < LinearMap.det T.toLinearMap ↔
      (characterSubspace (Representation.baseChange ℂ σ) χ).map
        (T.toLinearMap.baseChange ℂ) =
      characterSubspace (Representation.baseChange ℂ σ) χ := by
  obtain ⟨b, hb⟩ := exists_eigenbasis_of_finrank_two hdim σ χ hχ hne
  rw [← LinearMap.det_toMatrix b T.toLinearMap]
  exact det_toMatrix_pos_iff_preserves_char_orientation b b σ σ χ χ hχ hb hb α T hT

end TwoDimOrientation

/-! ### 5. Symmetric-Group Split Extensions in Real Representations -/

section SymmetricGroupReal

private lemma alternatingGroup_le_of_normal_ne_bot {m : ℕ} (hm3 : 3 ≤ m) (hm4 : m ≠ 4)
    {K : Subgroup (Equiv.Perm (Fin m))} [K.Normal] (hK : K ≠ ⊥) :
    alternatingGroup (Fin m) ≤ K := by
  have hex : ∃ g ∈ K, g ≠ 1 := by
    by_contra! h; exact hK (eq_bot_iff.mpr fun g hg ↦ h g hg)
  rcases show m = 3 ∨ 5 ≤ m by omega with rfl | hm5
  · let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hgen : ∀ g : Equiv.Perm (Fin 3), g ≠ 1 →
        g = c ∨ g⁻¹ = c ∨ ∃ h : Equiv.Perm (Fin 3), h * g * h⁻¹ * g = c := by decide
    have hc_mem : c ∈ K := by
      obtain ⟨g, hgK, hg1⟩ := hex
      rcases hgen g hg1 with h1 | h1 | ⟨h, h1⟩ <;> rw [← h1]
      · exact hgK
      · exact K.inv_mem hgK
      · exact K.mul_mem (‹K.Normal›.conj_mem g hgK h) hgK
    intro x hx
    have hx_cases : ∀ y : Equiv.Perm (Fin 3),
        Equiv.Perm.sign y = 1 → y = 1 ∨ y = c ∨ y = c⁻¹ := by decide
    rcases hx_cases x (Equiv.Perm.mem_alternatingGroup.mp hx) with rfl | rfl | rfl
    · exact K.one_mem
    · exact hc_mem
    · exact K.inv_mem hc_mem
  · let N : Subgroup (alternatingGroup (Fin m)) := K.comap (alternatingGroup (Fin m)).subtype
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin m)
        (by simpa using hm5) (N := N) with hbot | htop
    · exfalso
      obtain ⟨g, hgK, hg1⟩ := hex
      obtain ⟨a, ha⟩ : ∃ a : Fin m, g a ≠ a := by
        by_contra! hall; exact hg1 (Equiv.Perm.ext hall)
      have hsub : ({a, g a} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        have := Finset.card_le_two (a := a) (b := g a)
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
      have hca : c ≠ a := fun h ↦ hc (by simp [h])
      have hcg : c ≠ g a := fun h ↦ hc (by simp [h])
      let h : Equiv.Perm (Fin m) := Equiv.swap (g a) c
      let k : Equiv.Perm (Fin m) := h * g * h⁻¹ * g⁻¹
      have hkK : k ∈ K := K.mul_mem (‹K.Normal›.conj_mem g hgK h) (K.inv_mem hgK)
      have hkA : k ∈ alternatingGroup (Fin m) := by
        rw [Equiv.Perm.mem_alternatingGroup]; simp [k, mul_comm, mul_left_comm, mul_assoc]
      have hkN : (⟨k, hkA⟩ : alternatingGroup (Fin m)) ∈
          (⊥ : Subgroup (alternatingGroup (Fin m))) := hbot ▸ hkK
      have hk1 : k = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hkN)
      have heval := DFunLike.congr_fun (mul_inv_eq_one.mp hk1) a
      have hhinv : h⁻¹ a = a := Equiv.swap_apply_of_ne_of_ne ha.symm hca.symm
      have hhg : h (g a) = c := Equiv.swap_apply_left (g a) c
      simp only [Equiv.Perm.mul_apply, hhinv, hhg] at heval
      exact hcg heval
    · exact fun x hx ↦ (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : alternatingGroup (Fin m)) : _ ∈ N)

/-- **Factor-projection injectivity for symmetric groups**: for $m \notin \{2, 4\}$, if
$\psi : S_m \hookrightarrow \mathrm{DecoratedSignedPerm}(p, q)$ is an injective homomorphism, then
$\mathrm{pairHom} \circ \psi : S_m \to S_p \times S_q$ is injective and at least one of
$\mathrm{fstHom} \circ \psi : S_m \to S_p$ or $\mathrm{sndHom} \circ \psi : S_m \to S_q$ is
injective. -/
theorem injective_pairHom_of_semidirect_perm_real {m p q : ℕ} (hm2 : m ≠ 2) (hm4 : m ≠ 4)
    (ψ : Equiv.Perm (Fin m) →* DecoratedSignedPerm p q) (hψ : Function.Injective ψ) :
    Function.Injective ((DecoratedSignedPerm.pairHom p q).comp ψ) ∧
      (Function.Injective ((DecoratedSignedPerm.fstHom p q).comp ψ) ∨
        Function.Injective ((DecoratedSignedPerm.sndHom p q).comp ψ)) := by
  by_cases hm3 : 3 ≤ m
  · let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    let c : Equiv.Perm (Fin m) := Equiv.swap i0 i1 * Equiv.swap i1 i2
    have hcA : c ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by simp [i0, i1, Fin.ext_iff]),
        Equiv.Perm.sign_swap (by simp [i1, i2, Fin.ext_iff])]
      decide
    have hc0 : c i0 = i1 := by
      simp [c, i0, i1, i2, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
    have hc1 : c i1 = i2 := by
      simp [c, i0, i1, i2, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
    have hpair_inj : Function.Injective ((DecoratedSignedPerm.pairHom p q).comp ψ) := by
      rw [← MonoidHom.ker_eq_bot_iff]; by_contra hne
      have hcK := alternatingGroup_le_of_normal_ne_bot hm3 hm4 hne hcA
      have hsq := DecoratedSignedPerm.sq_eq_one_of_mem_ker_pairHom
        (MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hcK))
      have hc2 : c ^ 2 = 1 := hψ (by rw [map_pow, hsq, map_one])
      have h1 := DFunLike.congr_fun hc2 i0
      simp [pow_two, Equiv.Perm.mul_apply, hc0, hc1, i0, i2] at h1
    refine ⟨hpair_inj, ?_⟩
    by_contra hnot; push Not at hnot
    have hc1K := alternatingGroup_le_of_normal_ne_bot hm3 hm4
      (fun h ↦ hnot.1 ((MonoidHom.ker_eq_bot_iff _).mp h)) hcA
    have hc2K := alternatingGroup_le_of_normal_ne_bot hm3 hm4
      (fun h ↦ hnot.2 ((MonoidHom.ker_eq_bot_iff _).mp h)) hcA
    have hcpair : ψ c ∈ (DecoratedSignedPerm.pairHom p q).ker :=
      (DecoratedSignedPerm.ker_pairHom_eq_inf p q).symm ▸
        ⟨MonoidHom.mem_ker.mp hc1K, MonoidHom.mem_ker.mp hc2K⟩
    have hc1_eq : c = 1 := hpair_inj <| by
      rw [map_one]; exact MonoidHom.mem_ker.mp hcpair
    have h1 := DFunLike.congr_fun hc1_eq i0
    simp [hc0, i0, i1] at h1
  · have : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact ⟨Function.injective_of_subsingleton _, Or.inl (Function.injective_of_subsingleton _)⟩

/-- **Real symmetric-group split-extension structural bound**: for a finite commutative group $A$,
$m \notin \{1, 2, 4\}$, an injective homomorphism $\varphi : S_m \hookrightarrow \mathrm{Aut}(A)$,
and a faithful finite-dimensional real representation $\rho$ of $A \rtimes_\varphi S_m$ on $V$,
there exist $p, q \in \mathbb{N}$ and an injective homomorphism
$\psi : S_m \hookrightarrow \mathrm{DecoratedSignedPerm}(p, q)$ such that
$\mathrm{pairHom} \circ \psi$ is injective, at least one of $\mathrm{fstHom} \circ \psi$ or
$\mathrm{sndHom} \circ \psi$ is injective, $\dim_{\mathbb{R}} V = p + 2q$,
$c_2(A) + c_{>2}(A) \le p + q$, $c_{>2}(A) \le q$, and $m \le p \vee m \le q$. -/
theorem le_or_le_of_semidirect_perm_real {A : Type*} [CommGroup A] [Finite A]
    {m : ℕ} (hm1 : m ≠ 1) (hm2 : m ≠ 2) (hm4 : m ≠ 4)
    {φ : Equiv.Perm (Fin m) →* MulAut A} (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ (A ⋊[φ] Equiv.Perm (Fin m)) V) (hρ : Function.Injective ρ) :
    ∃ (p q : ℕ) (ψ : Equiv.Perm (Fin m) →* DecoratedSignedPerm p q),
      Function.Injective ψ ∧
      Function.Injective ((DecoratedSignedPerm.pairHom p q).comp ψ) ∧
      (Function.Injective ((DecoratedSignedPerm.fstHom p q).comp ψ) ∨
        Function.Injective ((DecoratedSignedPerm.sndHom p q).comp ψ)) ∧
      Module.finrank ℝ V = p + 2 * q ∧
      CommGroup.twoCount A + CommGroup.gtTwoCount A ≤ p + q ∧
      CommGroup.gtTwoCount A ≤ q ∧
      (m ≤ p ∨ m ≤ q) := by
  obtain ⟨p, q, ψ, hψ_inj, hdim, hsum, hq⟩ :=
    exists_injective_decoratedSignedPerm_of_semidirect_real hφ ρ hρ
  obtain ⟨hpair_inj, hfactor⟩ := injective_pairHom_of_semidirect_perm_real hm2 hm4 ψ hψ_inj
  have hle : m ≤ p ∨ m ≤ q := hfactor.imp
    (fun h ↦ by simpa [Group.minPermDeg_perm_fin hm1] using Group.minPermDeg_le_card _ h)
    (fun h ↦ by simpa [Group.minPermDeg_perm_fin hm1] using Group.minPermDeg_le_card _ h)
  exact ⟨p, q, ψ, hψ_inj, hpair_inj, hfactor, hdim, hsum, hq, hle⟩

/-- **Real minimal faithful dimension lower bound for symmetric-group split extensions**: for a
finite commutative group $A$, $m \notin \{1, 2, 4\}$, and an injective homomorphism
$\varphi : S_m \hookrightarrow \mathrm{Aut}(A)$, we have
$m \le d_{\mathbb{R}}(A \rtimes_\varphi S_m)$. -/
theorem le_minFaithfulDim_real_of_semidirect_perm {A : Type*} [CommGroup A] [Finite A]
    {m : ℕ} (hm1 : m ≠ 1) (hm2 : m ≠ 2) (hm4 : m ≠ 4)
    {φ : Equiv.Perm (Fin m) →* MulAut A} (hφ : Function.Injective φ) :
    m ≤ minFaithfulDim ℝ (A ⋊[φ] Equiv.Perm (Fin m)) := by
  have : Finite (A ⋊[φ] Equiv.Perm (Fin m)) :=
    Finite.of_equiv (A × Equiv.Perm (Fin m)) SemidirectProduct.equivProd.symm
  obtain ⟨ρ, hρ⟩ := exists_faithful_rep_minFaithfulDim ℝ (A ⋊[φ] Equiv.Perm (Fin m))
  obtain ⟨p, q, -, -, -, -, hdim, -, -, hle⟩ :=
    le_or_le_of_semidirect_perm_real hm1 hm2 hm4 hφ ρ hρ
  rw [Module.finrank_fin_fun] at hdim; omega

/-- For a nontrivial finite commutative group $A$, $m \notin \{2, 4\}$, and an injective
homomorphism $\varphi : S_m \hookrightarrow \mathrm{Aut}(A)$, we have
$m \le d_{\mathbb{R}}(A \rtimes_\varphi S_m)$. -/
theorem le_minFaithfulDim_real_of_semidirect_perm_of_nontrivial {A : Type*} [CommGroup A]
    [Finite A] [Nontrivial A] {m : ℕ} (hm2 : m ≠ 2) (hm4 : m ≠ 4)
    {φ : Equiv.Perm (Fin m) →* MulAut A} (hφ : Function.Injective φ) :
    m ≤ minFaithfulDim ℝ (A ⋊[φ] Equiv.Perm (Fin m)) := by
  by_cases hm1 : m = 1
  · subst hm1
    have : Finite (A ⋊[φ] Equiv.Perm (Fin 1)) :=
      Finite.of_equiv (A × Equiv.Perm (Fin 1)) SemidirectProduct.equivProd.symm
    have : Nontrivial (A ⋊[φ] Equiv.Perm (Fin 1)) := SemidirectProduct.inl_injective.nontrivial
    exact minFaithfulDim_pos_of_nontrivial ℝ (A ⋊[φ] Equiv.Perm (Fin 1))
  · exact le_minFaithfulDim_real_of_semidirect_perm hm1 hm2 hm4 hφ

end SymmetricGroupReal

end RealSemidirect

end PaperLib.Representation
