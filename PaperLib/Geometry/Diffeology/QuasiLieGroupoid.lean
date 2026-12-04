module

public import PaperLib.Geometry.Diffeology.DifferentialSpace
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Complex Sikorski Functions, Coset Quotient Groupoids, and Quasi-Lie Groupoids

This module extends `PaperLib.Geometry.Diffeology.DifferentialSpace` with the complex-valued
structure algebra $C^\infty(X, \mathbb{C})$, product Sikorski differential spaces, smooth
submersions between differential spaces, conjugation-invariant coset quotient groupoids
$\Gamma / S \rightrightarrows S$, and quasi-Lie groupoids $G \rightrightarrows G_0$:

1. **Product differential spaces and complex structure functions**:
   - `Diffeology.prodDifferentialSpace`: initial product differential structure on $X \times Y$
     characterized by `DiffSmooth h ↔ DiffSmooth (Prod.fst ∘ h) ∧ DiffSmooth (Prod.snd ∘ h)`.
   - `Diffeology.IsComplexDFunc`: complex-valued smooth functions $f : X \to \mathbb{C}$, closed
     under addition, multiplication, conjugation, composition with $C^\infty$ maps
     $(\mathrm{Fin}\, k \to \mathbb{C}) \to \mathbb{C}$, and `iTopology` locality.
2. **Smooth submersions on differential spaces (`Diffeology.IsDiffSubmersion`)**:
   - Maps $f : X \to Y$ locally equivalent via a `DiffEquiv` over `iTopology`-open neighborhoods to
     a Cartesian projection $Y \times (\mathrm{Fin}\, n \to \mathbb{R}) \to Y$, closed under
     precomposition with diffeomorphisms.
3. **Coset quotient groupoids (`Diffeology.CosetQuotientArrow`)**:
   - For a group $\Gamma$ and a conjugation-invariant family $S$ of subgroups of $\Gamma$, the
     arrows $A = \gamma H \eta \subseteq \Gamma$ ($H \in S$) form a groupoid over $S$ with source
     $A^{-1} A \in S$, target $A A^{-1} \in S$, unit $H \mapsto H$, inverse $A \mapsto A^{-1}$, and
     partial product $(B, A) \mapsto B A$ when $B^{-1} B = A A^{-1}$.
4. **Quasi-Lie groupoids (`Diffeology.QuasiLieGroupoid`)**:
   - Groupoids $G \rightrightarrows G_0$ over Sikorski differential spaces whose structure maps are
     smooth and whose source map $s : G \to G_0$ is a smooth submersion, proving that $\iota$ is a
     `DiffEquiv`, $u$ is an injective smooth section, $r = s \circ \iota$ is a smooth submersion,
     and every group / pair differential space forms a quasi-Lie groupoid.

## Main declarations

* `Diffeology.prodDifferentialSpace`, `Diffeology.IsComplexDFunc`,
  `Diffeology.DifferentialSpace.complexFuncsSubalgebra`,
  `Diffeology.IsComplexDFunc.comp_contDiff_complex`, `Diffeology.IsComplexDFunc.of_locally`.
* `Diffeology.IsLocalDiffEquivOn`, `Diffeology.IsDiffSubmersion`.
* `Diffeology.IsConjInvariantSubgroupFamily`, `Diffeology.CosetQuotientArrow`,
  `Diffeology.CosetQuotientArrow.src`, `Diffeology.CosetQuotientArrow.tgt`,
  `Diffeology.CosetQuotientArrow.unit`, `Diffeology.CosetQuotientArrow.inv`,
  `Diffeology.CosetQuotientArrow.mul`, `Diffeology.CosetQuotientArrow.toCategoryGroupoid`.
* `Diffeology.QuasiLieGroupoid`, `Diffeology.QuasiLieGroupoid.invDiffEquiv`,
  `Diffeology.QuasiLieGroupoid.isDiffSubmersion_tgt`, `Diffeology.QuasiLieGroupoid.trivial`,
  `Diffeology.QuasiLieGroupoid.euclideanPair`.
-/

public section

noncomputable section

open CategoryTheory Function Set
open scoped ContDiff Pointwise Topology

namespace Diffeology

/-! ### 1. Product differential spaces and complex structure functions -/

/-- The initial product differential structure on `X × Y` induced by `Prod.fst` and `Prod.snd`. -/
@[instance_reducible]
def prodDifferentialSpace (X Y : Type*) [DifferentialSpace X] [DifferentialSpace Y] :
    DifferentialSpace (X × Y) :=
  inducedDifferentialSpace (Prod.fst : X × Y → X) ⊓
    inducedDifferentialSpace (Prod.snd : X × Y → Y)

/-- Universal property of `prodDifferentialSpace`: a map into `X × Y` is smooth iff both component
maps are smooth. -/
@[simp]
theorem diffSmooth_prodDifferentialSpace_rng {X Y Z : Type*} [DifferentialSpace X]
    [DifferentialSpace Y] [DifferentialSpace Z] (h : Z → X × Y) :
    @DiffSmooth Z (X × Y) _ (prodDifferentialSpace X Y) h ↔
      DiffSmooth (Prod.fst ∘ h) ∧ DiffSmooth (Prod.snd ∘ h) := by
  rw [← coinducedDifferentialSpace_le_iff h, prodDifferentialSpace, le_inf_iff,
    coinducedDifferentialSpace_le_iff, coinducedDifferentialSpace_le_iff,
    diffSmooth_inducedDifferentialSpace_rng, diffSmooth_inducedDifferentialSpace_rng]

/-- First projection `Prod.fst : X × Y → X` is smooth for `prodDifferentialSpace`. -/
theorem diffSmooth_prod_fst (X Y : Type*) [DifferentialSpace X] [DifferentialSpace Y] :
    @DiffSmooth (X × Y) X (prodDifferentialSpace X Y) _ Prod.fst :=
  (le_inducedDifferentialSpace_iff Prod.fst).mp inf_le_left

/-- Second projection `Prod.snd : X × Y → Y` is smooth for `prodDifferentialSpace`. -/
theorem diffSmooth_prod_snd (X Y : Type*) [DifferentialSpace X] [DifferentialSpace Y] :
    @DiffSmooth (X × Y) Y (prodDifferentialSpace X Y) _ Prod.snd :=
  (le_inducedDifferentialSpace_iff Prod.snd).mp inf_le_right

section ComplexFuncs

variable {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y]

/-- A complex-valued function `f : X → ℂ` on a Sikorski differential space is smooth if both its
real and imaginary parts are smooth real structure functions. -/
def IsComplexDFunc (f : X → ℂ) : Prop :=
  IsDFunc (fun x ↦ (f x).re) ∧ IsDFunc (fun x ↦ (f x).im)

theorem isComplexDFunc_def (f : X → ℂ) :
    IsComplexDFunc f = (IsDFunc (fun x ↦ (f x).re) ∧ IsDFunc (fun x ↦ (f x).im)) := by rfl

@[simp, grind =]
theorem isComplexDFunc_iff {f : X → ℂ} :
    IsComplexDFunc f ↔ IsDFunc (fun x ↦ (f x).re) ∧ IsDFunc (fun x ↦ (f x).im) := by rfl

/-- Real part of a smooth complex function is a structure function. -/
theorem IsComplexDFunc.re {f : X → ℂ} (hf : IsComplexDFunc f) : IsDFunc (fun x ↦ (f x).re) :=
  hf.1

/-- Imaginary part of a smooth complex function is a structure function. -/
theorem IsComplexDFunc.im {f : X → ℂ} (hf : IsComplexDFunc f) : IsDFunc (fun x ↦ (f x).im) :=
  hf.2

/-- Coercing a real structure function `X → ℝ` to `ℂ` yields a smooth complex function. -/
theorem IsDFunc.ofReal {g : X → ℝ} (hg : IsDFunc g) :
    IsComplexDFunc (fun x ↦ Complex.ofReal (g x)) :=
  ⟨hg, isDFunc_const 0⟩

/-- Every constant function `X → ℂ` is smooth. -/
theorem isComplexDFunc_const (c : ℂ) : IsComplexDFunc (fun _ : X ↦ c) :=
  ⟨isDFunc_const c.re, isDFunc_const c.im⟩

/-- Pointwise sum of smooth complex functions is smooth. -/
theorem IsComplexDFunc.add {f g : X → ℂ} (hf : IsComplexDFunc f) (hg : IsComplexDFunc g) :
    IsComplexDFunc (fun x ↦ f x + g x) :=
  ⟨hf.re.add hg.re, hf.im.add hg.im⟩

/-- Pointwise negation of a smooth complex function is smooth. -/
theorem IsComplexDFunc.neg {f : X → ℂ} (hf : IsComplexDFunc f) :
    IsComplexDFunc (fun x ↦ -f x) :=
  ⟨hf.re.neg, hf.im.neg⟩

/-- Pointwise difference of smooth complex functions is smooth. -/
theorem IsComplexDFunc.sub {f g : X → ℂ} (hf : IsComplexDFunc f) (hg : IsComplexDFunc g) :
    IsComplexDFunc (fun x ↦ f x - g x) :=
  ⟨hf.re.sub hg.re, hf.im.sub hg.im⟩

/-- Pointwise product of smooth complex functions is smooth. -/
theorem IsComplexDFunc.mul {f g : X → ℂ} (hf : IsComplexDFunc f) (hg : IsComplexDFunc g) :
    IsComplexDFunc (fun x ↦ f x * g x) := by
  refine ⟨?_, ?_⟩
  · simpa only [Complex.mul_re] using (hf.re.mul hg.re).sub (hf.im.mul hg.im)
  · simpa only [Complex.mul_im] using (hf.re.mul hg.im).add (hf.im.mul hg.re)

/-- Pointwise complex conjugate of a smooth complex function is smooth. -/
theorem IsComplexDFunc.conj {f : X → ℂ} (hf : IsComplexDFunc f) :
    IsComplexDFunc (fun x ↦ star (f x)) :=
  ⟨hf.re, hf.im.neg⟩

/-- Scalar multiplication of a smooth complex function by `c : ℂ` is smooth. -/
theorem IsComplexDFunc.smul (c : ℂ) {f : X → ℂ} (hf : IsComplexDFunc f) :
    IsComplexDFunc (fun x ↦ c • f x) :=
  (isComplexDFunc_const c).mul hf

/-- Precomposition of a smooth complex function with a `DiffSmooth` map is smooth. -/
theorem IsComplexDFunc.comp_diffSmooth {f : Y → ℂ} (hf : IsComplexDFunc f)
    {g : X → Y} (hg : DiffSmooth g) : IsComplexDFunc (f ∘ g) :=
  ⟨hg _ hf.re, hg _ hf.im⟩

variable (X) in
/-- The `ℂ`-subalgebra of `X → ℂ` consisting of all smooth complex functions on `X`. -/
def DifferentialSpace.complexFuncsSubalgebra : Subalgebra ℂ (X → ℂ) where
  carrier := {f : X → ℂ | IsComplexDFunc f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isComplexDFunc_const 1
  add_mem' hf hg := hf.add hg
  zero_mem' := isComplexDFunc_const 0
  algebraMap_mem' c := isComplexDFunc_const c

@[simp, grind =]
theorem mem_complexFuncsSubalgebra_iff {f : X → ℂ} :
    f ∈ DifferentialSpace.complexFuncsSubalgebra X ↔ IsComplexDFunc f := by rfl

/-- Smooth composition closure for complex-valued structure functions: if `f₁, …, fₖ : X → ℂ` are
smooth and `F : (Fin k → ℂ) → ℂ` is `C^∞` over `ℝ`, then `x ↦ F (f₁ x, …, fₖ x)` is smooth. -/
theorem IsComplexDFunc.comp_contDiff_complex {k : ℕ} {f : Fin k → X → ℂ}
    (hf : ∀ i, IsComplexDFunc (f i)) {F : (Fin k → ℂ) → ℂ} (hF : ContDiff ℝ ∞ F) :
    IsComplexDFunc (fun x ↦ F (fun i ↦ f i x)) := by
  let pack : (Fin (k + k) → ℝ) → (Fin k → ℂ) := fun v i ↦
    Complex.equivRealProdCLM.symm (v (finSumFinEquiv (.inl i)), v (finSumFinEquiv (.inr i)))
  have hpack : ContDiff ℝ ∞ pack := by
    rw [contDiff_pi]
    intro i
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin (k + k) ↦ ℝ) (finSumFinEquiv (.inl i))).prodMk
        (contDiff_apply ℝ (fun _ : Fin (k + k) ↦ ℝ) (finSumFinEquiv (.inr i))))
  let coords : Fin (k + k) → X → ℝ := fun j x ↦
    match finSumFinEquiv.symm j with
    | .inl i => (f i x).re
    | .inr i => (f i x).im
  have hcoords : ∀ j, IsDFunc (coords j) := fun j ↦ by
    simp only [coords]
    rcases h : finSumFinEquiv.symm j with i | i
    · exact (hf i).re
    · exact (hf i).im
  have hpack_coords : ∀ x, pack (fun j ↦ coords j x) = fun i ↦ f i x := fun x ↦ by
    ext i
    simp only [pack, coords, Equiv.symm_apply_apply]
    exact Complex.equivRealProdCLM.symm_apply_apply (f i x)
  refine ⟨?_, ?_⟩
  · have hre : ContDiff ℝ ∞ (fun v ↦ (F (pack v)).re) :=
      Complex.reCLM.contDiff.comp (hF.comp hpack)
    simpa [hpack_coords] using IsDFunc.comp_contDiff hcoords hre
  · have him : ContDiff ℝ ∞ (fun v ↦ (F (pack v)).im) :=
      Complex.imCLM.contDiff.comp (hF.comp hpack)
    simpa [hpack_coords] using IsDFunc.comp_contDiff hcoords him

/-- Locality of smooth complex functions with respect to `iTopology X`. -/
theorem IsComplexDFunc.of_locally {f : X → ℂ}
    (hf : ∀ x : X, ∃ U : Set X, IsOpen[iTopology X] U ∧ x ∈ U ∧
      ∃ g : X → ℂ, IsComplexDFunc g ∧ EqOn f g U) :
    IsComplexDFunc f := by
  refine ⟨IsDFunc.of_locally fun x ↦ ?_, IsDFunc.of_locally fun x ↦ ?_⟩
  · obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf x
    exact ⟨U, hU, hxU, fun y ↦ (g y).re, hg.re, fun y hy ↦ congrArg Complex.re (hfg hy)⟩
  · obtain ⟨U, hU, hxU, g, hg, hfg⟩ := hf x
    exact ⟨U, hU, hxU, fun y ↦ (g y).im, hg.im, fun y hy ↦ congrArg Complex.im (hfg hy)⟩

end ComplexFuncs

/-! ### 2. Local diffeomorphisms and smooth submersions on differential spaces -/

/-- A map `φ : X → Y` restricts to a local diffeomorphism from an `iTopology`-open set `U ⊆ X`
onto an `iTopology`-open set `V ⊆ Y` when it restricts to a `DiffEquiv` between the induced
subspace differential structures. -/
def IsLocalDiffEquivOn {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y]
    (φ : X → Y) (U : Set X) (V : Set Y) : Prop :=
  IsOpen[iTopology X] U ∧ IsOpen[iTopology Y] V ∧ MapsTo φ U V ∧
    ∃ (e : @DiffEquiv U V (inducedDifferentialSpace Subtype.val)
        (inducedDifferentialSpace Subtype.val)),
      ∀ u : U, (e u : Y) = φ u.1

/-- A smooth map `f : X → Y` between Sikorski differential spaces is a *smooth submersion* if it is
smooth and around every `x : X` there exist `n : ℕ` and a smooth fiber coordinate map
`g : X → (Fin n → ℝ)` such that `y ↦ (f y, g y)` is a local diffeomorphism on an `iTopology`-open
neighborhood of `x`. -/
def IsDiffSubmersion {X Y : Type*} [DifferentialSpace X] [DifferentialSpace Y]
    (f : X → Y) : Prop :=
  DiffSmooth f ∧ ∀ x : X, ∃ (n : ℕ) (U : Set X)
    (W : Set (Y × (Fin n → ℝ))) (g : X → (Fin n → ℝ)),
    x ∈ U ∧
      @DiffSmooth X (Fin n → ℝ) _ (manifoldDifferentialSpace (Fin n → ℝ) (Fin n → ℝ)) g ∧
      @IsLocalDiffEquivOn X (Y × (Fin n → ℝ)) _
        (@prodDifferentialSpace Y (Fin n → ℝ) _
          (manifoldDifferentialSpace (Fin n → ℝ) (Fin n → ℝ)))
        (fun y ↦ (f y, g y)) U W

/-- The identity map on any differential space is a smooth submersion (with fiber dimension `0`). -/
theorem isDiffSubmersion_id (X : Type*) [DifferentialSpace X] :
    IsDiffSubmersion (id : X → X) := by
  refine ⟨diffSmooth_id, fun x ↦ ⟨0, univ, univ, fun _ ↦ Fin.elim0, mem_univ x, ?_, ?_⟩⟩
  · intro h _
    simpa [Function.comp_def] using isDFunc_const (h Fin.elim0)
  · let dEuc : DifferentialSpace (Fin 0 → ℝ) := manifoldDifferentialSpace (Fin 0 → ℝ) (Fin 0 → ℝ)
    let _ : DifferentialSpace (Fin 0 → ℝ) := dEuc
    let dProd : DifferentialSpace (X × (Fin 0 → ℝ)) := prodDifferentialSpace X (Fin 0 → ℝ)
    let _ : DifferentialSpace (X × (Fin 0 → ℝ)) := dProd
    let _ : DifferentialSpace ↥(univ : Set X) := inducedDifferentialSpace Subtype.val
    let _ : DifferentialSpace ↥(univ : Set (X × (Fin 0 → ℝ))) :=
      inducedDifferentialSpace Subtype.val
    let fwd : ↥(univ : Set X) → ↥(univ : Set (X × (Fin 0 → ℝ))) :=
      fun u ↦ ⟨(u.1, Fin.elim0), mem_univ _⟩
    let inv : ↥(univ : Set (X × (Fin 0 → ℝ))) → ↥(univ : Set X) := fun w ↦ ⟨w.1.1, mem_univ _⟩
    have hfwd : DiffSmooth fwd := by
      rw [@diffSmooth_inducedDifferentialSpace_rng ↥(univ : Set (X × (Fin 0 → ℝ)))
        (X × (Fin 0 → ℝ)) ↥(univ : Set X) dProd (inducedDifferentialSpace Subtype.val)
        Subtype.val fwd, @diffSmooth_prodDifferentialSpace_rng X (Fin 0 → ℝ) ↥(univ : Set X)
        _ dEuc (inducedDifferentialSpace Subtype.val)]
      refine ⟨@diffSmooth_inducedDifferentialSpace_dom ↥(univ : Set X) X _ Subtype.val, ?_⟩
      intro h _
      simpa [Function.comp_def] using
        @isDFunc_const ↥(univ : Set X) (inducedDifferentialSpace Subtype.val) (h Fin.elim0)
    have hinv : DiffSmooth inv := by
      rw [@diffSmooth_inducedDifferentialSpace_rng ↥(univ : Set X) X
        ↥(univ : Set (X × (Fin 0 → ℝ))) _
        (@inducedDifferentialSpace _ _ dProd Subtype.val) Subtype.val inv]
      exact @DiffSmooth.comp ↥(univ : Set (X × (Fin 0 → ℝ))) (X × (Fin 0 → ℝ)) X
        (@inducedDifferentialSpace _ _ dProd Subtype.val) dProd _
        Prod.fst Subtype.val (@diffSmooth_prod_fst X (Fin 0 → ℝ) _ dEuc)
        (@diffSmooth_inducedDifferentialSpace_dom _ _ dProd Subtype.val)
    let eIso : DiffEquiv ↥(univ : Set X) ↥(univ : Set (X × (Fin 0 → ℝ))) :=
      ⟨⟨fwd, inv, fun _ ↦ rfl, fun w ↦ by
        ext1
        refine Prod.ext rfl ?_
        ext i; exact i.elim0⟩, hfwd, hinv⟩
    exact ⟨@isOpen_univ X (iTopology X), @isOpen_univ _ (@iTopology _ dProd),
      mapsTo_univ _ _, eIso, fun _ ↦ rfl⟩

/-- Precomposing a smooth submersion `f : Y → Z` with a diffeomorphism `e : DiffEquiv X Y` yields
a smooth submersion `f ∘ e : X → Z`. -/
theorem IsDiffSubmersion.comp_diffEquiv {X Y Z : Type*} [DifferentialSpace X]
    [DifferentialSpace Y] [DifferentialSpace Z] {f : Y → Z} (hf : IsDiffSubmersion f)
    (e : DiffEquiv X Y) : IsDiffSubmersion (f ∘ e) := by
  refine ⟨hf.1.comp e.diffSmooth_toFun, fun x ↦ ?_⟩
  obtain ⟨n, U, W, g, hexU, hg, hUopen, hWopen, hmaps, eLoc, heLoc⟩ := hf.2 (e x)
  let dEuc : DifferentialSpace (Fin n → ℝ) := manifoldDifferentialSpace (Fin n → ℝ) (Fin n → ℝ)
  let dProd : DifferentialSpace (Z × (Fin n → ℝ)) := @prodDifferentialSpace Z (Fin n → ℝ) _ dEuc
  let _ : DifferentialSpace (e ⁻¹' U) := inducedDifferentialSpace Subtype.val
  let _ : DifferentialSpace U := inducedDifferentialSpace Subtype.val
  let _ : DifferentialSpace W := @inducedDifferentialSpace _ _ dProd Subtype.val
  have he_cont : Continuous[iTopology X, iTopology Y] e := e.diffSmooth_toFun.continuous_iTopology
  let eSub : DiffEquiv (e ⁻¹' U) U :=
    { toFun := fun z ↦ ⟨e z.1, z.2⟩
      invFun := fun u ↦ ⟨e.symm u.1, by simp [u.2]⟩
      left_inv := fun z ↦ by ext1; exact e.symm_apply_apply z.1
      right_inv := fun u ↦ by ext1; exact e.apply_symm_apply u.1
      diffSmooth_toFun := by
        rw [diffSmooth_inducedDifferentialSpace_rng]
        exact e.diffSmooth_toFun.comp (diffSmooth_inducedDifferentialSpace_dom Subtype.val)
      diffSmooth_invFun := by
        rw [diffSmooth_inducedDifferentialSpace_rng]
        exact e.diffSmooth_invFun.comp (diffSmooth_inducedDifferentialSpace_dom Subtype.val) }
  refine ⟨n, e ⁻¹' U, W, g ∘ e, hexU, @DiffSmooth.comp X Y (Fin n → ℝ) _ _ dEuc g e hg
    e.diffSmooth_toFun, @IsOpen.preimage X Y (iTopology X) (iTopology Y) e he_cont U hUopen,
    hWopen, fun z hz ↦ hmaps hz, eSub.trans eLoc, fun z ↦ heLoc ⟨e z.1, z.2⟩⟩

/-! ### 3. Coset quotient groupoids of conjugation-invariant subgroup families -/

section CosetQuotientGroupoid

variable {Γ : Type*} [Group Γ]

/-- A set `S` of subgroups of `Γ` is conjugation-invariant if `γ H γ⁻¹ ∈ S` for all `H ∈ S` and
`γ ∈ Γ`. -/
def IsConjInvariantSubgroupFamily (S : Set (Subgroup Γ)) : Prop :=
  ∀ ⦃H : Subgroup Γ⦄, H ∈ S → ∀ γ : Γ, Subgroup.map (MulAut.conj γ).toMonoidHom H ∈ S

@[simp]
theorem isConjInvariantSubgroupFamily_iff {S : Set (Subgroup Γ)} :
    IsConjInvariantSubgroupFamily S ↔
      ∀ ⦃H : Subgroup Γ⦄, H ∈ S → ∀ γ : Γ, Subgroup.map (MulAut.conj γ).toMonoidHom H ∈ S := by
  rfl

/-- An arrow in the coset quotient groupoid `Γ / S ⇉ S` is a subset `A ⊆ Γ` of the form
`γ H η = {γ * h * η | h ∈ H}` for some `γ, η ∈ Γ` and `H ∈ S`. -/
structure CosetQuotientArrow (S : Set (Subgroup Γ)) where
  /-- Underlying subset `A ⊆ Γ`. -/
  carrier : Set Γ
  /-- Existence of `(γ, η, H)` with `H ∈ S` representing `carrier` as `γ H η`. -/
  exists_rep : ∃ (γ η : Γ) (H : Subgroup Γ), H ∈ S ∧
    carrier = {x : Γ | ∃ h ∈ H, x = γ * h * η}

namespace CosetQuotientArrow

variable {S : Set (Subgroup Γ)}

@[ext]
theorem ext {A B : CosetQuotientArrow S} (h : A.carrier = B.carrier) : A = B := by
  cases A; cases B; congr

/-- Every coset arrow `A = γ H η` is nonempty (`γ * η ∈ A`). -/
theorem nonempty (A : CosetQuotientArrow S) : A.carrier.Nonempty := by
  obtain ⟨γ, η, H, _, hA⟩ := A.exists_rep
  rw [hA]
  exact ⟨γ * 1 * η, 1, H.one_mem, rfl⟩

private lemma inv_mul_self_eq_conj {γ η : Γ} (H : Subgroup Γ) :
    ({x : Γ | ∃ h ∈ H, x = γ * h * η})⁻¹ * {x : Γ | ∃ h ∈ H, x = γ * h * η} =
      (Subgroup.map (MulAut.conj η⁻¹).toMonoidHom H : Set Γ) := by
  ext z
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨h₁, hh₁, hu_eq⟩ := Set.mem_inv.mp hu
    obtain ⟨h₂, hh₂, rfl⟩ := hv
    have hu' : u = η⁻¹ * h₁⁻¹ * γ⁻¹ := by
      calc
        u = u⁻¹⁻¹ := (inv_inv u).symm
        _ = (γ * h₁ * η)⁻¹ := by rw [hu_eq]
        _ = η⁻¹ * h₁⁻¹ * γ⁻¹ := by group
    refine ⟨h₁⁻¹ * h₂, H.mul_mem (H.inv_mem hh₁) hh₂, ?_⟩
    rw [hu']
    change η⁻¹ * (h₁⁻¹ * h₂) * η⁻¹⁻¹ = (η⁻¹ * h₁⁻¹ * γ⁻¹) * (γ * h₂ * η)
    group
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(γ * 1 * η)⁻¹, ?_, γ * h * η, ⟨h, hh, rfl⟩, ?_⟩
    · rw [Set.mem_inv, inv_inv]
      exact ⟨1, H.one_mem, rfl⟩
    · change (γ * 1 * η)⁻¹ * (γ * h * η) = η⁻¹ * h * η⁻¹⁻¹
      group

private lemma self_mul_inv_eq_conj {γ η : Γ} (H : Subgroup Γ) :
    {x : Γ | ∃ h ∈ H, x = γ * h * η} * ({x : Γ | ∃ h ∈ H, x = γ * h * η})⁻¹ =
      (Subgroup.map (MulAut.conj γ).toMonoidHom H : Set Γ) := by
  ext z
  constructor
  · rintro ⟨u, ⟨h₁, hh₁, rfl⟩, v, hv, rfl⟩
    obtain ⟨h₂, hh₂, hv_eq⟩ := Set.mem_inv.mp hv
    have hv' : v = η⁻¹ * h₂⁻¹ * γ⁻¹ := by
      calc
        v = v⁻¹⁻¹ := (inv_inv v).symm
        _ = (γ * h₂ * η)⁻¹ := by rw [hv_eq]
        _ = η⁻¹ * h₂⁻¹ * γ⁻¹ := by group
    refine ⟨h₁ * h₂⁻¹, H.mul_mem hh₁ (H.inv_mem hh₂), ?_⟩
    rw [hv']
    change γ * (h₁ * h₂⁻¹) * γ⁻¹ = (γ * h₁ * η) * (η⁻¹ * h₂⁻¹ * γ⁻¹)
    group
  · rintro ⟨h, hh, rfl⟩
    refine ⟨γ * h * η, ⟨h, hh, rfl⟩, (γ * 1 * η)⁻¹, ?_, ?_⟩
    · rw [Set.mem_inv, inv_inv]
      exact ⟨1, H.one_mem, rfl⟩
    · change (γ * h * η) * (γ * 1 * η)⁻¹ = γ * h * γ⁻¹
      group

theorem existsUnique_src (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    ∃! K : S, (K.1 : Set Γ) = A.carrier⁻¹ * A.carrier := by
  obtain ⟨γ, η, H, hHS, hA⟩ := A.exists_rep
  refine ⟨⟨Subgroup.map (MulAut.conj η⁻¹).toMonoidHom H, hS hHS η⁻¹⟩, ?_, ?_⟩
  · change (Subgroup.map (MulAut.conj η⁻¹).toMonoidHom H : Set Γ) = A.carrier⁻¹ * A.carrier
    rw [hA, inv_mul_self_eq_conj]
  · rintro ⟨K', hK'S⟩ hK'
    ext1
    apply SetLike.coe_injective
    change (K' : Set Γ) = (Subgroup.map (MulAut.conj η⁻¹).toMonoidHom H : Set Γ)
    rw [hK', hA, inv_mul_self_eq_conj]

theorem existsUnique_tgt (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    ∃! K : S, (K.1 : Set Γ) = A.carrier * A.carrier⁻¹ := by
  obtain ⟨γ, η, H, hHS, hA⟩ := A.exists_rep
  refine ⟨⟨Subgroup.map (MulAut.conj γ).toMonoidHom H, hS hHS γ⟩, ?_, ?_⟩
  · change (Subgroup.map (MulAut.conj γ).toMonoidHom H : Set Γ) = A.carrier * A.carrier⁻¹
    rw [hA, self_mul_inv_eq_conj]
  · rintro ⟨K', hK'S⟩ hK'
    ext1
    apply SetLike.coe_injective
    change (K' : Set Γ) = (Subgroup.map (MulAut.conj γ).toMonoidHom H : Set Γ)
    rw [hK', hA, self_mul_inv_eq_conj]

/-- Source map `s(A) = A⁻¹ A ∈ S` of the coset quotient groupoid. -/
def src (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) : S :=
  (existsUnique_src hS A).choose

/-- Target map `r(A) = A A⁻¹ ∈ S` of the coset quotient groupoid. -/
def tgt (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) : S :=
  (existsUnique_tgt hS A).choose

@[simp]
theorem coe_src (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    ((src hS A).1 : Set Γ) = A.carrier⁻¹ * A.carrier :=
  (existsUnique_src hS A).choose_spec.1

@[simp]
theorem coe_tgt (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    ((tgt hS A).1 : Set Γ) = A.carrier * A.carrier⁻¹ :=
  (existsUnique_tgt hS A).choose_spec.1

/-- Unit section `u(H) = H` of the coset quotient groupoid. -/
def unit (H : S) : CosetQuotientArrow S where
  carrier := (H.1 : Set Γ)
  exists_rep := ⟨1, 1, H.1, H.2, by ext x; simp⟩

@[simp]
theorem carrier_unit (H : S) : (unit H).carrier = (H.1 : Set Γ) := by rfl

/-- Inversion `ι(A) = A⁻¹` of the coset quotient groupoid. -/
def inv (A : CosetQuotientArrow S) : CosetQuotientArrow S where
  carrier := A.carrier⁻¹
  exists_rep := by
    obtain ⟨γ, η, H, hHS, hA⟩ := A.exists_rep
    refine ⟨η⁻¹, γ⁻¹, H, hHS, ?_⟩
    ext x
    rw [Set.mem_inv, hA]
    constructor
    · rintro ⟨h, hh, hx⟩
      refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
      calc
        x = x⁻¹⁻¹ := (inv_inv x).symm
        _ = (γ * h * η)⁻¹ := by rw [hx]
        _ = η⁻¹ * h⁻¹ * γ⁻¹ := by group
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
      group

@[simp]
theorem carrier_inv (A : CosetQuotientArrow S) : (inv A).carrier = A.carrier⁻¹ := by rfl

private lemma carrier_eq_left_coset (hS : IsConjInvariantSubgroupFamily S)
    (A : CosetQuotientArrow S) {a₀ : Γ} (ha₀ : a₀ ∈ A.carrier) :
    A.carrier = {x : Γ | ∃ k ∈ (src hS A).1, x = a₀ * k} := by
  obtain ⟨γ, η, H, _, hA⟩ := A.exists_rep
  have hsrc : ((src hS A).1 : Set Γ) = A.carrier⁻¹ * A.carrier := coe_src hS A
  ext x
  constructor
  · intro hx
    have hmem : a₀⁻¹ * x ∈ A.carrier⁻¹ * A.carrier :=
      ⟨a₀⁻¹, Set.mem_inv.mpr (by simpa using ha₀), x, hx, rfl⟩
    rw [← hsrc] at hmem
    exact ⟨a₀⁻¹ * x, hmem, by group⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ∈ A.carrier⁻¹ * A.carrier := hsrc ▸ hk
    rw [hA, inv_mul_self_eq_conj] at hk'
    obtain ⟨h, hh, hk_eq⟩ := hk'
    rw [hA] at ha₀ ⊢
    obtain ⟨h₀, hh₀, rfl⟩ := ha₀
    refine ⟨h₀ * h, H.mul_mem hh₀ hh, ?_⟩
    rw [← hk_eq]
    change (γ * h₀ * η) * (η⁻¹ * h * η⁻¹⁻¹) = γ * (h₀ * h) * η
    group

private lemma carrier_eq_right_coset (hS : IsConjInvariantSubgroupFamily S)
    (A : CosetQuotientArrow S) {a₀ : Γ} (ha₀ : a₀ ∈ A.carrier) :
    A.carrier = {x : Γ | ∃ k ∈ (tgt hS A).1, x = k * a₀} := by
  obtain ⟨γ, η, H, _, hA⟩ := A.exists_rep
  have htgt : ((tgt hS A).1 : Set Γ) = A.carrier * A.carrier⁻¹ := coe_tgt hS A
  ext x
  constructor
  · intro hx
    have hmem : x * a₀⁻¹ ∈ A.carrier * A.carrier⁻¹ :=
      ⟨x, hx, a₀⁻¹, Set.mem_inv.mpr (by simpa using ha₀), rfl⟩
    rw [← htgt] at hmem
    exact ⟨x * a₀⁻¹, hmem, by group⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ∈ A.carrier * A.carrier⁻¹ := htgt ▸ hk
    rw [hA, self_mul_inv_eq_conj] at hk'
    obtain ⟨h, hh, hk_eq⟩ := hk'
    rw [hA] at ha₀ ⊢
    obtain ⟨h₀, hh₀, rfl⟩ := ha₀
    refine ⟨h * h₀, H.mul_mem hh hh₀, ?_⟩
    rw [← hk_eq]
    change (γ * h * γ⁻¹) * (γ * h₀ * η) = γ * (h * h₀) * η
    group

/-- Partial multiplication `m(B, A) = B * A` on composable coset arrows (`src B = tgt A`). -/
def mul (hS : IsConjInvariantSubgroupFamily S) (B A : CosetQuotientArrow S)
    (hBA : src hS B = tgt hS A) : CosetQuotientArrow S where
  carrier := B.carrier * A.carrier
  exists_rep := by
    obtain ⟨b₀, hb₀⟩ := B.nonempty
    obtain ⟨a₀, ha₀⟩ := A.nonempty
    let K : Subgroup Γ := (src hS B).1
    have hK : K ∈ S := (src hS B).2
    refine ⟨b₀, a₀, K, hK, ?_⟩
    have hB := carrier_eq_left_coset hS B hb₀
    have hA := carrier_eq_right_coset hS A ha₀
    rw [← hBA] at hA
    ext z
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [hB] at hu
      rw [hA] at hv
      obtain ⟨k₁, hk₁, rfl⟩ := hu
      obtain ⟨k₂, hk₂, rfl⟩ := hv
      exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, by group⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨b₀ * k, ?_, a₀, ha₀, by group⟩
      rw [hB]
      exact ⟨k, hk, rfl⟩

@[simp]
theorem carrier_mul (hS : IsConjInvariantSubgroupFamily S) (B A : CosetQuotientArrow S)
    (hBA : src hS B = tgt hS A) :
    (mul hS B A hBA).carrier = B.carrier * A.carrier := by rfl

@[simp]
theorem src_unit (hS : IsConjInvariantSubgroupFamily S) (H : S) :
    src hS (unit H) = H := by
  ext1; apply SetLike.coe_injective
  rw [coe_src, carrier_unit]
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact H.1.mul_mem (by simpa using H.1.inv_mem (Set.mem_inv.mp hu)) hv
  · intro hx
    exact ⟨1, by simp [H.1.one_mem], x, hx, one_mul x⟩

@[simp]
theorem tgt_unit (hS : IsConjInvariantSubgroupFamily S) (H : S) :
    tgt hS (unit H) = H := by
  ext1; apply SetLike.coe_injective
  rw [coe_tgt, carrier_unit]
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact H.1.mul_mem hu (by simpa using H.1.inv_mem (Set.mem_inv.mp hv))
  · intro hx
    exact ⟨x, hx, 1, by simp [H.1.one_mem], mul_one x⟩

@[simp]
theorem src_inv (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    src hS (inv A) = tgt hS A := by
  ext1; apply SetLike.coe_injective
  rw [coe_src, coe_tgt, carrier_inv, inv_inv]

@[simp]
theorem tgt_inv (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    tgt hS (inv A) = src hS A := by
  ext1; apply SetLike.coe_injective
  rw [coe_tgt, coe_src, carrier_inv, inv_inv]

@[simp]
theorem inv_inv_arrow (A : CosetQuotientArrow S) : inv (inv A) = A := by
  ext1; simp

@[simp]
theorem src_mul (hS : IsConjInvariantSubgroupFamily S) {B A : CosetQuotientArrow S}
    (hBA : src hS B = tgt hS A) : src hS (mul hS B A hBA) = src hS A := by
  obtain ⟨b₀, hb₀⟩ := B.nonempty
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  have hB := carrier_eq_left_coset hS B hb₀
  have hA := carrier_eq_right_coset hS A ha₀
  rw [← hBA] at hA
  have hmul : (mul hS B A hBA).carrier = {z : Γ | ∃ k ∈ (src hS B).1, z = b₀ * k * a₀} := by
    ext z
    rw [carrier_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [hB] at hu; rw [hA] at hv
      obtain ⟨k₁, hk₁, rfl⟩ := hu; obtain ⟨k₂, hk₂, rfl⟩ := hv
      exact ⟨k₁ * k₂, (src hS B).1.mul_mem hk₁ hk₂, by group⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨b₀ * k, hB.symm ▸ ⟨k, hk, rfl⟩, a₀, ha₀, by group⟩
  ext1; apply SetLike.coe_injective
  rw [coe_src, hmul, inv_mul_self_eq_conj]
  have hA_conj : ((src hS A).1 : Set Γ) =
      (Subgroup.map (MulAut.conj a₀⁻¹).toMonoidHom (src hS B).1 : Set Γ) := by
    have hA_set : A.carrier = {z : Γ | ∃ k ∈ (src hS B).1, z = 1 * k * a₀} := by
      simpa using hA
    rw [coe_src, hA_set, inv_mul_self_eq_conj]
  exact hA_conj.symm

@[simp]
theorem tgt_mul (hS : IsConjInvariantSubgroupFamily S) {B A : CosetQuotientArrow S}
    (hBA : src hS B = tgt hS A) : tgt hS (mul hS B A hBA) = tgt hS B := by
  obtain ⟨b₀, hb₀⟩ := B.nonempty
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  have hB := carrier_eq_left_coset hS B hb₀
  have hA := carrier_eq_right_coset hS A ha₀
  rw [← hBA] at hA
  have hmul : (mul hS B A hBA).carrier = {z : Γ | ∃ k ∈ (src hS B).1, z = b₀ * k * a₀} := by
    ext z
    rw [carrier_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [hB] at hu; rw [hA] at hv
      obtain ⟨k₁, hk₁, rfl⟩ := hu; obtain ⟨k₂, hk₂, rfl⟩ := hv
      exact ⟨k₁ * k₂, (src hS B).1.mul_mem hk₁ hk₂, by group⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨b₀ * k, hB.symm ▸ ⟨k, hk, rfl⟩, a₀, ha₀, by group⟩
  ext1; apply SetLike.coe_injective
  rw [coe_tgt, hmul, self_mul_inv_eq_conj]
  have hB_conj : ((tgt hS B).1 : Set Γ) =
      (Subgroup.map (MulAut.conj b₀).toMonoidHom (src hS B).1 : Set Γ) := by
    have hB_set : B.carrier = {z : Γ | ∃ k ∈ (src hS B).1, z = b₀ * k * 1} := by
      simpa using hB
    rw [coe_tgt, hB_set, self_mul_inv_eq_conj]
  exact hB_conj.symm

@[simp]
theorem mul_unit_right (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    mul hS A (unit (src hS A)) (tgt_unit hS (src hS A)).symm = A := by
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  have hA := carrier_eq_left_coset hS A ha₀
  ext1; rw [carrier_mul, carrier_unit]
  ext z
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [hA] at hu ⊢
    obtain ⟨k, hk, rfl⟩ := hu
    exact ⟨k * v, (src hS A).1.mul_mem hk hv, mul_assoc a₀ k v⟩
  · intro hz
    exact ⟨z, hz, 1, (src hS A).1.one_mem, mul_one z⟩

@[simp]
theorem mul_unit_left (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    mul hS (unit (tgt hS A)) A (src_unit hS (tgt hS A)) = A := by
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  have hA := carrier_eq_right_coset hS A ha₀
  ext1; rw [carrier_mul, carrier_unit]
  ext z
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [hA] at hv ⊢
    obtain ⟨k, hk, rfl⟩ := hv
    exact ⟨u * k, (tgt hS A).1.mul_mem hu hk, (mul_assoc u k a₀).symm⟩
  · intro hz
    exact ⟨1, (tgt hS A).1.one_mem, z, hz, one_mul z⟩

@[simp]
theorem mul_inv_right (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    mul hS A (inv A) (tgt_inv hS A).symm = unit (tgt hS A) := by
  ext1
  rw [carrier_mul, carrier_inv, carrier_unit, coe_tgt]

@[simp]
theorem mul_inv_left (hS : IsConjInvariantSubgroupFamily S) (A : CosetQuotientArrow S) :
    mul hS (inv A) A (src_inv hS A) = unit (src hS A) := by
  ext1
  rw [carrier_mul, carrier_inv, carrier_unit, coe_src]

theorem mul_assoc_arrow (hS : IsConjInvariantSubgroupFamily S)
    {C B A : CosetQuotientArrow S} (hCB : src hS C = tgt hS B) (hBA : src hS B = tgt hS A) :
    mul hS (mul hS C B hCB) A ((src_mul hS hCB).trans hBA) =
      mul hS C (mul hS B A hBA) (hCB.trans (tgt_mul hS hBA).symm) := by
  ext1
  simp [_root_.mul_assoc]

/-- Canonical `CategoryTheory.Groupoid S` structure induced by the coset quotient groupoid
`Γ / S ⇉ S`. -/
@[instance_reducible]
def toCategoryGroupoid (hS : IsConjInvariantSubgroupFamily S) : CategoryTheory.Groupoid S where
  Hom H K := {A : CosetQuotientArrow S // src hS A = H ∧ tgt hS A = K}
  id H := ⟨unit H, src_unit hS H, tgt_unit hS H⟩
  comp f g := ⟨mul hS g.1 f.1 (g.2.1.trans f.2.2.symm),
    (src_mul hS _).trans f.2.1, (tgt_mul hS _).trans g.2.2⟩
  id_comp f := Subtype.ext <| CosetQuotientArrow.ext <| by
    simpa [f.2.1] using congrArg carrier (mul_unit_right hS f.1)
  comp_id f := Subtype.ext <| CosetQuotientArrow.ext <| by
    simpa [f.2.2] using congrArg carrier (mul_unit_left hS f.1)
  assoc f g h := Subtype.ext <| CosetQuotientArrow.ext <| by
    simp [_root_.mul_assoc]
  inv f := ⟨inv f.1, (src_inv hS f.1).trans f.2.2, (tgt_inv hS f.1).trans f.2.1⟩
  inv_comp f := Subtype.ext <| (mul_inv_right hS f.1).trans (congrArg unit f.2.2)
  comp_inv f := Subtype.ext <| (mul_inv_left hS f.1).trans (congrArg unit f.2.1)

end CosetQuotientArrow

end CosetQuotientGroupoid

/-! ### 4. Quasi-Lie groupoids over Sikorski differential spaces -/

/-- A *quasi-Lie groupoid* `G ⇉ G₀` over Sikorski differential spaces `G₀` and `G`: all groupoid
structure maps are smooth (`DiffSmooth`, with `G⁽²⁾ ⊆ G × G` carrying the subspace differential
structure of `prodDifferentialSpace G G`) and the source map `src : G → G₀` is a smooth
submersion (`IsDiffSubmersion`). -/
structure QuasiLieGroupoid (G₀ G : Type*) [DifferentialSpace G₀] [DifferentialSpace G] where
  /-- Source map `s : G → G₀`. -/
  src : G → G₀
  /-- Target map `r : G → G₀`. -/
  tgt : G → G₀
  /-- Identity section `u : G₀ → G`. -/
  unit : G₀ → G
  /-- Inversion map `ι : G → G`. -/
  inv : G → G
  /-- Partial composition `m : G → G → G` specified on composable pairs `src g = tgt h`. -/
  mul : G → G → G
  src_unit (x : G₀) : src (unit x) = x
  tgt_unit (x : G₀) : tgt (unit x) = x
  src_mul {g h : G} (hgh : src g = tgt h) : src (mul g h) = src h
  tgt_mul {g h : G} (hgh : src g = tgt h) : tgt (mul g h) = tgt g
  mul_unit_right (g : G) : mul g (unit (src g)) = g
  mul_unit_left (g : G) : mul (unit (tgt g)) g = g
  mul_assoc {g h k : G} (hgh : src g = tgt h) (hhk : src h = tgt k) :
    mul (mul g h) k = mul g (mul h k)
  src_inv (g : G) : src (inv g) = tgt g
  tgt_inv (g : G) : tgt (inv g) = src g
  mul_inv_right (g : G) : mul g (inv g) = unit (tgt g)
  mul_inv_left (g : G) : mul (inv g) g = unit (src g)
  diffSmooth_src : DiffSmooth src
  diffSmooth_tgt : DiffSmooth tgt
  diffSmooth_unit : DiffSmooth unit
  diffSmooth_inv : DiffSmooth inv
  diffSmooth_mul :
    @DiffSmooth {p : G × G // src p.1 = tgt p.2} G
      (@inducedDifferentialSpace _ _ (prodDifferentialSpace G G) Subtype.val) _
      (fun p ↦ mul p.1.1 p.1.2)
  isDiffSubmersion_src : IsDiffSubmersion src

attribute [simp] QuasiLieGroupoid.src_unit QuasiLieGroupoid.tgt_unit
  QuasiLieGroupoid.mul_unit_right QuasiLieGroupoid.mul_unit_left
  QuasiLieGroupoid.src_inv QuasiLieGroupoid.tgt_inv QuasiLieGroupoid.mul_inv_right
  QuasiLieGroupoid.mul_inv_left

namespace QuasiLieGroupoid

variable {G₀ G : Type*} [DifferentialSpace G₀] [DifferentialSpace G]
  (Q : QuasiLieGroupoid G₀ G)

/-- Left cancellation in a quasi-Lie groupoid. -/
theorem mul_left_cancel {g h₁ h₂ : G} (hg₁ : Q.src g = Q.tgt h₁) (hg₂ : Q.src g = Q.tgt h₂)
    (heq : Q.mul g h₁ = Q.mul g h₂) : h₁ = h₂ := by
  have hc := congrArg (Q.mul (Q.inv g)) heq
  have hinv : Q.src (Q.inv g) = Q.tgt g := Q.src_inv g
  have lhs : Q.mul (Q.inv g) (Q.mul g h₁) = h₁ := by
    rw [← Q.mul_assoc hinv hg₁, Q.mul_inv_left, hg₁, Q.mul_unit_left]
  have rhs : Q.mul (Q.inv g) (Q.mul g h₂) = h₂ := by
    rw [← Q.mul_assoc hinv hg₂, Q.mul_inv_left, hg₂, Q.mul_unit_left]
  exact lhs.symm.trans (hc.trans rhs)

/-- Inversion in a quasi-Lie groupoid is an involution (`inv (inv g) = g`). -/
@[simp]
theorem inv_inv (g : G) : Q.inv (Q.inv g) = g := by
  refine Q.mul_left_cancel (g := Q.inv g) (by simp) (Q.src_inv g) ?_
  rw [Q.mul_inv_right, Q.mul_inv_left, Q.tgt_inv]

/-- Inversion `ι : G → G` is a Sikorski diffeomorphism (`DiffEquiv G G`). -/
def invDiffEquiv : DiffEquiv G G where
  toFun := Q.inv
  invFun := Q.inv
  left_inv := Q.inv_inv
  right_inv := Q.inv_inv
  diffSmooth_toFun := Q.diffSmooth_inv
  diffSmooth_invFun := Q.diffSmooth_inv

@[simp]
theorem invDiffEquiv_apply (g : G) : Q.invDiffEquiv g = Q.inv g := by rfl

/-- Unit section `u : G₀ → G` is injective. -/
theorem unit_injective : Function.Injective Q.unit := fun x y h ↦ by
  simpa using congrArg Q.src h

/-- Target map `r = s ∘ ι : G → G₀` is a smooth submersion. -/
theorem isDiffSubmersion_tgt : IsDiffSubmersion Q.tgt := by
  have heq : Q.tgt = Q.src ∘ Q.invDiffEquiv := by ext g; simp
  rw [heq]
  exact Q.isDiffSubmersion_src.comp_diffEquiv Q.invDiffEquiv

/-- A subset `A ⊆ G₀` is *saturated* for `Q` if `s⁻¹(A) = r⁻¹(A)`. -/
def IsSaturated (A : Set G₀) : Prop :=
  Q.src ⁻¹' A = Q.tgt ⁻¹' A

@[simp]
theorem isSaturated_iff {A : Set G₀} :
    Q.IsSaturated A ↔ Q.src ⁻¹' A = Q.tgt ⁻¹' A := by rfl

/-- Trivial quasi-Lie groupoid `X ⇉ X` over any Sikorski differential space `X`. -/
def trivial (X : Type*) [DifferentialSpace X] : QuasiLieGroupoid X X :=
  let _ : DifferentialSpace (X × X) := prodDifferentialSpace X X
  let _ : DifferentialSpace {p : X × X // id p.1 = id p.2} :=
    inducedDifferentialSpace Subtype.val
  { src := id
    tgt := id
    unit := id
    inv := id
    mul := fun x _ ↦ x
    src_unit := fun _ ↦ rfl
    tgt_unit := fun _ ↦ rfl
    src_mul := fun h ↦ h
    tgt_mul := fun _ ↦ rfl
    mul_unit_right := fun _ ↦ rfl
    mul_unit_left := fun _ ↦ rfl
    mul_assoc := fun _ _ ↦ rfl
    src_inv := fun _ ↦ rfl
    tgt_inv := fun _ ↦ rfl
    mul_inv_right := fun _ ↦ rfl
    mul_inv_left := fun _ ↦ rfl
    diffSmooth_src := diffSmooth_id
    diffSmooth_tgt := diffSmooth_id
    diffSmooth_unit := diffSmooth_id
    diffSmooth_inv := diffSmooth_id
    diffSmooth_mul := (diffSmooth_prod_fst X X).comp
      (diffSmooth_inducedDifferentialSpace_dom Subtype.val)
    isDiffSubmersion_src := isDiffSubmersion_id X }

/-- Pair quasi-Lie groupoid `(X × X) ⇉ X` over a Euclidean space `Fin n → ℝ` equipped with its
standard manifold Sikorski differential structure. -/
def euclideanPair (n : ℕ) :
    @QuasiLieGroupoid (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
      (manifoldDifferentialSpace (Fin n → ℝ) (Fin n → ℝ))
      (@prodDifferentialSpace (Fin n → ℝ) (Fin n → ℝ)
        (manifoldDifferentialSpace (Fin n → ℝ) (Fin n → ℝ))
        (manifoldDifferentialSpace (Fin n → ℝ) (Fin n → ℝ))) := by
  let E := Fin n → ℝ
  let _ : DifferentialSpace E := manifoldDifferentialSpace E E
  let _ : DifferentialSpace (E × E) := prodDifferentialSpace E E
  let _ : DifferentialSpace ((E × E) × (E × E)) := prodDifferentialSpace (E × E) (E × E)
  let _ : DifferentialSpace {p : (E × E) × (E × E) // p.1.2 = p.2.1} :=
    inducedDifferentialSpace Subtype.val
  let _ : DifferentialSpace ↥(univ : Set (E × E)) := inducedDifferentialSpace Subtype.val
  let fwd : ↥(univ : Set (E × E)) → ↥(univ : Set (E × E)) :=
    fun u ↦ ⟨(u.1.2, u.1.1), mem_univ _⟩
  have hfwd : DiffSmooth fwd := by
    rw [diffSmooth_inducedDifferentialSpace_rng, diffSmooth_prodDifferentialSpace_rng]
    exact ⟨(diffSmooth_prod_snd E E).comp (diffSmooth_inducedDifferentialSpace_dom Subtype.val),
      (diffSmooth_prod_fst E E).comp (diffSmooth_inducedDifferentialSpace_dom Subtype.val)⟩
  let eSwap : DiffEquiv ↥(univ : Set (E × E)) ↥(univ : Set (E × E)) :=
    ⟨⟨fwd, fwd, fun u ↦ by ext1; exact Prod.swap_swap u.1,
      fun u ↦ by ext1; exact Prod.swap_swap u.1⟩, hfwd, hfwd⟩
  exact
    { src := Prod.snd
      tgt := Prod.fst
      unit := fun x ↦ (x, x)
      inv := Prod.swap
      mul := fun p q ↦ (p.1, q.2)
      src_unit := fun _ ↦ rfl
      tgt_unit := fun _ ↦ rfl
      src_mul := fun _ ↦ rfl
      tgt_mul := fun _ ↦ rfl
      mul_unit_right := fun _ ↦ rfl
      mul_unit_left := fun _ ↦ rfl
      mul_assoc := fun _ _ ↦ rfl
      src_inv := fun _ ↦ rfl
      tgt_inv := fun _ ↦ rfl
      mul_inv_right := fun _ ↦ rfl
      mul_inv_left := fun _ ↦ rfl
      diffSmooth_src := diffSmooth_prod_snd E E
      diffSmooth_tgt := diffSmooth_prod_fst E E
      diffSmooth_unit := (diffSmooth_prodDifferentialSpace_rng _).mpr
        ⟨diffSmooth_id, diffSmooth_id⟩
      diffSmooth_inv := (diffSmooth_prodDifferentialSpace_rng _).mpr
        ⟨diffSmooth_prod_snd E E, diffSmooth_prod_fst E E⟩
      diffSmooth_mul := by
        let Z := {p : (E × E) × (E × E) // p.1.2 = p.2.1}
        have hsub : DiffSmooth (Subtype.val : Z → (E × E) × (E × E)) :=
          diffSmooth_inducedDifferentialSpace_dom Subtype.val
        have h1 : DiffSmooth (fun p : Z ↦ p.1.1.1) :=
          (diffSmooth_prod_fst E E).comp ((diffSmooth_prod_fst (E × E) (E × E)).comp hsub)
        have h2 : DiffSmooth (fun p : Z ↦ p.1.2.2) :=
          (diffSmooth_prod_snd E E).comp ((diffSmooth_prod_snd (E × E) (E × E)).comp hsub)
        exact (diffSmooth_prodDifferentialSpace_rng
          (fun p : Z ↦ (p.1.1.1, p.1.2.2))).mpr ⟨h1, h2⟩
      isDiffSubmersion_src := ⟨diffSmooth_prod_snd E E, fun p ↦ ⟨n, univ, univ, Prod.fst,
        mem_univ p, diffSmooth_prod_fst E E, @isOpen_univ _ (iTopology _),
        @isOpen_univ _ (iTopology _), mapsTo_univ _ _, eSwap, fun _ ↦ rfl⟩⟩ }

end QuasiLieGroupoid

end Diffeology
