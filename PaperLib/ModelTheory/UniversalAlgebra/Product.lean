module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Ultraproducts

import TauCeti.ModelTheory.Semantics

/-!
# Direct Products, Universal Product Cones, and Reduced Products

Coordinatewise first-order structures on terminal one-point carriers, binary Cartesian products,
indexed dependent products, and reduced products modulo arbitrary filters, together with their
universal cone equivalences and preservation of terms, atomic formulas, and strict universal Horn
sentences (`FirstOrder.Language.punitStructure`, `FirstOrder.Language.prodStructure`,
`FirstOrder.Language.piStructure`, `FirstOrder.Language.ReducedProduct.structure`,
`FirstOrder.Language.BoundedFormula.IsStrictHornMatrix`).

## Main declarations

- `FirstOrder.Language.punitStructure`, `FirstOrder.Language.Hom.terminal`,
  `FirstOrder.Language.Hom.instUniqueHomPUnit`, `FirstOrder.Language.Hom.eq_terminal`.
- `FirstOrder.Language.prodStructure`, `FirstOrder.Language.Hom.fst`, `FirstOrder.Language.Hom.snd`,
  `FirstOrder.Language.Hom.prod`, `FirstOrder.Language.Hom.prodEquiv`,
  `FirstOrder.Language.Hom.prodMap`, `FirstOrder.Language.Embedding.diag`,
  `FirstOrder.Language.Embedding.prodMap`, `FirstOrder.Language.Equiv.prodCongr`,
  `FirstOrder.Language.Equiv.prodComm`, `FirstOrder.Language.Equiv.prodAssoc`.
- `FirstOrder.Language.piStructure`, `FirstOrder.Language.Hom.proj`, `FirstOrder.Language.Hom.pi`,
  `FirstOrder.Language.Hom.piEquiv`, `FirstOrder.Language.Hom.piMap`,
  `FirstOrder.Language.Embedding.piMap`, `FirstOrder.Language.Embedding.piDiag`,
  `FirstOrder.Language.Equiv.piCongrRight`, `FirstOrder.Language.Equiv.piCongrLeft'`,
  `FirstOrder.Language.Equiv.piSigma`, `FirstOrder.Language.Equiv.piUnique`,
  `FirstOrder.Language.Equiv.piEmpty`, `FirstOrder.Language.instStructureCond`,
  `FirstOrder.Language.Equiv.prodEquivPiBool`, `FirstOrder.Language.Term.realize_pi`.
- `FirstOrder.Language.ReducedProduct.setoidPrestructure`,
  `FirstOrder.Language.ReducedProduct.structure`,
  `FirstOrder.Language.ReducedProduct.ultraproduct_structure_eq`,
  `FirstOrder.Language.ReducedProduct.mk`,
  `FirstOrder.Language.BoundedFormula.IsAtomic.realize_reducedProduct`.
- `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix`,
  `FirstOrder.Language.BoundedFormula.isStrictHornMatrix_iff_exists_list`,
  `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix.realize_reducedProduct_of_eventually`,
  `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix.realize_reducedProduct`,
  `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix.realize_pi`,
  `FirstOrder.Language.BoundedFormula.IsStrictHornMatrix.realize_prod`,
  `FirstOrder.Language.ringZeroOrOneSentence`,
  `FirstOrder.Language.zmod2_realize_ringZeroOrOneSentence`,
  `FirstOrder.Language.not_prod_zmod2_realize_ringZeroOrOneSentence`,
  `FirstOrder.Language.BoundedFormula.exists_isStrictHornMatrix`,
  `FirstOrder.Language.BoundedFormula.exists_not_isStrictHornMatrix`.
-/

@[expose] public section

universe u v w w' w'' u'

open FirstOrder Filter

namespace FirstOrder.Language

open Structure

/-! ### Terminal Structure on `PUnit` -/

section PUnit
variable {L : Language.{u, v}}

/-- The terminal `L`-structure on a one-element type `PUnit`, interpreting every function symbol as
the constant map to `PUnit.unit` and every relation symbol as identically `True`. -/
instance punitStructure : L.Structure PUnit.{w + 1} := ⟨fun _ _ ↦ PUnit.unit, fun _ _ ↦ True⟩

/-- Function symbols on `PUnit` evaluate to `PUnit.unit`. -/
@[simp] theorem funMap_punit {n : ℕ} (f : L.Functions n) (x : Fin n → PUnit.{w + 1}) :
    funMap f x = PUnit.unit := rfl

/-- Relation symbols on `PUnit` hold universally. -/
theorem relMap_punit {n : ℕ} (r : L.Relations n) (x : Fin n → PUnit.{w + 1}) :
    RelMap r x ↔ True := Iff.rfl

namespace Hom

/-- The unique `L`-homomorphism from an `L`-structure `M` into the terminal structure `PUnit`. -/
def terminal (L : Language.{u, v}) (M : Type w) [L.Structure M] : M →[L] PUnit.{w' + 1} :=
  ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl, fun _ _ _ ↦ trivial⟩

/-- Definitional unfolding of `Hom.terminal`. -/
theorem terminal_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (terminal L M : M →[L] PUnit.{w' + 1}) =
      ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl, fun _ _ _ ↦ trivial⟩ := rfl

/-- The terminal homomorphism `Hom.terminal` sends every element to `PUnit.unit`. -/
@[simp, grind =] theorem terminal_apply {M : Type w} [L.Structure M] (x : M) :
    (terminal L M : M →[L] PUnit.{w' + 1}) x = PUnit.unit := rfl

/-- Every `L`-homomorphism into `PUnit` equals `Hom.terminal`. -/
theorem eq_terminal {M : Type w} [L.Structure M] (f : M →[L] PUnit.{w' + 1}) :
    f = terminal L M := Hom.ext fun _ ↦ rfl

/-- `PUnit` is terminal in the category of `L`-structures and `L`-homomorphisms. -/
instance instUniqueHomPUnit {M : Type w} [L.Structure M] : Unique (M →[L] PUnit.{w' + 1}) :=
  ⟨⟨terminal L M⟩, eq_terminal⟩

end Hom
end PUnit

/-! ### Binary Direct Product `M × N` -/

section Prod
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Coordinatewise `L`-structure on the Cartesian product `M × N` of two `L`-structures. -/
instance prodStructure : L.Structure (M × N) where
  funMap f x := (funMap f (Prod.fst ∘ x), funMap f (Prod.snd ∘ x))
  RelMap r x := RelMap r (Prod.fst ∘ x) ∧ RelMap r (Prod.snd ∘ x)

/-- Function symbols on `M × N` act coordinatewise. -/
@[simp, grind =] theorem prod_funMap {n : ℕ} (f : L.Functions n) (x : Fin n → M × N) :
    funMap f x = (funMap f (Prod.fst ∘ x), funMap f (Prod.snd ∘ x)) := rfl

/-- First coordinate of a function symbol evaluated in `M × N`. -/
@[simp] theorem fst_funMap {n : ℕ} (f : L.Functions n) (x : Fin n → M × N) :
    (funMap f x).1 = funMap f (Prod.fst ∘ x) := rfl

/-- Second coordinate of a function symbol evaluated in `M × N`. -/
@[simp] theorem snd_funMap {n : ℕ} (f : L.Functions n) (x : Fin n → M × N) :
    (funMap f x).2 = funMap f (Prod.snd ∘ x) := rfl

/-- Relation symbols on `M × N` hold iff they hold on both coordinates. -/
@[simp, grind =] theorem prod_relMap {n : ℕ} (r : L.Relations n) (x : Fin n → M × N) :
    RelMap r x ↔ RelMap r (Prod.fst ∘ x) ∧ RelMap r (Prod.snd ∘ x) := Iff.rfl

/-- Constant symbols in `M × N` are interpreted coordinatewise. -/
@[simp] theorem coe_constants_prod (c : L.Constants) : (c : M × N) = ((c : M), (c : N)) := by
  rw [← funMap_eq_coe_constants (x := Fin.elim0), prod_funMap, funMap_eq_coe_constants,
    funMap_eq_coe_constants]

end Prod

namespace Hom
section ProdHom

/-- First coordinate projection `M × N →[L] M` as an `L`-homomorphism. -/
def fst (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    M × N →[L] M := ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ h ↦ h.1⟩

/-- Definitional unfolding of the first coordinate projection `Hom.fst`. -/
theorem fst_def (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    fst L M N = ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ h ↦ h.1⟩ := rfl

/-- Second coordinate projection `M × N →[L] N` as an `L`-homomorphism. -/
def snd (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    M × N →[L] N := ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ h ↦ h.2⟩

/-- Definitional unfolding of the second coordinate projection `Hom.snd`. -/
theorem snd_def (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    snd L M N = ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ h ↦ h.2⟩ := rfl

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Evaluation of the first coordinate projection `Hom.fst` on a pair `p : M × N`. -/
@[simp, grind =] theorem fst_apply (p : M × N) : fst L M N p = p.1 := rfl

/-- Evaluation of the second coordinate projection `Hom.snd` on a pair `p : M × N`. -/
@[simp, grind =] theorem snd_apply (p : M × N) : snd L M N p = p.2 := rfl

/-- Universal pairing homomorphism `P →[L] M × N` induced by `g : P →[L] M` and `h : P →[L] N`. -/
def prod {P : Type*} [L.Structure P] (g : P →[L] M) (h : P →[L] N) : P →[L] M × N :=
  ⟨fun x ↦ (g x, h x), fun f x ↦ Prod.ext (g.map_fun f x) (h.map_fun f x),
    fun r x hr ↦ ⟨g.map_rel r x hr, h.map_rel r x hr⟩⟩

/-- Definitional unfolding of the universal pairing homomorphism `Hom.prod`. -/
theorem prod_def {P : Type*} [L.Structure P] (g : P →[L] M) (h : P →[L] N) :
    g.prod h = ⟨fun x ↦ (g x, h x), fun f x ↦ Prod.ext (g.map_fun f x) (h.map_fun f x),
      fun r x hr ↦ ⟨g.map_rel r x hr, h.map_rel r x hr⟩⟩ := rfl

/-- Evaluation of the pairing homomorphism `g.prod h` at `x : P`. -/
@[simp, grind =] theorem prod_apply {P : Type*} [L.Structure P] (g : P →[L] M) (h : P →[L] N)
    (x : P) : g.prod h x = (g x, h x) := rfl

/-- Composing `Hom.fst` with the pairing `g.prod h` recovers `g`. -/
@[simp] theorem fst_comp_prod {P : Type*} [L.Structure P] (g : P →[L] M) (h : P →[L] N) :
    (fst L M N).comp (g.prod h) = g := rfl

/-- Composing `Hom.snd` with the pairing `g.prod h` recovers `h`. -/
@[simp] theorem snd_comp_prod {P : Type*} [L.Structure P] (g : P →[L] M) (h : P →[L] N) :
    (snd L M N).comp (g.prod h) = h := rfl

/-- Pairing the two coordinate projections `Hom.fst` and `Hom.snd` yields the identity on
`M × N`. -/
@[simp] theorem prod_fst_snd : (fst L M N).prod (snd L M N) = Hom.id L (M × N) := rfl

/-- Two homomorphisms into `M × N` are equal when their compositions with `fst` and `snd` agree. -/
theorem prod_ext {P : Type*} [L.Structure P] {f₁ f₂ : P →[L] M × N}
    (h₁ : (fst L M N).comp f₁ = (fst L M N).comp f₂)
    (h₂ : (snd L M N).comp f₁ = (snd L M N).comp f₂) : f₁ = f₂ :=
  Hom.ext fun x ↦ Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x)

/-- Universal property of binary direct products: homomorphisms into `M × N` correspond bijectively
to pairs of homomorphisms into `M` and `N`. -/
def prodEquiv {P : Type*} [L.Structure P] : (P →[L] M × N) ≃ (P →[L] M) × (P →[L] N) :=
  ⟨fun f ↦ ((fst L M N).comp f, (snd L M N).comp f), fun gh ↦ gh.1.prod gh.2,
    fun _ ↦ Hom.ext fun _ ↦ Prod.ext rfl rfl, fun _ ↦ Prod.ext rfl rfl⟩

/-- Definitional unfolding of the binary product universal equivalence `Hom.prodEquiv`. -/
theorem prodEquiv_def {P : Type*} [L.Structure P] :
    (prodEquiv : (P →[L] M × N) ≃ (P →[L] M) × (P →[L] N)) =
      ⟨fun f ↦ ((fst L M N).comp f, (snd L M N).comp f), fun gh ↦ gh.1.prod gh.2,
        fun _ ↦ Hom.ext fun _ ↦ Prod.ext rfl rfl, fun _ ↦ Prod.ext rfl rfl⟩ := rfl

/-- Forward action of `Hom.prodEquiv`, post-composing with `Hom.fst` and `Hom.snd`. -/
@[simp] theorem prodEquiv_apply {P : Type*} [L.Structure P] (f : P →[L] M × N) :
    prodEquiv f = ((fst L M N).comp f, (snd L M N).comp f) := rfl

/-- Inverse action of `Hom.prodEquiv`, pairing two homomorphisms via `Hom.prod`. -/
@[simp] theorem prodEquiv_symm_apply {P : Type*} [L.Structure P] (gh : (P →[L] M) × (P →[L] N)) :
    prodEquiv.symm gh = gh.1.prod gh.2 := rfl

/-- Cartesian product `M × N →[L] M' × N'` of two `L`-homomorphisms. -/
def prodMap {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M →[L] M') (h : N →[L] N') : M × N →[L] M' × N' :=
  (g.comp (fst L M N)).prod (h.comp (snd L M N))

/-- Definitional unfolding of the product homomorphism `Hom.prodMap`. -/
theorem prodMap_def {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M →[L] M') (h : N →[L] N') :
    prodMap g h = (g.comp (fst L M N)).prod (h.comp (snd L M N)) := rfl

/-- Evaluation of `Hom.prodMap g h` on a pair `p : M × N`. -/
@[simp, grind =] theorem prodMap_apply {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M →[L] M') (h : N →[L] N') (p : M × N) : prodMap g h p = (g p.1, h p.2) := rfl

/-- `Hom.prodMap g h` is surjective whenever `g` and `h` are surjective. -/
theorem prodMap_surjective {M' N' : Type*} [L.Structure M'] [L.Structure N']
    {g : M →[L] M'} {h : N →[L] N'}
    (hg : Function.Surjective g) (hh : Function.Surjective h) :
    Function.Surjective (prodMap g h) := hg.prodMap hh

end ProdHom
end Hom

namespace Embedding
section ProdEmbedding

/-- Diagonal `L`-embedding `M ↪[L] M × M` sending `x ↦ (x, x)`. -/
def diag (L : Language.{u, v}) (M : Type w) [L.Structure M] : M ↪[L] M × M :=
  ⟨⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩, fun _ _ ↦ rfl, fun _ _ ↦ and_self_iff⟩

/-- Definitional unfolding of the diagonal embedding `Embedding.diag`. -/
theorem diag_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    diag L M =
      ⟨⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩, fun _ _ ↦ rfl, fun _ _ ↦ and_self_iff⟩ :=
  rfl

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Evaluation of the diagonal embedding `Embedding.diag` at `x : M`. -/
@[simp, grind =] theorem diag_apply (x : M) : diag L M x = (x, x) := rfl

/-- Cartesian product `M × N ↪[L] M' × N'` of two `L`-embeddings. -/
def prodMap {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ↪[L] M') (h : N ↪[L] N') : M × N ↪[L] M' × N' :=
  ⟨g.toEmbedding.prodMap h.toEmbedding,
    fun f x ↦ Prod.ext (g.map_fun f (Prod.fst ∘ x)) (h.map_fun f (Prod.snd ∘ x)),
    fun r x ↦ and_congr (g.map_rel r (Prod.fst ∘ x)) (h.map_rel r (Prod.snd ∘ x))⟩

/-- Definitional unfolding of the product embedding `Embedding.prodMap`. -/
theorem prodMap_def {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ↪[L] M') (h : N ↪[L] N') :
    prodMap g h = ⟨g.toEmbedding.prodMap h.toEmbedding,
      fun f x ↦ Prod.ext (g.map_fun f (Prod.fst ∘ x)) (h.map_fun f (Prod.snd ∘ x)),
      fun r x ↦ and_congr (g.map_rel r (Prod.fst ∘ x)) (h.map_rel r (Prod.snd ∘ x))⟩ := rfl

/-- Evaluation of `Embedding.prodMap g h` on a pair `p : M × N`. -/
@[simp, grind =] theorem prodMap_apply {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ↪[L] M') (h : N ↪[L] N') (p : M × N) : prodMap g h p = (g p.1, h p.2) := rfl

end ProdEmbedding
end Embedding

namespace Equiv
section ProdEquiv
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Cartesian product `M × N ≃[L] M' × N'` of two `L`-isomorphisms. -/
def prodCongr {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ≃[L] M') (h : N ≃[L] N') : M × N ≃[L] M' × N' :=
  ⟨g.toEquiv.prodCongr h.toEquiv,
    fun f x ↦ Prod.ext (g.map_fun f (Prod.fst ∘ x)) (h.map_fun f (Prod.snd ∘ x)),
    fun r x ↦ and_congr (g.map_rel r (Prod.fst ∘ x)) (h.map_rel r (Prod.snd ∘ x))⟩

/-- Definitional unfolding of the product isomorphism `Equiv.prodCongr`. -/
theorem prodCongr_def {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ≃[L] M') (h : N ≃[L] N') :
    prodCongr g h = ⟨g.toEquiv.prodCongr h.toEquiv,
      fun f x ↦ Prod.ext (g.map_fun f (Prod.fst ∘ x)) (h.map_fun f (Prod.snd ∘ x)),
      fun r x ↦ and_congr (g.map_rel r (Prod.fst ∘ x)) (h.map_rel r (Prod.snd ∘ x))⟩ := rfl

/-- Forward evaluation of `Equiv.prodCongr g h` on a pair `p : M × N`. -/
@[simp] theorem prodCongr_apply {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ≃[L] M') (h : N ≃[L] N') (p : M × N) : prodCongr g h p = (g p.1, h p.2) := rfl

/-- Inverse evaluation of `Equiv.prodCongr g h` on a pair `p : M' × N'`. -/
@[simp] theorem prodCongr_symm_apply {M' N' : Type*} [L.Structure M'] [L.Structure N']
    (g : M ≃[L] M') (h : N ≃[L] N') (p : M' × N') :
    (prodCongr g h).symm p = (g.symm p.1, h.symm p.2) := rfl

/-- Symmetry isomorphism `M × N ≃[L] N × M` swapping coordinates of a binary direct product. -/
def prodComm : M × N ≃[L] N × M := ⟨_root_.Equiv.prodComm M N, fun _ _ ↦ rfl, fun _ _ ↦ and_comm⟩

/-- Definitional unfolding of the symmetry isomorphism `Equiv.prodComm`. -/
theorem prodComm_def :
    (prodComm : M × N ≃[L] N × M) =
      ⟨_root_.Equiv.prodComm M N, fun _ _ ↦ rfl, fun _ _ ↦ and_comm⟩ := rfl

/-- Forward evaluation of `Equiv.prodComm`, swapping coordinates of `p : M × N`. -/
@[simp] theorem prodComm_apply (p : M × N) : (prodComm : M × N ≃[L] N × M) p = p.swap := rfl

/-- Inverse evaluation of `Equiv.prodComm`, swapping coordinates of `p : N × M`. -/
@[simp] theorem prodComm_symm_apply (p : N × M) :
    (prodComm : M × N ≃[L] N × M).symm p = p.swap := rfl

/-- Associativity isomorphism `(M × N) × P ≃[L] M × (N × P)` for binary direct products. -/
def prodAssoc {P : Type w''} [L.Structure P] : (M × N) × P ≃[L] M × (N × P) :=
  ⟨_root_.Equiv.prodAssoc M N P, fun _ _ ↦ rfl, fun _ _ ↦ and_assoc.symm⟩

/-- Definitional unfolding of the associativity isomorphism `Equiv.prodAssoc`. -/
theorem prodAssoc_def {P : Type w''} [L.Structure P] :
    (prodAssoc : (M × N) × P ≃[L] M × (N × P)) =
      ⟨_root_.Equiv.prodAssoc M N P, fun _ _ ↦ rfl, fun _ _ ↦ and_assoc.symm⟩ := rfl

/-- Forward evaluation of `Equiv.prodAssoc`, reassociating `(M × N) × P` to `M × (N × P)`. -/
@[simp] theorem prodAssoc_apply {P : Type w''} [L.Structure P] (p : (M × N) × P) :
    (prodAssoc : (M × N) × P ≃[L] M × (N × P)) p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Inverse evaluation of `Equiv.prodAssoc`, reassociating `M × (N × P)` to `(M × N) × P`. -/
@[simp] theorem prodAssoc_symm_apply {P : Type w''} [L.Structure P] (p : M × (N × P)) :
    (prodAssoc : (M × N) × P ≃[L] M × (N × P)).symm p = ((p.1, p.2.1), p.2.2) := rfl

end ProdEquiv
end Equiv

section ProdSemantics
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Terms evaluate coordinatewise in a binary direct product `M × N`. -/
@[simp, grind =] theorem Term.realize_prod {α : Type*} (v : α → M × N) (t : L.Term α) :
    t.realize v = (t.realize (Prod.fst ∘ v), t.realize (Prod.snd ∘ v)) :=
  Prod.ext (HomClass.realize_term (Hom.fst L M N)).symm
    (HomClass.realize_term (Hom.snd L M N)).symm

/-- First coordinate of term evaluation in `M × N`. -/
theorem Term.fst_realize_prod {α : Type*} (v : α → M × N) (t : L.Term α) :
    (t.realize v).1 = t.realize (Prod.fst ∘ v) := by rw [Term.realize_prod]

/-- Second coordinate of term evaluation in `M × N`. -/
theorem Term.snd_realize_prod {α : Type*} (v : α → M × N) (t : L.Term α) :
    (t.realize v).2 = t.realize (Prod.snd ∘ v) := by rw [Term.realize_prod]

/-- Atomic bounded formulas hold in `M × N` if and only if they hold in both `M` and `N`. -/
theorem BoundedFormula.IsAtomic.realize_prod {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsAtomic) (v : α → M × N) (xs : Fin n → M × N) :
    φ.Realize v xs ↔
      φ.Realize (Prod.fst ∘ v) (Prod.fst ∘ xs) ∧ φ.Realize (Prod.snd ∘ v) (Prod.snd ∘ xs) := by
  cases hφ with
  | equal t₁ t₂ =>
    simp only [BoundedFormula.realize_bdEqual, Term.realize_prod, Prod.mk.injEq, Sum.comp_elim]
  | rel R ts =>
    have h₁ : (Prod.fst ∘ fun i ↦ (ts i).realize (Sum.elim v xs)) =
        fun i ↦ (ts i).realize (Sum.elim (Prod.fst ∘ v) (Prod.fst ∘ xs)) := by
      ext i; simp only [Function.comp_apply, Term.fst_realize_prod, Sum.comp_elim]
    have h₂ : (Prod.snd ∘ fun i ↦ (ts i).realize (Sum.elim v xs)) =
        fun i ↦ (ts i).realize (Sum.elim (Prod.snd ∘ v) (Prod.snd ∘ xs)) := by
      ext i; simp only [Function.comp_apply, Term.snd_realize_prod, Sum.comp_elim]
    simp only [BoundedFormula.realize_rel, prod_relMap, h₁, h₂]

end ProdSemantics

/-! ### Indexed Direct Product `∀ i, M i` -/

section Pi
variable {L : Language.{u, v}}

/-- Coordinatewise `L`-structure on the indexed dependent product `∀ i, M i` of a family of
`L`-structures. -/
instance piStructure {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)] :
    L.Structure (∀ i, M i) where
  funMap f x i := funMap f fun k ↦ x k i
  RelMap r x := ∀ i, RelMap r fun k ↦ x k i

/-- Function symbols on `∀ i, M i` act coordinatewise. -/
@[simp, grind =] theorem pi_funMap_apply {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    {n : ℕ} (f : L.Functions n) (x : Fin n → ∀ i, M i) (i : ι) :
    funMap f x i = funMap f fun k ↦ x k i := rfl

/-- Relation symbols on `∀ i, M i` hold iff they hold at every coordinate. -/
@[simp, grind =] theorem pi_relMap {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    {n : ℕ} (r : L.Relations n) (x : Fin n → ∀ i, M i) :
    RelMap r x ↔ ∀ i, RelMap r fun k ↦ x k i := Iff.rfl

/-- Constant symbols in `∀ j, M j` evaluate coordinatewise at each index `i`. -/
@[simp] theorem coe_constants_pi_apply {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    (c : L.Constants) (i : ι) : (c : ∀ j, M j) i = (c : M i) := by
  rw [← funMap_eq_coe_constants (x := Fin.elim0), pi_funMap_apply, funMap_eq_coe_constants]

namespace Hom

/-- Coordinate evaluation `(∀ j, M j) →[L] M i` at `i : ι` as an `L`-homomorphism. -/
def proj (L : Language.{u, v}) {ι : Type*} (M : ι → Type*) [∀ i, L.Structure (M i)] (i : ι) :
    (∀ j, M j) →[L] M i := ⟨fun x ↦ x i, fun _ _ ↦ rfl, fun _ _ h ↦ h i⟩

/-- Definitional unfolding of the coordinate projection `Hom.proj`. -/
theorem proj_def (L : Language.{u, v}) {ι : Type*} (M : ι → Type*) [∀ i, L.Structure (M i)]
    (i : ι) : proj L M i = ⟨fun x ↦ x i, fun _ _ ↦ rfl, fun _ _ h ↦ h i⟩ := rfl

/-- Evaluation of the coordinate projection `Hom.proj L M i` on `x : ∀ j, M j`. -/
@[simp, grind =] theorem proj_apply {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    (i : ι) (x : ∀ j, M j) : proj L M i x = x i := rfl

/-- Universal product cone homomorphism `P →[L] ∀ i, M i` induced by a family `∀ i, P →[L] M i`. -/
def pi {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*} [∀ i, L.Structure (M i)]
    (g : ∀ i, P →[L] M i) : P →[L] ∀ i, M i :=
  ⟨fun x i ↦ g i x, fun f x ↦ funext fun i ↦ (g i).map_fun f x,
    fun r x hr i ↦ (g i).map_rel r x hr⟩

/-- Definitional unfolding of the product cone homomorphism `Hom.pi`. -/
theorem pi_def {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*} [∀ i, L.Structure (M i)]
    (g : ∀ i, P →[L] M i) :
    pi g = ⟨fun x i ↦ g i x, fun f x ↦ funext fun i ↦ (g i).map_fun f x,
      fun r x hr i ↦ (g i).map_rel r x hr⟩ := rfl

/-- Coordinate evaluation of `Hom.pi g` at `x : P` and index `i : ι`. -/
@[simp, grind =] theorem pi_apply {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*}
    [∀ i, L.Structure (M i)] (g : ∀ i, P →[L] M i) (x : P) (i : ι) : pi g x i = g i x := rfl

/-- Composing the `i`-th coordinate projection with `Hom.pi g` recovers `g i`. -/
@[simp] theorem proj_comp_pi {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*}
    [∀ i, L.Structure (M i)] (g : ∀ i, P →[L] M i) (i : ι) :
    (proj L M i).comp (pi g) = g i := rfl

/-- Pairing the coordinate projections `Hom.proj L M` yields the identity on `∀ i, M i`. -/
@[simp] theorem pi_proj {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)] :
    pi (proj L M) = Hom.id L (∀ i, M i) := rfl

/-- Two homomorphisms into `∀ i, M i` are equal when all coordinate projections agree. -/
theorem pi_ext {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*} [∀ i, L.Structure (M i)]
    {f₁ f₂ : P →[L] ∀ i, M i} (h : ∀ i, (proj L M i).comp f₁ = (proj L M i).comp f₂) : f₁ = f₂ :=
  Hom.ext fun x ↦ funext fun i ↦ DFunLike.congr_fun (h i) x

/-- Universal property of indexed direct products: homomorphisms into `∀ i, M i` correspond
bijectively to indexed families of homomorphisms `∀ i, P →[L] M i`. -/
def piEquiv {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*} [∀ i, L.Structure (M i)] :
    (P →[L] ∀ i, M i) ≃ ∀ i, P →[L] M i :=
  ⟨fun f i ↦ (proj L M i).comp f, pi, fun _ ↦ Hom.ext fun _ ↦ rfl, fun _ ↦ funext fun _ ↦ rfl⟩

/-- Definitional unfolding of the indexed product universal equivalence `Hom.piEquiv`. -/
theorem piEquiv_def {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*}
    [∀ i, L.Structure (M i)] :
    (piEquiv : (P →[L] ∀ i, M i) ≃ ∀ i, P →[L] M i) =
      ⟨fun f i ↦ (proj L M i).comp f, pi,
        fun _ ↦ Hom.ext fun _ ↦ rfl, fun _ ↦ funext fun _ ↦ rfl⟩ := rfl

/-- Forward action of `Hom.piEquiv`, post-composing with `Hom.proj L M i`. -/
@[simp] theorem piEquiv_apply {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*}
    [∀ i, L.Structure (M i)] (f : P →[L] ∀ i, M i) (i : ι) :
    piEquiv f i = (proj L M i).comp f := rfl

/-- Inverse action of `Hom.piEquiv`, assembling a cone family via `Hom.pi`. -/
@[simp] theorem piEquiv_symm_apply {ι : Type*} {P : Type*} [L.Structure P] {M : ι → Type*}
    [∀ i, L.Structure (M i)] (g : ∀ i, P →[L] M i) : piEquiv.symm g = pi g := rfl

/-- Coordinatewise `L`-homomorphism `(∀ i, M i) →[L] (∀ i, N i)` induced by `∀ i, M i →[L] N i`. -/
def piMap {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (g : ∀ i, M i →[L] N i) : (∀ i, M i) →[L] (∀ i, N i) :=
  pi fun i ↦ (g i).comp (proj L M i)

/-- Definitional unfolding of the coordinatewise homomorphism `Hom.piMap`. -/
theorem piMap_def {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (g : ∀ i, M i →[L] N i) : piMap g = pi fun i ↦ (g i).comp (proj L M i) := rfl

/-- Coordinate evaluation of `Hom.piMap g` on `x : ∀ i, M i` at index `i : ι`. -/
@[simp, grind =] theorem piMap_apply {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] (g : ∀ i, M i →[L] N i) (x : ∀ i, M i) (i : ι) :
    piMap g x i = g i (x i) := rfl

/-- `Hom.piMap g` is surjective whenever every coordinate homomorphism `g i` is surjective. -/
theorem piMap_surjective {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] {g : ∀ i, M i →[L] N i} (hg : ∀ i, Function.Surjective (g i)) :
    Function.Surjective (piMap g) := Function.Surjective.piMap hg

end Hom

namespace Embedding

/-- Coordinatewise `L`-embedding `(∀ i, M i) ↪[L] (∀ i, N i)` induced by `∀ i, M i ↪[L] N i`. -/
def piMap {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (g : ∀ i, M i ↪[L] N i) : (∀ i, M i) ↪[L] (∀ i, N i) :=
  ⟨⟨fun x i ↦ g i (x i), fun _ _ h ↦ funext fun i ↦ (g i).injective (congr_fun h i)⟩,
    fun f x ↦ funext fun i ↦ (g i).map_fun f fun k ↦ x k i,
    fun r x ↦ forall_congr' fun i ↦ (g i).map_rel r fun k ↦ x k i⟩

/-- Definitional unfolding of the coordinatewise embedding `Embedding.piMap`. -/
theorem piMap_def {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (g : ∀ i, M i ↪[L] N i) :
    piMap g = ⟨⟨fun x i ↦ g i (x i), fun _ _ h ↦ funext fun i ↦ (g i).injective (congr_fun h i)⟩,
      fun f x ↦ funext fun i ↦ (g i).map_fun f fun k ↦ x k i,
      fun r x ↦ forall_congr' fun i ↦ (g i).map_rel r fun k ↦ x k i⟩ := rfl

/-- Coordinate evaluation of `Embedding.piMap g` on `x : ∀ i, M i` at index `i : ι`. -/
@[simp, grind =] theorem piMap_apply {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] (g : ∀ i, M i ↪[L] N i) (x : ∀ i, M i) (i : ι) :
    piMap g x i = g i (x i) := rfl

/-- The underlying homomorphism of `Embedding.piMap g` is `Hom.piMap` of the coordinate
homomorphisms. -/
@[simp] theorem piMap_toHom {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] (g : ∀ i, M i ↪[L] N i) :
    (piMap g).toHom = Hom.piMap fun i ↦ (g i).toHom := rfl

/-- Constant-tuple diagonal `L`-embedding `M ↪[L] (ι → M)` over a nonempty index type `ι`. -/
def piDiag (L : Language.{u, v}) (ι : Type*) [Nonempty ι] (M : Type w) [L.Structure M] :
    M ↪[L] (ι → M) where
  toFun x _ := x
  inj' _ _ h := let ⟨i⟩ := ‹Nonempty ι›; congr_fun h i
  map_fun' _ _ := rfl
  map_rel' _ _ := by simp only [pi_relMap, Function.comp_apply, forall_const]

/-- Underlying set embedding of the constant-tuple diagonal `Embedding.piDiag`. -/
theorem piDiag_def (L : Language.{u, v}) (ι : Type*) [Nonempty ι] (M : Type w) [L.Structure M] :
    (piDiag L ι M : M ↪[L] (ι → M)).toEmbedding =
      ⟨fun x _ ↦ x, fun _ _ h ↦ let ⟨i⟩ := ‹Nonempty ι›; congr_fun h i⟩ := rfl

/-- Coordinate evaluation of `Embedding.piDiag L ι M` at `x : M` and index `i : ι`. -/
@[simp, grind =] theorem piDiag_apply (ι : Type*) [Nonempty ι] {M : Type w} [L.Structure M]
    (x : M) (i : ι) : piDiag L ι M x i = x := rfl

end Embedding

namespace Equiv

/-- Coordinatewise `L`-isomorphism `(∀ i, M i) ≃[L] (∀ i, N i)` induced by `∀ i, M i ≃[L] N i`. -/
def piCongrRight {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (e : ∀ i, M i ≃[L] N i) : (∀ i, M i) ≃[L] (∀ i, N i) :=
  ⟨_root_.Equiv.piCongrRight fun i ↦ (e i).toEquiv,
    fun f x ↦ funext fun i ↦ (e i).map_fun f fun k ↦ x k i,
    fun r x ↦ forall_congr' fun i ↦ (e i).map_rel r fun k ↦ x k i⟩

/-- Definitional unfolding of the coordinatewise isomorphism `Equiv.piCongrRight`. -/
theorem piCongrRight_def {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] (e : ∀ i, M i ≃[L] N i) :
    piCongrRight e = ⟨_root_.Equiv.piCongrRight fun i ↦ (e i).toEquiv,
      fun f x ↦ funext fun i ↦ (e i).map_fun f fun k ↦ x k i,
      fun r x ↦ forall_congr' fun i ↦ (e i).map_rel r fun k ↦ x k i⟩ := rfl

/-- Forward coordinate evaluation of `Equiv.piCongrRight e` on `x : ∀ i, M i`. -/
@[simp] theorem piCongrRight_apply {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] (e : ∀ i, M i ≃[L] N i) (x : ∀ i, M i) (i : ι) :
    piCongrRight e x i = e i (x i) := rfl

/-- Inverse coordinate evaluation of `Equiv.piCongrRight e` on `y : ∀ i, N i`. -/
@[simp] theorem piCongrRight_symm_apply {ι : Type*} {M N : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, L.Structure (N i)] (e : ∀ i, M i ≃[L] N i) (y : ∀ i, N i) (i : ι) :
    (piCongrRight e).symm y i = (e i).symm (y i) := rfl

private lemma funMap_eq_rec {κ : Type*} {k₁ k₂ : κ} (M : κ → Type*) [∀ k, L.Structure (M k)]
    (h : k₁ = k₂) {n : ℕ} (f : L.Functions n) (x : Fin n → M k₁) :
    h ▸ funMap f x = funMap f fun j ↦ h ▸ x j := by subst h; rfl

private lemma relMap_eq_rec {κ : Type*} {k₁ k₂ : κ} (M : κ → Type*) [∀ k, L.Structure (M k)]
    (h : k₁ = k₂) {n : ℕ} (r : L.Relations n) (x : Fin n → M k₁) :
    (RelMap r fun j ↦ h ▸ x j) ↔ RelMap r x := by subst h; rfl

/-- Reindexing `L`-isomorphism `(∀ i, M (e i)) ≃[L] (∀ k, M k)` along a bijection `e : ι ≃ κ`. -/
def piCongrLeft' {ι κ : Type*} (M : κ → Type*) [∀ k, L.Structure (M k)] (e : ι ≃ κ) :
    (∀ i, M (e i)) ≃[L] (∀ k, M k) where
  toEquiv := _root_.Equiv.piCongrLeft M e
  map_fun' f x := funext fun k ↦ by
    simp only [_root_.Equiv.toFun_as_coe, _root_.Equiv.piCongrLeft_apply, pi_funMap_apply,
      Function.comp_apply]
    exact funMap_eq_rec M (e.apply_symm_apply k) f fun j ↦ x j (e.symm k)
  map_rel' r x := by
    simp only [_root_.Equiv.toFun_as_coe, pi_relMap, Function.comp_apply,
      _root_.Equiv.piCongrLeft_apply]
    refine ⟨fun h i ↦ ?_, fun h k ↦
      (relMap_eq_rec M (e.apply_symm_apply k) r fun j ↦ x j (e.symm k)).2 (h (e.symm k))⟩
    have hi := (relMap_eq_rec M (e.apply_symm_apply (e i)) r
      fun j ↦ x j (e.symm (e i))).1 (h (e i))
    have h_tr : ∀ {i₁ i₂ : ι} (p : i₁ = i₂),
        RelMap r (fun j ↦ x j i₁) → RelMap r (fun j ↦ x j i₂) := by
      intro i₁ i₂ p hp; subst p; exact hp
    exact h_tr (e.symm_apply_apply i) hi

/-- Underlying equivalence of the reindexing isomorphism `Equiv.piCongrLeft'`. -/
theorem piCongrLeft'_def {ι κ : Type*} (M : κ → Type*) [∀ k, L.Structure (M k)] (e : ι ≃ κ) :
    (piCongrLeft' M e : (∀ i, M (e i)) ≃[L] (∀ k, M k)).toEquiv = _root_.Equiv.piCongrLeft M e :=
  rfl

/-- Forward coordinate evaluation of `Equiv.piCongrLeft' M e` on `x : ∀ i, M (e i)`. -/
@[simp] theorem piCongrLeft'_apply {ι κ : Type*} (M : κ → Type*) [∀ k, L.Structure (M k)]
    (e : ι ≃ κ) (x : ∀ i, M (e i)) (k : κ) :
    (piCongrLeft' M e : (∀ i, M (e i)) ≃[L] (∀ k, M k)) x k =
      _root_.Equiv.piCongrLeft M e x k := rfl

/-- Inverse coordinate evaluation of `Equiv.piCongrLeft' M e` on `y : ∀ k, M k`. -/
@[simp] theorem piCongrLeft'_symm_apply {ι κ : Type*} (M : κ → Type*) [∀ k, L.Structure (M k)]
    (e : ι ≃ κ) (y : ∀ k, M k) (i : ι) :
    (piCongrLeft' M e : (∀ i, M (e i)) ≃[L] (∀ k, M k)).symm y i = y (e i) := rfl

/-- Currying `L`-isomorphism `(∀ p : Σ i, κ i, M p.1 p.2) ≃[L] (∀ i j, M i j)` for doubly indexed
direct products. -/
def piSigma {ι : Type*} {κ : ι → Type*} (M : ∀ i, κ i → Type*) [∀ i j, L.Structure (M i j)] :
    (∀ p : Σ i, κ i, M p.1 p.2) ≃[L] (∀ i j, M i j) :=
  ⟨_root_.Equiv.piCurry M, fun _ _ ↦ rfl, fun _ _ ↦ ⟨fun h ⟨i, j⟩ ↦ h i j, fun h i j ↦ h ⟨i, j⟩⟩⟩

/-- Underlying equivalence of the currying isomorphism `Equiv.piSigma`. -/
theorem piSigma_def {ι : Type*} {κ : ι → Type*} (M : ∀ i, κ i → Type*)
    [∀ i j, L.Structure (M i j)] :
    (piSigma M : (∀ p : Σ i, κ i, M p.1 p.2) ≃[L] (∀ i j, M i j)).toEquiv =
      _root_.Equiv.piCurry M := rfl

/-- Forward evaluation of `Equiv.piSigma M` at indices `i : ι` and `j : κ i`. -/
@[simp] theorem piSigma_apply {ι : Type*} {κ : ι → Type*} (M : ∀ i, κ i → Type*)
    [∀ i j, L.Structure (M i j)] (x : ∀ p : Σ i, κ i, M p.1 p.2) (i : ι) (j : κ i) :
    (piSigma M : (∀ p : Σ i, κ i, M p.1 p.2) ≃[L] (∀ i j, M i j)) x i j = x ⟨i, j⟩ := rfl

/-- Inverse evaluation of `Equiv.piSigma M` at a dependent pair `p : Σ i, κ i`. -/
@[simp] theorem piSigma_symm_apply {ι : Type*} {κ : ι → Type*} (M : ∀ i, κ i → Type*)
    [∀ i j, L.Structure (M i j)] (y : ∀ i j, M i j) (p : Σ i, κ i) :
    (piSigma M : (∀ p : Σ i, κ i, M p.1 p.2) ≃[L] (∀ i j, M i j)).symm y p = y p.1 p.2 := rfl

/-- Direct product over a singleton index type `[Unique ι]` is isomorphic to `M default`. -/
def piUnique {ι : Type*} [Unique ι] (M : ι → Type*) [∀ i, L.Structure (M i)] :
    (∀ i, M i) ≃[L] M default where
  toEquiv := _root_.Equiv.piUnique M
  map_fun' _ _ := rfl
  map_rel' _ _ := by
    simp only [_root_.Equiv.toFun_as_coe, _root_.Equiv.piUnique_apply, pi_relMap, Unique.forall_iff]
    rfl

/-- Underlying equivalence of the singleton-index isomorphism `Equiv.piUnique`. -/
theorem piUnique_def {ι : Type*} [Unique ι] (M : ι → Type*) [∀ i, L.Structure (M i)] :
    (piUnique M : (∀ i, M i) ≃[L] M default).toEquiv = _root_.Equiv.piUnique M := rfl

/-- Forward evaluation of `Equiv.piUnique M`, evaluating at `default : ι`. -/
@[simp] theorem piUnique_apply {ι : Type*} [Unique ι] (M : ι → Type*) [∀ i, L.Structure (M i)]
    (x : ∀ i, M i) : (piUnique M : (∀ i, M i) ≃[L] M default) x = x default := rfl

/-- Inverse evaluation of `Equiv.piUnique M`, sending `y : M default` via `uniqueElim`. -/
@[simp] theorem piUnique_symm_apply {ι : Type*} [Unique ι] (M : ι → Type*) [∀ i, L.Structure (M i)]
    (y : M default) (i : ι) :
    (piUnique M : (∀ i, M i) ≃[L] M default).symm y i = uniqueElim y i := rfl

/-- Direct product over an empty index type `[IsEmpty ι]` is isomorphic to `PUnit`. -/
def piEmpty {ι : Type*} [IsEmpty ι] (M : ι → Type*) [∀ i, L.Structure (M i)] :
    (∀ i, M i) ≃[L] PUnit.{w + 1} :=
  ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ isEmptyElim, fun _ ↦ funext isEmptyElim, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ ⟨fun _ ↦ isEmptyElim, fun _ ↦ trivial⟩⟩

/-- Definitional unfolding of the empty-index isomorphism `Equiv.piEmpty`. -/
theorem piEmpty_def {ι : Type*} [IsEmpty ι] (M : ι → Type*) [∀ i, L.Structure (M i)] :
    (piEmpty M : (∀ i, M i) ≃[L] PUnit.{w + 1}) =
      ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ isEmptyElim, fun _ ↦ funext isEmptyElim, fun _ ↦ rfl⟩,
        fun _ _ ↦ rfl, fun _ _ ↦ ⟨fun _ ↦ isEmptyElim, fun _ ↦ trivial⟩⟩ := rfl

/-- Forward evaluation of `Equiv.piEmpty M`, returning `PUnit.unit`. -/
@[simp] theorem piEmpty_apply {ι : Type*} [IsEmpty ι] (M : ι → Type*) [∀ i, L.Structure (M i)]
    (x : ∀ i, M i) : (piEmpty M : (∀ i, M i) ≃[L] PUnit.{w + 1}) x = PUnit.unit := rfl

/-- Inverse evaluation of `Equiv.piEmpty M`, eliminating `i : ι` via `isEmptyElim`. -/
@[simp] theorem piEmpty_symm_apply {ι : Type*} [IsEmpty ι] (M : ι → Type*) [∀ i, L.Structure (M i)]
    (u : PUnit.{w + 1}) (i : ι) :
    (piEmpty M : (∀ i, M i) ≃[L] PUnit.{w + 1}).symm u i = isEmptyElim i := rfl

end Equiv

section ProdEquivPiBool

variable {M N : Type w} [strM : L.Structure M] [strN : L.Structure N]

/-- Piecewise `L`-structure on the boolean-indexed two-factor family `bif b then M else N`,
agreeing with `M` at `true` and `N` at `false`. -/
instance instStructureCond : ∀ b : Bool, L.Structure (bif b then M else N)
  | true => strM
  | false => strN

/-- Canonical `L`-isomorphism between a binary product `M × N` and the `Bool`-indexed direct
product `∀ b : Bool, bif b then M else N`. -/
def Equiv.prodEquivPiBool : M × N ≃[L] (∀ b : Bool, bif b then M else N) where
  toFun p
    | true => p.1
    | false => p.2
  invFun f := (f true, f false)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun | true => rfl | false => rfl
  map_fun' _ _ := funext fun | true => rfl | false => rfl
  map_rel' _ _ := by rw [pi_relMap, Bool.forall_bool, prod_relMap, and_comm]; rfl

/-- Underlying equivalence of the binary-to-boolean product isomorphism `Equiv.prodEquivPiBool`. -/
theorem Equiv.prodEquivPiBool_def :
    (Equiv.prodEquivPiBool (L := L) (M := M) (N := N)).toEquiv =
      ⟨fun p ↦ fun | true => p.1 | false => p.2, fun f ↦ (f true, f false),
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ funext fun | true => rfl | false => rfl⟩ := rfl

/-- Coordinatewise evaluation of `Equiv.prodEquivPiBool` at `b : Bool`. -/
theorem Equiv.prodEquivPiBool_apply (p : M × N) :
    ∀ b : Bool, Equiv.prodEquivPiBool (L := L) p b =
      (match b with | true => p.1 | false => p.2)
  | true => rfl
  | false => rfl

/-- Evaluating `Equiv.prodEquivPiBool p` at `true` yields the first coordinate `p.1`. -/
@[simp]
theorem Equiv.prodEquivPiBool_apply_true (p : M × N) :
    Equiv.prodEquivPiBool (L := L) p true = p.1 := rfl

/-- Evaluating `Equiv.prodEquivPiBool p` at `false` yields the second coordinate `p.2`. -/
@[simp]
theorem Equiv.prodEquivPiBool_apply_false (p : M × N) :
    Equiv.prodEquivPiBool (L := L) p false = p.2 := rfl

/-- Inverse evaluation of `Equiv.prodEquivPiBool`, pairing `f true` and `f false`. -/
@[simp, grind =]
theorem Equiv.prodEquivPiBool_symm_apply (f : ∀ b : Bool, bif b then M else N) :
    (Equiv.prodEquivPiBool (L := L)).symm f = (f true, f false) := rfl

end ProdEquivPiBool

/-- Terms evaluate coordinatewise in an indexed direct product `∀ i, M i`. -/
@[simp, grind =] theorem Term.realize_pi_apply {ι α : Type*} {M : ι → Type*}
    [∀ i, L.Structure (M i)] (v : α → ∀ i, M i) (t : L.Term α) (i : ι) :
    t.realize v i = t.realize fun a ↦ v a i :=
  (HomClass.realize_term (Hom.proj L M i)).symm

/-- Term realization on a direct product `∀ i, M i` as a coordinatewise function. -/
theorem Term.realize_pi {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)] {α : Type*}
    (t : L.Term α) (v : α → ∀ i, M i) :
    t.realize v = fun i ↦ t.realize (fun a ↦ v a i) :=
  funext (Term.realize_pi_apply v t)

/-- Atomic bounded formulas hold in `∀ i, M i` if and only if they hold at every coordinate `i`. -/
theorem BoundedFormula.IsAtomic.realize_pi {ι α : Type*} {n : ℕ} {M : ι → Type*}
    [∀ i, L.Structure (M i)] {φ : L.BoundedFormula α n} (hφ : φ.IsAtomic)
    (v : α → ∀ i, M i) (xs : Fin n → ∀ i, M i) :
    φ.Realize v xs ↔ ∀ i, φ.Realize (fun a ↦ v a i) (fun k ↦ xs k i) := by
  have hsum : ∀ i : ι,
      (Sum.elim (fun a : α ↦ v a i) fun k : Fin n ↦ xs k i) = fun x ↦ Sum.elim v xs x i :=
    fun i ↦ (Sum.comp_elim (fun f : ∀ j, M j ↦ f i) v xs).symm
  cases hφ with
  | equal t₁ t₂ =>
    simp only [BoundedFormula.realize_bdEqual, funext_iff, Term.realize_pi_apply, hsum]
  | rel R ts =>
    simp only [BoundedFormula.realize_rel, pi_relMap, Term.realize_pi_apply, hsum]

end Pi

/-! ### Reduced Products over Arbitrary Filters -/

namespace ReducedProduct
variable {L : Language.{u, v}} {α : Type*}

/-- Prestructure on `∀ a, M a` modulo `F.productSetoid M` for an arbitrary filter `F` on `α`,
generalizing `Ultraproduct.setoidPrestructure` from ultrafilters to all filters. -/
instance setoidPrestructure (M : α → Type*) (F : Filter α) [∀ a, L.Structure (M a)] :
    L.Prestructure (F.productSetoid M) :=
  { F.productSetoid M with
    toStructure :=
      { funMap := fun {_} f x a ↦ funMap f fun i ↦ x i a
        RelMap := fun {_} r x ↦ ∀ᶠ a : α in F, RelMap r fun i ↦ x i a }
    fun_equiv := fun {_} _ _ _ xy ↦ by
      refine mem_of_superset (iInter_mem.2 xy) fun a ha ↦ ?_
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at ha
      simp only [Set.mem_ofPred_eq, ha]
    rel_equiv := fun {_} _ _ _ xy ↦ propext <| eventually_congr <|
      (eventually_all.2 xy).mono fun _ ha ↦ by rw [funext ha] }

/-- The reduced product `L`-structure on `F.Product M` modulo an arbitrary filter `F : Filter α`. -/
instance «structure» {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)] :
    L.Structure (F.Product M) :=
  inferInstanceAs <| L.Structure (Quotient (F.productSetoid M))

/-- When the filter is coerced from an ultrafilter `u`, the reduced product `L`-structure coincides
definitionally with Mathlib's `Ultraproduct.structure`. -/
theorem ultraproduct_structure_eq {M : α → Type*} [∀ a, L.Structure (M a)] (u : Ultrafilter α) :
    («structure» (L := L) (M := M) (F := (u : Filter α))) = Ultraproduct.structure := rfl

/-- Function symbols commute with the canonical coercion `(∀ a, M a) → F.Product M`. -/
theorem funMap_cast {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {n : ℕ} (f : L.Functions n) (x : Fin n → ∀ a, M a) :
    (funMap f fun i ↦ (x i : F.Product M)) =
      (fun a ↦ funMap f fun i ↦ x i a : F.Product M) :=
  funMap_quotient_mk' (F.productSetoid M) f x

/-- Relation symbols on equivalence classes in `F.Product M` hold if and only if they hold
`F`-eventually across coordinates. -/
theorem relMap_cast {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {n : ℕ} (r : L.Relations n) (x : Fin n → ∀ a, M a) :
    (RelMap r fun i ↦ (x i : F.Product M)) ↔
      ∀ᶠ a : α in F, RelMap r fun i ↦ x i a :=
  relMap_quotient_mk' (F.productSetoid M) r x

/-- Canonical quotient `L`-homomorphism `(∀ a, M a) →[L] F.Product M` from the direct product onto
the reduced product modulo `F`. -/
def mk (L : Language.{u, v}) (M : α → Type*) (F : Filter α) [∀ a, L.Structure (M a)] :
    (∀ a, M a) →[L] F.Product M :=
  ⟨fun x ↦ (x : F.Product M), fun f x ↦ (funMap_cast f x).symm,
    fun r x h ↦ (relMap_cast r x).2 (Eventually.of_forall h)⟩

/-- Definitional unfolding of the reduced product quotient homomorphism `ReducedProduct.mk`. -/
theorem mk_def (L : Language.{u, v}) (M : α → Type*) (F : Filter α) [∀ a, L.Structure (M a)] :
    mk L M F = ⟨fun x ↦ (x : F.Product M), fun f x ↦ (funMap_cast f x).symm,
      fun r x h ↦ (relMap_cast r x).2 (Eventually.of_forall h)⟩ := rfl

/-- Evaluation of `ReducedProduct.mk L M F` on `x : ∀ a, M a` as its quotient class. -/
@[simp, grind =] theorem mk_apply {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    (x : ∀ a, M a) : mk L M F x = (x : F.Product M) := rfl

/-- The canonical quotient homomorphism `ReducedProduct.mk` onto `F.Product M` is surjective. -/
theorem mk_surjective (L : Language.{u, v}) (M : α → Type*) (F : Filter α)
    [∀ a, L.Structure (M a)] : Function.Surjective (mk L M F) := Quotient.mk''_surjective

/-- Two tuples in `∀ a, M a` have equal images in `F.Product M` if and only if they agree
`F`-eventually. -/
@[grind =] theorem mk_eq_mk_iff {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {x y : ∀ a, M a} : mk L M F x = mk L M F y ↔ ∀ᶠ a in F, x a = y a := Quotient.eq''

/-- Terms evaluate on equivalence classes in `F.Product M` via coordinatewise term evaluation. -/
theorem term_realize_cast {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {β : Type*} (x : β → ∀ a, M a) (t : L.Term β) :
    (t.realize fun i ↦ (x i : F.Product M)) =
      (fun a ↦ t.realize fun i ↦ x i a : F.Product M) := by
  have hpi : t.realize x = fun a ↦ t.realize fun i ↦ x i a :=
    funext fun a ↦ Term.realize_pi_apply x t a
  exact (HomClass.realize_term (mk L M F) (t := t) (v := x)).trans (congrArg (mk L M F) hpi)

end ReducedProduct

/-! ### Atomic Realization and Strict Universal Horn Preservation -/

namespace BoundedFormula

/-- Atomic bounded formulas hold on equivalence classes in a reduced product `F.Product M` if and
only if they hold `F`-eventually in the factor structures `M a`. -/
theorem IsAtomic.realize_reducedProduct {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {φ : L.BoundedFormula β n} (hφ : φ.IsAtomic) (v : β → ∀ a, M a) (xs : Fin n → ∀ a, M a) :
    (φ.Realize (fun b ↦ (v b : F.Product M)) (fun i ↦ (xs i : F.Product M))) ↔
      ∀ᶠ a : α in F, φ.Realize (fun b ↦ v b a) (fun i ↦ xs i a) := by
  have hsum : ∀ a : α,
      (Sum.elim (fun b : β ↦ v b a) fun i : Fin n ↦ xs i a) = fun x ↦ Sum.elim v xs x a :=
    fun a ↦ (Sum.comp_elim (fun f : ∀ j, M j ↦ f a) v xs).symm
  cases hφ with
  | equal t₁ t₂ =>
    simp only [realize_bdEqual, hsum]
    erw [(Sum.comp_elim ((↑) : (∀ a, M a) → F.Product M) v xs).symm,
      ReducedProduct.term_realize_cast, ReducedProduct.term_realize_cast]
    exact Quotient.eq''
  | rel R ts =>
    simp only [realize_rel, hsum]
    erw [(Sum.comp_elim ((↑) : (∀ a, M a) → F.Product M) v xs).symm]
    conv_lhs => enter [2, i]; erw [ReducedProduct.term_realize_cast]
    exact ReducedProduct.relMap_cast R _

/-- A bounded formula is a strict Horn matrix when it is an iterated implication
`α₁ ⟹ α₂ ⟹ ⋯ ⟹ αₘ ⟹ β` (`m ≥ 0`) of atomic premises `αᵣ` and an atomic conclusion `β`. -/
inductive IsStrictHornMatrix {L : Language.{u, v}} {β : Type u'} {n : ℕ} :
    L.BoundedFormula β n → Prop
  /-- Every atomic bounded formula is a strict Horn matrix (with zero premises). -/
  | of_isAtomic {φ : L.BoundedFormula β n} : φ.IsAtomic → IsStrictHornMatrix φ
  /-- Prepending an atomic premise to a strict Horn matrix yields a strict Horn matrix. -/
  | imp_of_isAtomic {ψ θ : L.BoundedFormula β n} :
      ψ.IsAtomic → IsStrictHornMatrix θ → IsStrictHornMatrix (ψ.imp θ)

/-- Every strict Horn matrix is quantifier-free. -/
theorem IsStrictHornMatrix.isQF {L : Language.{u, v}} {β : Type u'} {n : ℕ}
    {φ : L.BoundedFormula β n} (hφ : φ.IsStrictHornMatrix) : φ.IsQF := by
  induction hφ with
  | of_isAtomic h => exact h.isQF
  | imp_of_isAtomic h _ ih => exact h.isQF.imp ih

/-- Characterization of strict Horn matrices as right-associated list folds of implications over
atomic premises into a single atomic conclusion. -/
@[grind =] theorem isStrictHornMatrix_iff_exists_list {L : Language.{u, v}} {β : Type u'}
    {n : ℕ} {φ : L.BoundedFormula β n} :
    φ.IsStrictHornMatrix ↔
      ∃ (premises : List (L.BoundedFormula β n)) (concl : L.BoundedFormula β n),
        (∀ ψ ∈ premises, ψ.IsAtomic) ∧ concl.IsAtomic ∧
          φ = premises.foldr BoundedFormula.imp concl := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | of_isAtomic hφ => exact ⟨[], _, by simp, hφ, rfl⟩
    | imp_of_isAtomic hψ _ ih =>
      rcases ih with ⟨premises, concl, hprem, hconcl, rfl⟩
      exact ⟨_ :: premises, concl, List.forall_mem_cons.2 ⟨hψ, hprem⟩, hconcl, rfl⟩
  · rintro ⟨premises, concl, hprem, hconcl, rfl⟩
    induction premises with
    | nil => exact .of_isAtomic hconcl
    | cons ψ premises ih =>
      rcases List.forall_mem_cons.1 hprem with ⟨hψ, hrest⟩
      exact .imp_of_isAtomic hψ (ih hrest)

private lemma IsStrictHornMatrix.realize_reducedProduct_aux {L : Language.{u, v}} {α β : Type*}
    {n : ℕ} {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {φ : L.BoundedFormula β n} (hφ : φ.IsStrictHornMatrix)
    (v : β → ∀ a, M a) (xs : Fin n → ∀ a, M a)
    (h : ∀ᶠ a : α in F, φ.Realize (fun b ↦ v b a) (fun i ↦ xs i a)) :
    φ.Realize (fun b ↦ (v b : F.Product M)) (fun i ↦ (xs i : F.Product M)) := by
  induction hφ with
  | of_isAtomic h_at => exact (h_at.realize_reducedProduct v xs).2 h
  | imp_of_isAtomic hψ _ ih =>
    rw [realize_imp]
    intro hψ_prod
    exact ih (h.mp (((hψ.realize_reducedProduct v xs).1 hψ_prod).mono fun _ ha h_imp ↦ h_imp ha))

/-- **Preservation of strict universal Horn sentences in reduced products**: if `φ` is a strict Horn
matrix with no free variables and `M a ⊨ φ.alls` holds `F`-eventually, then the reduced product
`F.Product M` models `φ.alls` (with no nonemptiness assumption on the factors `M a`). -/
theorem IsStrictHornMatrix.realize_reducedProduct_of_eventually {L : Language.{u, v}} {α : Type*}
    {n : ℕ} {M : α → Type*} {F : Filter α} [∀ a, L.Structure (M a)]
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsStrictHornMatrix)
    (h : ∀ᶠ a : α in F, M a ⊨ φ.alls) :
    F.Product M ⊨ φ.alls := by
  rw [Sentence.realize_alls]
  intro q
  induction q using Quotient.induction_on_pi with
  | _ xs =>
    let v₀ : Empty → ∀ a, M a := Empty.elim
    have hempty : (Empty.elim : Empty → F.Product M) = fun b ↦ (v₀ b : F.Product M) :=
      Subsingleton.elim _ _
    have hxs : (fun i ↦ (⟦xs i⟧ : F.Product M)) = fun i ↦ (xs i : F.Product M) := rfl
    rw [hempty, hxs]
    refine hφ.realize_reducedProduct_aux v₀ xs (h.mono fun a ha ↦ ?_)
    have ha' := (Sentence.realize_alls (M := M a) φ).1 ha fun i ↦ xs i a
    have hempty' : (fun b : Empty ↦ v₀ b a) = Empty.elim := Subsingleton.elim _ _
    rwa [hempty']

/-- If every factor `M a` models a strict universal Horn sentence `φ.alls`, then every reduced
product `F.Product M` models `φ.alls`. -/
theorem IsStrictHornMatrix.realize_reducedProduct {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : α → Type*} (F : Filter α) [∀ a, L.Structure (M a)]
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsStrictHornMatrix) (h : ∀ a : α, M a ⊨ φ.alls) :
    F.Product M ⊨ φ.alls :=
  hφ.realize_reducedProduct_of_eventually (Eventually.of_forall h)

private lemma IsStrictHornMatrix.realize_pi_aux {L : Language.{u, v}} {ι β : Type*} {n : ℕ}
    {M : ι → Type*} [∀ i, L.Structure (M i)] {φ : L.BoundedFormula β n} (hφ : φ.IsStrictHornMatrix)
    (v : β → ∀ i, M i) (xs : Fin n → ∀ i, M i)
    (h : ∀ i : ι, φ.Realize (fun b ↦ v b i) (fun k ↦ xs k i)) :
    φ.Realize v xs := by
  induction hφ with
  | of_isAtomic h_at => exact (h_at.realize_pi v xs).2 h
  | imp_of_isAtomic hψ _ ih =>
    rw [realize_imp]
    exact fun hψ_pi ↦ ih fun i ↦ h i ((hψ.realize_pi v xs).1 hψ_pi i)

/-- **Preservation of strict universal Horn sentences in indexed direct products**: if every factor
`M i` models `φ.alls` for a strict Horn matrix `φ`, then `∀ i, M i` models `φ.alls`. -/
theorem IsStrictHornMatrix.realize_pi {L : Language.{u, v}} {ι : Type*} {n : ℕ}
    {M : ι → Type*} [∀ i, L.Structure (M i)]
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsStrictHornMatrix) (h : ∀ i : ι, M i ⊨ φ.alls) :
    (∀ i, M i) ⊨ φ.alls := by
  rw [Sentence.realize_alls]
  intro xs
  refine hφ.realize_pi_aux Empty.elim xs fun i ↦ ?_
  have hi := (Sentence.realize_alls (M := M i) φ).1 (h i) fun k ↦ xs k i
  have hempty : (fun b : Empty ↦ (Empty.elim b : ∀ i, M i) i) = Empty.elim :=
    Subsingleton.elim _ _
  rwa [hempty]

private lemma IsStrictHornMatrix.realize_prod_aux {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {β : Type*} {n : ℕ}
    {φ : L.BoundedFormula β n} (hφ : φ.IsStrictHornMatrix) (v : β → M × N) (xs : Fin n → M × N)
    (hM : φ.Realize (Prod.fst ∘ v) (Prod.fst ∘ xs))
    (hN : φ.Realize (Prod.snd ∘ v) (Prod.snd ∘ xs)) :
    φ.Realize v xs := by
  induction hφ with
  | of_isAtomic h_at => exact (h_at.realize_prod v xs).2 ⟨hM, hN⟩
  | imp_of_isAtomic hψ _ ih =>
    rw [realize_imp]
    intro hψ_prod
    rcases (hψ.realize_prod v xs).1 hψ_prod with ⟨hψM, hψN⟩
    exact ih (hM hψM) (hN hψN)

/-- **Preservation of strict universal Horn sentences in binary direct products**: if `M` and `N`
both model `φ.alls` for a strict Horn matrix `φ`, then `M × N` models `φ.alls`. -/
theorem IsStrictHornMatrix.realize_prod {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : φ.IsStrictHornMatrix) (hM : M ⊨ φ.alls) (hN : N ⊨ φ.alls) :
    (M × N) ⊨ φ.alls := by
  rw [Sentence.realize_alls]
  intro xs
  have hemptyM : Prod.fst ∘ (Empty.elim : Empty → M × N) = Empty.elim := Subsingleton.elim _ _
  have hemptyN : Prod.snd ∘ (Empty.elim : Empty → M × N) = Empty.elim := Subsingleton.elim _ _
  exact hφ.realize_prod_aux Empty.elim xs
    (hemptyM.symm ▸ (Sentence.realize_alls (M := M) φ).1 hM (Prod.fst ∘ xs))
    (hemptyN.symm ▸ (Sentence.realize_alls (M := N) φ).1 hN (Prod.snd ∘ xs))

end BoundedFormula

/-! ### Disjunction-Failure Counterexample and Non-Vacuity Witnesses -/

section DisjunctionFailure

/-- The positive universal disjunction sentence `∀ x, (x = 0 ∨ x = 1)` in the language of rings. -/
def ringZeroOrOneSentence : Language.ring.Sentence :=
  (((&0 : Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 0) ⊔ ((&0).bdEqual 1)).alls

/-- Definitional unfolding of `ringZeroOrOneSentence`. -/
theorem ringZeroOrOneSentence_def :
    ringZeroOrOneSentence =
      (((&0 : Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 0) ⊔ ((&0).bdEqual 1)).alls := rfl

/-- The two-element field `ZMod 2` models `∀ x, (x = 0 ∨ x = 1)`. -/
theorem zmod2_realize_ringZeroOrOneSentence :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    ZMod 2 ⊨ ringZeroOrOneSentence := by
  intro _
  rw [ringZeroOrOneSentence_def, Sentence.realize_alls]
  intro a
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    Term.realize_var, Function.comp_apply, Sum.elim_inr,
    FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one]
  match a 0 with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- The binary direct product `ZMod 2 × ZMod 2` refutes `∀ x, (x = 0 ∨ x = 1)`, witnessed by the
nontrivial idempotent `(1, 0)`; thus positive universal disjunctions fail to be preserved by direct
products. -/
theorem not_prod_zmod2_realize_ringZeroOrOneSentence :
    let _ := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
    ¬ (ZMod 2 × ZMod 2) ⊨ ringZeroOrOneSentence := by
  intro _
  rw [ringZeroOrOneSentence_def, Sentence.realize_alls, not_forall]
  refine ⟨fun _ ↦ ((1 : ZMod 2), (0 : ZMod 2)), ?_⟩
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    Term.realize_prod, Term.realize_var, Function.comp_apply, Sum.elim_inr,
    FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one, Prod.mk.injEq, not_or, not_and]
  exact ⟨fun h _ ↦ by revert h; decide, fun _ h ↦ by revert h; decide⟩

namespace BoundedFormula

/-- Non-vacuity witness: there exists a strict Horn matrix in `Language.ring` (the zero-product
implication `x = 0 ⟹ x * y = 0`). -/
theorem exists_isStrictHornMatrix :
    ∃ φ : Language.ring.BoundedFormula Empty 2, φ.IsStrictHornMatrix := by
  let x : Language.ring.Term (Empty ⊕ Fin 2) := &0
  let y : Language.ring.Term (Empty ⊕ Fin 2) := &1
  exact ⟨(x.bdEqual 0).imp ((x * y).bdEqual 0),
    .imp_of_isAtomic (.equal _ _) (.of_isAtomic (.equal _ _))⟩

/-- Non-tautology witness: there exists a quantifier-free bounded formula in `Language.ring` (namely
the disjunction matrix `x = 0 ∨ x = 1`) that is not a strict Horn matrix. -/
theorem exists_not_isStrictHornMatrix :
    ∃ φ : Language.ring.BoundedFormula Empty 1, φ.IsQF ∧ ¬ φ.IsStrictHornMatrix := by
  refine ⟨((&0 : Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 0) ⊔ ((&0).bdEqual 1),
    (IsAtomic.equal _ _).isQF.sup (IsAtomic.equal _ _).isQF, ?_⟩
  intro h
  cases h with
  | of_isAtomic hat => cases hat
  | imp_of_isAtomic hat _ => cases hat

end BoundedFormula
end DisjunctionFailure

end FirstOrder.Language
