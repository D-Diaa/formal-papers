module

public import PaperLib.SetTheory.InnerModel.ZFASet

/-!
# Permutation Action, Transitive Closure, and Equivariance on ZFA Sets

Ambient image and internal map combinators, transitive closure, and the canonical recursive
action of atom permutations `Equiv.Perm U` on Zermelo–Fraenkel sets with atoms
`PaperLib.SetTheory.ZFASet.{u} U` (under standard Lean axioms):

1. **Ambient image constructor and internal ZFA map combinators**:
   `PaperLib.SetTheory.ZFASet.image`, `PaperLib.SetTheory.ZFASet.zfaFunGraph`,
   `PaperLib.SetTheory.ZFASet.zfaId`, `PaperLib.SetTheory.ZFASet.zfaInv`, and
   `PaperLib.SetTheory.ZFASet.zfaComp`, together with sethood, membership, evaluation (`zfaApp`),
   and preservation of internal functions, injections, and bijections.
2. **Transitive closure (`PaperLib.SetTheory.PZFA.transitiveClosure`,
   `PaperLib.SetTheory.ZFASet.transitiveClosure`)**: structural pre-set transitive closure,
   quotient descent, recursive and `Relation.TransGen` membership characterizations, pure-set
   compatibility, and the atom-disjointness characterization
   `PaperLib.SetTheory.ZFASet.isPure_iff_disjoint_atomsSet`.
3. **Recursive permutation action (`PaperLib.SetTheory.PZFA.permAct`,
   `MulAction (Equiv.Perm U) (PaperLib.SetTheory.ZFASet.{u} U)`)**: group action laws, sort
   preservation (`IsAtom`, `IsSet`), `∈`-automorphism laws, pointwise fixation of pure sets
   (`smul_ofPure`, `IsPure.smul_eq`), invariance of `atomsSet U`, transposition witness
   `swap_smul_atom_ne`, and full equivariance of ZFA set, relation, and function constructors.

## Main definitions

* `PaperLib.SetTheory.ZFASet.image`, `PaperLib.SetTheory.ZFASet.zfaFunGraph`,
  `PaperLib.SetTheory.ZFASet.zfaId`, `PaperLib.SetTheory.ZFASet.zfaInv`,
  `PaperLib.SetTheory.ZFASet.zfaComp`.
* `PaperLib.SetTheory.PZFA.transitiveClosure`, `PaperLib.SetTheory.ZFASet.transitiveClosure`.
* `PaperLib.SetTheory.PZFA.permAct`, `PaperLib.SetTheory.ZFASet.instMulActionPerm`.

## Main results

* `PaperLib.SetTheory.ZFASet.isZFAFunc_zfaFunGraph`,
  `PaperLib.SetTheory.ZFASet.isZFAInjection_zfaFunGraph`,
  `PaperLib.SetTheory.ZFASet.isZFABijection_zfaFunGraph`,
  `PaperLib.SetTheory.ZFASet.isZFABijection_zfaId`,
  `PaperLib.SetTheory.ZFASet.IsZFABijection.zfaInv`,
  `PaperLib.SetTheory.ZFASet.IsZFAFunc.zfaComp`,
  `PaperLib.SetTheory.ZFASet.IsZFAInjection.zfaComp`,
  `PaperLib.SetTheory.ZFASet.IsZFABijection.zfaComp`.
* `PaperLib.SetTheory.ZFASet.mem_transitiveClosure_iff`,
  `PaperLib.SetTheory.ZFASet.mem_transitiveClosure_of_mem`,
  `PaperLib.SetTheory.ZFASet.mem_transitiveClosure_iff_transGen`,
  `PaperLib.SetTheory.ZFASet.isPure_iff_disjoint_atomsSet`.
* `PaperLib.SetTheory.ZFASet.smul_atom`, `PaperLib.SetTheory.ZFASet.smul_mem_smul_iff`,
  `PaperLib.SetTheory.ZFASet.mem_smul_iff`, `PaperLib.SetTheory.ZFASet.IsPure.smul_eq`,
  `PaperLib.SetTheory.ZFASet.smul_ofPure`, `PaperLib.SetTheory.ZFASet.smul_atomsSet`,
  `PaperLib.SetTheory.ZFASet.swap_smul_atom_ne`, `PaperLib.SetTheory.ZFASet.smul_zfaApp`,
  `PaperLib.SetTheory.ZFASet.isZFAFunc_smul_iff`,
  `PaperLib.SetTheory.ZFASet.isZFAInjection_smul_iff`,
  `PaperLib.SetTheory.ZFASet.isZFABijection_smul_iff`.

## References

* A. Mostowski, *Über die Unabhängigkeit des Wohlordnungssatzes vom Ordnungsprinzip*,
  Fund. Math. 32 (1939), 201–252, doi:10.4064/fm-32-1-201-252.
* T. J. Jech, *The Axiom of Choice*, Chapter 4, North-Holland, Amsterdam (1973),
  doi:10.1016/s0049-237x(08)x7090-9.
* L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*,
  Springer, London (2011), doi:10.1007/978-1-4471-2173-2.
-/

public section

universe u

namespace PaperLib.SetTheory

/-! ### 1. Ambient image constructor and internal ZFA map combinators -/

namespace ZFASet

section ImageAndGraphs

variable {U : Type u}

/-- Congruence of `ZFASet.sep` under predicates agreeing on all members of `x`. -/
theorem sep_congr {x : ZFASet.{u} U} {p q : ZFASet.{u} U → Prop}
    (h : ∀ z ∈ x, p z ↔ q z) : sep x p = sep x q :=
  ext_of_isSet (isSet_sep x p) (isSet_sep x q) fun z ↦ by
    rw [mem_sep_iff, mem_sep_iff]
    exact and_congr_right (h z)

/-- Pre-set member ranges of an ambient function `F` agree across `PZFA.Equiv` pre-sets. -/
theorem image_mk_elem_congr (F : ZFASet.{u} U → ZFASet.{u} U) {w₁ w₂ : PZFA.{u} U}
    (hw : PZFA.Equiv w₁ w₂) :
    range (fun i : w₁.Idx ↦ F (mk (w₁.elem i))) =
      range (fun j : w₂.Idx ↦ F (mk (w₂.elem j))) :=
  ext_of_isSet (isSet_range _) (isSet_range _) fun z ↦ by
    rw [mem_range_iff, mem_range_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · obtain ⟨j, hj⟩ := PZFA.mem_iff_idx.mp
        ((PZFA.Mem.congr hw (.refl _)).mp (PZFA.mem_iff_idx.mpr ⟨i, .refl _⟩))
      exact ⟨j, hi.trans (congrArg F (sound hj))⟩
    · obtain ⟨i, hi⟩ := PZFA.mem_iff_idx.mp
        ((PZFA.Mem.congr hw (.refl _)).mpr (PZFA.mem_iff_idx.mpr ⟨j, .refl _⟩))
      exact ⟨i, hj.trans (congrArg F (sound hi))⟩

/-- Ambient Replacement image `{F y | y ∈ x}` of a ZFA element `x` under a meta-function
`F : ZFASet.{u} U → ZFASet.{u} U` (returning `∅` on atoms). -/
noncomputable def image (F : ZFASet.{u} U → ZFASet.{u} U) (x : ZFASet.{u} U) : ZFASet.{u} U :=
  Quotient.liftOn x (fun w ↦ range fun i : w.Idx ↦ F (mk (w.elem i)))
    fun _ _ hw ↦ image_mk_elem_congr F hw

theorem image_def (F : ZFASet.{u} U → ZFASet.{u} U) (x : ZFASet.{u} U) :
    image F x = Quotient.liftOn x (fun w ↦ range fun i : w.Idx ↦ F (mk (w.elem i)))
      (fun _ _ hw ↦ image_mk_elem_congr F hw) := by rfl

@[simp] theorem image_mk (F : ZFASet.{u} U → ZFASet.{u} U) (w : PZFA.{u} U) :
    image F (mk w) = range fun i : w.Idx ↦ F (mk (w.elem i)) := by rfl

@[simp] theorem isSet_image (F : ZFASet.{u} U → ZFASet.{u} U) (x : ZFASet.{u} U) :
    (image F x).IsSet := by
  induction x using ind with
  | h w => rw [image_mk]; exact isSet_range _

@[simp] theorem not_isAtom_image (F : ZFASet.{u} U → ZFASet.{u} U) (x : ZFASet.{u} U) :
    ¬ (image F x).IsAtom := isSet_iff_not_isAtom.mp (isSet_image F x)

@[grind =] theorem mem_image_iff {F : ZFASet.{u} U → ZFASet.{u} U} {x z : ZFASet.{u} U} :
    z ∈ image F x ↔ ∃ y ∈ x, F y = z := by
  induction x using ind with
  | h w =>
    rw [image_mk, mem_range_iff]
    refine ⟨fun ⟨i, hz⟩ ↦ ⟨mk (w.elem i),
      mk_mem_mk_iff.mpr (PZFA.mem_iff_idx.mpr ⟨i, .refl _⟩), hz.symm⟩, ?_⟩
    rintro ⟨y, hyw, rfl⟩
    induction y using ind with
    | h b =>
      obtain ⟨i, hbi⟩ := PZFA.mem_iff_idx.mp (mk_mem_mk_iff.mp hyw)
      exact ⟨i, congrArg F (sound hbi)⟩

/-- Every `y ∈ x` maps to `F y ∈ image F x`. -/
theorem mem_image_of_mem {F : ZFASet.{u} U → ZFASet.{u} U} {x y : ZFASet.{u} U} (hy : y ∈ x) :
    F y ∈ image F x := mem_image_iff.mpr ⟨y, hy, rfl⟩

@[simp] theorem image_empty (F : ZFASet.{u} U → ZFASet.{u} U) :
    image F (∅ : ZFASet.{u} U) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_image F ∅) (by simp [mem_image_iff])

@[simp] theorem image_atom (F : ZFASet.{u} U → ZFASet.{u} U) (a : U) :
    image F (atom a) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_image F (atom a)) (by simp [mem_image_iff])

/-- Two ambient functions agreeing on all members of `x` have identical `ZFASet.image` on `x`. -/
theorem image_congr {F G : ZFASet.{u} U → ZFASet.{u} U} {x : ZFASet.{u} U}
    (h : ∀ y ∈ x, F y = G y) : image F x = image G x :=
  ext_of_isSet (isSet_image F x) (isSet_image G x) fun z ↦ by
    rw [mem_image_iff, mem_image_iff]
    exact exists_congr fun y ↦ and_congr_right fun hy ↦ by rw [h y hy]

/-- Composition of ambient `ZFASet.image` operations. -/
theorem image_image (G F : ZFASet.{u} U → ZFASet.{u} U) (x : ZFASet.{u} U) :
    image G (image F x) = image (fun y ↦ G (F y)) x :=
  ext_of_isSet (isSet_image _ _) (isSet_image _ _) fun z ↦ by
    simp only [mem_image_iff]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, hz⟩,
      fun ⟨y, hy, hz⟩ ↦ ⟨F y, ⟨y, hy, rfl⟩, hz⟩⟩

/-- Internal Kuratowski function graph `{pair a (F a) | a ∈ A}` of `F` over `A`. -/
noncomputable def zfaFunGraph (A : ZFASet.{u} U) (F : ZFASet.{u} U → ZFASet.{u} U) :
    ZFASet.{u} U :=
  image (fun a ↦ pair a (F a)) A

theorem zfaFunGraph_def (A : ZFASet.{u} U) (F : ZFASet.{u} U → ZFASet.{u} U) :
    zfaFunGraph A F = image (fun a ↦ pair a (F a)) A := by rfl

@[simp] theorem isSet_zfaFunGraph (A : ZFASet.{u} U) (F : ZFASet.{u} U → ZFASet.{u} U) :
    (zfaFunGraph A F).IsSet := isSet_image _ A

@[simp] theorem not_isAtom_zfaFunGraph (A : ZFASet.{u} U) (F : ZFASet.{u} U → ZFASet.{u} U) :
    ¬ (zfaFunGraph A F).IsAtom := isSet_iff_not_isAtom.mp (isSet_zfaFunGraph A F)

@[grind =] theorem mem_zfaFunGraph_iff {A : ZFASet.{u} U}
    {F : ZFASet.{u} U → ZFASet.{u} U} {p : ZFASet.{u} U} :
    p ∈ zfaFunGraph A F ↔ ∃ a ∈ A, pair a (F a) = p := mem_image_iff

@[grind =] theorem pair_mem_zfaFunGraph_iff {A a b : ZFASet.{u} U}
    {F : ZFASet.{u} U → ZFASet.{u} U} :
    pair a b ∈ zfaFunGraph A F ↔ a ∈ A ∧ F a = b := by simp [mem_zfaFunGraph_iff]

@[simp] theorem zfaFunGraph_empty (F : ZFASet.{u} U → ZFASet.{u} U) :
    zfaFunGraph (∅ : ZFASet.{u} U) F = ∅ := image_empty _

@[simp] theorem zfaFunGraph_atom (a : U) (F : ZFASet.{u} U → ZFASet.{u} U) :
    zfaFunGraph (atom a) F = ∅ := image_atom _ a

/-- Congruence of `zfaFunGraph` when two functions agree on `A`. -/
theorem zfaFunGraph_congr {A : ZFASet.{u} U} {F G : ZFASet.{u} U → ZFASet.{u} U}
    (h : ∀ a ∈ A, F a = G a) : zfaFunGraph A F = zfaFunGraph A G :=
  image_congr fun a ha ↦ congrArg (pair a) (h a ha)

/-- Every `zfaFunGraph A F` is an internal ZFA partial function. -/
theorem isZFAPartialFunc_zfaFunGraph (A : ZFASet.{u} U) (F : ZFASet.{u} U → ZFASet.{u} U) :
    IsZFAPartialFunc (zfaFunGraph A F) := by
  rw [isZFAPartialFunc_iff]
  refine ⟨isSet_zfaFunGraph A F, fun p hp ↦ ?_, fun a b₁ b₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := mem_zfaFunGraph_iff.mp hp
    exact ⟨a, F a, rfl⟩
  · exact (pair_mem_zfaFunGraph_iff.mp h₁).2.symm.trans (pair_mem_zfaFunGraph_iff.mp h₂).2

/-- If `F` maps every member of `A` into `B`, then `zfaFunGraph A F` is an internal ZFA function
from `A` to `B`. -/
theorem isZFAFunc_zfaFunGraph {A B : ZFASet.{u} U} {F : ZFASet.{u} U → ZFASet.{u} U}
    (hF : ∀ a ∈ A, F a ∈ B) : IsZFAFunc A B (zfaFunGraph A F) := by
  rw [isZFAFunc_iff]
  refine ⟨isSet_zfaFunGraph A F, fun p hp ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_zfaFunGraph_iff.mp hp
    exact pair_mem_prod_iff.mpr ⟨ha, hF a ha⟩
  · exact ⟨F a, pair_mem_zfaFunGraph_iff.mpr ⟨ha, rfl⟩,
      fun b hb ↦ (pair_mem_zfaFunGraph_iff.mp hb).2.symm⟩

/-- Evaluating `zfaFunGraph A F` at `a ∈ A` recovers `F a`. -/
@[simp, grind =] theorem zfaApp_zfaFunGraph {A a : ZFASet.{u} U}
    {F : ZFASet.{u} U → ZFASet.{u} U} (ha : a ∈ A) :
    zfaApp (zfaFunGraph A F) a = F a :=
  zfaApp_eq_of_pair_mem (isZFAPartialFunc_zfaFunGraph A F)
    (pair_mem_zfaFunGraph_iff.mpr ⟨ha, rfl⟩)

/-- If `F` maps `A` injectively into `B`, then `zfaFunGraph A F` is an internal ZFA injection
from `A` into `B`. -/
theorem isZFAInjection_zfaFunGraph {A B : ZFASet.{u} U} {F : ZFASet.{u} U → ZFASet.{u} U}
    (hF : ∀ a ∈ A, F a ∈ B) (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, F a₁ = F a₂ → a₁ = a₂) :
    IsZFAInjection A B (zfaFunGraph A F) :=
  isZFAInjection_iff.mpr ⟨isZFAFunc_zfaFunGraph hF, fun a₁ ha₁ a₂ ha₂ _ h₁ h₂ ↦
    hinj a₁ ha₁ a₂ ha₂ ((pair_mem_zfaFunGraph_iff.mp h₁).2.trans
      (pair_mem_zfaFunGraph_iff.mp h₂).2.symm)⟩

/-- If `F` maps `A` bijectively onto `B`, then `zfaFunGraph A F` is an internal ZFA bijection
from `A` onto `B`. -/
theorem isZFABijection_zfaFunGraph {A B : ZFASet.{u} U} {F : ZFASet.{u} U → ZFASet.{u} U}
    (hF : ∀ a ∈ A, F a ∈ B) (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, F a₁ = F a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, F a = b) :
    IsZFABijection A B (zfaFunGraph A F) :=
  isZFABijection_iff.mpr ⟨isZFAInjection_zfaFunGraph hF hinj, fun b hb ↦
    let ⟨a, ha, hab⟩ := hsurj b hb
    ⟨a, ha, pair_mem_zfaFunGraph_iff.mpr ⟨ha, hab⟩⟩⟩

/-- Internal identity function graph `{pair a a | a ∈ A}` on `A`. -/
noncomputable def zfaId (A : ZFASet.{u} U) : ZFASet.{u} U := zfaFunGraph A id

theorem zfaId_def (A : ZFASet.{u} U) : zfaId A = zfaFunGraph A id := by rfl

@[simp] theorem isSet_zfaId (A : ZFASet.{u} U) : (zfaId A).IsSet := isSet_zfaFunGraph A id

@[grind =] theorem mem_zfaId_iff {A p : ZFASet.{u} U} :
    p ∈ zfaId A ↔ ∃ a ∈ A, pair a a = p := mem_zfaFunGraph_iff

@[grind =] theorem pair_mem_zfaId_iff {A a b : ZFASet.{u} U} :
    pair a b ∈ zfaId A ↔ a ∈ A ∧ a = b := pair_mem_zfaFunGraph_iff

/-- `zfaId A` is an internal ZFA bijection from `A` onto `A`. -/
theorem isZFABijection_zfaId (A : ZFASet.{u} U) : IsZFABijection A A (zfaId A) :=
  isZFABijection_zfaFunGraph (fun _ ha ↦ ha) (fun _ _ _ _ h ↦ h) fun b hb ↦ ⟨b, hb, rfl⟩

@[simp, grind =] theorem zfaApp_zfaId {A a : ZFASet.{u} U} (ha : a ∈ A) :
    zfaApp (zfaId A) a = a := zfaApp_zfaFunGraph ha

/-- Converse Kuratowski-pair graph `{pair b a | pair a b ∈ f}` of a ZFA relation `f`. -/
def zfaInv (f : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (prod (zfaRan f) (zfaDom f)) fun q ↦ ∃ a b, q = pair b a ∧ pair a b ∈ f

theorem zfaInv_def (f : ZFASet.{u} U) :
    zfaInv f = sep (prod (zfaRan f) (zfaDom f)) fun q ↦
      ∃ a b, q = pair b a ∧ pair a b ∈ f := by rfl

@[simp] theorem isSet_zfaInv (f : ZFASet.{u} U) : (zfaInv f).IsSet := isSet_sep _ _

@[grind =] theorem mem_zfaInv_iff {f q : ZFASet.{u} U} :
    q ∈ zfaInv f ↔ ∃ a b, q = pair b a ∧ pair a b ∈ f := by
  rw [zfaInv_def, mem_sep_iff]
  refine ⟨And.right, ?_⟩
  rintro ⟨a, b, rfl, hab⟩
  exact ⟨pair_mem_prod_iff.mpr ⟨mem_zfaRan_iff.mpr ⟨a, hab⟩, mem_zfaDom_iff.mpr ⟨b, hab⟩⟩,
    a, b, rfl, hab⟩

@[grind =] theorem pair_mem_zfaInv_iff {f a b : ZFASet.{u} U} :
    pair b a ∈ zfaInv f ↔ pair a b ∈ f := by
  rw [mem_zfaInv_iff]
  refine ⟨?_, fun h ↦ ⟨a, b, rfl, h⟩⟩
  rintro ⟨a', b', hEq, hab'⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hEq
  exact hab'

@[simp] theorem zfaInv_empty : zfaInv (∅ : ZFASet.{u} U) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_zfaInv ∅) (by simp [mem_zfaInv_iff])

/-- The converse graph of an internal ZFA injection is an internal ZFA partial function. -/
theorem IsZFAInjection.isZFAPartialFunc_zfaInv {A B f : ZFASet.{u} U}
    (hf : IsZFAInjection A B f) : IsZFAPartialFunc (ZFASet.zfaInv f) := by
  obtain ⟨hf1, hf2⟩ := isZFAInjection_iff.mp hf
  have hsub := (isZFAFunc_iff.mp hf1).2.1
  rw [isZFAPartialFunc_iff]
  refine ⟨isSet_zfaInv f, fun q hq ↦ ?_, fun b a₁ a₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨a, b, rfl, _⟩ := mem_zfaInv_iff.mp hq
    exact ⟨b, a, rfl⟩
  · have hm₁ : pair a₁ b ∈ f := pair_mem_zfaInv_iff.mp h₁
    have hm₂ : pair a₂ b ∈ f := pair_mem_zfaInv_iff.mp h₂
    exact hf2 a₁ (pair_mem_prod_iff.mp (hsub _ hm₁)).1
      a₂ (pair_mem_prod_iff.mp (hsub _ hm₂)).1 b hm₁ hm₂

/-- The converse graph `zfaInv f` of an internal ZFA bijection `A ≃ B` is an internal ZFA
bijection `B ≃ A`. -/
theorem IsZFABijection.zfaInv {A B f : ZFASet.{u} U} (hf : IsZFABijection A B f) :
    IsZFABijection B A (ZFASet.zfaInv f) := by
  obtain ⟨hfinj, hfsurj⟩ := isZFABijection_iff.mp hf
  obtain ⟨hffunc, hfinj'⟩ := isZFAInjection_iff.mp hfinj
  have hsub := (isZFAFunc_iff.mp hffunc).2.1
  have hpart := (isZFAPartialFunc_iff.mp hffunc.isZFAPartialFunc).2.2
  rw [isZFABijection_iff, isZFAInjection_iff, isZFAFunc_iff]
  refine ⟨⟨⟨isSet_zfaInv f, fun q hq ↦ ?_, fun b hb ↦ ?_⟩, fun b₁ _ b₂ _ a h₁ h₂ ↦ ?_⟩,
    fun a ha ↦ ?_⟩
  · obtain ⟨a, b, rfl, hab⟩ := mem_zfaInv_iff.mp hq
    obtain ⟨ha, hb⟩ := pair_mem_prod_iff.mp (hsub _ hab)
    exact pair_mem_prod_iff.mpr ⟨hb, ha⟩
  · obtain ⟨a, ha, hab⟩ := hfsurj b hb
    refine ⟨a, pair_mem_zfaInv_iff.mpr hab, fun a' ha' ↦ ?_⟩
    have hab' : pair a' b ∈ f := pair_mem_zfaInv_iff.mp ha'
    exact hfinj' a' (pair_mem_prod_iff.mp (hsub _ hab')).1 a ha b hab' hab
  · exact hpart a b₁ b₂ (pair_mem_zfaInv_iff.mp h₁) (pair_mem_zfaInv_iff.mp h₂)
  · exact ⟨zfaApp f a, hffunc.zfaApp_mem ha,
      pair_mem_zfaInv_iff.mpr (hffunc.pair_zfaApp_mem ha)⟩

/-- Evaluating `zfaInv f` on `b` when `pair a b ∈ f` for an injection `f` recovers `a`. -/
theorem zfaApp_zfaInv_eq_of_pair_mem {A B f a b : ZFASet.{u} U} (hf : IsZFAInjection A B f)
    (hab : pair a b ∈ f) : zfaApp (zfaInv f) b = a :=
  zfaApp_eq_of_pair_mem hf.isZFAPartialFunc_zfaInv (pair_mem_zfaInv_iff.mpr hab)

/-- Left-inverse law `zfaApp (zfaInv f) (zfaApp f a) = a` for an internal ZFA injection `f` at
`a ∈ A`. -/
theorem zfaApp_zfaInv {A B f a : ZFASet.{u} U} (hf : IsZFAInjection A B f) (ha : a ∈ A) :
    zfaApp (zfaInv f) (zfaApp f a) = a :=
  zfaApp_zfaInv_eq_of_pair_mem hf (hf.isZFAFunc.pair_zfaApp_mem ha)

/-- Right-inverse law `zfaApp f (zfaApp (zfaInv f) b) = b` for an internal ZFA bijection `f` at
`b ∈ B`. -/
theorem IsZFABijection.zfaApp_zfaInv {A B f b : ZFASet.{u} U} (hf : IsZFABijection A B f)
    (hb : b ∈ B) : zfaApp f (zfaApp (ZFASet.zfaInv f) b) = b :=
  zfaApp_eq_of_pair_mem hf.isZFAFunc.isZFAPartialFunc
    (pair_mem_zfaInv_iff.mp (hf.zfaInv.isZFAFunc.pair_zfaApp_mem hb))

/-- Relational composition `{pair a c | ∃ b, pair a b ∈ f ∧ pair b c ∈ g}` of two ZFA graphs `g`
and `f`. -/
def zfaComp (g f : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (prod (zfaDom f) (zfaRan g)) fun q ↦ ∃ a b c, q = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g

theorem zfaComp_def (g f : ZFASet.{u} U) :
    zfaComp g f = sep (prod (zfaDom f) (zfaRan g))
      fun q ↦ ∃ a b c, q = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g := by rfl

@[simp] theorem isSet_zfaComp (g f : ZFASet.{u} U) : (zfaComp g f).IsSet := isSet_sep _ _

@[grind =] theorem mem_zfaComp_iff {g f q : ZFASet.{u} U} :
    q ∈ zfaComp g f ↔ ∃ a b c, q = pair a c ∧ pair a b ∈ f ∧ pair b c ∈ g := by
  rw [zfaComp_def, mem_sep_iff]
  refine ⟨And.right, ?_⟩
  rintro ⟨a, b, c, rfl, hab, hbc⟩
  exact ⟨pair_mem_prod_iff.mpr ⟨mem_zfaDom_iff.mpr ⟨b, hab⟩, mem_zfaRan_iff.mpr ⟨b, hbc⟩⟩,
    a, b, c, rfl, hab, hbc⟩

@[grind =] theorem pair_mem_zfaComp_iff {g f a c : ZFASet.{u} U} :
    pair a c ∈ zfaComp g f ↔ ∃ b, pair a b ∈ f ∧ pair b c ∈ g := by
  rw [mem_zfaComp_iff]
  refine ⟨?_, fun ⟨b, hab, hbc⟩ ↦ ⟨a, b, c, rfl, hab, hbc⟩⟩
  rintro ⟨a', b, c', hEq, hab, hbc⟩
  obtain ⟨rfl, rfl⟩ := pair_injective hEq
  exact ⟨b, hab, hbc⟩

/-- Composing two internal ZFA partial functions yields an internal ZFA partial function. -/
theorem IsZFAPartialFunc.zfaComp {g f : ZFASet.{u} U} (hg : IsZFAPartialFunc g)
    (hf : IsZFAPartialFunc f) : IsZFAPartialFunc (ZFASet.zfaComp g f) := by
  have hf2 := (isZFAPartialFunc_iff.mp hf).2.2
  have hg2 := (isZFAPartialFunc_iff.mp hg).2.2
  rw [isZFAPartialFunc_iff]
  refine ⟨isSet_zfaComp g f, fun q hq ↦ ?_, fun a c₁ c₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨a, _, c, rfl, _, _⟩ := mem_zfaComp_iff.mp hq
    exact ⟨a, c, rfl⟩
  · obtain ⟨b₁, hab₁, hb₁c₁⟩ := pair_mem_zfaComp_iff.mp h₁
    obtain ⟨b₂, hab₂, hb₂c₂⟩ := pair_mem_zfaComp_iff.mp h₂
    cases hf2 a b₁ b₂ hab₁ hab₂
    exact hg2 b₁ c₁ c₂ hb₁c₁ hb₂c₂

/-- Composing internal ZFA functions `f : A → B` and `g : B → C` yields `zfaComp g f : A → C`. -/
theorem IsZFAFunc.zfaComp {A B C g f : ZFASet.{u} U} (hg : IsZFAFunc B C g)
    (hf : IsZFAFunc A B f) : IsZFAFunc A C (ZFASet.zfaComp g f) := by
  have hfsub := (isZFAFunc_iff.mp hf).2.1
  have hgsub := (isZFAFunc_iff.mp hg).2.1
  rw [isZFAFunc_iff]
  refine ⟨isSet_zfaComp g f, fun q hq ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a, b, c, rfl, hab, hbc⟩ := mem_zfaComp_iff.mp hq
    exact pair_mem_prod_iff.mpr
      ⟨(pair_mem_prod_iff.mp (hfsub _ hab)).1, (pair_mem_prod_iff.mp (hgsub _ hbc)).2⟩
  · refine ⟨zfaApp g (zfaApp f a), pair_mem_zfaComp_iff.mpr
      ⟨zfaApp f a, hf.pair_zfaApp_mem ha, hg.pair_zfaApp_mem (hf.zfaApp_mem ha)⟩,
      fun c hc ↦ ?_⟩
    obtain ⟨b, hab, hbc⟩ := pair_mem_zfaComp_iff.mp hc
    cases zfaApp_eq_of_pair_mem hf.isZFAPartialFunc hab
    exact (zfaApp_eq_of_pair_mem hg.isZFAPartialFunc hbc).symm

/-- Composing internal ZFA injections `f : A ↪ B` and `g : B ↪ C` yields an injection `A ↪ C`. -/
theorem IsZFAInjection.zfaComp {A B C g f : ZFASet.{u} U} (hg : IsZFAInjection B C g)
    (hf : IsZFAInjection A B f) : IsZFAInjection A C (ZFASet.zfaComp g f) := by
  obtain ⟨hf1, hf2⟩ := isZFAInjection_iff.mp hf
  obtain ⟨hg1, hg2⟩ := isZFAInjection_iff.mp hg
  have hfsub := (isZFAFunc_iff.mp hf1).2.1
  rw [isZFAInjection_iff]
  refine ⟨hg1.zfaComp hf1, fun a₁ ha₁ a₂ ha₂ c h₁ h₂ ↦ ?_⟩
  obtain ⟨b₁, hab₁, hb₁c⟩ := pair_mem_zfaComp_iff.mp h₁
  obtain ⟨b₂, hab₂, hb₂c⟩ := pair_mem_zfaComp_iff.mp h₂
  have hb₁ : b₁ ∈ B := (pair_mem_prod_iff.mp (hfsub _ hab₁)).2
  have hb₂ : b₂ ∈ B := (pair_mem_prod_iff.mp (hfsub _ hab₂)).2
  cases hg2 b₁ hb₁ b₂ hb₂ c hb₁c hb₂c
  exact hf2 a₁ ha₁ a₂ ha₂ b₁ hab₁ hab₂

/-- Composing internal ZFA bijections `f : A ≃ B` and `g : B ≃ C` yields a bijection `A ≃ C`. -/
theorem IsZFABijection.zfaComp {A B C g f : ZFASet.{u} U} (hg : IsZFABijection B C g)
    (hf : IsZFABijection A B f) : IsZFABijection A C (ZFASet.zfaComp g f) := by
  obtain ⟨hf1, hf2⟩ := isZFABijection_iff.mp hf
  obtain ⟨hg1, hg2⟩ := isZFABijection_iff.mp hg
  rw [isZFABijection_iff]
  refine ⟨hg1.zfaComp hf1, fun c hc ↦ ?_⟩
  obtain ⟨b, hb, hbc⟩ := hg2 c hc
  obtain ⟨a, ha, hab⟩ := hf2 b hb
  exact ⟨a, ha, pair_mem_zfaComp_iff.mpr ⟨b, hab, hbc⟩⟩

/-- Evaluation of a composite ZFA function `zfaComp g f` at `a ∈ A`. -/
theorem zfaApp_zfaComp {A B C g f a : ZFASet.{u} U} (hg : IsZFAFunc B C g)
    (hf : IsZFAFunc A B f) (ha : a ∈ A) :
    zfaApp (zfaComp g f) a = zfaApp g (zfaApp f a) :=
  zfaApp_eq_of_pair_mem (hg.zfaComp hf).isZFAPartialFunc
    (pair_mem_zfaComp_iff.mpr
      ⟨zfaApp f a, hf.pair_zfaApp_mem ha, hg.pair_zfaApp_mem (hf.zfaApp_mem ha)⟩)

end ImageAndGraphs

end ZFASet

/-! ### 2. Transitive closure on `PZFA` and `ZFASet` -/

namespace PZFA

section TransitiveClosure

variable {U : Type u}

/-- Pre-set transitive closure: sends `.atom _` to the empty `.set` node and `.set ι f` to a
`.set` node containing every `f i` together with all members of `transitiveClosure (f i)`. -/
def transitiveClosure : PZFA.{u} U → PZFA.{u} U
  | .atom _ => .set PEmpty PEmpty.elim
  | .set ι f =>
    let u := sUnion (.set ι fun i ↦ transitiveClosure (f i))
    .set (ι ⊕ u.Idx) (Sum.elim f u.elem)

@[simp] theorem transitiveClosure_atom (a : U) :
    transitiveClosure (PZFA.atom a) = .set PEmpty PEmpty.elim := by rfl

theorem mem_transitiveClosure_set_iff {ι : Type u} {f : ι → PZFA.{u} U} {z : PZFA.{u} U} :
    z ∈ transitiveClosure (.set ι f) ↔
      (∃ i, Equiv z (f i)) ∨ ∃ i, z ∈ transitiveClosure (f i) := by
  let u : PZFA.{u} U := sUnion (.set ι fun i ↦ transitiveClosure (f i))
  change z ∈ PZFA.set (ι ⊕ u.Idx) (Sum.elim f u.elem) ↔ _
  rw [mem_set_iff]
  have hu : ∀ w : PZFA.{u} U, w ∈ u ↔ ∃ i, w ∈ transitiveClosure (f i) := by
    intro w
    rw [mem_sUnion_iff]
    refine ⟨?_, fun ⟨i, hwi⟩ ↦ ⟨transitiveClosure (f i), mem_set_iff.mpr ⟨i, .refl _⟩, hwi⟩⟩
    rintro ⟨y, hy, hwy⟩
    obtain ⟨i, hy⟩ := mem_set_iff.mp hy
    exact ⟨i, (Mem.congr hy (.refl w)).mp hwy⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨i | j, hz⟩
    · exact Or.inl ⟨i, hz⟩
    · exact Or.inr ((hu z).mp (mem_iff_idx.mpr ⟨j, hz⟩))
  · rintro (⟨i, hi⟩ | hzu)
    · exact ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iff_idx.mp ((hu z).mpr hzu)
      exact ⟨Sum.inr j, hj⟩

/-- `PZFA.transitiveClosure` respects extensional equivalence `PZFA.Equiv`. -/
theorem transitiveClosure_equiv : {x₁ x₂ : PZFA.{u} U} → Equiv x₁ x₂ →
    Equiv (transitiveClosure x₁) (transitiveClosure x₂)
  | .atom _, .atom _, _ => .refl _
  | .atom _, .set _ _, h => (not_equiv_atom_set h).elim
  | .set _ _, .atom _, h => (not_equiv_set_atom h).elim
  | .set ι f, .set κ g, h => by
    obtain ⟨h₁, h₂⟩ := equiv_set_set_iff.mp h
    refine (equiv_set_iff_mem (f := Sum.elim f _) (g := Sum.elim g _)).mpr fun z ↦ ?_
    change z ∈ transitiveClosure (.set ι f) ↔ z ∈ transitiveClosure (.set κ g)
    rw [mem_transitiveClosure_set_iff, mem_transitiveClosure_set_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hzi⟩ | ⟨i, hzi⟩)
      · obtain ⟨j, hij⟩ := h₁ i
        exact Or.inl ⟨j, hzi.trans hij⟩
      · obtain ⟨j, hij⟩ := h₁ i
        exact Or.inr ⟨j, (Mem.congr (transitiveClosure_equiv hij) (.refl z)).mp hzi⟩
    · rintro (⟨j, hzj⟩ | ⟨j, hzj⟩)
      · obtain ⟨i, hij⟩ := h₂ j
        exact Or.inl ⟨i, hzj.trans hij.symm⟩
      · obtain ⟨i, hij⟩ := h₂ j
        exact Or.inr ⟨i, (Mem.congr (transitiveClosure_equiv hij) (.refl z)).mpr hzj⟩

end TransitiveClosure

end PZFA

namespace ZFASet

section TransitiveClosure

variable {U : Type u}

/-- Transitive closure `tc(x)` of a ZFA element `x : ZFASet.{u} U`, equal to `∅` on atoms and to
`x ∪ ⋃_{y ∈ x} tc(y)` on sets. -/
def transitiveClosure (x : ZFASet.{u} U) : ZFASet.{u} U :=
  Quotient.lift (fun a ↦ mk (PZFA.transitiveClosure a))
    (fun _ _ hab ↦ sound (PZFA.transitiveClosure_equiv hab)) x

theorem transitiveClosure_def (x : ZFASet.{u} U) :
    transitiveClosure x = Quotient.lift (fun a ↦ mk (PZFA.transitiveClosure a))
      (fun _ _ hab ↦ sound (PZFA.transitiveClosure_equiv hab)) x := by rfl

@[simp] theorem transitiveClosure_mk (a : PZFA.{u} U) :
    transitiveClosure (mk a) = mk (PZFA.transitiveClosure a) := by rfl

@[simp] theorem isSet_transitiveClosure (x : ZFASet.{u} U) : (transitiveClosure x).IsSet := by
  induction x using ind with
  | h a => rw [transitiveClosure_mk]; cases a <;> exact isSet_mk_set _ _

@[simp] theorem not_isAtom_transitiveClosure (x : ZFASet.{u} U) :
    ¬ (transitiveClosure x).IsAtom := isSet_iff_not_isAtom.mp (isSet_transitiveClosure x)

@[simp, grind =] theorem transitiveClosure_atom (a : U) :
    transitiveClosure (atom a) = ∅ := by
  rw [atom_def, transitiveClosure_mk, PZFA.transitiveClosure_atom, empty_def]

/-- Recursive characterization of membership in `transitiveClosure x`. -/
theorem mem_transitiveClosure_iff {x z : ZFASet.{u} U} :
    z ∈ transitiveClosure x ↔ z ∈ x ∨ ∃ y ∈ x, z ∈ transitiveClosure y := by
  induction x using ind with
  | h a =>
    induction z using ind with
    | h c =>
      cases a with
      | atom u =>
        rw [← atom_def u, transitiveClosure_atom]
        simp
      | set ι f =>
        rw [transitiveClosure_mk, mk_mem_mk_iff, PZFA.mem_transitiveClosure_set_iff,
          mk_mem_mk_iff, PZFA.mem_set_iff]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨i, hci⟩
          exact ⟨mk (f i), mem_mk_set_iff.mpr ⟨i, rfl⟩,
            by rw [transitiveClosure_mk, mk_mem_mk_iff]; exact hci⟩
        · rintro ⟨y, hy, hcy⟩
          obtain ⟨i, rfl⟩ := mem_mk_set_iff.mp hy
          rw [transitiveClosure_mk, mk_mem_mk_iff] at hcy
          exact ⟨i, hcy⟩

@[simp, grind =] theorem transitiveClosure_empty :
    transitiveClosure (∅ : ZFASet.{u} U) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_transitiveClosure ∅) fun z hz ↦ by
    rcases mem_transitiveClosure_iff.mp hz with h | ⟨_, h, _⟩ <;> exact notMem_empty _ h

/-- Every direct member of `x` belongs to `transitiveClosure x`. -/
theorem subset_transitiveClosure {x z : ZFASet.{u} U} (hz : z ∈ x) :
    z ∈ transitiveClosure x :=
  mem_transitiveClosure_iff.mpr (Or.inl hz)

/-- Recursive union equation `tc(x) = x ∪ ⋃_{y ∈ x} tc(y)` for ZFA elements. -/
theorem transitiveClosure_eq_union_sUnion_image (x : ZFASet.{u} U) :
    transitiveClosure x = x ∪ sUnion (image transitiveClosure x) :=
  ext_of_isSet (isSet_transitiveClosure x) (isSet_union _ _) fun z ↦ by
    rw [mem_transitiveClosure_iff, mem_union_iff, mem_sUnion_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y, hyx, hzy⟩
      exact ⟨transitiveClosure y, mem_image_of_mem hyx, hzy⟩
    · rintro ⟨u, hu, hzu⟩
      obtain ⟨y, hyx, rfl⟩ := mem_image_iff.mp hu
      exact ⟨y, hyx, hzu⟩

/-- `transitiveClosure x` is transitive: `y ∈ transitiveClosure x` and `z ∈ y` imply
`z ∈ transitiveClosure x`. -/
theorem mem_transitiveClosure_of_mem {x y z : ZFASet.{u} U}
    (hy : y ∈ transitiveClosure x) (hz : z ∈ y) : z ∈ transitiveClosure x := by
  induction x using inductionOn with
  | h x ih =>
    rcases mem_transitiveClosure_iff.mp hy with hyx | ⟨w, hwx, hyw⟩
    · exact mem_transitiveClosure_iff.mpr (Or.inr ⟨y, hyx, subset_transitiveClosure hz⟩)
    · exact mem_transitiveClosure_iff.mpr (Or.inr ⟨w, hwx, ih w hwx hyw⟩)

/-- Membership in `transitiveClosure x` coincides with existence of a nonempty finite `∈`-chain
`Relation.TransGen (· ∈ ·) z x` from `z` to `x`. -/
theorem mem_transitiveClosure_iff_transGen {x z : ZFASet.{u} U} :
    z ∈ transitiveClosure x ↔ Relation.TransGen (· ∈ ·) z x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction x using inductionOn with
    | h x ih =>
      rcases mem_transitiveClosure_iff.mp h with hzx | ⟨y, hyx, hzy⟩
      · exact .single hzx
      · exact (ih y hyx hzy).tail hyx
  · induction h with
    | single hzx => exact subset_transitiveClosure hzx
    | tail _ hyx ih => exact mem_transitiveClosure_iff.mpr (Or.inr ⟨_, hyx, ih⟩)

private theorem transGen_ofPure_iff {w z : ZFSet.{u}} :
    Relation.TransGen (· ∈ ·) (ofPure (U := U) w) (ofPure z) ↔
      Relation.TransGen (· ∈ ·) w z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · generalize hu : ofPure (U := U) w = u at h
    generalize hv : ofPure (U := U) z = v at h
    induction h generalizing w z with
    | single huv =>
      subst hu hv
      exact .single (ofPure_mem_ofPure_iff.mp huv)
    | tail _ hbv ih =>
      subst hu hv
      obtain ⟨y, hyz, rfl⟩ := mem_ofPure_iff.mp hbv
      exact (ih rfl rfl).tail hyz
  · induction h with
    | single hwz => exact .single (ofPure_mem_ofPure_iff.mpr hwz)
    | tail _ hyz ih => exact ih.tail (ofPure_mem_ofPure_iff.mpr hyz)

@[simp, grind =] theorem ofPure_transitiveClosure (z : ZFSet.{u}) :
    ofPure (U := U) z.transitiveClosure = transitiveClosure (ofPure z) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_transitiveClosure _) fun y ↦ ?_
  rw [mem_ofPure_iff, mem_transitiveClosure_iff_transGen]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact transGen_ofPure_iff.mpr (ZFSet.mem_transitiveClosure_iff_transGen.mp hw)
  · have hyPure : y.IsPure := by
      generalize hv : ofPure (U := U) z = v at h
      induction h generalizing z with
      | single hyv => subst hv; exact (isPure_ofPure z).mem hyv
      | tail _ hbv ih =>
        subst hv
        obtain ⟨b, _, rfl⟩ := mem_ofPure_iff.mp hbv
        exact ih b rfl
    rw [isPure_def] at hyPure
    obtain ⟨w, rfl⟩ := hyPure
    exact ⟨w, ZFSet.mem_transitiveClosure_iff_transGen.mpr (transGen_ofPure_iff.mp h), rfl⟩

/-- The transitive closure of a pure ZFA set is pure. -/
theorem IsPure.transitiveClosure {x : ZFASet.{u} U} (hx : x.IsPure) :
    (ZFASet.transitiveClosure x).IsPure := by
  rw [isPure_def] at hx
  obtain ⟨z, rfl⟩ := hx
  exact ofPure_transitiveClosure (U := U) z ▸ isPure_ofPure z.transitiveClosure

/-- Characterization of pure ZFA sets via atom-freeness of the transitive closure: `x` is pure if
and only if `x` is a set and `transitiveClosure x ∩ atomsSet U = ∅`. -/
theorem isPure_iff_disjoint_atomsSet {x : ZFASet.{u} U} :
    x.IsPure ↔ x.IsSet ∧ transitiveClosure x ∩ atomsSet U = ∅ := by
  refine ⟨fun hx ↦ ⟨hx.isSet,
    eq_empty_of_isSet_of_forall_notMem (isSet_inter _ _) fun z hz ↦ ?_⟩, ?_⟩
  · obtain ⟨hztc, hza⟩ := mem_inter_iff.mp hz
    exact isSet_iff_not_isAtom.mp (hx.transitiveClosure.mem hztc).isSet
      (mem_atomsSet_iff_isAtom.mp hza)
  · induction x using inductionOn with
    | h x ih =>
      rintro ⟨hx, hdisj⟩
      refine isPure_iff.mpr ⟨hx, fun y hyx ↦
        ih y hyx ⟨isSet_iff_not_isAtom.mpr fun hyAtom ↦ ?_, ?_⟩⟩
      · exact notMem_empty y (hdisj ▸ mem_inter_iff.mpr
          ⟨subset_transitiveClosure hyx, mem_atomsSet_iff_isAtom.mpr hyAtom⟩)
      · refine eq_empty_of_isSet_of_forall_notMem (isSet_inter _ _) fun z hz ↦ ?_
        obtain ⟨hzy, hza⟩ := mem_inter_iff.mp hz
        exact notMem_empty z (hdisj ▸ mem_inter_iff.mpr
          ⟨mem_transitiveClosure_iff.mpr (Or.inr ⟨y, hyx, hzy⟩), hza⟩)

end TransitiveClosure

end ZFASet

/-! ### 3. Recursive permutation action and equivariance -/

namespace PZFA

section PermAction

variable {U : Type u}

/-- Recursive extension of an atom permutation `π : Equiv.Perm U` to pre-sets `PZFA.{u} U`. -/
def permAct (π : Equiv.Perm U) : PZFA.{u} U → PZFA.{u} U
  | .atom a => .atom (π a)
  | .set ι f => .set ι fun i ↦ permAct π (f i)

@[simp] theorem permAct_atom (π : Equiv.Perm U) (a : U) :
    permAct π (.atom a) = .atom (π a) := by rfl

@[simp] theorem permAct_set (π : Equiv.Perm U) (ι : Type u) (f : ι → PZFA.{u} U) :
    permAct π (.set ι f) = .set ι (fun i ↦ permAct π (f i)) := by rfl

/-- The identity permutation acts as the identity on all pre-sets. -/
@[simp] theorem permAct_one : (x : PZFA.{u} U) → permAct (1 : Equiv.Perm U) x = x
  | .atom _ => rfl
  | .set ι f => congrArg (PZFA.set ι) (funext fun i ↦ permAct_one (f i))

/-- Composition of permutations acts by composition of `PZFA.permAct`. -/
theorem permAct_mul (π σ : Equiv.Perm U) :
    (x : PZFA.{u} U) → permAct (π * σ) x = permAct π (permAct σ x)
  | .atom _ => rfl
  | .set ι f => congrArg (PZFA.set ι) (funext fun i ↦ permAct_mul π σ (f i))

/-- `PZFA.permAct` preserves extensional equivalence `PZFA.Equiv`. -/
theorem permAct_equiv (π : Equiv.Perm U) : {x y : PZFA.{u} U} → Equiv x y →
    Equiv (permAct π x) (permAct π y)
  | .atom _, .atom _, h => equiv_atom_atom_iff.mpr (congrArg π (equiv_atom_atom_iff.mp h))
  | .atom _, .set _ _, h => (not_equiv_atom_set h).elim
  | .set _ _, .atom _, h => (not_equiv_set_atom h).elim
  | .set _ _, .set _ _, h =>
    let ⟨h₁, h₂⟩ := equiv_set_set_iff.mp h
    equiv_set_set_iff.mpr
      ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, permAct_equiv π hij⟩,
        fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, permAct_equiv π hij⟩⟩

end PermAction

end PZFA

namespace ZFASet

section PermAction

variable {U : Type u}

/-- Canonical left `MulAction` of `Equiv.Perm U` on `ZFASet.{u} U` induced by `PZFA.permAct`. -/
instance instMulActionPerm : MulAction (Equiv.Perm U) (ZFASet.{u} U) where
  smul π := Quotient.lift (fun w ↦ mk (PZFA.permAct π w))
    fun _ _ hw ↦ sound (PZFA.permAct_equiv π hw)
  one_smul := ind fun w ↦ congrArg mk (PZFA.permAct_one w)
  mul_smul π σ := ind fun w ↦ congrArg mk (PZFA.permAct_mul π σ w)

@[simp] theorem smul_mk (π : Equiv.Perm U) (w : PZFA.{u} U) :
    π • mk w = mk (PZFA.permAct π w) := rfl

/-- Each atom permutation `π : Equiv.Perm U` acts injectively on `ZFASet.{u} U`. -/
theorem smul_injective (π : Equiv.Perm U) :
    Function.Injective (π • · : ZFASet.{u} U → ZFASet.{u} U) :=
  fun _ _ h ↦ by simpa using congrArg (π⁻¹ • ·) h

/-- Each atom permutation `π : Equiv.Perm U` acts bijectively on `ZFASet.{u} U`. -/
theorem smul_bijective (π : Equiv.Perm U) :
    Function.Bijective (π • · : ZFASet.{u} U → ZFASet.{u} U) :=
  ⟨smul_injective π, fun y ↦ ⟨π⁻¹ • y, smul_inv_smul π y⟩⟩

/-- Inversion law `π • x = y ↔ x = π⁻¹ • y` for the permutation action on `ZFASet.{u} U`. -/
theorem smul_eq_iff_eq_inv_smul {π : Equiv.Perm U} {x y : ZFASet.{u} U} :
    π • x = y ↔ x = π⁻¹ • y :=
  ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩

/-! #### Sort preservation and `∈`-automorphism laws -/

@[simp, grind =] theorem smul_atom (π : Equiv.Perm U) (a : U) :
    π • atom a = atom (π a) := by rw [atom_def, atom_def, smul_mk, PZFA.permAct_atom]

@[simp, grind =] theorem isAtom_smul_iff {π : Equiv.Perm U} {x : ZFASet.{u} U} :
    (π • x).IsAtom ↔ x.IsAtom := by
  rw [isAtom_iff, isAtom_iff]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨π⁻¹ b, by rw [← smul_atom, ← hb, inv_smul_smul]⟩,
    fun ⟨a, ha⟩ ↦ ⟨π a, by rw [ha, smul_atom]⟩⟩

/-- Permutations send atoms to atoms. -/
theorem IsAtom.smul {x : ZFASet.{u} U} (hx : x.IsAtom) (π : Equiv.Perm U) : (π • x).IsAtom :=
  isAtom_smul_iff.mpr hx

@[simp, grind =] theorem isSet_smul_iff {π : Equiv.Perm U} {x : ZFASet.{u} U} :
    (π • x).IsSet ↔ x.IsSet := by
  rw [isSet_iff_not_isAtom, isSet_iff_not_isAtom, isAtom_smul_iff]

/-- Permutations send sets to sets. -/
theorem IsSet.smul {x : ZFASet.{u} U} (hx : x.IsSet) (π : Equiv.Perm U) : (π • x).IsSet :=
  isSet_smul_iff.mpr hx

private theorem smul_mem_smul_of_mem {π : Equiv.Perm U} {x y : ZFASet.{u} U} (h : y ∈ x) :
    π • y ∈ π • x := by
  induction x using ind with
  | h w =>
    cases w with
    | atom a => exact (notMem_atom a y (atom_def a ▸ h)).elim
    | set ι f =>
      obtain ⟨i, rfl⟩ := mem_mk_set_iff.mp h
      exact mem_mk_set_iff.mpr ⟨i, rfl⟩

@[simp, grind =] theorem smul_mem_smul_iff {π : Equiv.Perm U} {x y : ZFASet.{u} U} :
    π • y ∈ π • x ↔ y ∈ x :=
  ⟨fun h ↦ by simpa using smul_mem_smul_of_mem (π := π⁻¹) h, smul_mem_smul_of_mem⟩

/-- Membership in a permuted ZFA element: `y ∈ π • x ↔ π⁻¹ • y ∈ x`. -/
@[grind =] theorem mem_smul_iff {π : Equiv.Perm U} {x y : ZFASet.{u} U} :
    y ∈ π • x ↔ π⁻¹ • y ∈ x := by
  conv_lhs => rw [← smul_inv_smul π y]
  exact smul_mem_smul_iff

/-! #### Pure-set fixation and `atomsSet` invariance -/

/-- Every atom permutation fixes every pure ZFA set pointwise. -/
theorem IsPure.smul_eq {x : ZFASet.{u} U} (hx : x.IsPure) (π : Equiv.Perm U) : π • x = x := by
  induction x using inductionOn generalizing π with
  | h x ih =>
    refine ext_of_isSet (hx.isSet.smul π) hx.isSet fun z ↦ ?_
    rw [mem_smul_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hEq := ih (π⁻¹ • z) hz (hx.mem hz) π
      rw [smul_inv_smul] at hEq
      rwa [hEq]
    · rw [ih z hz (hx.mem hz) π⁻¹]
      exact hz

@[simp, grind =] theorem smul_ofPure (π : Equiv.Perm U) (z : ZFSet.{u}) :
    π • ofPure (U := U) z = ofPure z := (isPure_ofPure z).smul_eq π

@[simp, grind =] theorem isPure_smul_iff {π : Equiv.Perm U} {x : ZFASet.{u} U} :
    (π • x).IsPure ↔ x.IsPure := by
  rw [isPure_def, isPure_def]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← inv_smul_smul π x, hz, smul_ofPure]⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz, smul_ofPure]⟩⟩

@[simp, grind =] theorem smul_empty (π : Equiv.Perm U) :
    π • (∅ : ZFASet.{u} U) = ∅ := isPure_empty.smul_eq π

@[simp, grind =] theorem smul_atomsSet (π : Equiv.Perm U) :
    π • atomsSet U = atomsSet U :=
  ext_of_isSet (isSet_atomsSet.smul π) isSet_atomsSet fun z ↦ by
    rw [mem_smul_iff, mem_atomsSet_iff_isAtom, mem_atomsSet_iff_isAtom, isAtom_smul_iff]

/-- A transposition `Equiv.swap a b` moves `atom a` whenever `a ≠ b`. -/
theorem swap_smul_atom_ne [DecidableEq U] {a b : U} (hab : a ≠ b) :
    Equiv.swap a b • atom a ≠ atom a := by
  rw [smul_atom, Equiv.swap_apply_left, ne_eq, atom_inj]
  exact hab.symm

/-! #### Constructor equivariance -/

@[simp, grind =] theorem smul_insert (π : Equiv.Perm U) (x y : ZFASet.{u} U) :
    π • insert x y = insert (π • x) (π • y) :=
  ext_of_isSet ((isSet_insert x y).smul π) (isSet_insert _ _) fun z ↦ by
    rw [mem_smul_iff, mem_insert_iff, mem_insert_iff, ← mem_smul_iff, smul_eq_iff_eq_inv_smul,
      inv_inv, eq_comm]

@[simp, grind =] theorem smul_singleton (π : Equiv.Perm U) (x : ZFASet.{u} U) :
    π • ({x} : ZFASet.{u} U) = {π • x} := by
  rw [← singleton_eq, singleton_def, smul_insert, smul_empty, ← singleton_def, singleton_eq]

/-- Unordered pairs `{x, y}` are equivariant under `Equiv.Perm U`. -/
theorem smul_upair (π : Equiv.Perm U) (x y : ZFASet.{u} U) :
    π • ({x, y} : ZFASet.{u} U) = {π • x, π • y} := by rw [smul_insert, smul_singleton]

@[simp, grind =] theorem smul_pair (π : Equiv.Perm U) (x y : ZFASet.{u} U) :
    π • pair x y = pair (π • x) (π • y) := by simp [pair_def]

@[simp, grind =] theorem smul_sUnion (π : Equiv.Perm U) (x : ZFASet.{u} U) :
    π • sUnion x = sUnion (π • x) :=
  ext_of_isSet ((isSet_sUnion x).smul π) (isSet_sUnion _) fun z ↦ by
    rw [mem_smul_iff, mem_sUnion_iff, mem_sUnion_iff]
    exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨π • y, smul_mem_smul_iff.mpr hyx, mem_smul_iff.mpr hzy⟩,
      fun ⟨y, hyx, hzy⟩ ↦ ⟨π⁻¹ • y, mem_smul_iff.mp hyx, smul_mem_smul_iff.mpr hzy⟩⟩

@[simp, grind =] theorem smul_union (π : Equiv.Perm U) (x y : ZFASet.{u} U) :
    π • (x ∪ y) = π • x ∪ π • y := by rw [union_def, union_def, smul_sUnion, smul_upair]

@[simp, grind =] theorem smul_inter (π : Equiv.Perm U) (x y : ZFASet.{u} U) :
    π • (x ∩ y) = π • x ∩ π • y :=
  ext_of_isSet ((isSet_inter x y).smul π) (isSet_inter _ _) fun z ↦ by
    rw [mem_smul_iff, mem_inter_iff, mem_inter_iff, ← mem_smul_iff, ← mem_smul_iff]

@[simp, grind =] theorem smul_sdiff (π : Equiv.Perm U) (x y : ZFASet.{u} U) :
    π • (x \ y) = π • x \ π • y :=
  ext_of_isSet ((isSet_sdiff x y).smul π) (isSet_sdiff _ _) fun z ↦ by
    rw [mem_smul_iff, mem_sdiff_iff, mem_sdiff_iff, ← mem_smul_iff, ← mem_smul_iff]

@[simp, grind =] theorem smul_powerset (π : Equiv.Perm U) (x : ZFASet.{u} U) :
    π • powerset x = powerset (π • x) :=
  ext_of_isSet ((isSet_powerset x).smul π) (isSet_powerset _) fun z ↦ by
    rw [mem_smul_iff, mem_powerset_iff, mem_powerset_iff, isSet_smul_iff]
    refine and_congr_right fun _ ↦ ⟨fun h w hwz ↦
      mem_smul_iff.mpr (h (π⁻¹ • w) (smul_mem_smul_iff.mpr hwz)), fun h w hwz ↦ ?_⟩
    have hwz' : π • w ∈ z := by simpa using (smul_mem_smul_iff (π := π)).mpr hwz
    simpa using mem_smul_iff.mp (h (π • w) hwz')

@[simp, grind =] theorem smul_range {ι : Type u} (π : Equiv.Perm U) (f : ι → ZFASet.{u} U) :
    π • range f = range (fun i ↦ π • f i) :=
  ext_of_isSet ((isSet_range f).smul π) (isSet_range _) fun z ↦ by
    rw [mem_smul_iff, mem_range_iff, mem_range_iff]
    exact exists_congr fun _ ↦ by rw [smul_eq_iff_eq_inv_smul, inv_inv]

@[simp, grind =] theorem smul_sep (π : Equiv.Perm U) (x : ZFASet.{u} U)
    (p : ZFASet.{u} U → Prop) : π • sep x p = sep (π • x) (fun z ↦ p (π⁻¹ • z)) :=
  ext_of_isSet ((isSet_sep x p).smul π) (isSet_sep _ _) fun z ↦ by
    rw [mem_smul_iff, mem_sep_iff, mem_sep_iff, ← mem_smul_iff]

@[simp, grind =] theorem smul_image (π : Equiv.Perm U) (F : ZFASet.{u} U → ZFASet.{u} U)
    (x : ZFASet.{u} U) : π • image F x = image (fun y ↦ π • F (π⁻¹ • y)) (π • x) :=
  ext_of_isSet ((isSet_image F x).smul π) (isSet_image _ _) fun z ↦ by
    rw [mem_smul_iff, mem_image_iff, mem_image_iff]
    exact ⟨fun ⟨y, hyx, hyz⟩ ↦ ⟨π • y, smul_mem_smul_iff.mpr hyx,
        by rw [inv_smul_smul, hyz, smul_inv_smul]⟩,
      fun ⟨y, hyx, hEq⟩ ↦ ⟨π⁻¹ • y, mem_smul_iff.mp hyx,
        by rw [← hEq, inv_smul_smul]⟩⟩

@[simp, grind =] theorem smul_prod (π : Equiv.Perm U) (A B : ZFASet.{u} U) :
    π • prod A B = prod (π • A) (π • B) :=
  ext_of_isSet ((isSet_prod A B).smul π) (isSet_prod _ _) fun z ↦ by
    rw [mem_smul_iff, mem_prod_iff, mem_prod_iff]
    refine ⟨fun ⟨a, ha, b, hb, hEq⟩ ↦ ⟨π • a, smul_mem_smul_iff.mpr ha,
        π • b, smul_mem_smul_iff.mpr hb, by rw [← smul_pair, ← hEq, smul_inv_smul]⟩, ?_⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨π⁻¹ • a, mem_smul_iff.mp ha, π⁻¹ • b, mem_smul_iff.mp hb, by rw [smul_pair]⟩

private theorem transGen_smul {π : Equiv.Perm U} {x z : ZFASet.{u} U}
    (h : Relation.TransGen (· ∈ ·) z x) : Relation.TransGen (· ∈ ·) (π • z) (π • x) := by
  induction h with
  | single hzx => exact .single (smul_mem_smul_iff.mpr hzx)
  | tail _ hyx ih => exact ih.tail (smul_mem_smul_iff.mpr hyx)

@[simp, grind =] theorem smul_transitiveClosure (π : Equiv.Perm U) (x : ZFASet.{u} U) :
    π • transitiveClosure x = transitiveClosure (π • x) :=
  ext_of_isSet ((isSet_transitiveClosure x).smul π) (isSet_transitiveClosure _) fun z ↦ by
    rw [mem_smul_iff, mem_transitiveClosure_iff_transGen, mem_transitiveClosure_iff_transGen]
    exact ⟨fun h ↦ by simpa using transGen_smul (π := π) h,
      fun h ↦ by simpa using transGen_smul (π := π⁻¹) h⟩

/-! #### Function and graph equivariance -/

@[grind =] theorem pair_mem_smul_iff {π : Equiv.Perm U} {f a b : ZFASet.{u} U} :
    pair a b ∈ π • f ↔ pair (π⁻¹ • a) (π⁻¹ • b) ∈ f := by rw [mem_smul_iff, smul_pair]

/-- Permuting an internal ZFA partial function produces an internal ZFA partial function. -/
theorem IsZFAPartialFunc.smul {f : ZFASet.{u} U} (hf : IsZFAPartialFunc f) (π : Equiv.Perm U) :
    IsZFAPartialFunc (π • f) := by
  obtain ⟨hf1, hf2, hf3⟩ := isZFAPartialFunc_iff.mp hf
  rw [isZFAPartialFunc_iff]
  refine ⟨hf1.smul π, fun p hp ↦ ?_, fun a b₁ b₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := hf2 _ (mem_smul_iff.mp hp)
    exact ⟨π • a, π • b, by rw [← smul_pair, ← hab, smul_inv_smul]⟩
  · exact smul_injective π⁻¹ (hf3 (π⁻¹ • a) (π⁻¹ • b₁) (π⁻¹ • b₂)
      (pair_mem_smul_iff.mp h₁) (pair_mem_smul_iff.mp h₂))

@[simp, grind =] theorem isZFAPartialFunc_smul_iff {π : Equiv.Perm U} {f : ZFASet.{u} U} :
    IsZFAPartialFunc (π • f) ↔ IsZFAPartialFunc f :=
  ⟨fun h ↦ by simpa using h.smul π⁻¹, fun h ↦ h.smul π⟩

@[simp, grind =] theorem zfaDom_smul (π : Equiv.Perm U) (f : ZFASet.{u} U) :
    zfaDom (π • f) = π • zfaDom f :=
  ext_of_isSet (isSet_zfaDom _) ((isSet_zfaDom f).smul π) fun a ↦ by
    rw [mem_zfaDom_iff, mem_smul_iff, mem_zfaDom_iff]
    exact ⟨fun ⟨b, hab⟩ ↦ ⟨π⁻¹ • b, pair_mem_smul_iff.mp hab⟩,
      fun ⟨b, hab⟩ ↦ ⟨π • b, by rw [pair_mem_smul_iff, inv_smul_smul]; exact hab⟩⟩

@[simp, grind =] theorem zfaRan_smul (π : Equiv.Perm U) (f : ZFASet.{u} U) :
    zfaRan (π • f) = π • zfaRan f :=
  ext_of_isSet (isSet_zfaRan _) ((isSet_zfaRan f).smul π) fun b ↦ by
    rw [mem_zfaRan_iff, mem_smul_iff, mem_zfaRan_iff]
    exact ⟨fun ⟨a, hab⟩ ↦ ⟨π⁻¹ • a, pair_mem_smul_iff.mp hab⟩,
      fun ⟨a, hab⟩ ↦ ⟨π • a, by rw [pair_mem_smul_iff, inv_smul_smul]; exact hab⟩⟩

/-- Equivariance of internal function evaluation: `π • zfaApp f x = zfaApp (π • f) (π • x)` for
every internal ZFA partial function `f`. -/
theorem smul_zfaApp {f : ZFASet.{u} U} (hf : IsZFAPartialFunc f) (π : Equiv.Perm U)
    (x : ZFASet.{u} U) : π • zfaApp f x = zfaApp (π • f) (π • x) := by
  by_cases hx : x ∈ zfaDom f
  · refine (zfaApp_eq_of_pair_mem (hf.smul π) ?_).symm
    rw [pair_mem_smul_iff, inv_smul_smul, inv_smul_smul]; exact pair_zfaApp_mem hx
  · have hx' : π • x ∉ zfaDom (π • f) := by rwa [zfaDom_smul, smul_mem_smul_iff]
    rw [zfaApp_eq_empty_of_notMem_zfaDom hx, zfaApp_eq_empty_of_notMem_zfaDom hx', smul_empty]

/-- Permuting an internal ZFA function `f : A → B` produces `π • f : π • A → π • B`. -/
theorem IsZFAFunc.smul {A B f : ZFASet.{u} U} (hf : IsZFAFunc A B f) (π : Equiv.Perm U) :
    IsZFAFunc (π • A) (π • B) (π • f) := by
  obtain ⟨hf1, hf2, hf3⟩ := isZFAFunc_iff.mp hf
  rw [isZFAFunc_iff]
  refine ⟨hf1.smul π, fun p hp ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← smul_prod, mem_smul_iff]; exact hf2 _ (mem_smul_iff.mp hp)
  · obtain ⟨b, hab, huniq⟩ := hf3 (π⁻¹ • a) (mem_smul_iff.mp ha)
    refine ⟨π • b, ?_, fun b' hb' ↦ ?_⟩
    · dsimp only; rw [pair_mem_smul_iff, inv_smul_smul]; exact hab
    · dsimp only at hb'
      rw [← smul_inv_smul π b', huniq (π⁻¹ • b') (pair_mem_smul_iff.mp hb')]

@[simp, grind =] theorem isZFAFunc_smul_iff {π : Equiv.Perm U} {A B f : ZFASet.{u} U} :
    IsZFAFunc (π • A) (π • B) (π • f) ↔ IsZFAFunc A B f :=
  ⟨fun h ↦ by simpa using h.smul π⁻¹, fun h ↦ h.smul π⟩

/-- Permuting an internal ZFA injection `f : A ↪ B` produces `π • f : π • A ↪ π • B`. -/
theorem IsZFAInjection.smul {A B f : ZFASet.{u} U} (hf : IsZFAInjection A B f)
    (π : Equiv.Perm U) : IsZFAInjection (π • A) (π • B) (π • f) := by
  obtain ⟨hf1, hf2⟩ := isZFAInjection_iff.mp hf
  exact isZFAInjection_iff.mpr ⟨hf1.smul π, fun a₁ ha₁ a₂ ha₂ b h₁ h₂ ↦
    smul_injective π⁻¹ (hf2 (π⁻¹ • a₁) (mem_smul_iff.mp ha₁) (π⁻¹ • a₂) (mem_smul_iff.mp ha₂)
      (π⁻¹ • b) (pair_mem_smul_iff.mp h₁) (pair_mem_smul_iff.mp h₂))⟩

@[simp, grind =] theorem isZFAInjection_smul_iff {π : Equiv.Perm U} {A B f : ZFASet.{u} U} :
    IsZFAInjection (π • A) (π • B) (π • f) ↔ IsZFAInjection A B f :=
  ⟨fun h ↦ by simpa using h.smul π⁻¹, fun h ↦ h.smul π⟩

/-- Permuting an internal ZFA bijection `f : A ≃ B` produces `π • f : π • A ≃ π • B`. -/
theorem IsZFABijection.smul {A B f : ZFASet.{u} U} (hf : IsZFABijection A B f)
    (π : Equiv.Perm U) : IsZFABijection (π • A) (π • B) (π • f) := by
  obtain ⟨hf1, hf2⟩ := isZFABijection_iff.mp hf
  exact isZFABijection_iff.mpr ⟨hf1.smul π, fun b hb ↦
    let ⟨a, ha, hab⟩ := hf2 (π⁻¹ • b) (mem_smul_iff.mp hb)
    ⟨π • a, smul_mem_smul_iff.mpr ha, by rw [pair_mem_smul_iff, inv_smul_smul]; exact hab⟩⟩

@[simp, grind =] theorem isZFABijection_smul_iff {π : Equiv.Perm U} {A B f : ZFASet.{u} U} :
    IsZFABijection (π • A) (π • B) (π • f) ↔ IsZFABijection A B f :=
  ⟨fun h ↦ by simpa using h.smul π⁻¹, fun h ↦ h.smul π⟩

@[simp, grind =] theorem smul_zfaFunGraph (π : Equiv.Perm U) (A : ZFASet.{u} U)
    (F : ZFASet.{u} U → ZFASet.{u} U) :
    π • zfaFunGraph A F = zfaFunGraph (π • A) (fun a ↦ π • F (π⁻¹ • a)) := by
  rw [zfaFunGraph_def, zfaFunGraph_def, smul_image]
  exact image_congr fun _ _ ↦ by rw [smul_pair, smul_inv_smul]

@[simp, grind =] theorem smul_zfaId (π : Equiv.Perm U) (A : ZFASet.{u} U) :
    π • zfaId A = zfaId (π • A) := by
  rw [zfaId_def, zfaId_def, smul_zfaFunGraph]
  exact zfaFunGraph_congr fun a _ ↦ smul_inv_smul π a

@[simp, grind =] theorem smul_zfaInv (π : Equiv.Perm U) (f : ZFASet.{u} U) :
    π • zfaInv f = zfaInv (π • f) :=
  ext_of_isSet ((isSet_zfaInv f).smul π) (isSet_zfaInv _) fun q ↦ by
    rw [mem_smul_iff, mem_zfaInv_iff, mem_zfaInv_iff]
    refine ⟨fun ⟨a, b, hq, hab⟩ ↦ ⟨π • a, π • b, by rw [← smul_pair, ← hq, smul_inv_smul],
        by rw [pair_mem_smul_iff, inv_smul_smul, inv_smul_smul]; exact hab⟩, ?_⟩
    rintro ⟨a, b, rfl, hab⟩
    exact ⟨π⁻¹ • a, π⁻¹ • b, by rw [smul_pair], pair_mem_smul_iff.mp hab⟩

@[simp, grind =] theorem smul_zfaComp (π : Equiv.Perm U) (g f : ZFASet.{u} U) :
    π • zfaComp g f = zfaComp (π • g) (π • f) :=
  ext_of_isSet ((isSet_zfaComp g f).smul π) (isSet_zfaComp _ _) fun q ↦ by
    rw [mem_smul_iff, mem_zfaComp_iff, mem_zfaComp_iff]
    refine ⟨fun ⟨a, b, c, hq, hab, hbc⟩ ↦ ⟨π • a, π • b, π • c,
        by rw [← smul_pair, ← hq, smul_inv_smul],
        by rw [pair_mem_smul_iff, inv_smul_smul, inv_smul_smul]; exact hab,
        by rw [pair_mem_smul_iff, inv_smul_smul, inv_smul_smul]; exact hbc⟩, ?_⟩
    rintro ⟨a, b, c, rfl, hab, hbc⟩
    exact ⟨π⁻¹ • a, π⁻¹ • b, π⁻¹ • c, by rw [smul_pair],
      pair_mem_smul_iff.mp hab, pair_mem_smul_iff.mp hbc⟩

end PermAction

end ZFASet

end PaperLib.SetTheory
