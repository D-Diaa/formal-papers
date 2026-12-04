module

public import PaperLib.GroupTheory.Semigroup.SingularSquare
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Basic.Finite.Sum

/-!
# Spanning-Tree Presentation of Free Idempotent-Generated Transformation Semigroups

This module formalizes the Gray–Ruškuc lexicographic spanning-tree presentation for maximal
subgroups of rank-$r$ idempotents in the free idempotent-generated semigroup of the opposite full
transformation monoid $((\mathrm{End}(\mathrm{Fin}\ n))^{\mathrm{op}})$, constructs the label
homomorphism into $S_r$, and proves that convex-kernel idempotents vanish in the presentation.

## Main declarations

- `Semigroup.TransRankIdem`, `Semigroup.TransRankIdem.kerSetoid`,
  `Semigroup.TransRankIdem.imgFinset`, `Semigroup.TransRankIdem.minFinset`,
  `Semigroup.mkTransIdem`, `Semigroup.transLabel`: rank-$r$ idempotent transformations on `Fin n`
  and their block-minimum-to-image label permutations in `Equiv.Perm (Fin r)`.
- `Semigroup.tlexPartIdem`, `Semigroup.tlexSubIdem`, `Semigroup.tlexEdges`,
  `Semigroup.TLexVertex`, `Semigroup.tlexGraph`, `Semigroup.tlexGraph_isTree`: the lexicographic
  spanning tree $T_{\mathrm{lex}}$ on $r$-partitions and $r$-subsets for $1 \le r \le n$.
- `Semigroup.tlexRels`, `Semigroup.TLexGroup`, `Semigroup.tlexOf`, `Semigroup.tlexToPerm`: the
  singular-square presentation $G(T_{\mathrm{lex}})$ and label homomorphism into $S_r$.
- `Semigroup.IsConvexKer`, `Semigroup.tlexOf_eq_one_of_isConvexKer`: order-convex kernel
  partitions and triviality of their generators in `TLexGroup`.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Rank-`r` Idempotent Transformations and Labels -/

section TransRankIdem

/-- Idempotent transformations of rank `r` in `(Function.End (Fin n))ᵐᵒᵖ`. -/
@[ext]
structure TransRankIdem (n r : ℕ) where
  /-- Underlying endomorphism in `(Function.End (Fin n))ᵐᵒᵖ`. -/
  val : (Function.End (Fin n))ᵐᵒᵖ
  /-- Idempotency of `val`. -/
  isIdempotent : IsIdempotentElem val
  /-- Rank constraint: the image of `val.unop` has cardinality `r`. -/
  card_img : (Finset.image val.unop Finset.univ).card = r

lemma TransRankIdem.val_inj {n r : ℕ} :
    Function.Injective (TransRankIdem.val : TransRankIdem n r → (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ _ h ↦ TransRankIdem.ext h

instance {n r : ℕ} : Finite (TransRankIdem n r) :=
  Finite.of_injective (fun (e : TransRankIdem n r) (x : Fin n) ↦ e.val.unop x)
    fun _ _ h ↦ TransRankIdem.ext (MulOpposite.unop_injective (funext (congrFun h)))

/-- Pointwise idempotency of `e.val.unop`. -/
@[simp, grind =]
theorem TransRankIdem.unop_unop {n r : ℕ} (e : TransRankIdem n r) (x : Fin n) :
    e.val.unop (e.val.unop x) = e.val.unop x :=
  congrFun (congrArg MulOpposite.unop e.isIdempotent.eq) x

/-- The kernel equivalence relation `Setoid.ker e.val.unop` of `e : TransRankIdem n r`. -/
def TransRankIdem.kerSetoid {n r : ℕ} (e : TransRankIdem n r) : Setoid (Fin n) :=
  Setoid.ker e.val.unop

lemma TransRankIdem.kerSetoid_def {n r : ℕ} (e : TransRankIdem n r) :
    e.kerSetoid = Setoid.ker e.val.unop := rfl

@[simp]
theorem TransRankIdem.kerSetoid_rel {n r : ℕ} (e : TransRankIdem n r) (x y : Fin n) :
    e.kerSetoid x y ↔ e.val.unop x = e.val.unop y := Iff.rfl

/-- The image finset of `e.val.unop`. -/
def TransRankIdem.imgFinset {n r : ℕ} (e : TransRankIdem n r) : Finset (Fin n) :=
  Finset.image e.val.unop Finset.univ

lemma TransRankIdem.imgFinset_def {n r : ℕ} (e : TransRankIdem n r) :
    e.imgFinset = Finset.image e.val.unop Finset.univ := rfl

@[simp, grind =]
theorem TransRankIdem.card_imgFinset {n r : ℕ} (e : TransRankIdem n r) :
    e.imgFinset.card = r := e.card_img

@[simp, grind =]
theorem TransRankIdem.mem_imgFinset_iff {n r : ℕ} (e : TransRankIdem n r) {x : Fin n} :
    x ∈ e.imgFinset ↔ e.val.unop x = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩⟩
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact e.unop_unop y

/-- The kernel block `{y | e.val.unop y = c}` of `c ∈ e.imgFinset`. -/
def TransRankIdem.block {n r : ℕ} (e : TransRankIdem n r) (c : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun y ↦ e.val.unop y = c) (fun _ ↦ inferInstance) Finset.univ

@[simp, grind =]
theorem TransRankIdem.mem_block_iff {n r : ℕ} (e : TransRankIdem n r) {c y : Fin n} :
    y ∈ e.block c ↔ e.val.unop y = c := by
  simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]

theorem TransRankIdem.block_nonempty {n r : ℕ} (e : TransRankIdem n r) {c : Fin n}
    (hc : c ∈ e.imgFinset) : (e.block c).Nonempty :=
  ⟨c, e.mem_block_iff.mpr (e.mem_imgFinset_iff.mp hc)⟩

/-- Minimum element of the kernel block containing `c ∈ e.imgFinset`. -/
def TransRankIdem.blockMin {n r : ℕ} (e : TransRankIdem n r) {c : Fin n}
    (hc : c ∈ e.imgFinset) : Fin n :=
  (e.block c).min' (e.block_nonempty hc)

theorem TransRankIdem.blockMin_mem_block {n r : ℕ} (e : TransRankIdem n r) {c : Fin n}
    (hc : c ∈ e.imgFinset) : e.blockMin hc ∈ e.block c :=
  Finset.min'_mem _ _

@[simp, grind =]
theorem TransRankIdem.unop_blockMin {n r : ℕ} (e : TransRankIdem n r) {c : Fin n}
    (hc : c ∈ e.imgFinset) : e.val.unop (e.blockMin hc) = c :=
  e.mem_block_iff.mp (e.blockMin_mem_block hc)

theorem TransRankIdem.blockMin_le_of_unop_eq {n r : ℕ} (e : TransRankIdem n r) {c y : Fin n}
    (hc : c ∈ e.imgFinset) (hy : e.val.unop y = c) : e.blockMin hc ≤ y :=
  Finset.min'_le _ _ (e.mem_block_iff.mpr hy)

/-- The set of minimum elements of all kernel blocks of `e : TransRankIdem n r`. -/
def TransRankIdem.minFinset {n r : ℕ} (e : TransRankIdem n r) : Finset (Fin n) :=
  e.imgFinset.attach.image fun c ↦ e.blockMin c.2

theorem TransRankIdem.mem_minFinset_iff {n r : ℕ} (e : TransRankIdem n r) {m : Fin n} :
    m ∈ e.minFinset ↔ ∀ y : Fin n, e.val.unop y = e.val.unop m → m ≤ y := by
  refine ⟨fun hm y hy ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hm
    rw [e.unop_blockMin hc] at hy
    exact e.blockMin_le_of_unop_eq hc hy
  · have hc : e.val.unop m ∈ e.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ m)
    refine Finset.mem_image.mpr ⟨⟨e.val.unop m, hc⟩, Finset.mem_attach _ _, ?_⟩
    exact le_antisymm (e.blockMin_le_of_unop_eq hc rfl)
      (hm (e.blockMin hc) (e.unop_blockMin hc))

@[simp, grind =]
theorem TransRankIdem.card_minFinset {n r : ℕ} (e : TransRankIdem n r) :
    e.minFinset.card = r := by
  rw [minFinset, Finset.card_image_of_injective _ fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ heq ↦ by
    have h := congrArg e.val.unop heq
    rw [e.unop_blockMin h₁, e.unop_blockMin h₂] at h
    exact Subtype.ext h]
  rw [Finset.card_attach, e.card_imgFinset]

theorem TransRankIdem.ext_ker_img {n r : ℕ} {e f : TransRankIdem n r}
    (hker : e.kerSetoid = f.kerSetoid) (himg : e.imgFinset = f.imgFinset) : e = f := by
  refine TransRankIdem.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))
  have hx_img : e.val.unop x ∈ f.imgFinset :=
    himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hrel : f.kerSetoid x (e.val.unop x) := by
    rw [← hker, TransRankIdem.kerSetoid_rel, e.unop_unop]
  exact (((f.kerSetoid_rel _ _).mp hrel).trans (f.mem_imgFinset_iff.mp hx_img)).symm

/-- Construct a `TransRankIdem n r` from a partition `V` and a cross-section `C` of size `r`. -/
noncomputable def mkTransIdem {n r : ℕ} (V : Setoid (Fin n)) (C : Finset (Fin n))
    (hC_card : C.card = r) (hCross : ∀ x : Fin n, ∃! c ∈ C, V x c) : TransRankIdem n r := by
  classical
  let f : Function.End (Fin n) := fun x ↦ Classical.choose (hCross x).exists
  have hf_mem : ∀ x, f x ∈ C := fun x ↦ (Classical.choose_spec (hCross x).exists).1
  have hf_rel : ∀ x, V x (f x) := fun x ↦ (Classical.choose_spec (hCross x).exists).2
  have hf_eq : ∀ {x c}, c ∈ C → V x c → f x = c := fun {x c} hc hrel ↦
    (hCross x).unique ⟨hf_mem x, hf_rel x⟩ ⟨hc, hrel⟩
  have hf_idem : IsIdempotentElem (MulOpposite.op f) := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change f (f x) = f x
    exact hf_eq (hf_mem x) (V.refl' _)
  have hf_img : Finset.image (MulOpposite.op f).unop Finset.univ = C := by
    ext c
    change c ∈ Finset.image f Finset.univ ↔ c ∈ C
    rw [Finset.mem_image]
    refine ⟨?_, fun hc ↦ ⟨c, Finset.mem_univ c, hf_eq hc (V.refl' c)⟩⟩
    rintro ⟨x, _, rfl⟩
    exact hf_mem x
  exact ⟨MulOpposite.op f, hf_idem, by rw [hf_img, hC_card]⟩

@[simp, grind =]
theorem mkTransIdem_kerSetoid {n r : ℕ} (V : Setoid (Fin n)) (C : Finset (Fin n))
    (hC_card : C.card = r) (hCross : ∀ x : Fin n, ∃! c ∈ C, V x c) :
    (mkTransIdem V C hC_card hCross).kerSetoid = V := by
  ext x y
  rw [TransRankIdem.kerSetoid_rel]
  dsimp only [mkTransIdem]
  classical
  obtain ⟨hx_mem, hx_rel⟩ := Classical.choose_spec (hCross x).exists
  obtain ⟨hy_mem, hy_rel⟩ := Classical.choose_spec (hCross y).exists
  change Classical.choose (hCross x).exists = Classical.choose (hCross y).exists ↔ V x y
  refine ⟨fun h ↦ V.trans' hx_rel (V.symm' (h ▸ hy_rel)),
    fun h ↦ (hCross x).unique ⟨hx_mem, hx_rel⟩ ⟨hy_mem, V.trans' h hy_rel⟩⟩

@[simp, grind =]
theorem mkTransIdem_imgFinset {n r : ℕ} (V : Setoid (Fin n)) (C : Finset (Fin n))
    (hC_card : C.card = r) (hCross : ∀ x : Fin n, ∃! c ∈ C, V x c) :
    (mkTransIdem V C hC_card hCross).imgFinset = C := by
  ext c
  rw [TransRankIdem.mem_imgFinset_iff]
  dsimp only [mkTransIdem]
  classical
  have hf_mem : Classical.choose (hCross c).exists ∈ C :=
    (Classical.choose_spec (hCross c).exists).1
  have hf_rel : V c (Classical.choose (hCross c).exists) :=
    (Classical.choose_spec (hCross c).exists).2
  change Classical.choose (hCross c).exists = c ↔ c ∈ C
  exact ⟨fun h ↦ h ▸ hf_mem,
    fun hc ↦ (hCross c).unique ⟨hf_mem, hf_rel⟩ ⟨hc, V.refl' c⟩⟩

/-- The permutation label $\lambda(e) \in S_r$ of `e : TransRankIdem n r`, sending the order-rank
of each kernel-block minimum in `e.minFinset` to the order-rank of its image in `e.imgFinset`. -/
noncomputable def transLabel {n r : ℕ} (e : TransRankIdem n r) : Equiv.Perm (Fin r) :=
  let φmin := e.minFinset.orderIsoOfFin e.card_minFinset
  let φimg := e.imgFinset.orderIsoOfFin e.card_imgFinset
  have hbij : Function.Bijective (fun k : Fin r ↦
      φimg.symm ⟨e.val.unop (φmin k).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) := by
    refine Finite.injective_iff_bijective.mp fun k₁ k₂ h ↦ ?_
    have h' := congrArg (fun x : Fin r ↦ (φimg x).1) h
    simp only [OrderIso.apply_symm_apply] at h'
    have hm₁ := e.mem_minFinset_iff.mp (φmin k₁).2
    have hm₂ := e.mem_minFinset_iff.mp (φmin k₂).2
    have hle₁ : (φmin k₁).1 ≤ (φmin k₂).1 := hm₁ _ h'.symm
    have hle₂ : (φmin k₂).1 ≤ (φmin k₁).1 := hm₂ _ h'
    exact φmin.injective (Subtype.ext (le_antisymm hle₁ hle₂))
  Equiv.ofBijective _ hbij

theorem transLabel_apply {n r : ℕ} (e : TransRankIdem n r) (k : Fin r) :
    (e.imgFinset.orderEmbOfFin e.card_imgFinset) (transLabel e k) =
      e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset k) := by
  dsimp only [transLabel, Equiv.ofBijective_apply, Finset.orderEmbOfFin,
    RelEmbedding.coe_trans, OrderEmbedding.coe_subtype, Function.comp_apply,
    OrderIso.coe_toOrderEmbedding]
  exact congrArg Subtype.val ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply _)

theorem transLabel_symm_apply {n r : ℕ} (e : TransRankIdem n r) (j : Fin r) :
    e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset ((transLabel e).symm j)) =
      e.imgFinset.orderEmbOfFin e.card_imgFinset j := by
  simpa only [Equiv.apply_symm_apply] using (transLabel_apply e ((transLabel e).symm j)).symm

end TransRankIdem

/-! ### 2. The Lexicographic Spanning Tree $T_{\mathrm{lex}}$ -/

section TLexTree

/-- Underlying map of the canonical $r$-partition idempotent `tlexPartIdem`. -/
noncomputable def tlexPartFun {n r : ℕ} (e : TransRankIdem n r) (x : Fin n) : Fin n :=
  e.blockMin (Finset.mem_image_of_mem _ (Finset.mem_univ x))

/-- The canonical $r$-partition idempotent $e_{V, C(V)}$ sending each element to the minimum of
its kernel block in `e.kerSetoid`. -/
noncomputable def tlexPartIdem {n r : ℕ} (e : TransRankIdem n r) : TransRankIdem n r :=
  have hf_ker : ∀ x y, e.kerSetoid x y → tlexPartFun e x = tlexPartFun e y := fun x y hxy ↦ by
    dsimp only [tlexPartFun]
    have hEq : e.val.unop x = e.val.unop y := hxy
    congr 1
  have hf_idem :
      IsIdempotentElem (@MulOpposite.op (Function.End (Fin n)) (tlexPartFun e)) := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change tlexPartFun e (tlexPartFun e x) = tlexPartFun e x
    apply hf_ker
    rw [TransRankIdem.kerSetoid_rel]
    exact e.unop_blockMin (Finset.mem_image_of_mem e.val.unop (Finset.mem_univ x))
  have hf_img : Finset.image (tlexPartFun e) Finset.univ = e.minFinset := by
    ext m
    rw [Finset.mem_image, e.mem_minFinset_iff]
    refine ⟨?_, fun hm ↦ ⟨m, Finset.mem_univ m, ?_⟩⟩
    · rintro ⟨x, _, rfl⟩ y hy
      have hy' : e.val.unop y = e.val.unop (tlexPartFun e x) := hy
      have hfx : e.val.unop (tlexPartFun e x) = e.val.unop x := e.unop_blockMin _
      rw [hfx] at hy'
      exact e.blockMin_le_of_unop_eq _ hy'
    · exact le_antisymm (e.blockMin_le_of_unop_eq _ rfl) (hm _ (e.unop_blockMin _))
  ⟨@MulOpposite.op (Function.End (Fin n)) (tlexPartFun e), hf_idem, by
    change (Finset.image (tlexPartFun e) Finset.univ).card = r
    rw [hf_img, e.card_minFinset]⟩

@[simp]
theorem tlexPartIdem_unop {n r : ℕ} (e : TransRankIdem n r) (x : Fin n) :
    (tlexPartIdem e).val.unop x = tlexPartFun e x := rfl

@[simp, grind =]
theorem tlexPartIdem_kerSetoid {n r : ℕ} (e : TransRankIdem n r) :
    (tlexPartIdem e).kerSetoid = e.kerSetoid := by
  ext x y
  rw [TransRankIdem.kerSetoid_rel, TransRankIdem.kerSetoid_rel,
    tlexPartIdem_unop, tlexPartIdem_unop]
  refine ⟨fun h ↦ ?_, fun h ↦ by dsimp only [tlexPartFun]; congr 1⟩
  have h1 := congrArg e.val.unop h
  have hx := e.unop_blockMin (Finset.mem_image_of_mem e.val.unop (Finset.mem_univ x))
  have hy := e.unop_blockMin (Finset.mem_image_of_mem e.val.unop (Finset.mem_univ y))
  exact hx.symm.trans (h1.trans hy)

@[simp, grind =]
theorem tlexPartIdem_imgFinset {n r : ℕ} (e : TransRankIdem n r) :
    (tlexPartIdem e).imgFinset = e.minFinset := by
  ext m
  rw [TransRankIdem.mem_imgFinset_iff, e.mem_minFinset_iff, tlexPartIdem_unop]
  dsimp only [tlexPartFun]
  refine ⟨fun hm y hy ↦ ?_, fun hm ↦ le_antisymm (e.blockMin_le_of_unop_eq _ rfl)
    (hm _ (e.unop_blockMin _))⟩
  have hbm := e.unop_blockMin (Finset.mem_image_of_mem e.val.unop (Finset.mem_univ m))
  rw [hm] at hbm
  rw [← hm]
  exact e.blockMin_le_of_unop_eq _ (hy.trans hbm.symm)

/-- Underlying map of the canonical $r$-subset idempotent `tlexSubIdem`. -/
def tlexSubFun {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) (x : Fin n) : Fin n :=
  if hx : (C.filter fun c ↦ x ≤ c).Nonempty
    then (C.filter fun c ↦ x ≤ c).min' hx
    else C.max' hC

lemma tlexSubFun_mem {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) (x : Fin n) :
    tlexSubFun C hC x ∈ C := by
  dsimp only [tlexSubFun]
  split_ifs with hx
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hx)).1
  · exact Finset.max'_mem _ hC

lemma tlexSubFun_of_mem {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) {c : Fin n}
    (hc : c ∈ C) : tlexSubFun C hC c = c := by
  have hx : (C.filter fun d ↦ c ≤ d).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hc, le_rfl⟩⟩
  dsimp only [tlexSubFun]
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc, le_rfl⟩))
    (Finset.mem_filter.mp (Finset.min'_mem _ hx)).2

/-- When `C` has an element `≥ x`, `tlexSubFun C hC x` equals the least such element. -/
lemma tlexSubFun_eq_min' {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) {x : Fin n}
    (hx : (C.filter fun c ↦ x ≤ c).Nonempty) :
    tlexSubFun C hC x = (C.filter fun c ↦ x ≤ c).min' hx := by
  dsimp only [tlexSubFun]
  rw [dite_eq_left_of_eq_true (eq_true hx)]

/-- The canonical $r$-subset idempotent $e_{V(C), C}$ defined for $C \subseteq \mathrm{Fin}\ n$
with $|C| = r$ and $0 < r$. -/
def tlexSubIdem {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r) (hr : 0 < r) :
    TransRankIdem n r :=
  ⟨MulOpposite.op (tlexSubFun C (Finset.card_pos.mp (hC ▸ hr)) : Function.End (Fin n)),
    MulOpposite.unop_injective (funext fun x ↦
      tlexSubFun_of_mem C _ (tlexSubFun_mem C _ x)),
    by
      have hf_img :
          Finset.image (tlexSubFun C (Finset.card_pos.mp (hC ▸ hr))) Finset.univ = C := by
        ext c
        rw [Finset.mem_image]
        refine ⟨?_, fun hc ↦ ⟨c, Finset.mem_univ c, tlexSubFun_of_mem C _ hc⟩⟩
        rintro ⟨x, _, rfl⟩
        exact tlexSubFun_mem C _ x
      change (Finset.image (tlexSubFun C (Finset.card_pos.mp (hC ▸ hr))) Finset.univ).card = r
      rw [hf_img, hC]⟩

@[simp]
theorem tlexSubIdem_unop {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r) (hr : 0 < r)
    (x : Fin n) :
    (tlexSubIdem C hC hr).val.unop x = tlexSubFun C (Finset.card_pos.mp (hC ▸ hr)) x := rfl

@[simp, grind =]
theorem tlexSubIdem_imgFinset {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r) (hr : 0 < r) :
    (tlexSubIdem C hC hr).imgFinset = C := by
  ext c
  rw [TransRankIdem.mem_imgFinset_iff, tlexSubIdem_unop]
  exact ⟨fun h ↦ h ▸ tlexSubFun_mem C _ c, fun hc ↦ tlexSubFun_of_mem C _ hc⟩

private lemma tlexSubIdem_blockMin_eq_zero {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r)
    (hr : 0 < r) (hc : C.min' (Finset.card_pos.mp (hC ▸ hr)) ∈ (tlexSubIdem C hC hr).imgFinset) :
    (tlexSubIdem C hC hr).blockMin hc =
      ⟨0, lt_of_le_of_lt (Nat.zero_le _) (C.min' (Finset.card_pos.mp (hC ▸ hr))).isLt⟩ := by
  set c₀ := C.min' (Finset.card_pos.mp (hC ▸ hr))
  have hne : C.Nonempty := Finset.card_pos.mp (hC ▸ hr)
  have h0_mem : (⟨0, lt_of_le_of_lt (Nat.zero_le _) c₀.isLt⟩ : Fin n) ∈
      (tlexSubIdem C hC hr).block c₀ := by
    rw [TransRankIdem.mem_block_iff, tlexSubIdem_unop]
    have hx : (C.filter fun d ↦
        (⟨0, lt_of_le_of_lt (Nat.zero_le _) c₀.isLt⟩ : Fin n) ≤ d).Nonempty :=
      ⟨c₀, Finset.mem_filter.mpr ⟨Finset.min'_mem _ hne,
        Fin.mk_le_mk.mpr (Nat.zero_le _)⟩⟩
    dsimp only [tlexSubFun]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.min'_mem _ hne, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩))
      (Finset.min'_le _ _ (Finset.mem_filter.mp (Finset.min'_mem _ hx)).1)
  exact Fin.ext (Nat.le_zero.mp (Fin.mk_le_mk.mp (Finset.min'_le _ _ h0_mem)))

private lemma tlexSubIdem_blockMin_of_gt {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r)
    (hr : 0 < r) {c : Fin n} (hc : c ∈ (tlexSubIdem C hC hr).imgFinset)
    (hlt : (C.filter fun d ↦ d < c).Nonempty) :
    (tlexSubIdem C hC hr).blockMin hc =
      ⟨((C.filter fun d ↦ d < c).max' hlt).val + 1,
        lt_of_le_of_lt (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2 c.isLt⟩ := by
  set p := (C.filter fun d ↦ d < c).max' hlt
  have hcC : c ∈ C := (tlexSubIdem_imgFinset C hC hr) ▸ hc
  have hp_mem : p ∈ C := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).1
  have hp_lt : p < c := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
  let m : Fin n := ⟨p.val + 1, lt_of_le_of_lt hp_lt c.isLt⟩
  have hm_le_c : m ≤ c := Fin.mk_le_mk.mpr hp_lt
  have hm_mem : m ∈ (tlexSubIdem C hC hr).block c := by
    rw [TransRankIdem.mem_block_iff, tlexSubIdem_unop]
    have hx : (C.filter fun d ↦ m ≤ d).Nonempty := ⟨c, Finset.mem_filter.mpr ⟨hcC, hm_le_c⟩⟩
    dsimp only [tlexSubFun]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hcC, hm_le_c⟩)) ?_
    obtain ⟨hdC, hmd⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hx)
    by_contra hlt_d
    have hd_lt : (C.filter fun d ↦ m ≤ d).min' hx < c := not_le.mp hlt_d
    have hle_p : (C.filter fun d ↦ m ≤ d).min' hx ≤ p :=
      Finset.le_max' (C.filter fun d ↦ d < c) _ (Finset.mem_filter.mpr ⟨hdC, hd_lt⟩)
    have : p.val + 1 ≤ p.val := Fin.mk_le_mk.mp (hmd.trans hle_p)
    omega
  refine le_antisymm (Finset.min'_le _ _ hm_mem) ?_
  by_contra hlt_m
  have hbm_lt : (tlexSubIdem C hC hr).blockMin hc < m := not_le.mp hlt_m
  have hbm_le_p : (tlexSubIdem C hC hr).blockMin hc ≤ p :=
    Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hbm_lt)
  have hval := (tlexSubIdem C hC hr).unop_blockMin hc
  rw [tlexSubIdem_unop] at hval
  have hx : (C.filter fun d ↦ (tlexSubIdem C hC hr).blockMin hc ≤ d).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hbm_le_p⟩⟩
  dsimp only [tlexSubFun] at hval
  rw [dite_eq_left_of_eq_true (eq_true hx)] at hval
  have hc_le_p : c ≤ p := hval ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hp_mem, hbm_le_p⟩)
  exact not_lt_of_ge hc_le_p hp_lt

private lemma tlexSubIdem_sum_minFinset_le {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r)
    (hr : 0 < r) :
    ∑ m ∈ (tlexSubIdem C hC hr).minFinset, m.val ≤ ∑ c ∈ C, c.val ∧
      (∑ m ∈ (tlexSubIdem C hC hr).minFinset, m.val = ∑ c ∈ C, c.val →
        C = Finset.univ.filter fun x : Fin n ↦ x.val < r) := by
  let e := tlexSubIdem C hC hr
  have hne : C.Nonempty := Finset.card_pos.mp (hC ▸ hr)
  have he_img : e.imgFinset = C := tlexSubIdem_imgFinset C hC hr
  let emb := C.orderEmbOfFin hC
  have hemb_img : ∀ k : Fin r, emb k ∈ e.imgFinset := fun k ↦
    he_img ▸ Finset.orderEmbOfFin_mem C hC k
  have hmin_sum : ∑ m ∈ e.minFinset, m.val = ∑ k : Fin r, (e.blockMin (hemb_img k)).val := by
    have hinj : ∀ a ∈ e.imgFinset.attach, ∀ b ∈ e.imgFinset.attach,
        e.blockMin a.2 = e.blockMin b.2 → a = b := by
      rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      have h := congrArg e.val.unop hab
      rw [e.unop_blockMin ha, e.unop_blockMin hb] at h
      exact Subtype.ext h
    rw [TransRankIdem.minFinset, Finset.sum_image hinj]
    exact (Finset.sum_bij' (fun k _ ↦ ⟨emb k, hemb_img k⟩)
      (fun c _ ↦ (C.orderIsoOfFin hC).symm ⟨c.1, he_img ▸ c.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by
        apply (C.orderIsoOfFin hC).injective
        apply Subtype.ext
        exact congrArg Subtype.val ((C.orderIsoOfFin hC).apply_symm_apply _))
      (fun c _ ↦ Subtype.ext (by
        dsimp only [emb, Finset.orderEmbOfFin]
        exact congrArg Subtype.val ((C.orderIsoOfFin hC).apply_symm_apply ⟨c.1, he_img ▸ c.2⟩)))
      (fun _ _ ↦ rfl)).symm
  have hC_sum : ∑ c ∈ C, c.val = ∑ k : Fin r, (emb k).val := by
    exact (Finset.sum_bij' (fun k _ ↦ emb k)
      (fun c hc ↦ (C.orderIsoOfFin hC).symm ⟨c, hc⟩)
      (fun k _ ↦ Finset.orderEmbOfFin_mem C hC k) (fun _ _ ↦ Finset.mem_univ _)
      (fun k _ ↦ by
        apply (C.orderIsoOfFin hC).injective
        apply Subtype.ext
        exact congrArg Subtype.val ((C.orderIsoOfFin hC).apply_symm_apply _))
      (fun c hc ↦ congrArg Subtype.val ((C.orderIsoOfFin hC).apply_symm_apply ⟨c, hc⟩))
      (fun _ _ ↦ rfl)).symm
  have hc0 : emb ⟨0, hr⟩ = C.min' hne := by
    refine le_antisymm ?_ (Finset.min'_le C _ (Finset.orderEmbOfFin_mem C hC _))
    set k := (C.orderIsoOfFin hC).symm ⟨C.min' hne, Finset.min'_mem C hne⟩
    have hk : emb k = C.min' hne :=
      congrArg Subtype.val ((C.orderIsoOfFin hC).apply_symm_apply _)
    exact hk ▸ emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  have hbm0 : (e.blockMin (hemb_img ⟨0, hr⟩)).val = 0 := by
    have hm_img : C.min' hne ∈ (tlexSubIdem C hC hr).imgFinset := by
      rw [tlexSubIdem_imgFinset]
      exact Finset.min'_mem C hne
    have h0' := tlexSubIdem_blockMin_eq_zero C hC hr hm_img
    have heq0 : e.blockMin (hemb_img ⟨0, hr⟩) = (tlexSubIdem C hC hr).blockMin hm_img := by
      congr 1
    rw [heq0, h0']
  have hbm_succ : ∀ (j : ℕ) (hj : j + 1 < r),
      (e.blockMin (hemb_img ⟨j + 1, hj⟩)).val = (emb ⟨j, Nat.lt_of_succ_lt hj⟩).val + 1 := by
    intro j hj
    have hgt : C.min' hne < emb ⟨j + 1, hj⟩ := by
      have h0 : emb ⟨0, hr⟩ < emb ⟨j + 1, hj⟩ :=
        emb.strictMono (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j))
      exact hc0 ▸ h0
    have hlt : (C.filter fun d ↦ d < emb ⟨j + 1, hj⟩).Nonempty :=
      ⟨C.min' hne, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, hgt⟩⟩
    have hbm := tlexSubIdem_blockMin_of_gt C hC hr (hemb_img ⟨j + 1, hj⟩) hlt
    have hp_eq : (C.filter fun d ↦ d < emb ⟨j + 1, hj⟩).max' hlt =
        emb ⟨j, Nat.lt_of_succ_lt hj⟩ := by
      refine le_antisymm
        (Finset.max'_le (C.filter fun d ↦ d < emb ⟨j + 1, hj⟩) hlt
          (emb ⟨j, Nat.lt_of_succ_lt hj⟩) fun d hd ↦ ?_)
        (Finset.le_max' (C.filter fun d ↦ d < emb ⟨j + 1, hj⟩) (emb ⟨j, Nat.lt_of_succ_lt hj⟩)
          (Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem C hC _,
            emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))⟩))
      obtain ⟨hdC, hdc⟩ := Finset.mem_filter.mp hd
      set m := (C.orderIsoOfFin hC).symm ⟨d, hdC⟩
      have hm_eq : emb m = d :=
        congrArg Subtype.val ((C.orderIsoOfFin hC).apply_symm_apply ⟨d, hdC⟩)
      have hm_lt : m < ⟨j + 1, hj⟩ := emb.strictMono.lt_iff_lt.mp (hm_eq.symm ▸ hdc)
      have hm_le : m ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hm_lt)
      exact hm_eq ▸ emb.monotone hm_le
    rw [hbm]
    exact congrArg (·.val + 1) hp_eq
  have hle_k : ∀ k : Fin r, (e.blockMin (hemb_img k)).val ≤ (emb k).val := by
    rintro ⟨k, hk⟩
    rcases k with _ | j
    · rw [hbm0]; exact Nat.zero_le _
    · rw [hbm_succ j hk]
      exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
  have hle : ∑ m ∈ e.minFinset, m.val ≤ ∑ c ∈ C, c.val := by
    rw [hmin_sum, hC_sum]
    exact Finset.sum_le_sum fun k _ ↦ hle_k k
  refine ⟨hle, fun heq ↦ ?_⟩
  rw [hmin_sum, hC_sum] at heq
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle_k k)).mp heq
  have hemb_val : ∀ k : ℕ, (hk : k < r) → (emb ⟨k, hk⟩).val = k := by
    intro k
    induction k with
    | zero => intro hk; have h0 := hpt ⟨0, hk⟩ (Finset.mem_univ _); rw [hbm0] at h0; exact h0.symm
    | succ j ih =>
      intro hk
      have hs := hpt ⟨j + 1, hk⟩ (Finset.mem_univ _)
      rw [hbm_succ j hk, ih (Nat.lt_of_succ_lt hk)] at hs
      exact hs.symm
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · set k := (C.orderIsoOfFin hC).symm ⟨x, hx⟩
    have hk_eq : (emb k).val = x.val :=
      congrArg (fun y : C ↦ y.1.val) ((C.orderIsoOfFin hC).apply_symm_apply ⟨x, hx⟩)
    rw [← hk_eq, hemb_val k.1 k.2]
    exact k.2
  · have hmem := Finset.orderEmbOfFin_mem C hC ⟨x.1, hx⟩
    rwa [show emb ⟨x.1, hx⟩ = x from Fin.ext (hemb_val x.1 hx)] at hmem

/-- Predicate that `e : TransRankIdem n r` belongs to the lexicographic spanning tree
$T_{\mathrm{lex}}(n, r)$: either `e = tlexPartIdem e` or `e = tlexSubIdem e.imgFinset ...`. -/
def memTLexEdges {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r) : Prop :=
  e = tlexPartIdem e ∨ e = tlexSubIdem e.imgFinset e.card_imgFinset hr

lemma memTLexEdges_def {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r) :
    memTLexEdges hr e = (e = tlexPartIdem e ∨ e = tlexSubIdem e.imgFinset e.card_imgFinset hr) :=
  rfl

/-- The set of edges of $T_{\mathrm{lex}}(n, r)$ inside `TransRankIdem n r`. -/
def tlexEdges (n r : ℕ) (hr : 0 < r) : Set (TransRankIdem n r) :=
  {e | memTLexEdges hr e}

theorem mem_tlexEdges_iff {n r : ℕ} (hr : 0 < r) {e : TransRankIdem n r} :
    e ∈ tlexEdges n r hr ↔
      e = tlexPartIdem e ∨ e = tlexSubIdem e.imgFinset e.card_imgFinset hr := Iff.rfl

/-- An $r$-partition of `Fin n`, represented as the kernel setoid of a `TransRankIdem n r`. -/
def RankPart (n r : ℕ) : Type := Set.range (TransRankIdem.kerSetoid (n := n) (r := r))

/-- An $r$-subset of `Fin n`. -/
def RankSub (n r : ℕ) : Type := {C : Finset (Fin n) // C.card = r}

instance (n r : ℕ) : Finite (RankPart n r) := by
  dsimp [RankPart]
  exact Set.finite_range _

instance (n r : ℕ) : Finite (RankSub n r) := by
  dsimp [RankSub]
  exact Subtype.finite

/-- Vertex type `RankPart n r ⊕ RankSub n r` of the Graham–Houghton graph of rank-`r`
transformations on `Fin n`. -/
abbrev TLexVertex (n r : ℕ) : Type := RankPart n r ⊕ RankSub n r

/-- Adjacency in the $T_{\mathrm{lex}}$ spanning subgraph on `TLexVertex n r`: `u` and `v` are
connected by an edge in `tlexEdges n r hr`. -/
def tlexGraph (n r : ℕ) (hr : 0 < r) : SimpleGraph (TLexVertex n r) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inr c =>
      ∃ e ∈ tlexEdges n r hr, e.kerSetoid = p.1 ∧ e.imgFinset = c.1
    | Sum.inr c, Sum.inl p =>
      ∃ e ∈ tlexEdges n r hr, e.kerSetoid = p.1 ∧ e.imgFinset = c.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private lemma tlexPartIdem_tlexPartIdem {n r : ℕ} (e : TransRankIdem n r) :
    tlexPartIdem (tlexPartIdem e) = tlexPartIdem e := by
  apply TransRankIdem.ext_ker_img
  · rw [tlexPartIdem_kerSetoid]
  · rw [tlexPartIdem_imgFinset, tlexPartIdem_imgFinset]
    ext m
    rw [TransRankIdem.mem_minFinset_iff, TransRankIdem.mem_minFinset_iff]
    refine ⟨fun h y hy ↦ h y ?_, fun h y hy ↦ h y ?_⟩
    · exact ((tlexPartIdem e).kerSetoid_rel y m).mp
        ((tlexPartIdem_kerSetoid e ▸ (e.kerSetoid_rel y m).mpr hy))
    · exact ((e.kerSetoid_rel y m).mp
        ((tlexPartIdem_kerSetoid e ▸ ((tlexPartIdem e).kerSetoid_rel y m).mpr hy)))

private lemma tlexSubIdem_sum_strict {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r)
    (hr : 0 < r) (hne : C ≠ Finset.univ.filter fun x : Fin n ↦ x.val < r) :
    ∑ m ∈ (tlexSubIdem C hC hr).minFinset, m.val < ∑ c ∈ C, c.val := by
  obtain ⟨hle, heq⟩ := tlexSubIdem_sum_minFinset_le C hC hr
  exact lt_of_le_of_ne hle fun h ↦ hne (heq h)

/-- **`pr:treeTn` Part 1**: For $1 \le r \le n$, the lexicographic subgraph `tlexGraph n r hr` on
$r$-partitions and $r$-subsets is a tree (`SimpleGraph.IsTree`). -/
theorem tlexGraph_isTree {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    (tlexGraph n r hr).IsTree := by
  classical
  let C₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val < r
  have hC₀ : C₀.card = r := by
    let φ : Fin r ↪ Fin n := ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt hrn⟩,
      fun a b h ↦ Fin.ext (by simpa only [Fin.ext_iff] using congrArg Fin.val h)⟩
    have hmap : Finset.univ.map φ = C₀ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, C₀, Finset.mem_filter,
        Fin.ext_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rw [← hmap, Finset.card_map, Finset.card_fin]
  let e₀ := tlexSubIdem C₀ hC₀ hr
  let c₀ : RankSub n r := ⟨C₀, hC₀⟩
  let v₀ : TLexVertex n r := Sum.inr c₀
  have hsub_reach : ∀ c : RankSub n r, (tlexGraph n r hr).Reachable (Sum.inr c) v₀ := by
    intro ⟨C, hC⟩
    induction hsum : ∑ c ∈ C, c.val using Nat.strong_induction_on generalizing C with
    | ind s ih =>
      by_cases hC0 : C = C₀
      · subst hC0; exact SimpleGraph.Reachable.refl _
      · let e := tlexSubIdem C hC hr
        let p : RankPart n r := ⟨e.kerSetoid, ⟨e, rfl⟩⟩
        let e' := tlexPartIdem e
        let c' : RankSub n r := ⟨e'.imgFinset, e'.card_imgFinset⟩
        have he_mem : e ∈ tlexEdges n r hr := Or.inr (by simp [e, tlexSubIdem_imgFinset])
        have he'_mem : e' ∈ tlexEdges n r hr := Or.inl (tlexPartIdem_tlexPartIdem e).symm
        have hadj₁ : (tlexGraph n r hr).Adj (Sum.inr ⟨C, hC⟩) (Sum.inl p) :=
          ⟨e, he_mem, rfl, tlexSubIdem_imgFinset C hC hr⟩
        have hadj₂ : (tlexGraph n r hr).Adj (Sum.inl p) (Sum.inr c') :=
          ⟨e', he'_mem, tlexPartIdem_kerSetoid e, rfl⟩
        have hlt : ∑ m ∈ c'.1, m.val < s := by
          rw [← hsum]
          simpa only [c', e', tlexPartIdem_imgFinset] using tlexSubIdem_sum_strict C hC hr hC0
        exact hadj₁.reachable.trans (hadj₂.reachable.trans (ih _ hlt c'.1 c'.2 rfl))
  have hpart_reach : ∀ p : RankPart n r, (tlexGraph n r hr).Reachable (Sum.inl p) v₀ := by
    rintro ⟨V, e, rfl⟩
    let e' := tlexPartIdem e
    let c' : RankSub n r := ⟨e'.imgFinset, e'.card_imgFinset⟩
    have he'_mem : e' ∈ tlexEdges n r hr := Or.inl (tlexPartIdem_tlexPartIdem e).symm
    have hadj : (tlexGraph n r hr).Adj (Sum.inl ⟨e.kerSetoid, ⟨e, rfl⟩⟩) (Sum.inr c') :=
      ⟨e', he'_mem, tlexPartIdem_kerSetoid e, rfl⟩
    exact hadj.reachable.trans (hsub_reach c')
  have hneV : Nonempty (TLexVertex n r) := ⟨v₀⟩
  have hconn : (tlexGraph n r hr).Connected :=
    ⟨fun u v ↦ by
      have hu : (tlexGraph n r hr).Reachable u v₀ := by
        cases u with | inl p => exact hpart_reach p | inr c => exact hsub_reach c
      have hv : (tlexGraph n r hr).Reachable v v₀ := by
        cases v with | inl p => exact hpart_reach p | inr c => exact hsub_reach c
      exact hu.trans hv.symm⟩
  have hcard : Nat.card (tlexGraph n r hr).edgeSet + 1 ≤ Nat.card (TLexVertex n r) := by
    let g₁ : RankPart n r → Sym2 (TLexVertex n r) := fun p ↦
      let e := tlexPartIdem (Classical.choose p.2)
      s(Sum.inl p, Sum.inr ⟨e.imgFinset, e.card_imgFinset⟩)
    let g₂ : RankSub n r → Sym2 (TLexVertex n r) := fun c ↦
      let e := tlexSubIdem c.1 c.2 hr
      s(Sum.inl ⟨e.kerSetoid, ⟨e, rfl⟩⟩, Sum.inr c)
    let p₀ : RankPart n r := ⟨e₀.kerSetoid, ⟨e₀, rfl⟩⟩
    have hchoose_part : ∀ (e : TransRankIdem n r) (p : RankPart n r),
        p.1 = e.kerSetoid → tlexPartIdem (Classical.choose p.2) = tlexPartIdem e := by
      intro e p hp
      have hker : (Classical.choose p.2).kerSetoid = e.kerSetoid :=
        (Classical.choose_spec p.2).trans hp
      apply TransRankIdem.ext_ker_img
      · rw [tlexPartIdem_kerSetoid, tlexPartIdem_kerSetoid, hker]
      · rw [tlexPartIdem_imgFinset, tlexPartIdem_imgFinset]
        ext m
        rw [TransRankIdem.mem_minFinset_iff, TransRankIdem.mem_minFinset_iff]
        refine ⟨fun h y hy ↦ h y ((Classical.choose p.2).kerSetoid_rel _ _ |>.mp
            (hker.symm ▸ (e.kerSetoid_rel y m).mpr hy)),
          fun h y hy ↦ h y ((e.kerSetoid_rel _ _).mp
            (hker ▸ ((Classical.choose p.2).kerSetoid_rel y m).mpr hy))⟩
    have he₀_part : tlexPartIdem e₀ = e₀ := by
      have hsub_C0 : ∀ x : Fin n,
          e₀.val.unop x = if hx : x.val < r then x else ⟨r - 1, by omega⟩ := by
        intro x
        dsimp only [e₀]
        rw [tlexSubIdem_unop]
        dsimp only [tlexSubFun]
        by_cases hx : x.val < r
        · have hne_x : (C₀.filter fun c ↦ x ≤ c).Nonempty :=
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, le_rfl⟩⟩
          rw [dite_eq_left_of_eq_true (eq_true hne_x), dite_eq_left_of_eq_true (eq_true hx)]
          exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, le_rfl⟩))
            (Finset.mem_filter.mp (Finset.min'_mem _ hne_x)).2
        · have hempty : ¬ (C₀.filter fun c ↦ x ≤ c).Nonempty := by
            rintro ⟨c, hc⟩
            have hc0 := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
            have hle := (Finset.mem_filter.mp hc).2
            have : x.val ≤ c.val := hle
            omega
          rw [dite_eq_right_of_eq_false (eq_false hempty), dite_eq_right_of_eq_false (eq_false hx)]
          refine le_antisymm ?_ (Finset.le_max' C₀ ⟨r - 1, by omega⟩ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.sub_lt hr Nat.one_pos⟩))
          have hmax := Finset.mem_filter.mp (Finset.max'_mem C₀ (Finset.card_pos.mp (hC₀ ▸ hr)))
          have hmax_lt : (C₀.max' (Finset.card_pos.mp (hC₀ ▸ hr))).val < r := hmax.2
          exact Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hmax_lt)
      apply TransRankIdem.ext_ker_img
      · rw [tlexPartIdem_kerSetoid]
      · rw [tlexPartIdem_imgFinset, tlexSubIdem_imgFinset]
        ext m
        rw [e₀.mem_minFinset_iff, Finset.mem_filter]
        refine ⟨fun hm ↦ ⟨Finset.mem_univ m, ?_⟩, fun ⟨_, hm⟩ y hy ↦ ?_⟩
        · by_contra hge
          have hle := hm ⟨r - 1, by omega⟩ (by
            change e₀.val.unop ⟨r - 1, by omega⟩ = e₀.val.unop m
            rw [hsub_C0, hsub_C0, dite_eq_left_of_eq_true (eq_true (by
              change r - 1 < r; omega)),
              dite_eq_right_of_eq_false (eq_false hge)])
          have : m.val ≤ r - 1 := hle
          omega
        · have hy' : e₀.val.unop y = e₀.val.unop m := hy
          rw [hsub_C0, hsub_C0, dite_eq_left_of_eq_true (eq_true hm)] at hy'
          split_ifs at hy' with hy_lt
          · exact le_of_eq (Fin.ext (congrArg Fin.val hy').symm)
          · have hmy : m.val = r - 1 := by simpa [Fin.ext_iff] using hy'.symm
            have : m.val ≤ y.val := by omega
            exact this
    have h_edge_sub : (tlexGraph n r hr).edgeSet ⊆
        (Set.range (fun p : {p : RankPart n r // p ≠ p₀} ↦ g₁ p.1)) ∪ Set.range g₂ := by
      have h_handle : ∀ (e : TransRankIdem n r) (p : RankPart n r) (c : RankSub n r),
          e ∈ tlexEdges n r hr → e.kerSetoid = p.1 → e.imgFinset = c.1 →
          s(Sum.inl p, Sum.inr c) ∈
            (Set.range (fun p : {p : RankPart n r // p ≠ p₀} ↦ g₁ p.1)) ∪ Set.range g₂ := by
        intro e p c he hp hc
        rcases he with he_part | he_sub
        · by_cases hpp : p = p₀
          · refine Or.inr ⟨c₀, ?_⟩
            have hc_eq : c = c₀ := Subtype.ext (by
              rw [← hc, he_part, tlexPartIdem_imgFinset]
              have hpart := hchoose_part e p hp.symm
              have hp0 := hchoose_part e₀ p₀ rfl
              rw [hpp] at hpart
              have : tlexPartIdem e = tlexPartIdem e₀ := hpart.symm.trans hp0
              rw [← tlexPartIdem_imgFinset e, this, he₀_part, tlexSubIdem_imgFinset])
            subst hpp hc_eq
            rfl
          · refine Or.inl ⟨⟨p, hpp⟩, ?_⟩
            have hcp := hchoose_part e p hp.symm
            rw [← he_part] at hcp
            have hc_eq : c = ⟨e.imgFinset, e.card_imgFinset⟩ := Subtype.ext hc.symm
            subst hc_eq
            simp only [g₁, hcp]
        · refine Or.inr ⟨c, ?_⟩
          have he_eq : tlexSubIdem c.1 c.2 hr = e := by
            have h1 : tlexSubIdem e.imgFinset e.card_imgFinset hr = e := he_sub.symm
            cases c; simp only at hc; subst hc; exact h1
          have hp_eq : p = ⟨e.kerSetoid, ⟨e, rfl⟩⟩ := Subtype.ext hp.symm
          subst hp_eq
          simp only [g₂, he_eq]
      rintro ⟨u, v⟩ huv
      rcases u with p | c <;> rcases v with p' | c'
      · exact False.elim huv
      · obtain ⟨e, he, hp, hc⟩ := huv
        exact h_handle e p c' he hp hc
      · obtain ⟨e, he, hp, hc⟩ := huv
        change Quot.mk (Sym2.Rel (TLexVertex n r)) (Sum.inr c, Sum.inl p') ∈ _
        rw [show Quot.mk (Sym2.Rel (TLexVertex n r)) (Sum.inr c, Sum.inl p') =
            s(Sum.inl p', Sum.inr c) from Sym2.eq_swap]
        exact h_handle e p' c he hp hc
      · exact False.elim huv
    have hcard_le_sum : Nat.card (tlexGraph n r hr).edgeSet ≤
        Nat.card {p : RankPart n r // p ≠ p₀} + Nat.card (RankSub n r) := by
      let s₁ : Set (Sym2 (TLexVertex n r)) :=
        Set.range (fun p : {p : RankPart n r // p ≠ p₀} ↦ g₁ p.1)
      let s₂ : Set (Sym2 (TLexVertex n r)) := Set.range g₂
      have := Fintype.ofFinite s₁; have := Fintype.ofFinite s₂
      have := Fintype.ofFinite ↑(s₁ ∪ s₂)
      have := Fintype.ofFinite {p : RankPart n r // p ≠ p₀}; have := Fintype.ofFinite (RankSub n r)
      have hcard_u : Nat.card ↑(s₁ ∪ s₂) ≤ Nat.card s₁ + Nat.card s₂ := by
        simp only [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_union]
        exact Finset.card_union_le _ _
      exact (Nat.card_mono (Set.toFinite _) h_edge_sub).trans (hcard_u.trans (Nat.add_le_add
        (by simp only [Nat.card_eq_fintype_card, s₁]; exact Fintype.card_range_le _)
        (by simp only [Nat.card_eq_fintype_card, s₂]; exact Fintype.card_range_le _)))
    have hp_card : Nat.card {p : RankPart n r // p ≠ p₀} + 1 = Nat.card (RankPart n r) := by
      have := Fintype.ofFinite (RankPart n r)
      have hpos : 0 < Fintype.card (RankPart n r) := Fintype.card_pos_iff.mpr ⟨p₀⟩
      have h1 : Fintype.card {x : RankPart n r // x = p₀} = 1 := Fintype.card_unique
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; omega
    have hvert_card : Nat.card (TLexVertex n r) =
        Nat.card (RankPart n r) + Nat.card (RankSub n r) := by
      have := Fintype.ofFinite (RankPart n r); have := Fintype.ofFinite (RankSub n r)
      simp only [Nat.card_eq_fintype_card, TLexVertex, Fintype.card_sum]
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn,
    le_antisymm hcard hconn.card_vert_le_card_edgeSet_add_one⟩

end TLexTree

/-! ### 3. The Singular-Square Presentation `TLexGroup` and Label Homomorphism `tlexToPerm` -/

section Presentation

/-- Predicate characterizing the defining relations of `TLexGroup n r hr` in
`FreeGroup (TransRankIdem n r)`: either a tree edge generator `e ∈ tlexEdges n r hr` or a
singular-square relation `(of e)⁻¹ * of f * ((of g)⁻¹ * of h)⁻¹`. -/
def memTLexRels (n r : ℕ) (hr : 0 < r) (w : FreeGroup (TransRankIdem n r)) : Prop :=
  (∃ e ∈ tlexEdges n r hr, w = FreeGroup.of e) ∨
    (∃ e f g h : TransRankIdem n r, IsSingularSquare e.val f.val g.val h.val ∧
      w = (FreeGroup.of e)⁻¹ * FreeGroup.of f * ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹)

/-- The defining relation set of $G(T_{\mathrm{lex}}(n, r))$. -/
def tlexRels (n r : ℕ) (hr : 0 < r) : Set (FreeGroup (TransRankIdem n r)) :=
  {w | memTLexRels n r hr w}

theorem mem_tlexRels_iff {n r : ℕ} {hr : 0 < r} {w : FreeGroup (TransRankIdem n r)} :
    w ∈ tlexRels n r hr ↔
      (∃ e ∈ tlexEdges n r hr, w = FreeGroup.of e) ∨
        (∃ e f g h : TransRankIdem n r, IsSingularSquare e.val f.val g.val h.val ∧
          w = (FreeGroup.of e)⁻¹ * FreeGroup.of f * ((FreeGroup.of g)⁻¹ * FreeGroup.of h)⁻¹) :=
  Iff.rfl

/-- The maximal subgroup presentation $G(T_{\mathrm{lex}}(n, r))$ of rank-$r$ idempotent
transformations on `Fin n`. -/
def TLexGroup (n r : ℕ) (hr : 0 < r) : Type :=
  PresentedGroup (tlexRels n r hr)
  deriving Group

/-- Canonical generator $a_e \in G(T_{\mathrm{lex}}(n, r))$ attached to `e : TransRankIdem n r`. -/
def tlexOf {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r) : TLexGroup n r hr :=
  PresentedGroup.of e

theorem tlexOf_eq_one_of_mem_tlexEdges {n r : ℕ} {hr : 0 < r} {e : TransRankIdem n r}
    (he : e ∈ tlexEdges n r hr) : tlexOf hr e = 1 :=
  PresentedGroup.one_of_mem (Or.inl ⟨e, he, rfl⟩)

theorem tlexOf_tlexPartIdem {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r) :
    tlexOf hr (tlexPartIdem e) = 1 :=
  tlexOf_eq_one_of_mem_tlexEdges (Or.inl (tlexPartIdem_tlexPartIdem e).symm)

theorem tlexOf_tlexSubIdem {n r : ℕ} (hr : 0 < r) (C : Finset (Fin n)) (hC : C.card = r) :
    tlexOf hr (tlexSubIdem C hC hr) = 1 :=
  tlexOf_eq_one_of_mem_tlexEdges (Or.inr (by simp [tlexSubIdem_imgFinset]))

theorem tlexOf_inv_mul_eq_of_isSingularSquare {n r : ℕ} (hr : 0 < r)
    {e f g h : TransRankIdem n r} (hsq : IsSingularSquare e.val f.val g.val h.val) :
    (tlexOf hr e)⁻¹ * tlexOf hr f = (tlexOf hr g)⁻¹ * tlexOf hr h :=
  eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (Or.inr ⟨e, f, g, h, hsq, rfl⟩))

theorem tlexOf_eq_of_isSingularSquare {n r : ℕ} (hr : 0 < r)
    {e f g h : TransRankIdem n r} (hsq : IsSingularSquare e.val f.val g.val h.val)
    (hg : tlexOf hr g = 1) (hh : tlexOf hr h = 1) : tlexOf hr e = tlexOf hr f := by
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  rw [hg, hh, inv_one, one_mul] at hrel
  exact eq_of_inv_mul_eq_one hrel

private lemma orderEmbOfFin_congr {n r : ℕ} {s t : Finset (Fin n)} (hst : s = t)
    (hs : s.card = r) (ht : t.card = r) (i : Fin r) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst hst; rfl

theorem transLabel_tlexPartIdem {n r : ℕ} (e : TransRankIdem n r) :
    transLabel (tlexPartIdem e) = 1 := by
  refine Equiv.Perm.ext fun k ↦ ?_
  apply ((tlexPartIdem e).imgFinset.orderEmbOfFin (tlexPartIdem e).card_imgFinset).injective
  rw [transLabel_apply, Equiv.Perm.one_apply]
  have himg : (tlexPartIdem e).imgFinset = (tlexPartIdem e).minFinset := by
    rw [tlexPartIdem_imgFinset]
    ext m
    rw [TransRankIdem.mem_minFinset_iff, TransRankIdem.mem_minFinset_iff]
    have hker : ∀ x y, (tlexPartIdem e).val.unop x = (tlexPartIdem e).val.unop y ↔
        e.val.unop x = e.val.unop y := fun x y ↦ by
      simpa only [TransRankIdem.kerSetoid_rel] using
        Setoid.ext_iff.mp (tlexPartIdem_kerSetoid e) x y
    exact ⟨fun hm y hy ↦ hm y ((hker y m).mp hy), fun hm y hy ↦ hm y ((hker y m).mpr hy)⟩
  have hmem : ((tlexPartIdem e).minFinset.orderEmbOfFin
      (tlexPartIdem e).card_minFinset k) ∈ (tlexPartIdem e).imgFinset := by
    rw [himg]
    exact Finset.orderEmbOfFin_mem _ _ k
  rw [(tlexPartIdem e).mem_imgFinset_iff.mp hmem]
  exact (orderEmbOfFin_congr himg (tlexPartIdem e).card_imgFinset
    (tlexPartIdem e).card_minFinset k).symm

private lemma tlexSubFun_mono {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) :
    Monotone (tlexSubFun C hC) := by
  intro x y hxy
  dsimp only [tlexSubFun]
  split_ifs with hx hy
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hy)).1,
        hxy.trans (Finset.mem_filter.mp (Finset.min'_mem _ hy)).2⟩)
  · exact Finset.le_max' _ _ (Finset.mem_filter.mp (Finset.min'_mem _ hx)).1
  · exfalso
    obtain ⟨c, hc⟩ := ‹(C.filter fun c ↦ y ≤ c).Nonempty›
    exact hx ⟨c, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hc).1, hxy.trans (Finset.mem_filter.mp hc).2⟩⟩
  · exact le_rfl

theorem transLabel_tlexSubIdem {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r) (hr : 0 < r) :
    transLabel (tlexSubIdem C hC hr) = 1 := by
  let e := tlexSubIdem C hC hr
  have hmono : StrictMono (fun k : Fin r ↦
      e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset k)) := by
    intro a b hab
    have hlt := (e.minFinset.orderEmbOfFin e.card_minFinset).strictMono hab
    have hle := tlexSubFun_mono C (Finset.card_pos.mp (hC ▸ hr)) (le_of_lt hlt)
    refine lt_of_le_of_ne hle fun heq ↦ ne_of_lt hab ?_
    have ha := (e.imgFinset.orderEmbOfFin e.card_imgFinset).injective
      ((transLabel_apply e a).trans (heq.trans (transLabel_apply e b).symm))
    exact (transLabel e).injective ha
  have hidx : ∀ a b : Fin r, a < b → transLabel e a < transLabel e b := fun a b hab ↦ by
    have hlt : e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset a) <
        e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset b) := hmono hab
    rw [← transLabel_apply e a, ← transLabel_apply e b] at hlt
    exact (e.imgFinset.orderEmbOfFin e.card_imgFinset).strictMono.lt_iff_lt.mp hlt
  have hle_id : ∀ k : Fin r, k.1 ≤ (transLabel e k).1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj := ih (Nat.lt_of_succ_lt hk)
      have hlt := hidx ⟨j, Nat.lt_of_succ_lt hk⟩ ⟨j + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hj hlt)
  have hsum : ∑ k : Fin r, (transLabel e k).1 = ∑ k : Fin r, k.1 := by
    refine Finset.sum_bij' (fun k _ ↦ transLabel e k) (fun k _ ↦ (transLabel e).symm k)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ (transLabel e).symm_apply_apply _)
      (fun _ _ ↦ (transLabel e).apply_symm_apply _) (fun _ _ ↦ rfl)
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle_id k)).mp hsum.symm
  exact Equiv.Perm.ext fun k ↦ Fin.ext (hpt k (Finset.mem_univ k)).symm

private lemma imgFinset_eq_of_greenL {n r : ℕ} {e g : TransRankIdem n r}
    (hL : GreenL e.val g.val) : e.imgFinset = g.imgFinset := by
  have hrange := endOp_greenL_iff_range_eq.mp hL
  ext x
  rw [TransRankIdem.imgFinset_def, TransRankIdem.imgFinset_def]
  change x ∈ Finset.image (fun y ↦ e.val.unop y) Finset.univ ↔
    x ∈ Finset.image (fun y ↦ g.val.unop y) Finset.univ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact Set.ext_iff.mp hrange x

/-- `GreenR`-equivalent rank-`r` idempotents share the same set of kernel-block minima. -/
theorem minFinset_eq_of_greenR {n r : ℕ} {e f : TransRankIdem n r}
    (hR : GreenR e.val f.val) : e.minFinset = f.minFinset := by
  have hker : ∀ x y, e.val.unop x = e.val.unop y ↔ f.val.unop x = f.val.unop y :=
    fun x y ↦ Setoid.ext_iff.mp (endOp_greenR_iff_ker_eq.mp hR) x y
  ext m
  rw [e.mem_minFinset_iff, f.mem_minFinset_iff]
  exact ⟨fun hm y hy ↦ hm y ((hker y m).mpr hy), fun hm y hy ↦ hm y ((hker y m).mp hy)⟩

private lemma transLabel_lr_eq {n r : ℕ} {e f g h : TransRankIdem n r}
    (hsq : IsLRSingularSquare e.val f.val g.val h.val) :
    transLabel e * (transLabel f)⁻¹ = transLabel g * (transLabel h)⁻¹ := by
  obtain ⟨u, hsq_id, _, hue, hug, heu, hgu⟩ := hsq
  have hImgEG := imgFinset_eq_of_greenL hsq_id.2.2.2.2.2.2.1
  have hImgFH := imgFinset_eq_of_greenL hsq_id.2.2.2.2.2.2.2
  have hMinEF := minFinset_eq_of_greenR hsq_id.2.2.2.2.1
  have hMinGH := minFinset_eq_of_greenR hsq_id.2.2.2.2.2.1
  have hFE_apply : ∀ j : Fin r,
      f.imgFinset.orderEmbOfFin f.card_imgFinset ((transLabel f * (transLabel e)⁻¹) j) =
        u.unop (e.imgFinset.orderEmbOfFin e.card_imgFinset j) := by
    intro j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, transLabel_apply,
      orderEmbOfFin_congr hMinEF.symm f.card_minFinset e.card_minFinset]
    have hfun : ∀ x, f.val.unop x = u.unop (e.val.unop x) :=
      fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) heu.symm
    rw [hfun, transLabel_symm_apply]
  have hHG_apply : ∀ j : Fin r,
      h.imgFinset.orderEmbOfFin h.card_imgFinset ((transLabel h * (transLabel g)⁻¹) j) =
        u.unop (g.imgFinset.orderEmbOfFin g.card_imgFinset j) := by
    intro j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, transLabel_apply,
      orderEmbOfFin_congr hMinGH.symm h.card_minFinset g.card_minFinset]
    have hfun : ∀ x, h.val.unop x = u.unop (g.val.unop x) :=
      fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hgu.symm
    rw [hfun, transLabel_symm_apply]
  have h_inv_eq : transLabel f * (transLabel e)⁻¹ = transLabel h * (transLabel g)⁻¹ := by
    refine Equiv.Perm.ext fun j ↦ ?_
    apply (f.imgFinset.orderEmbOfFin f.card_imgFinset).injective
    rw [hFE_apply, orderEmbOfFin_congr hImgFH f.card_imgFinset h.card_imgFinset,
      hHG_apply, orderEmbOfFin_congr hImgEG e.card_imgFinset g.card_imgFinset]
  calc transLabel e * (transLabel f)⁻¹ = (transLabel f * (transLabel e)⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv]
    _ = (transLabel h * (transLabel g)⁻¹)⁻¹ := congrArg Inv.inv h_inv_eq
    _ = transLabel g * (transLabel h)⁻¹ := by rw [mul_inv_rev, inv_inv]

private lemma transLabel_ud_eq {n r : ℕ} {e f g h : TransRankIdem n r}
    (hsq : IsUDSingularSquare e.val f.val g.val h.val) :
    transLabel e * (transLabel f)⁻¹ = transLabel g * (transLabel h)⁻¹ := by
  obtain ⟨u, hsq_id, _, _, _, hue, huf⟩ := hsq
  have hKerEF : e.kerSetoid = f.kerSetoid := endOp_greenR_iff_ker_eq.mp hsq_id.2.2.2.2.1
  have hMinEF := minFinset_eq_of_greenR hsq_id.2.2.2.2.1
  have hMinGH := minFinset_eq_of_greenR hsq_id.2.2.2.2.2.1
  have hImgEG := imgFinset_eq_of_greenL hsq_id.2.2.2.2.2.2.1
  have hImgFH := imgFinset_eq_of_greenL hsq_id.2.2.2.2.2.2.2
  have h_inv_eq : (transLabel e)⁻¹ * transLabel g = (transLabel f)⁻¹ * transLabel h := by
    refine Equiv.Perm.ext fun k ↦ ?_
    have hg_fun : ∀ x, g.val.unop x = e.val.unop (u.unop x) :=
      fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hue.symm
    have hh_fun : ∀ x, h.val.unop x = f.val.unop (u.unop x) :=
      fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) huf.symm
    have he1 : e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset
        (((transLabel e)⁻¹ * transLabel g) k)) =
        e.val.unop (u.unop (g.minFinset.orderEmbOfFin g.card_minFinset k)) := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, transLabel_symm_apply,
        orderEmbOfFin_congr hImgEG e.card_imgFinset g.card_imgFinset,
        transLabel_apply, hg_fun]
    have hf1 : f.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset
        (((transLabel f)⁻¹ * transLabel h) k)) =
        f.val.unop (u.unop (g.minFinset.orderEmbOfFin g.card_minFinset k)) := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        orderEmbOfFin_congr hMinEF e.card_minFinset f.card_minFinset,
        transLabel_symm_apply,
        orderEmbOfFin_congr hImgFH f.card_imgFinset h.card_imgFinset,
        transLabel_apply, hh_fun,
        orderEmbOfFin_congr hMinGH.symm h.card_minFinset g.card_minFinset]
    have he_rel : e.kerSetoid (e.minFinset.orderEmbOfFin e.card_minFinset
        (((transLabel f)⁻¹ * transLabel h) k))
        (u.unop (g.minFinset.orderEmbOfFin g.card_minFinset k)) :=
      (e.kerSetoid_rel _ _).mp (hKerEF ▸ (f.kerSetoid_rel _ _).mpr hf1)
    have hval_eq : e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset
        (((transLabel e)⁻¹ * transLabel g) k)) =
        e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset
        (((transLabel f)⁻¹ * transLabel h) k)) :=
      he1.trans he_rel.symm
    have hm₁ := e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem e.minFinset e.card_minFinset
      (((transLabel e)⁻¹ * transLabel g) k))
    have hm₂ := e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem e.minFinset e.card_minFinset
      (((transLabel f)⁻¹ * transLabel h) k))
    exact (e.minFinset.orderEmbOfFin e.card_minFinset).injective
      (le_antisymm (hm₁ _ hval_eq.symm) (hm₂ _ hval_eq))
  calc transLabel e * (transLabel f)⁻¹
      = transLabel g * ((transLabel e)⁻¹ * transLabel g)⁻¹ * (transLabel f)⁻¹ := by
        simp
    _ = transLabel g * ((transLabel f)⁻¹ * transLabel h)⁻¹ * (transLabel f)⁻¹ := by
        rw [h_inv_eq]
    _ = transLabel g * (transLabel h)⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_assoc (transLabel g),
          mul_assoc (transLabel h)⁻¹ (transLabel f) (transLabel f)⁻¹,
          mul_inv_cancel, mul_one]

theorem transLabel_mul_inv_eq_of_isSingularSquare {n r : ℕ} {e f g h : TransRankIdem n r}
    (hsq : IsSingularSquare e.val f.val g.val h.val) :
    transLabel e * (transLabel f)⁻¹ = transLabel g * (transLabel h)⁻¹ := by
  rcases hsq with hLR | hRL | hUD | hDU
  · exact transLabel_lr_eq hLR
  · have h1 := transLabel_lr_eq (isRLSingularSquare_iff.mp hRL)
    calc transLabel e * (transLabel f)⁻¹ = (transLabel f * (transLabel e)⁻¹)⁻¹ := by
          rw [mul_inv_rev, inv_inv]
      _ = (transLabel h * (transLabel g)⁻¹)⁻¹ := congrArg Inv.inv h1
      _ = transLabel g * (transLabel h)⁻¹ := by rw [mul_inv_rev, inv_inv]
  · exact transLabel_ud_eq hUD
  · exact (transLabel_ud_eq hDU).symm

/-- Canonical label homomorphism `tlexToPerm : TLexGroup n r hr →* Equiv.Perm (Fin r)` sending
`tlexOf hr e ↦ (transLabel e)⁻¹`. -/
noncomputable def tlexToPerm (n r : ℕ) (hr : 0 < r) : TLexGroup n r hr →* Equiv.Perm (Fin r) :=
  PresentedGroup.toGroup (f := fun e : TransRankIdem n r ↦ (transLabel e)⁻¹) fun w hw ↦ by
    rcases hw with ⟨e, he, rfl⟩ | ⟨e, f, g, h, hsq, rfl⟩
    · simp only [FreeGroup.lift_apply_of, inv_eq_one]
      rcases he with he_part | he_sub
      · rw [he_part]; exact transLabel_tlexPartIdem e
      · rw [he_sub]; exact transLabel_tlexSubIdem _ _ _
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, inv_inv]
      rw [transLabel_mul_inv_eq_of_isSingularSquare hsq, mul_inv_cancel]

@[simp]
theorem tlexToPerm_tlexOf {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r) :
    tlexToPerm n r hr (tlexOf hr e) = (transLabel e)⁻¹ :=
  PresentedGroup.toGroup.of _ (x := e)

end Presentation

/-! ### 4. Order-Convex Kernel Partitions -/

section ConvexKernel

/-- A kernel partition `V` (represented via `e : TransRankIdem n r`) is *convex* if every kernel
block is order-convex (`x ≤ y ≤ z` and `V x z` imply `V x y`). -/
def IsConvexKer {n r : ℕ} (e : TransRankIdem n r) : Prop :=
  ∀ x y z : Fin n, x ≤ y → y ≤ z → e.kerSetoid x z → e.kerSetoid x y

lemma isConvexKer_def {n r : ℕ} (e : TransRankIdem n r) :
    IsConvexKer e = (∀ x y z : Fin n, x ≤ y → y ≤ z → e.kerSetoid x z → e.kerSetoid x y) := rfl

/-- Every canonical subset idempotent `tlexSubIdem C hC hr` has an order-convex kernel. -/
theorem isConvexKer_tlexSubIdem {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r)
    (hr : 0 < r) : IsConvexKer (tlexSubIdem C hC hr) := by
  intro x y z hxy hyz hxz
  rw [TransRankIdem.kerSetoid_rel, tlexSubIdem_unop, tlexSubIdem_unop] at hxz ⊢
  have h1 := tlexSubFun_mono C (Finset.card_pos.mp (hC ▸ hr)) hxy
  have h2 := tlexSubFun_mono C (Finset.card_pos.mp (hC ▸ hr)) hyz
  exact le_antisymm h1 (hxz ▸ h2)

/-- Every rank-`r` idempotent with an order-convex kernel has trivial permutation label. -/
theorem transLabel_eq_one_of_isConvexKer {n r : ℕ} {e : TransRankIdem n r}
    (hconv : IsConvexKer e) : transLabel e = 1 := by
  have hmono : ∀ a b : Fin r, a < b →
      e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset a) <
        e.val.unop (e.minFinset.orderEmbOfFin e.card_minFinset b) := by
    intro a b hab
    set ma := e.minFinset.orderEmbOfFin e.card_minFinset a
    set mb := e.minFinset.orderEmbOfFin e.card_minFinset b
    have hlt_m : ma < mb := (e.minFinset.orderEmbOfFin e.card_minFinset).strictMono hab
    have ha_img : e.val.unop ma ∈ e.imgFinset :=
      Finset.mem_image_of_mem _ (Finset.mem_univ ma)
    have hb_img : e.val.unop mb ∈ e.imgFinset :=
      Finset.mem_image_of_mem _ (Finset.mem_univ mb)
    have hne : e.val.unop ma ≠ e.val.unop mb := fun h ↦ by
      have := (e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ b)) ma h
      exact absurd hlt_m (not_lt_of_ge this)
    have hma_le : ma ≤ e.val.unop ma :=
      (e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ a)) _ (e.unop_unop ma)
    have hmb_le : mb ≤ e.val.unop mb :=
      (e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ b)) _ (e.unop_unop mb)
    refine lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) hne
    have hle_chain : mb ≤ e.val.unop ma := le_trans hmb_le (le_of_lt hgt)
    have hrel := hconv ma mb (e.val.unop ma) (le_of_lt hlt_m) hle_chain
      ((e.kerSetoid_rel _ _).mpr (e.unop_unop ma).symm)
    exact hne hrel
  have hidx : ∀ a b : Fin r, a < b → transLabel e a < transLabel e b := fun a b hab ↦ by
    have h := hmono a b hab
    rw [← transLabel_apply e a, ← transLabel_apply e b] at h
    exact (e.imgFinset.orderEmbOfFin e.card_imgFinset).strictMono.lt_iff_lt.mp h
  have hle_id : ∀ k : Fin r, k.1 ≤ (transLabel e k).1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj := ih (Nat.lt_of_succ_lt hk)
      have hlt := hidx ⟨j, Nat.lt_of_succ_lt hk⟩ ⟨j + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hj hlt)
  have hsum : ∑ k : Fin r, (transLabel e k).1 = ∑ k : Fin r, k.1 := by
    refine Finset.sum_bij' (fun k _ ↦ transLabel e k) (fun k _ ↦ (transLabel e).symm k)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ (transLabel e).symm_apply_apply _)
      (fun _ _ ↦ (transLabel e).apply_symm_apply _) (fun _ _ ↦ rfl)
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hle_id k)).mp hsum.symm
  exact Equiv.Perm.ext fun k ↦ Fin.ext (hpt k (Finset.mem_univ k)).symm

private lemma rect_band_lr_singularSquare {n r : ℕ} {e f g h : TransRankIdem n r}
    (hRef : GreenR e.val f.val) (hRgh : GreenR g.val h.val)
    (hLeg : GreenL e.val g.val) (hLfh : GreenL f.val h.val)
    (hfg : f.val * g.val = e.val) (hgf : g.val * f.val = h.val) :
    IsSingularSquare e.val f.val g.val h.val := by
  classical
  have hfe : f.val * e.val = e.val := f.isIdempotent.mul_eq_right_of_greenRLE hRef.1
  have hef : e.val * f.val = f.val := e.isIdempotent.mul_eq_right_of_greenRLE hRef.2
  have heg : e.val * g.val = e.val := g.isIdempotent.mul_eq_left_of_greenLLE hLeg.1
  have hge : g.val * e.val = g.val := e.isIdempotent.mul_eq_left_of_greenLLE hLeg.2
  have hfg_pt : ∀ x, g.val.unop (f.val.unop x) = e.val.unop x :=
    fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hfg
  have hgf_pt : ∀ x, f.val.unop (g.val.unop x) = h.val.unop x :=
    fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hgf
  have hef_pt : ∀ x, f.val.unop (e.val.unop x) = f.val.unop x :=
    fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hef
  have hfe_pt : ∀ x, e.val.unop (f.val.unop x) = e.val.unop x :=
    fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hfe
  have heg_pt : ∀ x, g.val.unop (e.val.unop x) = e.val.unop x :=
    fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) heg
  have hge_pt : ∀ x, e.val.unop (g.val.unop x) = g.val.unop x :=
    fun x ↦ congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hge
  let u : Function.End (Fin n) := fun x ↦
    if g.val.unop x = e.val.unop x then f.val.unop x else x
  have hsq_id : IsIdempotentSquare e.val f.val g.val h.val :=
    ⟨e.isIdempotent, f.isIdempotent, g.isIdempotent, h.isIdempotent, hRef, hRgh, hLeg, hLfh⟩
  have hu_idem : IsIdempotentElem (MulOpposite.op u) := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (u x) = u x
    dsimp only [u]
    split_ifs with h1 h2
    · exact f.unop_unop x
    · exact absurd (by rw [hfg_pt, hfe_pt]) h2
    · rfl
  have hue : MulOpposite.op u * e.val = e.val := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change e.val.unop (u x) = e.val.unop x
    dsimp only [u]
    split_ifs <;> [exact hfe_pt x; rfl]
  have hug : MulOpposite.op u * g.val = g.val := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change g.val.unop (u x) = g.val.unop x
    dsimp only [u]
    split_ifs with h1
    · exact (hfg_pt x).trans h1.symm
    · rfl
  have heu : e.val * MulOpposite.op u = f.val := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (e.val.unop x) = f.val.unop x
    dsimp only [u]
    split_ifs with h1
    · exact hef_pt x
    · exact absurd (by rw [heg_pt, e.unop_unop]) h1
  have hgu : g.val * MulOpposite.op u = h.val := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (g.val.unop x) = h.val.unop x
    dsimp only [u]
    split_ifs with h1
    · exact hgf_pt x
    · exact absurd (by rw [g.unop_unop, hge_pt]) h1
  exact Or.inl ⟨MulOpposite.op u, hsq_id, hu_idem, hue, hug, heu, hgu⟩

/-- Two rank-`r` idempotents with equal kernels are `GreenR`-related. -/
theorem greenR_of_ker_eq {n r : ℕ} {e f : TransRankIdem n r}
    (hker : e.kerSetoid = f.kerSetoid) : GreenR e.val f.val :=
  endOp_greenR_iff_ker_eq.mpr hker

/-- Two rank-`r` idempotents with equal images are `GreenL`-related. -/
theorem greenL_of_img_eq {n r : ℕ} {e g : TransRankIdem n r}
    (himg : e.imgFinset = g.imgFinset) : GreenL e.val g.val := by
  refine endOp_greenL_iff_range_eq.mpr (Set.ext fun x ↦ ?_)
  have hx := Finset.ext_iff.mp himg x
  rw [TransRankIdem.imgFinset_def, TransRankIdem.imgFinset_def] at hx
  change x ∈ Finset.image (fun y ↦ e.val.unop y) Finset.univ ↔
    x ∈ Finset.image (fun y ↦ g.val.unop y) Finset.univ at hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
  exact hx

private lemma rect_band_prod_of_cross {n r : ℕ} {a b c : TransRankIdem n r}
    (φa : Fin r → a.imgFinset) (φb : Fin r → b.imgFinset)
    (ha_bij : Function.Bijective φa)
    (hab_rel : ∀ i, b.kerSetoid (φa i).1 (φb i).1)
    (hba_rel : ∀ i, a.kerSetoid (φb i).1 (φa i).1)
    (hc_ker : c.kerSetoid = a.kerSetoid)
    (hc_img : c.imgFinset = b.imgFinset) :
    a.val * b.val = c.val := by
  refine MulOpposite.unop_injective (funext fun x ↦ ?_)
  change b.val.unop (a.val.unop x) = c.val.unop x
  have hax : a.val.unop x ∈ a.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨i, hi⟩ := ha_bij.2 ⟨a.val.unop x, hax⟩
  have hax_eq : a.val.unop x = (φa i).1 := (congrArg Subtype.val hi).symm
  have hba : b.val.unop (a.val.unop x) = (φb i).1 := by
    rw [hax_eq, ((b.kerSetoid_rel _ _).mp (hab_rel i)), b.mem_imgFinset_iff.mp (φb i).2]
  have hcx_rel : c.kerSetoid x (φb i).1 := by
    rw [hc_ker]
    have hx_a : a.kerSetoid x (φa i).1 := by
      rw [TransRankIdem.kerSetoid_rel, ← hax_eq, a.unop_unop]
    exact a.kerSetoid.trans hx_a (a.kerSetoid.symm (hba_rel i))
  have hcx : c.val.unop x = (φb i).1 := by
    have h1 := (c.kerSetoid_rel _ _).mp hcx_rel
    have h2 : c.val.unop (φb i).1 = (φb i).1 := by
      rw [← c.mem_imgFinset_iff, hc_img]
      exact (φb i).2
    exact h1.trans h2
  exact hba.trans hcx.symm

private lemma isConvexKer_ext_min_img {n r : ℕ} {e g : TransRankIdem n r}
    (he : IsConvexKer e) (hg : IsConvexKer g)
    (hmin : e.minFinset = g.minFinset) (himg : e.imgFinset = g.imgFinset) : e = g := by
  refine TransRankIdem.ext_ker_img ?_ himg
  have hblock : ∀ a b : TransRankIdem n r, IsConvexKer a → IsConvexKer b →
      a.minFinset = b.minFinset → ∀ x, ∃ m ∈ a.minFinset, a.kerSetoid x m ∧ b.kerSetoid x m := by
    intro a b ha hb hab x
    set cx := a.val.unop x
    have hcx : cx ∈ a.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    set m := a.blockMin hcx
    have hm_min : m ∈ a.minFinset :=
      Finset.mem_image.mpr ⟨⟨cx, hcx⟩, Finset.mem_attach _ _, rfl⟩
    have hm_a : a.kerSetoid x m := (a.kerSetoid_rel _ _).mpr (a.unop_blockMin hcx).symm
    have hm_le_x : m ≤ x := (a.mem_minFinset_iff.mp hm_min) x ((a.kerSetoid_rel _ _).mp hm_a)
    have hmb_min : m ∈ b.minFinset := hab ▸ hm_min
    set cy := b.val.unop x
    have hcy : cy ∈ b.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    set m' := b.blockMin hcy
    have hm'_min : m' ∈ b.minFinset :=
      Finset.mem_image.mpr ⟨⟨cy, hcy⟩, Finset.mem_attach _ _, rfl⟩
    have hm'_b : b.kerSetoid x m' := (b.kerSetoid_rel _ _).mpr (b.unop_blockMin hcy).symm
    have hm'_le_x : m' ≤ x := (b.mem_minFinset_iff.mp hm'_min) x ((b.kerSetoid_rel _ _).mp hm'_b)
    have hmm' : m = m' := by
      rcases lt_trichotomy m m' with hlt | heq | hgt
      · exfalso
        have hm'_a_mem : m' ∈ a.minFinset := hab.symm ▸ hm'_min
        have hrel := ha m m' x (le_of_lt hlt) hm'_le_x hm_a.symm
        have hle := (a.mem_minFinset_iff.mp hm'_a_mem) m hrel
        exact absurd hlt (not_lt_of_ge hle)
      · exact heq
      · exfalso
        have hrel := hb m' m x (le_of_lt hgt) hm_le_x hm'_b.symm
        have hle := (b.mem_minFinset_iff.mp hmb_min) m' hrel
        exact absurd hgt (not_lt_of_ge hle)
    exact ⟨m, hm_min, hm_a, hmm' ▸ hm'_b⟩
  ext x y
  obtain ⟨mx, _, hxa, hxb⟩ := hblock e g he hg hmin x
  obtain ⟨my, _, hya, hyb⟩ := hblock e g he hg hmin y
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · have hmx_my : mx = my := by
      have h1 := (e.kerSetoid_rel _ _).mp (e.kerSetoid.trans (e.kerSetoid.symm hxa)
        (e.kerSetoid.trans hxy hya))
      exact le_antisymm
        ((e.mem_minFinset_iff.mp ‹_›) my h1.symm) ((e.mem_minFinset_iff.mp ‹_›) mx h1)
    exact g.kerSetoid.trans hxb (hmx_my ▸ g.kerSetoid.symm hyb)
  · have hmx_my : mx = my := by
      have h1 := (g.kerSetoid_rel _ _).mp (g.kerSetoid.trans (g.kerSetoid.symm hxb)
        (g.kerSetoid.trans hxy hyb))
      have hm_x_g : mx ∈ g.minFinset := hmin ▸ ‹_›
      have hm_y_g : my ∈ g.minFinset := hmin ▸ ‹_›
      exact le_antisymm
        ((g.mem_minFinset_iff.mp hm_x_g) my h1.symm) ((g.mem_minFinset_iff.mp hm_y_g) mx h1)
    exact e.kerSetoid.trans hxa (hmx_my ▸ e.kerSetoid.symm hya)

private lemma sum_orderEmbOfFin {n r : ℕ} (s : Finset (Fin n)) (hs : s.card = r) :
    ∑ x ∈ s, x.val = ∑ i : Fin r, (s.orderEmbOfFin hs i).val :=
  (Finset.sum_bij' (fun i _ ↦ s.orderEmbOfFin hs i)
    (fun x hx ↦ (s.orderIsoOfFin hs).symm ⟨x, hx⟩)
    (fun i _ ↦ Finset.orderEmbOfFin_mem s hs i) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ (s.orderIsoOfFin hs).symm_apply_apply i)
    (fun x hx ↦ congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩))
    (fun _ _ ↦ rfl)).symm

private lemma orderEmbOfFin_subtype_bijective {n r : ℕ} {s t : Finset (Fin n)} (hs : s.card = r)
    (hst : ∀ i, s.orderEmbOfFin hs i ∈ t) (hts : t ⊆ s) :
    Function.Bijective (fun i : Fin r ↦ (⟨s.orderEmbOfFin hs i, hst i⟩ : t)) :=
  ⟨fun _ _ hab ↦ (s.orderEmbOfFin hs).injective (Fin.ext (congrArg (fun z : t ↦ z.1.val) hab)),
    fun ⟨x, hx⟩ ↦ ⟨(s.orderIsoOfFin hs).symm ⟨x, hts hx⟩, Subtype.ext
      (show s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm ⟨x, hts hx⟩) = x from
        congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hts hx⟩))⟩⟩

/-- Every rank-`r` idempotent with an order-convex kernel maps to `1` in `TLexGroup n r hr`. -/
theorem tlexOf_eq_one_of_isConvexKer {n r : ℕ} (hr : 0 < r) {e : TransRankIdem n r}
    (hconv : IsConvexKer e) : tlexOf hr e = 1 := by
  induction hs : (∑ m ∈ e.minFinset, m.val) + (∑ c ∈ e.imgFinset, c.val)
      using Nat.strong_induction_on generalizing e with
  | ind s ih =>
    let f := tlexPartIdem e
    let g := tlexSubIdem e.imgFinset e.card_imgFinset hr
    by_cases heq_f : e = f
    · rw [heq_f]; exact tlexOf_tlexPartIdem hr e
    · by_cases heq_g : e = g
      · rw [heq_g]; exact tlexOf_tlexSubIdem hr e.imgFinset e.card_imgFinset
      · have hlab : transLabel e = 1 := transLabel_eq_one_of_isConvexKer hconv
        let dEmb := e.minFinset.orderEmbOfFin e.card_minFinset
        let cEmb := e.imgFinset.orderEmbOfFin e.card_imgFinset
        have hdc_map : ∀ i : Fin r, e.val.unop (dEmb i) = cEmb i := fun i ↦ by
          have := transLabel_apply e i
          rw [hlab, Equiv.Perm.one_apply] at this
          exact this.symm
        have hdc_le : ∀ i : Fin r, dEmb i ≤ cEmb i := fun i ↦
          (e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i)) _
            (by rw [e.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i), hdc_map i])
        have hcd_lt : ∀ i j : Fin r, i < j → cEmb i < dEmb j := fun i j hij ↦ by
          by_contra hle
          have hrel := hconv (dEmb i) (dEmb j) (cEmb i) (le_of_lt (dEmb.strictMono hij))
            (not_lt.mp hle) ((e.kerSetoid_rel _ _).mpr ((hdc_map i).trans
              (e.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i)).symm))
          exact ne_of_lt hij (cEmb.injective (((hdc_map i).symm.trans hrel).trans (hdc_map j)))
        have hd_ker_g : ∀ i : Fin r, g.kerSetoid (dEmb i) (cEmb i) := fun i ↦ by
          rw [TransRankIdem.kerSetoid_rel, tlexSubIdem_unop, tlexSubIdem_unop,
            tlexSubFun_of_mem _ _ (Finset.orderEmbOfFin_mem _ _ i)]
          have hx : (e.imgFinset.filter fun c ↦ dEmb i ≤ c).Nonempty :=
            ⟨cEmb i, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ i, hdc_le i⟩⟩
          dsimp only [tlexSubFun]
          rw [dite_eq_left_of_eq_true (eq_true hx)]
          refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
            ⟨Finset.orderEmbOfFin_mem _ _ i, hdc_le i⟩)) ?_
          obtain ⟨hdC, hid⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hx)
          set k := (e.imgFinset.orderIsoOfFin e.card_imgFinset).symm ⟨_, hdC⟩
          have hk_eq : cEmb k = (e.imgFinset.filter fun c ↦ dEmb i ≤ c).min' hx :=
            congrArg Subtype.val ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply _)
          by_contra hlt_c
          exact absurd (hk_eq ▸ hid) (not_le_of_gt
            (hcd_lt k i (cEmb.strictMono.lt_iff_lt.mp (hk_eq.symm ▸ not_le.mp hlt_c))))
        have hCross : ∀ x : Fin n, ∃! d ∈ e.minFinset, g.kerSetoid x d := by
          intro x
          have hgx : g.val.unop x ∈ e.imgFinset := by
            rw [← tlexSubIdem_imgFinset e.imgFinset e.card_imgFinset hr]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
          set i := (e.imgFinset.orderIsoOfFin e.card_imgFinset).symm ⟨g.val.unop x, hgx⟩
          have hi_eq : cEmb i = g.val.unop x :=
            congrArg Subtype.val ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply _)
          refine ⟨dEmb i, ⟨Finset.orderEmbOfFin_mem _ _ i, ?_⟩, ?_⟩
          · rw [TransRankIdem.kerSetoid_rel]
            exact (by rw [hi_eq, g.unop_unop] : g.val.unop x = g.val.unop (cEmb i)).trans
              ((g.kerSetoid_rel _ _).mp (hd_ker_g i)).symm
          · rintro d ⟨hd_mem, hxd⟩
            set j := (e.minFinset.orderIsoOfFin e.card_minFinset).symm ⟨d, hd_mem⟩
            have hj_eq : dEmb j = d :=
              congrArg Subtype.val ((e.minFinset.orderIsoOfFin e.card_minFinset).apply_symm_apply _)
            have hcj : g.val.unop x = cEmb j := by
              have h3 : g.val.unop (cEmb j) = cEmb j := by
                rw [← g.mem_imgFinset_iff, tlexSubIdem_imgFinset]
                exact Finset.orderEmbOfFin_mem _ _ j
              exact ((g.kerSetoid_rel _ _).mp hxd).trans
                ((hj_eq ▸ (g.kerSetoid_rel _ _).mp (hd_ker_g j)).trans h3)
            exact hj_eq.symm.trans (congrArg dEmb (cEmb.injective (hi_eq.trans hcj)).symm)
        let h := mkTransIdem g.kerSetoid e.minFinset e.card_minFinset hCross
        have hconv_h : IsConvexKer h := fun x y z hxy hyz hxz ↦ by
          rw [mkTransIdem_kerSetoid] at hxz ⊢
          exact isConvexKer_tlexSubIdem e.imgFinset e.card_imgFinset hr x y z hxy hyz hxz
        have hsum_d_lt : ∑ m ∈ e.minFinset, m.val < ∑ c ∈ e.imgFinset, c.val := by
          rw [sum_orderEmbOfFin e.minFinset e.card_minFinset,
            sum_orderEmbOfFin e.imgFinset e.card_imgFinset]
          have hdc_nat : ∀ i : Fin r, (dEmb i).val ≤ (cEmb i).val := fun i ↦ hdc_le i
          refine lt_of_le_of_ne (Finset.sum_le_sum fun i _ ↦ hdc_nat i) fun hsum_eq ↦ heq_f ?_
          have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hdc_nat i)).mp hsum_eq
          refine TransRankIdem.ext_ker_img (tlexPartIdem_kerSetoid e).symm ?_
          rw [tlexPartIdem_imgFinset]; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · set i := (e.imgFinset.orderIsoOfFin e.card_imgFinset).symm ⟨x, hx⟩
            have hi : cEmb i = x :=
              congrArg Subtype.val ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply _)
            rw [← hi, ← Fin.ext (hpt i (Finset.mem_univ i))]; exact Finset.orderEmbOfFin_mem _ _ i
          · set i := (e.minFinset.orderIsoOfFin e.card_minFinset).symm ⟨x, hx⟩
            have hi : dEmb i = x :=
              congrArg Subtype.val ((e.minFinset.orderIsoOfFin e.card_minFinset).apply_symm_apply _)
            rw [← hi, Fin.ext (hpt i (Finset.mem_univ i))]; exact Finset.orderEmbOfFin_mem _ _ i
        have hmin_g_eq : h.minFinset = g.minFinset :=
          minFinset_eq_of_greenR (greenR_of_ker_eq (mkTransIdem_kerSetoid _ _ _ _))
        have hsum_m_lt : ∑ m ∈ h.minFinset, m.val < ∑ m ∈ e.minFinset, m.val := by
          rw [hmin_g_eq, sum_orderEmbOfFin g.minFinset g.card_minFinset,
            sum_orderEmbOfFin e.minFinset e.card_minFinset]
          have hmin_g_le_d : ∀ i : Fin r,
              (g.minFinset.orderEmbOfFin g.card_minFinset i).val ≤ (dEmb i).val := fun i ↦ by
            have hm_mem := Finset.orderEmbOfFin_mem g.minFinset g.card_minFinset i
            have hgm_eq : g.val.unop (g.minFinset.orderEmbOfFin g.card_minFinset i) = cEmb i := by
              have := transLabel_apply g i
              rw [transLabel_tlexSubIdem, Equiv.Perm.one_apply] at this
              exact this.symm.trans (orderEmbOfFin_congr
                (tlexSubIdem_imgFinset e.imgFinset e.card_imgFinset hr)
                g.card_imgFinset e.card_imgFinset i)
            have hcg_fix : g.val.unop (cEmb i) = cEmb i := by
              rw [← g.mem_imgFinset_iff, tlexSubIdem_imgFinset]
              exact Finset.orderEmbOfFin_mem _ _ i
            exact (g.mem_minFinset_iff.mp hm_mem) (dEmb i)
              (((g.kerSetoid_rel _ _).mp (hd_ker_g i)).trans (hcg_fix.trans hgm_eq.symm))
          refine lt_of_le_of_ne (Finset.sum_le_sum fun i _ ↦ hmin_g_le_d i) fun hsum_eq ↦ heq_g ?_
          have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hmin_g_le_d i)).mp hsum_eq
          refine isConvexKer_ext_min_img hconv
            (isConvexKer_tlexSubIdem e.imgFinset e.card_imgFinset hr) ?_
            (tlexSubIdem_imgFinset e.imgFinset e.card_imgFinset hr).symm
          ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · set i := (e.minFinset.orderIsoOfFin e.card_minFinset).symm ⟨x, hx⟩
            have hi : dEmb i = x :=
              congrArg Subtype.val ((e.minFinset.orderIsoOfFin e.card_minFinset).apply_symm_apply _)
            rw [← hi, ← Fin.ext (hpt i (Finset.mem_univ i))]; exact Finset.orderEmbOfFin_mem _ _ i
          · set i := (g.minFinset.orderIsoOfFin g.card_minFinset).symm ⟨x, hx⟩
            have hi : g.minFinset.orderEmbOfFin g.card_minFinset i = x :=
              congrArg Subtype.val ((g.minFinset.orderIsoOfFin g.card_minFinset).apply_symm_apply _)
            rw [← hi, Fin.ext (hpt i (Finset.mem_univ i))]; exact Finset.orderEmbOfFin_mem _ _ i
        have hh_lt : (∑ m ∈ h.minFinset, m.val) + (∑ c ∈ h.imgFinset, c.val) < s := by
          rw [← hs, mkTransIdem_imgFinset]; exact Nat.add_lt_add hsum_m_lt hsum_d_lt
        have hsq : IsSingularSquare e.val f.val g.val h.val := by
          have hmf : ∀ i, dEmb i ∈ f.imgFinset := fun i ↦
            (tlexPartIdem_imgFinset e).symm ▸ Finset.orderEmbOfFin_mem _ _ i
          have hcg : ∀ i, cEmb i ∈ g.imgFinset := fun i ↦
            (tlexSubIdem_imgFinset _ _ _).symm ▸ Finset.orderEmbOfFin_mem _ _ i
          refine rect_band_lr_singularSquare (greenR_of_ker_eq (tlexPartIdem_kerSetoid e).symm)
            (greenR_of_ker_eq (mkTransIdem_kerSetoid _ _ _ _).symm)
            (greenL_of_img_eq (tlexSubIdem_imgFinset _ _ _).symm)
            (greenL_of_img_eq ((tlexPartIdem_imgFinset e).trans
              (mkTransIdem_imgFinset _ _ _ _).symm))
            ?_ ?_
          · exact rect_band_prod_of_cross (a := f) (b := g) (c := e)
              (fun i ↦ ⟨dEmb i, hmf i⟩) (fun i ↦ ⟨cEmb i, hcg i⟩)
              (orderEmbOfFin_subtype_bijective e.card_minFinset hmf (tlexPartIdem_imgFinset e).le)
              (fun i ↦ hd_ker_g i)
              (fun i ↦ by
                rw [tlexPartIdem_kerSetoid, TransRankIdem.kerSetoid_rel]
                exact (e.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i)).trans
                  (hdc_map i).symm)
              (tlexPartIdem_kerSetoid e).symm (tlexSubIdem_imgFinset _ _ _).symm
          · exact rect_band_prod_of_cross (a := g) (b := f) (c := h)
              (fun i ↦ ⟨cEmb i, hcg i⟩) (fun i ↦ ⟨dEmb i, hmf i⟩)
              (orderEmbOfFin_subtype_bijective e.card_imgFinset hcg
                (tlexSubIdem_imgFinset _ _ _).le)
              (fun i ↦ by
                rw [tlexPartIdem_kerSetoid, TransRankIdem.kerSetoid_rel]
                exact (e.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i)).trans
                  (hdc_map i).symm)
              (fun i ↦ hd_ker_g i)
              (mkTransIdem_kerSetoid _ _ _ _)
              ((mkTransIdem_imgFinset _ _ _ _).trans (tlexPartIdem_imgFinset e).symm)
        exact (tlexOf_eq_of_isSingularSquare hr hsq
          (tlexOf_tlexSubIdem hr e.imgFinset e.card_imgFinset)
          (ih _ hh_lt hconv_h rfl)).trans (tlexOf_tlexPartIdem hr e)

end ConvexKernel

end Semigroup
