module

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import PaperLib.Algebra.LeftBrace.OreStructureGroup
public import PaperLib.Algebra.YangBaxter.SkewBrace

import Mathlib.Tactic.Abel

/-!
# Underlying Left Brace of an Involutive Non-Degenerate Yang--Baxter Solution

This module formalizes Rump's underlying left brace $B(X, r)$ attached to an arbitrary-cardinality
involutive non-degenerate set-theoretic solution $(X, r)$ of the Yang--Baxter (braid) equation,
proving Rump's converse theorem
(`YangBaxter.InvolutiveNondegenerateYBESolution.exists_underlying_leftBrace` and
`YangBaxter.IsInvolutiveYBESolution.exists_underlying_leftBrace`): every involutive
non-degenerate solution $(X, r)$ injects into a left brace $(B, +, \cdot)$ generated both
additively and multiplicatively by $X$ whose canonical Yang--Baxter solution restricts to $r$ on
$X \times X$.

## Main declarations

- `YangBaxter.StructureBrace`, `YangBaxter.StructureBrace.ext`,
  `YangBaxter.StructureBrace.toGroupEquiv`, `YangBaxter.StructureBrace.instGroup`,
  `YangBaxter.StructureBrace.instAddCommGroup`, `YangBaxter.StructureBrace.cocycleAddEquiv`,
  `YangBaxter.StructureBrace.cocycleAddEquiv_apply`, `YangBaxter.StructureBrace.toGroup_one`,
  `YangBaxter.StructureBrace.toGroup_mul`, `YangBaxter.StructureBrace.toGroup_inv`: underlying
  left brace carrier transporting `FreeAbelianGroup X` along `OreStructureGroup.cocycleEquiv`.
- `YangBaxter.StructureBrace.instLeftBrace`, `YangBaxter.StructureBrace.of`,
  `YangBaxter.StructureBrace.toGroup_of`, `YangBaxter.StructureBrace.of_injective`,
  `YangBaxter.StructureBrace.cocycleAddEquiv_lambda`, `YangBaxter.StructureBrace.lambda_of`,
  `YangBaxter.StructureBrace.toYBE_of`, `YangBaxter.StructureBrace.toBraidSolution_of`,
  `YangBaxter.StructureBrace.addSubgroup_closure_range_of`,
  `YangBaxter.StructureBrace.subgroup_closure_range_of`: `LeftBrace` instance, compatibility of
  `YangBaxter.CycleSet.toYBE` and `SkewLeftBrace.toBraidSolution` with $r$, and additive and
  multiplicative generation by $X$.
- `YangBaxter.InvolutiveNondegenerateYBESolution.exists_underlying_leftBrace`,
  `YangBaxter.IsInvolutiveYBESolution.exists_underlying_leftBrace`: Rump's converse theorem for
  arbitrary involutive non-degenerate set-theoretic Yang--Baxter solutions.
- `YangBaxter.StructureBrace.trivial_swap_witness`,
  `YangBaxter.StructureBrace.zmod4_nontrivial_nonSwap_witness`: concrete trivial and nontrivial
  non-swap witnesses.
-/

@[expose] public section

namespace YangBaxter

universe u

/-- The **underlying left brace** $B(X, r)$ of an involutive non-degenerate set-theoretic
Yang--Baxter solution $(X, r)$, carrying the structure group `YangBaxter.OreStructureGroup r` as its
multiplicative group and the abelian group transported from `FreeAbelianGroup X` along the
bijective $1$-cocycle. -/
structure StructureBrace {X : Type u} (r : InvolutiveNondegenerateYBESolution X) where
  /-- Extract the underlying element of `YangBaxter.OreStructureGroup r`. -/
  toGroup : OreStructureGroup r

namespace StructureBrace

variable {X : Type u} {r : InvolutiveNondegenerateYBESolution X}

/-- Extensionality for `YangBaxter.StructureBrace r`. -/
@[ext]
theorem ext {a b : StructureBrace r} (h : a.toGroup = b.toGroup) : a = b := by
  cases a; cases b; cases h; rfl

/-- Equivalence between `YangBaxter.StructureBrace r` and `YangBaxter.OreStructureGroup r`. -/
def toGroupEquiv : StructureBrace r ≃ OreStructureGroup r :=
  ⟨toGroup, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Multiplicative group structure on `YangBaxter.StructureBrace r` inherited from
`YangBaxter.OreStructureGroup r`. -/
noncomputable instance instGroup : Group (StructureBrace r) where
  one := ⟨1⟩
  mul a b := ⟨a.toGroup * b.toGroup⟩
  inv a := ⟨a.toGroup⁻¹⟩
  mul_assoc a b c := ext (mul_assoc a.toGroup b.toGroup c.toGroup)
  one_mul a := ext (one_mul a.toGroup)
  mul_one a := ext (mul_one a.toGroup)
  inv_mul_cancel a := ext (inv_mul_cancel a.toGroup)

/-- Abelian additive group structure on `YangBaxter.StructureBrace r` transported from
`FreeAbelianGroup X` along `OreStructureGroup.cocycleEquiv`. -/
noncomputable instance instAddCommGroup : AddCommGroup (StructureBrace r) :=
  let zero0 : StructureBrace r := ⟨OreStructureGroup.cocycleEquiv.symm 0⟩
  let add0 : StructureBrace r → StructureBrace r → StructureBrace r :=
    fun a b ↦ ⟨OreStructureGroup.cocycleEquiv.symm
      (OreStructureGroup.cocycleEquiv a.toGroup + OreStructureGroup.cocycleEquiv b.toGroup)⟩
  let neg0 : StructureBrace r → StructureBrace r :=
    fun a ↦ ⟨OreStructureGroup.cocycleEquiv.symm (-OreStructureGroup.cocycleEquiv a.toGroup)⟩
  let sub0 : StructureBrace r → StructureBrace r → StructureBrace r :=
    fun a b ↦ ⟨OreStructureGroup.cocycleEquiv.symm
      (OreStructureGroup.cocycleEquiv a.toGroup - OreStructureGroup.cocycleEquiv b.toGroup)⟩
  let nsmul0 : ℕ → StructureBrace r → StructureBrace r :=
    fun n a ↦ ⟨OreStructureGroup.cocycleEquiv.symm (n • OreStructureGroup.cocycleEquiv a.toGroup)⟩
  let zsmul0 : ℤ → StructureBrace r → StructureBrace r :=
    fun n a ↦ ⟨OreStructureGroup.cocycleEquiv.symm (n • OreStructureGroup.cocycleEquiv a.toGroup)⟩
  { zero := zero0
    add := add0
    neg := neg0
    sub := sub0
    nsmul := nsmul0
    zsmul := zsmul0
    add_assoc := fun a b c ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (add0 (add0 a b) c).toGroup =
        OreStructureGroup.cocycleEquiv (add0 a (add0 b c)).toGroup
      simp only [add0, Equiv.apply_symm_apply, add_assoc]))
    zero_add := fun a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (add0 zero0 a).toGroup =
        OreStructureGroup.cocycleEquiv a.toGroup
      simp only [add0, zero0, Equiv.apply_symm_apply, zero_add]))
    add_zero := fun a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (add0 a zero0).toGroup =
        OreStructureGroup.cocycleEquiv a.toGroup
      simp only [add0, zero0, Equiv.apply_symm_apply, add_zero]))
    neg_add_cancel := fun a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (add0 (neg0 a) a).toGroup =
        OreStructureGroup.cocycleEquiv zero0.toGroup
      simp only [add0, neg0, zero0, Equiv.apply_symm_apply, neg_add_cancel]))
    add_comm := fun a b ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (add0 a b).toGroup =
        OreStructureGroup.cocycleEquiv (add0 b a).toGroup
      simp only [add0, Equiv.apply_symm_apply, add_comm]))
    sub_eq_add_neg := fun a b ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (sub0 a b).toGroup =
        OreStructureGroup.cocycleEquiv (add0 a (neg0 b)).toGroup
      simp only [sub0, add0, neg0, Equiv.apply_symm_apply, sub_eq_add_neg]))
    nsmul_zero := fun a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (nsmul0 0 a).toGroup =
        OreStructureGroup.cocycleEquiv zero0.toGroup
      simp only [nsmul0, zero0, Equiv.apply_symm_apply, zero_smul]))
    nsmul_succ := fun n a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (nsmul0 (n + 1) a).toGroup =
        OreStructureGroup.cocycleEquiv (add0 (nsmul0 n a) a).toGroup
      simp only [nsmul0, add0, Equiv.apply_symm_apply, succ_nsmul]))
    zsmul_zero' := fun a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (zsmul0 0 a).toGroup =
        OreStructureGroup.cocycleEquiv zero0.toGroup
      simp only [zsmul0, zero0, Equiv.apply_symm_apply, zero_smul]))
    zsmul_succ' := fun n a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (zsmul0 (↑n + 1) a).toGroup =
        OreStructureGroup.cocycleEquiv (add0 (zsmul0 (↑n) a) a).toGroup
      simp only [zsmul0, add0, Equiv.apply_symm_apply, add_smul, one_smul]))
    zsmul_neg' := fun n a ↦ ext (OreStructureGroup.cocycleEquiv.injective (by
      change OreStructureGroup.cocycleEquiv (zsmul0 (Int.negSucc n) a).toGroup =
        OreStructureGroup.cocycleEquiv (neg0 (zsmul0 (↑n + 1) a)).toGroup
      simp only [zsmul0, neg0, Equiv.apply_symm_apply, Int.negSucc_eq, neg_smul])) }

/-- The bijective $1$-cocycle $B(X, r) \simeq_+ \mathbb{Z}^{(X)}$ packaged as an additive group
isomorphism. -/
noncomputable def cocycleAddEquiv : StructureBrace r ≃+ FreeAbelianGroup X where
  toFun a := OreStructureGroup.cocycleEquiv a.toGroup
  invFun f := ⟨OreStructureGroup.cocycleEquiv.symm f⟩
  left_inv a := ext (OreStructureGroup.cocycleEquiv.left_inv a.toGroup)
  right_inv f := OreStructureGroup.cocycleEquiv.right_inv f
  map_add' _ _ := OreStructureGroup.cocycleEquiv.apply_symm_apply _

@[grind =]
theorem cocycleAddEquiv_apply (a : StructureBrace r) :
    cocycleAddEquiv a = OreStructureGroup.cocycleEquiv a.toGroup :=
  rfl

@[simp, grind =]
theorem toGroup_one : (1 : StructureBrace r).toGroup = 1 :=
  rfl

@[simp, grind =]
theorem toGroup_mul (a b : StructureBrace r) : (a * b).toGroup = a.toGroup * b.toGroup :=
  rfl

@[simp, grind =]
theorem toGroup_inv (a : StructureBrace r) : a⁻¹.toGroup = a.toGroup⁻¹ :=
  rfl

/-- Canonical `LeftBrace` structure on `YangBaxter.StructureBrace r`. -/
noncomputable instance instLeftBrace : LeftBrace (StructureBrace r) where
  mul_add_add_self a b c := cocycleAddEquiv.injective (by
    rw [map_add, map_add, cocycleAddEquiv_apply, cocycleAddEquiv_apply, cocycleAddEquiv_apply,
      cocycleAddEquiv_apply, toGroup_mul, toGroup_mul, toGroup_mul,
      OreStructureGroup.cocycleEquiv_mul, OreStructureGroup.cocycleEquiv_mul,
      OreStructureGroup.cocycleEquiv_mul, ← cocycleAddEquiv_apply (b + c), map_add,
      cocycleAddEquiv_apply, cocycleAddEquiv_apply, map_add]
    abel)

/-- Canonical generator embedding $X \to B(X, r)$. -/
noncomputable def of (x : X) : StructureBrace r :=
  ⟨OreStructureGroup.of x⟩

@[simp, grind =]
theorem toGroup_of (x : X) : (of x : StructureBrace r).toGroup = OreStructureGroup.of x :=
  rfl

/-- Injectivity of the generator embedding `of : X → StructureBrace r`. -/
theorem of_injective : Function.Injective (of : X → StructureBrace r) :=
  fun _ _ h ↦ OreStructureGroup.of_injective (congrArg toGroup h)

/-- Evaluation of `LeftBrace.lambda` on `YangBaxter.StructureBrace r` via the cocycle. -/
@[simp, grind =]
theorem cocycleAddEquiv_lambda (a b : StructureBrace r) :
    cocycleAddEquiv (LeftBrace.lambda a b) =
      FreeAbelianGroup.equivOfEquiv (OreStructureGroup.leftAction a.toGroup)
        (cocycleAddEquiv b) := by
  rw [LeftBrace.lambda_apply, map_add, map_neg, cocycleAddEquiv_apply, cocycleAddEquiv_apply,
    toGroup_mul, OreStructureGroup.cocycleEquiv_mul, cocycleAddEquiv_apply]
  abel

/-- On generators, `LeftBrace.lambda (of x) (of y) = of (r (x, y)).1`. -/
@[simp, grind =]
theorem lambda_of (x y : X) :
    LeftBrace.lambda (of x : StructureBrace r) (of y) = of (r (x, y)).1 := by
  apply cocycleAddEquiv.injective
  rw [cocycleAddEquiv_lambda, cocycleAddEquiv_apply, cocycleAddEquiv_apply, toGroup_of,
    toGroup_of, toGroup_of, OreStructureGroup.cocycleEquiv_of, OreStructureGroup.cocycleEquiv_of,
    OreStructureGroup.leftAction_of, OreStructureGroup.equivOfEquiv_of]
  rfl

/-- Compatibility of the canonical Yang--Baxter solution `YangBaxter.CycleSet.toYBE` on
`YangBaxter.StructureBrace r` with $(X, r)$ under the embedding `of`. -/
@[grind =]
theorem toYBE_of (x y : X) :
    YangBaxter.CycleSet.toYBE (StructureBrace r) (of x, of y) =
      (of (r (x, y)).1, of (r (x, y)).2) := by
  rw [LeftBrace.toYBE_eq, lambda_of]
  refine Prod.ext rfl ?_
  apply cocycleAddEquiv.injective
  dsimp only
  rw [cocycleAddEquiv_lambda, cocycleAddEquiv_apply, cocycleAddEquiv_apply, toGroup_inv,
    toGroup_of, toGroup_of, toGroup_of, map_inv, OreStructureGroup.leftAction_of,
    OreStructureGroup.cocycleEquiv_of, OreStructureGroup.cocycleEquiv_of,
    OreStructureGroup.equivOfEquiv_of]
  congr 1
  exact (r.rightPerm_eq_sigmaPerm_leftPerm x y).symm

/-- Compatibility of the Guarnieri--Vendramin solution `SkewLeftBrace.toBraidSolution` on
`YangBaxter.StructureBrace r` with $(X, r)$ under the embedding `of`. -/
@[grind =]
theorem toBraidSolution_of (x y : X) :
    SkewLeftBrace.toBraidSolution (StructureBrace r) (of x, of y) =
      (of (r (x, y)).1, of (r (x, y)).2) := by
  have hEq : SkewLeftBrace.toBraidSolution (StructureBrace r) (of x, of y) =
      YangBaxter.CycleSet.toYBE (StructureBrace r) (of x, of y) := by
    rw [SkewLeftBrace.toBraidSolution_apply,
      YangBaxter.ybe_pair_eq (YangBaxter.CycleSet.toYBE (StructureBrace r)),
      YangBaxter.ybeLeft_apply, LeftBrace.toYBE_eq, LeftBrace.ybeRight_toYBE_eq_inv_mul,
      SkewLeftBrace.lambdaFun_apply, SkewLeftBrace.rhoFun_apply, LeftBrace.lambda_apply]
  rw [hEq, toYBE_of]

/-- The image of $X$ generates the additive group `(StructureBrace r, +)`. -/
theorem addSubgroup_closure_range_of :
    AddSubgroup.closure (Set.range (of : X → StructureBrace r)) = ⊤ := by
  rw [eq_top_iff]
  intro b _
  have hmem : ∀ z : FreeAbelianGroup X,
      cocycleAddEquiv.symm z ∈ AddSubgroup.closure (Set.range (of : X → StructureBrace r)) := by
    intro z
    induction z using FreeAbelianGroup.induction_on with
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | of x =>
      have hx : cocycleAddEquiv.symm (FreeAbelianGroup.of x) = (of x : StructureBrace r) := by
        apply cocycleAddEquiv.injective
        simp only [AddEquiv.apply_symm_apply, cocycleAddEquiv_apply, toGroup_of,
          OreStructureGroup.cocycleEquiv_of]
      rw [hx]
      exact AddSubgroup.subset_closure ⟨x, rfl⟩
    | neg x ih =>
      rw [map_neg]
      exact neg_mem ih
    | add x y ih₁ ih₂ =>
      rw [map_add]
      exact add_mem ih₁ ih₂
  simpa only [AddEquiv.symm_apply_apply] using hmem (cocycleAddEquiv b)

/-- The image of $X$ generates the multiplicative group `(StructureBrace r, *)`. -/
theorem subgroup_closure_range_of :
    Subgroup.closure (Set.range (of : X → StructureBrace r)) = ⊤ := by
  let e : StructureBrace r ≃* OreStructureGroup r :=
    { toEquiv := toGroupEquiv
      map_mul' := toGroup_mul }
  have hrange :
      Set.range (OreStructureGroup.of : X → OreStructureGroup r) =
        e.toMonoidHom '' Set.range (of : X → StructureBrace r) := by
    ext g
    simp only [Set.mem_range, Set.mem_image, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨of x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  rw [eq_top_iff]
  intro b _
  have hg : e b ∈ Subgroup.closure (Set.range (OreStructureGroup.of : X → OreStructureGroup r)) :=
    OreStructureGroup.subgroup_closure_range_of ▸ trivial
  rw [hrange, ← MonoidHom.map_closure e.toMonoidHom] at hg
  rcases hg with ⟨b', hb', hbb'⟩
  have heq : b' = b := e.injective hbb'
  rwa [← heq]

end StructureBrace

/-- **Rump's converse theorem** (bundled version): every involutive non-degenerate set-theoretic
solution $(X, r)$ of the braid equation admits an underlying left brace $B$ into which $X$ injects
as a set of additive and multiplicative generators restricting `YangBaxter.CycleSet.toYBE B` to
$r$. -/
theorem InvolutiveNondegenerateYBESolution.exists_underlying_leftBrace {X : Type u}
    (r : InvolutiveNondegenerateYBESolution X) :
    ∃ (B : Type u) (inst : LeftBrace B) (ι : X → B),
      Function.Injective ι ∧
        (∀ x y : X,
          @CycleSet.toYBE B (@LeftBrace.instCycleSet B inst) (ι x, ι y) =
            (ι (r (x, y)).1, ι (r (x, y)).2)) ∧
        AddSubgroup.closure (Set.range ι) = ⊤ ∧
        Subgroup.closure (Set.range ι) = ⊤ :=
  ⟨StructureBrace r, StructureBrace.instLeftBrace, StructureBrace.of,
    StructureBrace.of_injective, StructureBrace.toYBE_of,
    StructureBrace.addSubgroup_closure_range_of, StructureBrace.subgroup_closure_range_of⟩

/-- **Rump's converse theorem**: every involutive non-degenerate set-theoretic solution $(X, r)$
of the Yang--Baxter (braid) equation admits an underlying left brace $B$ into which $X$ injects as a
set of additive and multiplicative generators such that `YangBaxter.CycleSet.toYBE B` restricts to
$r$ on $\iota(X) \times \iota(X)$. -/
theorem IsInvolutiveYBESolution.exists_underlying_leftBrace {X : Type u} {r : X × X → X × X}
    (hinv : IsInvolutiveYBESolution r) (hnd : IsNondegenerateYBESolution r) :
    ∃ (B : Type u) (inst : LeftBrace B) (ι : X → B),
      Function.Injective ι ∧
        (∀ x y : X,
          @CycleSet.toYBE B (@LeftBrace.instCycleSet B inst) (ι x, ι y) =
            (ι (r (x, y)).1, ι (r (x, y)).2)) ∧
        AddSubgroup.closure (Set.range ι) = ⊤ ∧
        Subgroup.closure (Set.range ι) = ⊤ :=
  let r' : InvolutiveNondegenerateYBESolution X :=
    ⟨r, hinv.1, hinv.2, hnd.2.1, hnd.2.2⟩
  r'.exists_underlying_leftBrace

namespace StructureBrace

/-- Concrete trivial witness: for the coordinate twist `Prod.swap` on `ZMod 2`,
`YangBaxter.StructureBrace` is a nontrivial trivial left brace whose canonical Yang--Baxter
solution restricts to `Prod.swap` on `ZMod 2`. -/
theorem trivial_swap_witness :
    let r : InvolutiveNondegenerateYBESolution (ZMod 2) :=
      ⟨Prod.swap, isYBESolution_swap, Prod.swap_swap,
        isNondegenerateYBESolution_swap.2.1, isNondegenerateYBESolution_swap.2.2⟩
    Nontrivial (StructureBrace r) ∧ LeftBrace.IsTrivial (StructureBrace r) ∧
      ∀ x y : ZMod 2, CycleSet.toYBE (StructureBrace r) (of x, of y) = (of y, of x) := by
  intro r
  have hnt : Nontrivial (StructureBrace r) :=
    ⟨⟨of 0, of 1, fun h ↦ zero_ne_one (of_injective h)⟩⟩
  have htriv : LeftBrace.IsTrivial (StructureBrace r) := by
    rw [LeftBrace.isTrivial_iff_lambda_eq_one]
    intro a b
    apply cocycleAddEquiv.injective
    rw [cocycleAddEquiv_lambda]
    have hact : ∀ g : OreStructureGroup r, OreStructureGroup.leftAction g = 1 := by
      intro g
      have hmem :
          g ∈ Subgroup.closure (Set.range (OreStructureGroup.of : ZMod 2 → OreStructureGroup r)) :=
        OreStructureGroup.subgroup_closure_range_of ▸ trivial
      induction hmem using Subgroup.closure_induction with
      | mem _ hx =>
        rcases hx with ⟨x, rfl⟩
        rw [OreStructureGroup.leftAction_of]
        ext _
        rfl
      | one => simp only [map_one]
      | mul x y _ _ ihx ihy => rw [map_mul, ihx, ihy, mul_one]
      | inv x _ ih => rw [map_inv, ih, inv_one]
    rw [hact a.toGroup]
    exact OreStructureGroup.equivOfEquiv_refl (cocycleAddEquiv b)
  exact ⟨hnt, htriv, fun x y ↦ toYBE_of x y⟩

/-- Concrete nontrivial non-swap witness: on `r := LeftBrace.toInvolutiveNondegenerateYBESolution
ZMod4LeftBrace`, `YangBaxter.StructureBrace r` is a nontrivial, non-trivial left brace on which
`toYBE (of (ZMod4LeftBrace.mk 1), of (ZMod4LeftBrace.mk 1)) = (of (ZMod4LeftBrace.mk 3),
of (ZMod4LeftBrace.mk 3))`. -/
theorem zmod4_nontrivial_nonSwap_witness :
    let r := LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace
    Nontrivial (StructureBrace r) ∧ ¬ LeftBrace.IsTrivial (StructureBrace r) ∧
      CycleSet.toYBE (StructureBrace r) (of (ZMod4LeftBrace.mk 1), of (ZMod4LeftBrace.mk 1)) =
        (of (ZMod4LeftBrace.mk 3), of (ZMod4LeftBrace.mk 3)) := by
  intro r
  have hnt : Nontrivial (StructureBrace r) :=
    ⟨⟨of (ZMod4LeftBrace.mk 0), of (ZMod4LeftBrace.mk 1), fun h ↦ by
      have hv := congrArg ZMod4LeftBrace.val (of_injective h)
      revert hv; decide⟩⟩
  have hnon : ¬ LeftBrace.IsTrivial (StructureBrace r) := by
    intro htriv
    have hlam := (LeftBrace.isTrivial_iff_lambda_eq_one (A := StructureBrace r)).mp htriv
      (of (ZMod4LeftBrace.mk 1)) (of (ZMod4LeftBrace.mk 1))
    have h2 : LeftBrace.lambda (of (ZMod4LeftBrace.mk 1) : StructureBrace r)
        (of (ZMod4LeftBrace.mk 1)) = of (ZMod4LeftBrace.mk 1) := hlam
    rw [lambda_of] at h2
    have hmk := of_injective h2
    have hr1 : (r (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1)).1 = ZMod4LeftBrace.mk 3 := by
      change (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace
        (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1)).1 = ZMod4LeftBrace.mk 3
      rw [LeftBrace.toInvolutiveNondegenerateYBESolution_apply, ZMod4LeftBrace.lambda_mk1_mk1]
    rw [hr1] at hmk
    have hv := congrArg ZMod4LeftBrace.val hmk
    revert hv; decide
  have hybe :
      CycleSet.toYBE (StructureBrace r) (of (ZMod4LeftBrace.mk 1), of (ZMod4LeftBrace.mk 1)) =
        (of (ZMod4LeftBrace.mk 3), of (ZMod4LeftBrace.mk 3)) := by
    rw [toYBE_of]
    have h1 : (r (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1)).1 = ZMod4LeftBrace.mk 3 :=
      congrArg Prod.fst ZMod4LeftBrace.toYBE_mk1_mk1
    have h2 : (r (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1)).2 = ZMod4LeftBrace.mk 3 :=
      congrArg Prod.snd ZMod4LeftBrace.toYBE_mk1_mk1
    rw [h1, h2]
  exact ⟨hnt, hnon, hybe⟩

end StructureBrace

end YangBaxter
