module

public import PaperLib.Topology.Circle.Bruschlinsky
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Topology.Instances.ZMod

/-!
# Additive, Ring, and Product Structures on Free Homotopy Quotients

For topological spaces `X` and `Y`, the free homotopy quotient
`ContinuousMap.Homotopic.Quotient X Y` represents the set `[X, Y]` of free homotopy classes of
continuous maps `C(X, Y)`. Complementing the multiplicative cohomotopy group structure from
`PaperLib.Topology.Circle.Bruschlinsky`, this module develops:

1. Pointwise additive operations (`add`, `neg`, `sub`, `nsmul`, `zsmul`) on homotopies and free
   homotopy relations, together with `AddGroup`, `AddCommGroup`, `Ring`, and `CommRing` instances on
   `ContinuousMap.Homotopic.Quotient` when the target is a topological additive group or a
   topological ring.
2. Canonical quotient homomorphisms (`mkAddHom`, `mkRingHom`), explicit kernel characterizations in
   terms of nullhomotopy to `1` or `0`, and computable First Isomorphism equivalences
   (`quotientKerMulEquiv`, `quotientKerAddEquiv`, `quotientKerRingEquiv`).
3. Contravariant pullback homomorphisms (`precompAddHom`, `precompRingHom`) and additive-group and
   ring isomorphisms induced by domain homotopy equivalences `X ≃ₕ X'`
   (`homotopicQuotientAddEquivLeft`, `homotopicQuotientRingEquivLeft`).
4. Unconditional target-product homotopy characterization
   (`PaperLib.ContinuousMap.Homotopic.prodMk_iff`), target-product equivalences and algebraic
   isomorphisms (`prodEquiv`, `prodMulEquiv`, `prodAddEquiv`, `prodRingEquiv`), and
   contractible-target vanishing (`homotopic_of_contractibleSpace_target`,
   `instSubsingletonOfContractibleTarget`).
5. The zero-to-one path criterion `PaperLib.contractibleSpace_iff_joined_zero_one` for
   contractibility of topological spaces with continuous multiplication and `0, 1`,
   non-nullhomotopy of `1 : C(X, R)` and nontriviality of `[X, R]` over nonempty `X` when `R` is a
   non-contractible topological ring, and concrete discrete witnesses `ℤ` and `ZMod 2`.

## Main declarations

- `PaperLib.ContinuousMap.Homotopy.add`, `PaperLib.ContinuousMap.Homotopy.neg`,
  `PaperLib.ContinuousMap.Homotopy.sub`, `PaperLib.ContinuousMap.Homotopy.nsmul`,
  `PaperLib.ContinuousMap.Homotopy.zsmul`, `PaperLib.ContinuousMap.Homotopic.add`,
  `PaperLib.ContinuousMap.Homotopic.neg`, `PaperLib.ContinuousMap.Homotopic.sub`,
  `PaperLib.ContinuousMap.Homotopic.nsmul`, `PaperLib.ContinuousMap.Homotopic.zsmul`
- `PaperLib.ContinuousMap.Homotopic.prodMk_iff`
- `PaperLib.ContinuousMap.Homotopic.Quotient.instAddGroup`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.instAddCommGroup`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.instRing`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.instCommRing`
- `PaperLib.ContinuousMap.Homotopic.Quotient.mkAddHom`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.mkRingHom`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.mem_ker_mkMulHom_iff`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.quotientKerMulEquiv`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.mem_ker_mkAddHom_iff`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.quotientKerAddEquiv`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.mem_ker_mkRingHom_iff`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.quotientKerRingEquiv`
- `PaperLib.ContinuousMap.Homotopic.Quotient.precompAddHom`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.precompRingHom`,
  `PaperLib.ContinuousMap.HomotopyEquiv.homotopicQuotientAddEquivLeft`,
  `PaperLib.ContinuousMap.HomotopyEquiv.homotopicQuotientRingEquivLeft`
- `PaperLib.ContinuousMap.Homotopic.Quotient.prodEquiv`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.prodMulEquiv`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.prodAddEquiv`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.prodRingEquiv`
- `PaperLib.ContinuousMap.homotopic_of_contractibleSpace_target`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.instSubsingletonOfContractibleTarget`
- `PaperLib.contractibleSpace_iff_joined_zero_one`,
  `PaperLib.ContinuousMap.not_homotopic_one_zero_of_not_contractibleSpace`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.nontrivial_of_not_contractibleSpace`,
  `PaperLib.not_contractibleSpace_int`, `PaperLib.not_contractibleSpace_zmod_two`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.instNontrivialInt`,
  `PaperLib.ContinuousMap.Homotopic.Quotient.instNontrivialZModTwo`

## References

* E. H. Spanier, *Borsuk's Cohomotopy Groups*, Ann. of Math. 50 (1949), 203–245,
  DOI `10.2307/1969362`.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer, 1978,
  DOI `10.1007/978-1-4612-6318-0`.
* E. H. Spanier, *Algebraic Topology*, Springer, 1981, DOI `10.1007/978-1-4684-9322-1`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

namespace PaperLib

open scoped ContinuousMap unitInterval

namespace ContinuousMap

/-! ### 1. Pointwise additive operations on homotopies and free homotopy relations -/

namespace Homotopy

section Additive

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- The pointwise sum of two homotopies into a space with continuous addition. -/
def add [Add A] [ContinuousAdd A] {f₀ f₁ g₀ g₁ : C(X, A)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) : (f₀ + g₀).Homotopy (f₁ + g₁) where
  toContinuousMap := F.toContinuousMap + F'.toContinuousMap
  map_zero_left x := by simp
  map_one_left x := by simp

theorem add_def [Add A] [ContinuousAdd A] {f₀ f₁ g₀ g₁ : C(X, A)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) :
    (add F F').toContinuousMap = F.toContinuousMap + F'.toContinuousMap := by rfl

@[simp, grind =] theorem add_apply [Add A] [ContinuousAdd A] {f₀ f₁ g₀ g₁ : C(X, A)}
    (F : f₀.Homotopy f₁) (F' : g₀.Homotopy g₁) (p : I × X) : add F F' p = F p + F' p := by rfl

/-- The pointwise negation of a homotopy into a space with continuous negation. -/
def neg [Neg A] [ContinuousNeg A] {f₀ f₁ : C(X, A)} (F : f₀.Homotopy f₁) :
    (-f₀).Homotopy (-f₁) where
  toContinuousMap := -F.toContinuousMap
  map_zero_left x := by simp
  map_one_left x := by simp

theorem neg_def [Neg A] [ContinuousNeg A] {f₀ f₁ : C(X, A)} (F : f₀.Homotopy f₁) :
    (neg F).toContinuousMap = -F.toContinuousMap := by rfl

@[simp, grind =] theorem neg_apply [Neg A] [ContinuousNeg A] {f₀ f₁ : C(X, A)}
    (F : f₀.Homotopy f₁) (p : I × X) : neg F p = -F p := by rfl

/-- The pointwise difference of two homotopies into a space with continuous subtraction. -/
def sub [Sub A] [ContinuousSub A] {f₀ f₁ g₀ g₁ : C(X, A)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) : (f₀ - g₀).Homotopy (f₁ - g₁) where
  toContinuousMap := F.toContinuousMap - F'.toContinuousMap
  map_zero_left x := by simp
  map_one_left x := by simp

theorem sub_def [Sub A] [ContinuousSub A] {f₀ f₁ g₀ g₁ : C(X, A)} (F : f₀.Homotopy f₁)
    (F' : g₀.Homotopy g₁) :
    (sub F F').toContinuousMap = F.toContinuousMap - F'.toContinuousMap := by rfl

@[simp, grind =] theorem sub_apply [Sub A] [ContinuousSub A] {f₀ f₁ g₀ g₁ : C(X, A)}
    (F : f₀.Homotopy f₁) (F' : g₀.Homotopy g₁) (p : I × X) : sub F F' p = F p - F' p := by rfl

/-- The pointwise natural-number scalar multiple of a homotopy into an additive monoid with
continuous addition. -/
def nsmul [AddMonoid A] [ContinuousAdd A] {f₀ f₁ : C(X, A)} (F : f₀.Homotopy f₁) (n : ℕ) :
    (n • f₀).Homotopy (n • f₁) where
  toContinuousMap := n • F.toContinuousMap
  map_zero_left x := by simp [_root_.ContinuousMap.nsmul_apply]
  map_one_left x := by simp [_root_.ContinuousMap.nsmul_apply]

theorem nsmul_def [AddMonoid A] [ContinuousAdd A] {f₀ f₁ : C(X, A)} (F : f₀.Homotopy f₁) (n : ℕ) :
    (nsmul F n).toContinuousMap = n • F.toContinuousMap := by rfl

@[simp, grind =] theorem nsmul_apply [AddMonoid A] [ContinuousAdd A] {f₀ f₁ : C(X, A)}
    (F : f₀.Homotopy f₁) (n : ℕ) (p : I × X) : nsmul F n p = n • F p := by rfl

/-- The pointwise integer scalar multiple of a homotopy into a topological additive group. -/
def zsmul [AddGroup A] [IsTopologicalAddGroup A] {f₀ f₁ : C(X, A)} (F : f₀.Homotopy f₁) (z : ℤ) :
    (z • f₀).Homotopy (z • f₁) where
  toContinuousMap := z • F.toContinuousMap
  map_zero_left x := by simp [_root_.ContinuousMap.zsmul_apply]
  map_one_left x := by simp [_root_.ContinuousMap.zsmul_apply]

theorem zsmul_def [AddGroup A] [IsTopologicalAddGroup A] {f₀ f₁ : C(X, A)} (F : f₀.Homotopy f₁)
    (z : ℤ) : (zsmul F z).toContinuousMap = z • F.toContinuousMap := by rfl

@[simp, grind =] theorem zsmul_apply [AddGroup A] [IsTopologicalAddGroup A] {f₀ f₁ : C(X, A)}
    (F : f₀.Homotopy f₁) (z : ℤ) (p : I × X) : zsmul F z p = z • F p := by rfl

end Additive

end Homotopy

namespace Homotopic

section Additive

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- Pointwise addition of continuous maps into a space with continuous addition preserves free
homotopy. -/
theorem add [Add A] [ContinuousAdd A] {f₀ f₁ g₀ g₁ : C(X, A)} (hf : f₀.Homotopic f₁)
    (hg : g₀.Homotopic g₁) : (f₀ + g₀).Homotopic (f₁ + g₁) :=
  hf.map2 Homotopy.add hg

/-- Pointwise negation of continuous maps into a space with continuous negation preserves free
homotopy. -/
theorem neg [Neg A] [ContinuousNeg A] {f₀ f₁ : C(X, A)} (hf : f₀.Homotopic f₁) :
    (-f₀).Homotopic (-f₁) :=
  hf.map Homotopy.neg

/-- Pointwise subtraction of continuous maps into a space with continuous subtraction preserves
free homotopy. -/
theorem sub [Sub A] [ContinuousSub A] {f₀ f₁ g₀ g₁ : C(X, A)} (hf : f₀.Homotopic f₁)
    (hg : g₀.Homotopic g₁) : (f₀ - g₀).Homotopic (f₁ - g₁) :=
  hf.map2 Homotopy.sub hg

/-- Pointwise natural-number scalar multiples of continuous maps into an additive monoid with
continuous addition preserve free homotopy. -/
theorem nsmul [AddMonoid A] [ContinuousAdd A] {f₀ f₁ : C(X, A)} (hf : f₀.Homotopic f₁) (n : ℕ) :
    (n • f₀).Homotopic (n • f₁) :=
  hf.map fun F ↦ Homotopy.nsmul F n

/-- Pointwise integer scalar multiples of continuous maps into a topological additive group
preserve free homotopy. -/
theorem zsmul [AddGroup A] [IsTopologicalAddGroup A] {f₀ f₁ : C(X, A)} (hf : f₀.Homotopic f₁)
    (z : ℤ) : (z • f₀).Homotopic (z • f₁) :=
  hf.map fun F ↦ Homotopy.zsmul F z

end Additive

section Prod

/-- Two paired continuous maps into a product space `Y × Z` are freely homotopic if and only if
both coordinate maps are freely homotopic. -/
theorem prodMk_iff {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₁ g₁ : C(X, Y)} {f₂ g₂ : C(X, Z)} :
    (f₁.prodMk f₂).Homotopic (g₁.prodMk g₂) ↔ f₁.Homotopic g₁ ∧ f₂.Homotopic g₂ :=
  ⟨fun h ↦ ⟨(_root_.ContinuousMap.Homotopic.refl _root_.ContinuousMap.fst).comp h,
      (_root_.ContinuousMap.Homotopic.refl _root_.ContinuousMap.snd).comp h⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.map2 _root_.ContinuousMap.Homotopy.prod h₂⟩

end Prod

/-! ### 2. Additive group, ring, First Isomorphism, and product structures on `[X, Y]` -/

namespace Quotient

open _root_.ContinuousMap.Homotopic.Quotient

section MulKer

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- A continuous map into a topological group lies in the kernel of `mkMulHom X G` if and only if
it is freely homotopic to the constant map `1`. -/
@[grind =] theorem mem_ker_mkMulHom_iff {f : C(X, G)} :
    f ∈ (mkMulHom X G).ker ↔ f.Homotopic 1 :=
  MonoidHom.mem_ker.trans mk_eq_one_iff

variable (X G) in
/-- First Isomorphism group equivalence `C(X, G) ⧸ (mkMulHom X G).ker ≃* [X, G]` for a topological
group `G`. -/
def quotientKerMulEquiv :
    C(X, G) ⧸ (mkMulHom X G).ker ≃* _root_.ContinuousMap.Homotopic.Quotient X G where
  __ := QuotientGroup.kerLift (mkMulHom X G)
  invFun := _root_.Quotient.lift QuotientGroup.mk fun f g h ↦
    QuotientGroup.eq.mpr <| by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mkMulHom_apply, mkMulHom_apply, sound h,
        inv_mul_cancel]
  left_inv q := by induction q using QuotientGroup.induction_on with | H f => rfl
  right_inv q := by induction q with | h f => rfl

@[simp, grind =] theorem quotientKerMulEquiv_mk (f : C(X, G)) :
    quotientKerMulEquiv X G (QuotientGroup.mk f) = mk f := by rfl

@[simp, grind =] theorem quotientKerMulEquiv_symm_mk (f : C(X, G)) :
    (quotientKerMulEquiv X G).symm (mk f) = QuotientGroup.mk f := by rfl

end MulKer

section AddGroup

variable {X X' X'' A : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace A] [AddGroup A] [IsTopologicalAddGroup A]

/-- Pointwise addition, negation, subtraction, and scalar multiples endow `[X, A]` with an additive
group structure whenever `A` is a topological additive group. -/
instance instAddGroup : AddGroup (_root_.ContinuousMap.Homotopic.Quotient X A) where
  zero := mk 0
  add := _root_.Quotient.map₂ (· + ·) fun _ _ hf _ _ hg ↦ Homotopic.add hf hg
  neg := _root_.Quotient.map (- ·) fun _ _ hf ↦ Homotopic.neg hf
  sub := _root_.Quotient.map₂ (· - ·) fun _ _ hf _ _ hg ↦ Homotopic.sub hf hg
  nsmul n := _root_.Quotient.map (n • ·) fun _ _ hf ↦ Homotopic.nsmul hf n
  zsmul z := _root_.Quotient.map (z • ·) fun _ _ hf ↦ Homotopic.zsmul hf z
  add_assoc q₁ q₂ q₃ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    induction q₃ with | h k => exact congrArg mk (add_assoc f g k)
  zero_add q := by induction q with | h f => exact congrArg mk (zero_add f)
  add_zero q := by induction q with | h f => exact congrArg mk (add_zero f)
  neg_add_cancel q := by induction q with | h f => exact congrArg mk (neg_add_cancel f)
  sub_eq_add_neg q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
      exact congrArg mk (sub_eq_add_neg f g)
  nsmul_zero q := by induction q with | h f => exact congrArg mk (zero_nsmul f)
  nsmul_succ n q := by induction q with | h f => exact congrArg mk (succ_nsmul f n)
  zsmul_zero' q := by induction q with | h f => exact congrArg mk (zero_zsmul f)
  zsmul_succ' n q := by induction q with | h f => exact congrArg mk (SubNegMonoid.zsmul_succ' n f)
  zsmul_neg' n q := by induction q with | h f => exact congrArg mk (SubNegMonoid.zsmul_neg' n f)

@[simp, grind =] theorem mk_zero : mk (0 : C(X, A)) = 0 := by rfl

@[simp, grind =] theorem mk_add (f g : C(X, A)) : mk (f + g) = mk f + mk g := by rfl

@[simp, grind =] theorem mk_neg (f : C(X, A)) : mk (-f) = -mk f := by rfl

@[simp, grind =] theorem mk_sub (f g : C(X, A)) : mk (f - g) = mk f - mk g := by rfl

@[simp, grind =] theorem mk_nsmul (n : ℕ) (f : C(X, A)) : mk (n • f) = n • mk f := by rfl

@[simp, grind =] theorem mk_zsmul (z : ℤ) (f : C(X, A)) : mk (z • f) = z • mk f := by rfl

/-- A continuous map into a topological additive group represents `0` in `[X, A]` if and only if it
is freely homotopic to the constant map `0`. -/
@[simp, grind =] theorem mk_eq_zero_iff {f : C(X, A)} : mk f = 0 ↔ f.Homotopic 0 := eq

variable (X A) in
/-- The canonical quotient additive homomorphism `C(X, A) →+ [X, A]` sending `f` to `[f]`. -/
def mkAddHom : C(X, A) →+ _root_.ContinuousMap.Homotopic.Quotient X A where
  toFun := mk
  map_zero' := by rfl
  map_add' _ _ := by rfl

variable (X A) in
theorem mkAddHom_def : ⇑(mkAddHom X A) = mk := by rfl

@[simp, grind =] theorem mkAddHom_apply (f : C(X, A)) : mkAddHom X A f = mk f := by rfl

/-- The quotient additive homomorphism `PaperLib.ContinuousMap.Homotopic.Quotient.mkAddHom X A` is
surjective. -/
theorem mkAddHom_surjective : Function.Surjective (mkAddHom X A) := mk_surjective

/-- A continuous map into a topological additive group lies in the kernel of `mkAddHom X A` if and
only if it is freely homotopic to the constant map `0`. -/
@[grind =] theorem mem_ker_mkAddHom_iff {f : C(X, A)} :
    f ∈ (mkAddHom X A).ker ↔ f.Homotopic 0 :=
  AddMonoidHom.mem_ker.trans mk_eq_zero_iff

variable (X A) in
/-- First Isomorphism additive-group equivalence `C(X, A) ⧸ (mkAddHom X A).ker ≃+ [X, A]` for a
topological additive group `A`. -/
def quotientKerAddEquiv :
    C(X, A) ⧸ (mkAddHom X A).ker ≃+ _root_.ContinuousMap.Homotopic.Quotient X A where
  __ := QuotientAddGroup.kerLift (mkAddHom X A)
  invFun := _root_.Quotient.lift QuotientAddGroup.mk fun f g h ↦
    QuotientAddGroup.eq.mpr <| by
      rw [AddMonoidHom.mem_ker, map_add, map_neg, mkAddHom_apply, mkAddHom_apply, sound h,
        neg_add_cancel]
  left_inv q := by induction q using QuotientAddGroup.induction_on with | H f => rfl
  right_inv q := by induction q with | h f => rfl

@[simp] theorem quotientKerAddEquiv_mk (f : C(X, A)) :
    quotientKerAddEquiv X A (QuotientAddGroup.mk f) = mk f := by rfl

@[simp] theorem quotientKerAddEquiv_symm_mk (f : C(X, A)) :
    (quotientKerAddEquiv X A).symm (mk f) = QuotientAddGroup.mk f := by rfl

/-- Contravariant precomposition `[X, A] →+ [X', A]` as an additive homomorphism when `A` is a
topological additive group. -/
def precompAddHom (φ : C(X', X)) :
    _root_.ContinuousMap.Homotopic.Quotient X A →+
      _root_.ContinuousMap.Homotopic.Quotient X' A where
  toFun := compLeft φ
  map_zero' := by rfl
  map_add' q₁ q₂ := by induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g => rfl

theorem precompAddHom_def (φ : C(X', X)) : ⇑(precompAddHom (A := A) φ) = compLeft φ := by rfl

theorem precompAddHom_apply (φ : C(X', X)) (q : _root_.ContinuousMap.Homotopic.Quotient X A) :
    precompAddHom φ q = compLeft φ q := by rfl

@[simp, grind =] theorem precompAddHom_mk (φ : C(X', X)) (f : C(X, A)) :
    precompAddHom φ (mk f) = mk (f.comp φ) := by rfl

/-- Precomposition along the identity map is the identity additive homomorphism on `[X, A]`. -/
@[simp] theorem precompAddHom_id :
    precompAddHom (A := A) (.id X) =
      AddMonoidHom.id (_root_.ContinuousMap.Homotopic.Quotient X A) := by
  ext q; exact compLeft_id q

/-- Contravariant functoriality of `PaperLib.ContinuousMap.Homotopic.Quotient.precompAddHom`. -/
theorem precompAddHom_comp (φ : C(X', X)) (φ' : C(X'', X')) :
    precompAddHom (A := A) (φ.comp φ') = (precompAddHom φ').comp (precompAddHom φ) := by
  ext q; exact compLeft_comp φ φ' q

/-- Freely homotopic domain maps induce equal additive homomorphisms on `[X, A]`. -/
theorem precompAddHom_congr {φ₁ φ₂ : C(X', X)} (h : φ₁.Homotopic φ₂) :
    precompAddHom (A := A) φ₁ = precompAddHom φ₂ := by
  ext q; exact compLeft_congr h q

end AddGroup

section AddCommGroup

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] [AddCommGroup A]
  [IsTopologicalAddGroup A]

/-- Pointwise addition endows `[X, A]` with a commutative additive group structure whenever `A` is
a commutative topological additive group. -/
instance instAddCommGroup :
    AddCommGroup (_root_.ContinuousMap.Homotopic.Quotient X A) where
  __ := instAddGroup
  add_comm q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g => exact congrArg mk (add_comm f g)

end AddCommGroup

section Ring

variable {X X' X'' R : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace R] [Ring R] [IsTopologicalRing R]

/-- Pointwise ring operations endow `[X, R]` with an associative unital ring structure whenever `R`
is a topological ring. -/
instance instRing : Ring (_root_.ContinuousMap.Homotopic.Quotient X R) where
  __ := instAddCommGroup
  one := mk 1
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ hf _ _ hg ↦
    _root_.ContinuousMap.Homotopic.mul hf hg
  npow n := _root_.Quotient.map (· ^ n) fun _ _ hf ↦
    _root_.ContinuousMap.Homotopic.pow hf n
  natCast n := mk n
  intCast z := mk z
  mul_assoc q₁ q₂ q₃ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    induction q₃ with | h k => exact congrArg mk (mul_assoc f g k)
  one_mul q := by induction q with | h f => exact congrArg mk (one_mul f)
  mul_one q := by induction q with | h f => exact congrArg mk (mul_one f)
  zero_mul q := by induction q with | h f => exact congrArg mk (zero_mul f)
  mul_zero q := by induction q with | h f => exact congrArg mk (mul_zero f)
  left_distrib q₁ q₂ q₃ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    induction q₃ with | h k => exact congrArg mk (left_distrib f g k)
  right_distrib q₁ q₂ q₃ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    induction q₃ with | h k => exact congrArg mk (right_distrib f g k)
  npow_zero q := by induction q with | h f => exact congrArg mk (pow_zero f)
  npow_succ n q := by induction q with | h f => exact congrArg mk (pow_succ f n)
  natCast_zero := congrArg mk Nat.cast_zero
  natCast_succ n := congrArg mk (Nat.cast_succ n)
  intCast_ofNat n := congrArg mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg mk (Int.cast_negSucc n)

@[simp, grind =] theorem mk_natCast (n : ℕ) : mk (n : C(X, R)) = n := by rfl

@[simp, grind =] theorem mk_intCast (z : ℤ) : mk (z : C(X, R)) = z := by rfl

variable (X R) in
/-- The canonical quotient ring homomorphism `C(X, R) →+* [X, R]` sending `f` to `[f]`. -/
def mkRingHom : C(X, R) →+* _root_.ContinuousMap.Homotopic.Quotient X R where
  toFun := mk
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

variable (X R) in
theorem mkRingHom_def : ⇑(mkRingHom X R) = mk := by rfl

@[simp, grind =] theorem mkRingHom_apply (f : C(X, R)) : mkRingHom X R f = mk f := by rfl

/-- The quotient ring homomorphism `PaperLib.ContinuousMap.Homotopic.Quotient.mkRingHom X R` is
surjective. -/
theorem mkRingHom_surjective : Function.Surjective (mkRingHom X R) := mk_surjective

/-- A continuous map into a topological ring lies in the kernel ideal of `mkRingHom X R` if and
only if it is freely homotopic to the constant map `0`. -/
@[grind =] theorem mem_ker_mkRingHom_iff {f : C(X, R)} :
    f ∈ RingHom.ker (mkRingHom X R) ↔ f.Homotopic 0 :=
  RingHom.mem_ker.trans mk_eq_zero_iff

variable (X R) in
/-- First Isomorphism ring equivalence `C(X, R) ⧸ RingHom.ker (mkRingHom X R) ≃+* [X, R]` for a
topological ring `R`. -/
def quotientKerRingEquiv :
    C(X, R) ⧸ RingHom.ker (mkRingHom X R) ≃+* _root_.ContinuousMap.Homotopic.Quotient X R where
  __ := RingHom.kerLift (mkRingHom X R)
  invFun := _root_.Quotient.lift (Ideal.Quotient.mk (RingHom.ker (mkRingHom X R))) fun f g h ↦
    Ideal.Quotient.eq.mpr <| by
      rw [RingHom.mem_ker, map_sub, mkRingHom_apply, mkRingHom_apply, sound h, sub_self]
  left_inv q := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  right_inv q := by induction q with | h f => rfl

@[simp] theorem quotientKerRingEquiv_mk (f : C(X, R)) :
    quotientKerRingEquiv X R (Ideal.Quotient.mk (RingHom.ker (mkRingHom X R)) f) = mk f := by rfl

@[simp] theorem quotientKerRingEquiv_symm_mk (f : C(X, R)) :
    (quotientKerRingEquiv X R).symm (mk f) =
      Ideal.Quotient.mk (RingHom.ker (mkRingHom X R)) f := by rfl

/-- Contravariant precomposition `[X, R] →+* [X', R]` as a ring homomorphism when `R` is a
topological ring. -/
def precompRingHom (φ : C(X', X)) :
    _root_.ContinuousMap.Homotopic.Quotient X R →+*
      _root_.ContinuousMap.Homotopic.Quotient X' R where
  toFun := compLeft φ
  map_one' := by rfl
  map_mul' q₁ q₂ := by induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g => rfl
  map_zero' := by rfl
  map_add' q₁ q₂ := by induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g => rfl

theorem precompRingHom_def (φ : C(X', X)) : ⇑(precompRingHom (R := R) φ) = compLeft φ := by rfl

theorem precompRingHom_apply (φ : C(X', X)) (q : _root_.ContinuousMap.Homotopic.Quotient X R) :
    precompRingHom φ q = compLeft φ q := by rfl

@[simp, grind =] theorem precompRingHom_mk (φ : C(X', X)) (f : C(X, R)) :
    precompRingHom φ (mk f) = mk (f.comp φ) := by rfl

/-- Precomposition along the identity map is the identity ring homomorphism on `[X, R]`. -/
@[simp] theorem precompRingHom_id :
    precompRingHom (R := R) (.id X) =
      RingHom.id (_root_.ContinuousMap.Homotopic.Quotient X R) := by
  ext q; exact compLeft_id q

/-- Contravariant functoriality of `PaperLib.ContinuousMap.Homotopic.Quotient.precompRingHom`. -/
theorem precompRingHom_comp (φ : C(X', X)) (φ' : C(X'', X')) :
    precompRingHom (R := R) (φ.comp φ') = (precompRingHom φ').comp (precompRingHom φ) := by
  ext q; exact compLeft_comp φ φ' q

/-- Freely homotopic domain maps induce equal ring homomorphisms on `[X, R]`. -/
theorem precompRingHom_congr {φ₁ φ₂ : C(X', X)} (h : φ₁.Homotopic φ₂) :
    precompRingHom (R := R) φ₁ = precompRingHom φ₂ := by
  ext q; exact compLeft_congr h q

end Ring

section CommRing

variable {X R : Type*} [TopologicalSpace X] [TopologicalSpace R] [CommRing R]
  [IsTopologicalRing R]

/-- Pointwise ring operations endow `[X, R]` with a commutative ring structure whenever `R` is a
commutative topological ring. -/
instance instCommRing : CommRing (_root_.ContinuousMap.Homotopic.Quotient X R) where
  __ := instRing
  mul_comm q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g => exact congrArg mk (mul_comm f g)

end CommRing

/-! ### 3. Target-product equivalences and algebraic isomorphisms -/

section TargetProd

/-- Canonical bijection `[X, Y × Z] ≃ [X, Y] × [X, Z]` for arbitrary topological spaces `X`, `Y`,
and `Z`, sending `[f]` to `([fst ∘ f], [snd ∘ f])` with inverse `([f₁], [f₂]) ↦ [f₁.prodMk f₂]`. -/
def prodEquiv (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    _root_.ContinuousMap.Homotopic.Quotient X (Y × Z) ≃
      _root_.ContinuousMap.Homotopic.Quotient X Y ×
        _root_.ContinuousMap.Homotopic.Quotient X Z where
  toFun q := (compRight _root_.ContinuousMap.fst q, compRight _root_.ContinuousMap.snd q)
  invFun p :=
    _root_.Quotient.map₂ _root_.ContinuousMap.prodMk
      (fun _ _ h₁ _ _ h₂ ↦ prodMk_iff.mpr ⟨h₁, h₂⟩) p.1 p.2
  left_inv q := by
    induction q with | h f =>
    exact congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl)
  right_inv p := by
    rcases p with ⟨q₁, q₂⟩
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f₁ f₂ =>
    exact Prod.ext (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))
      (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))

theorem prodEquiv_def (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (q : _root_.ContinuousMap.Homotopic.Quotient X (Y × Z)) :
    prodEquiv X Y Z q =
      (compRight _root_.ContinuousMap.fst q, compRight _root_.ContinuousMap.snd q) := by rfl

@[simp, grind =] theorem prodEquiv_mk {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y × Z)) :
    prodEquiv X Y Z (mk f) =
      (mk (_root_.ContinuousMap.fst.comp f), mk (_root_.ContinuousMap.snd.comp f)) := by rfl

@[simp, grind =] theorem prodEquiv_symm_mk {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f₁ : C(X, Y)) (f₂ : C(X, Z)) :
    (prodEquiv X Y Z).symm (mk f₁, mk f₂) = mk (f₁.prodMk f₂) := by rfl

/-- Canonical group isomorphism `[X, G × H] ≃* [X, G] × [X, H]` for topological groups `G` and `H`
and any topological space `X`. -/
def prodMulEquiv (X G H : Type*) [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace H]
    [Group G] [IsTopologicalGroup G] [Group H] [IsTopologicalGroup H] :
    _root_.ContinuousMap.Homotopic.Quotient X (G × H) ≃*
      _root_.ContinuousMap.Homotopic.Quotient X G ×
        _root_.ContinuousMap.Homotopic.Quotient X H where
  __ := prodEquiv X G H
  map_mul' q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    exact Prod.ext (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))
      (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))

theorem prodMulEquiv_def (X G H : Type*) [TopologicalSpace X] [TopologicalSpace G]
    [TopologicalSpace H] [Group G] [IsTopologicalGroup G] [Group H] [IsTopologicalGroup H] :
    (prodMulEquiv X G H).toEquiv = prodEquiv X G H := by rfl

@[simp, grind =] theorem prodMulEquiv_mk {X G H : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [TopologicalSpace H] [Group G] [IsTopologicalGroup G] [Group H]
    [IsTopologicalGroup H] (f : C(X, G × H)) :
    prodMulEquiv X G H (mk f) =
      (mk (_root_.ContinuousMap.fst.comp f), mk (_root_.ContinuousMap.snd.comp f)) := by rfl

@[simp, grind =] theorem prodMulEquiv_symm_mk {X G H : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [TopologicalSpace H] [Group G] [IsTopologicalGroup G] [Group H]
    [IsTopologicalGroup H] (f₁ : C(X, G)) (f₂ : C(X, H)) :
    (prodMulEquiv X G H).symm (mk f₁, mk f₂) = mk (f₁.prodMk f₂) := by rfl

/-- Canonical additive group isomorphism `[X, A × B] ≃+ [X, A] × [X, B]` for topological additive
groups `A` and `B` and any topological space `X`. -/
def prodAddEquiv (X A B : Type*) [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    [AddGroup A] [IsTopologicalAddGroup A] [AddGroup B] [IsTopologicalAddGroup B] :
    _root_.ContinuousMap.Homotopic.Quotient X (A × B) ≃+
      _root_.ContinuousMap.Homotopic.Quotient X A ×
        _root_.ContinuousMap.Homotopic.Quotient X B where
  __ := prodEquiv X A B
  map_add' q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    exact Prod.ext (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))
      (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))

theorem prodAddEquiv_def (X A B : Type*) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [AddGroup A] [IsTopologicalAddGroup A] [AddGroup B]
    [IsTopologicalAddGroup B] :
    (prodAddEquiv X A B).toEquiv = prodEquiv X A B := by rfl

@[simp, grind =] theorem prodAddEquiv_mk {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] [AddGroup A] [IsTopologicalAddGroup A] [AddGroup B]
    [IsTopologicalAddGroup B] (f : C(X, A × B)) :
    prodAddEquiv X A B (mk f) =
      (mk (_root_.ContinuousMap.fst.comp f), mk (_root_.ContinuousMap.snd.comp f)) := by rfl

@[simp, grind =] theorem prodAddEquiv_symm_mk {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] [AddGroup A] [IsTopologicalAddGroup A] [AddGroup B]
    [IsTopologicalAddGroup B] (f₁ : C(X, A)) (f₂ : C(X, B)) :
    (prodAddEquiv X A B).symm (mk f₁, mk f₂) = mk (f₁.prodMk f₂) := by rfl

/-- Canonical ring isomorphism `[X, R × S] ≃+* [X, R] × [X, S]` for topological rings `R` and `S`
and any topological space `X`. -/
def prodRingEquiv (X R S : Type*) [TopologicalSpace X] [TopologicalSpace R] [TopologicalSpace S]
    [Ring R] [IsTopologicalRing R] [Ring S] [IsTopologicalRing S] :
    _root_.ContinuousMap.Homotopic.Quotient X (R × S) ≃+*
      _root_.ContinuousMap.Homotopic.Quotient X R ×
        _root_.ContinuousMap.Homotopic.Quotient X S where
  __ := prodEquiv X R S
  map_mul' q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    exact Prod.ext (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))
      (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))
  map_add' q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    exact Prod.ext (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))
      (congrArg mk (_root_.ContinuousMap.ext fun _ ↦ rfl))

theorem prodRingEquiv_def (X R S : Type*) [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace S] [Ring R] [IsTopologicalRing R] [Ring S] [IsTopologicalRing S] :
    (prodRingEquiv X R S).toEquiv = prodEquiv X R S := by rfl

@[simp, grind =] theorem prodRingEquiv_mk {X R S : Type*} [TopologicalSpace X]
    [TopologicalSpace R] [TopologicalSpace S] [Ring R] [IsTopologicalRing R] [Ring S]
    [IsTopologicalRing S] (f : C(X, R × S)) :
    prodRingEquiv X R S (mk f) =
      (mk (_root_.ContinuousMap.fst.comp f), mk (_root_.ContinuousMap.snd.comp f)) := by rfl

@[simp, grind =] theorem prodRingEquiv_symm_mk {X R S : Type*} [TopologicalSpace X]
    [TopologicalSpace R] [TopologicalSpace S] [Ring R] [IsTopologicalRing R] [Ring S]
    [IsTopologicalRing S] (f₁ : C(X, R)) (f₂ : C(X, S)) :
    (prodRingEquiv X R S).symm (mk f₁, mk f₂) = mk (f₁.prodMk f₂) := by rfl

end TargetProd

end Quotient

end Homotopic

/-! ### 4. Additive-group and ring equivalences induced by domain homotopy equivalences -/

namespace HomotopyEquiv

section AddGroup

variable {X X' X'' A : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace A] [AddGroup A] [IsTopologicalAddGroup A]

/-- A homotopy equivalence `e : X ≃ₕ X'` induces an additive group isomorphism
`[X, A] ≃+ [X', A]` for any topological additive group `A`, given forward by precomposition with
`e.invFun` and backward by precomposition with `e.toFun`. -/
def homotopicQuotientAddEquivLeft (e : X ≃ₕ X') :
    _root_.ContinuousMap.Homotopic.Quotient X A ≃+
      _root_.ContinuousMap.Homotopic.Quotient X' A where
  __ := e.symm.homotopicQuotientEquivLeft
  map_add' q₁ q₂ := (Homotopic.Quotient.precompAddHom e.invFun).map_add q₁ q₂

theorem homotopicQuotientAddEquivLeft_def (e : X ≃ₕ X') :
    (homotopicQuotientAddEquivLeft (A := A) e).toEquiv = e.symm.homotopicQuotientEquivLeft := by rfl

@[simp, grind =] theorem homotopicQuotientAddEquivLeft_apply (e : X ≃ₕ X')
    (q : _root_.ContinuousMap.Homotopic.Quotient X A) :
    homotopicQuotientAddEquivLeft e q = Homotopic.Quotient.precompAddHom e.invFun q := by rfl

@[simp, grind =] theorem homotopicQuotientAddEquivLeft_symm_apply (e : X ≃ₕ X')
    (q : _root_.ContinuousMap.Homotopic.Quotient X' A) :
    (homotopicQuotientAddEquivLeft e).symm q = Homotopic.Quotient.precompAddHom e.toFun q := by rfl

/-- The identity homotopy equivalence induces the identity additive group isomorphism on
`[X, A]`. -/
@[simp] theorem homotopicQuotientAddEquivLeft_refl :
    homotopicQuotientAddEquivLeft (A := A) (_root_.ContinuousMap.HomotopyEquiv.refl X) =
      AddEquiv.refl _ := by
  ext q; exact _root_.ContinuousMap.Homotopic.Quotient.compLeft_id q

/-- Transitivity of domain homotopy equivalences corresponds to composition of additive group
isomorphisms on `[X, A]`. -/
theorem homotopicQuotientAddEquivLeft_trans (e₁ : X ≃ₕ X') (e₂ : X' ≃ₕ X'') :
    homotopicQuotientAddEquivLeft (A := A) (e₁.trans e₂) =
      (homotopicQuotientAddEquivLeft e₁).trans (homotopicQuotientAddEquivLeft e₂) := by
  ext q; exact _root_.ContinuousMap.Homotopic.Quotient.compLeft_comp e₁.invFun e₂.invFun q

end AddGroup

section Ring

variable {X X' X'' R : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace R] [Ring R] [IsTopologicalRing R]

/-- A homotopy equivalence `e : X ≃ₕ X'` induces a ring isomorphism `[X, R] ≃+* [X', R]` for any
topological ring `R`, given forward by precomposition with `e.invFun` and backward by
precomposition with `e.toFun`. -/
def homotopicQuotientRingEquivLeft (e : X ≃ₕ X') :
    _root_.ContinuousMap.Homotopic.Quotient X R ≃+*
      _root_.ContinuousMap.Homotopic.Quotient X' R where
  __ := e.symm.homotopicQuotientEquivLeft
  map_mul' q₁ q₂ := (Homotopic.Quotient.precompRingHom e.invFun).map_mul q₁ q₂
  map_add' q₁ q₂ := (Homotopic.Quotient.precompRingHom e.invFun).map_add q₁ q₂

theorem homotopicQuotientRingEquivLeft_def (e : X ≃ₕ X') :
    (homotopicQuotientRingEquivLeft (R := R) e).toEquiv = e.symm.homotopicQuotientEquivLeft := by
      rfl

@[simp, grind =] theorem homotopicQuotientRingEquivLeft_apply (e : X ≃ₕ X')
    (q : _root_.ContinuousMap.Homotopic.Quotient X R) :
    homotopicQuotientRingEquivLeft e q = Homotopic.Quotient.precompRingHom e.invFun q := by rfl

@[simp, grind =] theorem homotopicQuotientRingEquivLeft_symm_apply (e : X ≃ₕ X')
    (q : _root_.ContinuousMap.Homotopic.Quotient X' R) :
    (homotopicQuotientRingEquivLeft e).symm q = Homotopic.Quotient.precompRingHom e.toFun q := by
      rfl

/-- The identity homotopy equivalence induces the identity ring isomorphism on `[X, R]`. -/
@[simp] theorem homotopicQuotientRingEquivLeft_refl :
    homotopicQuotientRingEquivLeft (R := R) (_root_.ContinuousMap.HomotopyEquiv.refl X) =
      RingEquiv.refl _ := by
  ext q; exact _root_.ContinuousMap.Homotopic.Quotient.compLeft_id q

/-- Transitivity of domain homotopy equivalences corresponds to composition of ring isomorphisms on
`[X, R]`. -/
theorem homotopicQuotientRingEquivLeft_trans (e₁ : X ≃ₕ X') (e₂ : X' ≃ₕ X'') :
    homotopicQuotientRingEquivLeft (R := R) (e₁.trans e₂) =
      (homotopicQuotientRingEquivLeft e₁).trans (homotopicQuotientRingEquivLeft e₂) := by
  ext q; exact _root_.ContinuousMap.Homotopic.Quotient.compLeft_comp e₁.invFun e₂.invFun q

end Ring

end HomotopyEquiv

/-! ### 5. Contractible-target vanishing -/

section ContractibleTarget

/-- Any two continuous maps from any topological space into a contractible target space are freely
homotopic. -/
theorem homotopic_of_contractibleSpace_target {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] (f g : C(X, Y)) : f.Homotopic g := by
  obtain ⟨y₀, hy₀⟩ := id_nullhomotopic Y
  have hf : f.Homotopic (.const X y₀) := by simpa using hy₀.comp (.refl f)
  have hg : g.Homotopic (.const X y₀) := by simpa using hy₀.comp (.refl g)
  exact hf.trans hg.symm

namespace Homotopic.Quotient

/-- When the target `Y` is contractible, the free homotopy quotient `[X, Y]` is a subsingleton for
every topological space `X`. -/
instance instSubsingletonOfContractibleTarget {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] :
    Subsingleton (_root_.ContinuousMap.Homotopic.Quotient X Y) where
  allEq q₁ q₂ := by
    induction q₁, q₂ using _root_.Quotient.ind₂ with | h f g =>
    exact _root_.ContinuousMap.Homotopic.Quotient.sound
      (homotopic_of_contractibleSpace_target f g)

end Homotopic.Quotient

end ContractibleTarget

end ContinuousMap

/-! ### 6. Contractibility criterion for topological rings and nontriviality of homotopy rings -/

/-- A topological space `R` equipped with `0`, `1`, and continuous multiplication satisfying
`0 * r = 0` and `1 * r = r` (in particular, any topological semiring or topological ring) is
contractible if and only if `0` and `1` can be joined by a continuous path in `R`. -/
theorem contractibleSpace_iff_joined_zero_one {R : Type*} [TopologicalSpace R]
    [MulZeroOneClass R] [ContinuousMul R] : ContractibleSpace R ↔ Joined (0 : R) (1 : R) := by
  constructor
  · intro _
    exact PathConnectedSpace.joined (0 : R) 1
  · rintro ⟨γ⟩
    refine (contractible_iff_id_nullhomotopic R).mpr ⟨0, _root_.ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p ↦ γ p.1 * p.2
      continuous_toFun := (γ.continuous.comp continuous_fst).mul continuous_snd
      map_zero_left := fun r ↦ by simp [γ.source]
      map_one_left := fun r ↦ by simp [γ.target] }⟩⟩

namespace ContinuousMap

/-- Over a nonempty domain `X`, if `R` is a non-contractible topological ring, then the constant
maps `1` and `0` in `C(X, R)` are not freely homotopic. -/
theorem not_homotopic_one_zero_of_not_contractibleSpace {X R : Type*} [TopologicalSpace X]
    [Nonempty X] [TopologicalSpace R] [Ring R] [IsTopologicalRing R]
    (hR : ¬ ContractibleSpace R) : ¬ (1 : C(X, R)).Homotopic 0 := by
  rintro ⟨F⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact hR (contractibleSpace_iff_joined_zero_one.mpr ⟨(F.evalAt x₀).symm⟩)

namespace Homotopic.Quotient

/-- Over a nonempty domain `X`, if `R` is a non-contractible topological ring, then the free
homotopy ring `[X, R]` is nontrivial. -/
theorem nontrivial_of_not_contractibleSpace {X R : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace R] [Ring R] [IsTopologicalRing R] (hR : ¬ ContractibleSpace R) :
    Nontrivial (_root_.ContinuousMap.Homotopic.Quotient X R) :=
  ⟨1, 0, fun h ↦ not_homotopic_one_zero_of_not_contractibleSpace hR
    (_root_.ContinuousMap.Homotopic.Quotient.eq.mp h)⟩

end Homotopic.Quotient

end ContinuousMap

private lemma not_contractibleSpace_of_discrete {R : Type*} [TopologicalSpace R]
    [DiscreteTopology R] [MulZeroOneClass R] [Nontrivial R] : ¬ ContractibleSpace R := by
  intro hR
  obtain ⟨γ⟩ := contractibleSpace_iff_joined_zero_one.mp hR
  exact zero_ne_one
    (γ.source.symm.trans ((γ.continuous.isConst_of_preconnectedSpace 0 1).trans γ.target))

/-- The discrete topological ring `ℤ` is not a contractible space. -/
theorem not_contractibleSpace_int : ¬ ContractibleSpace ℤ :=
  not_contractibleSpace_of_discrete

/-- The discrete topological ring `ZMod 2` is not a contractible space. -/
theorem not_contractibleSpace_zmod_two : ¬ ContractibleSpace (ZMod 2) :=
  not_contractibleSpace_of_discrete

namespace ContinuousMap.Homotopic.Quotient

/-- Over any nonempty topological space `X`, the free homotopy ring `[X, ℤ]` is nontrivial. -/
instance instNontrivialInt {X : Type*} [TopologicalSpace X] [Nonempty X] :
    Nontrivial (_root_.ContinuousMap.Homotopic.Quotient X ℤ) :=
  nontrivial_of_not_contractibleSpace not_contractibleSpace_int

/-- Over any nonempty topological space `X`, the free homotopy ring `[X, ZMod 2]` is nontrivial. -/
instance instNontrivialZModTwo {X : Type*} [TopologicalSpace X] [Nonempty X] :
    Nontrivial (_root_.ContinuousMap.Homotopic.Quotient X (ZMod 2)) :=
  nontrivial_of_not_contractibleSpace not_contractibleSpace_zmod_two

end ContinuousMap.Homotopic.Quotient

end PaperLib

end
