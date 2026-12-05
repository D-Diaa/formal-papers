module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Convolution Algebras of One-Dimensional Subshifts

Constructs Nekrashevych's convolution algebra (Steinberg algebra) attached to the transformation
groupoid `ℤ × X` of a `ℤ`-subshift `X : SymbolicDynamics.FullShift.Subshift α ℤ` over an arbitrary
base ring `R`, without imposing `[TopologicalSpace R]` (avoiding any topology diamond on `R`).

## Main declarations

* `PaperLib.Algebra.SubshiftConvolutionAlgebra`: functions `f : ℤ × X → R` locally constant on each
  slice and nonzero on finitely many slices, with `FunLike`, `@[ext]`, `supportSlice`, `Semiring`,
  `Ring`, `Algebra R`, and `Nontrivial` instances.
* `PaperLib.Algebra.SubshiftConvolutionAlgebra.continuous_and_hasCompactSupport_iff`: topological
  equivalence with continuous compactly supported maps `ℤ × X → R` when `R` is discrete and `X` is
  compact.
* `sliceIndicator`, `shiftPow`, `shiftGen`, `shiftInvGen`, `symbolGen`, `cylinderSet`,
  `cylinderIndicator`: slice/cylinder indicators, generators, and convolution identities.
* `homogeneousSubmodule`: `ℤ`-grading with `DirectSum.Decomposition`, `GradedAlgebra`, and
  injective `Polynomial.aeval (shiftGen R X)`.
* `genSubspace` (`V`), `cylinderFiltration` (`W_N`): generating subspace and bilateral cylinder
  filtration, with `W_N * W_M ≤ W_{N + M}`, `V ^ N ≤ W_N`, `W_N ≤ V ^ (7 * N + 1)`,
  `W_N ≤ V ^ (8 * N)` (`1 ≤ N`), `W_0 ≤ V ^ 1`, exhaustiveness, `Algebra.FiniteType`, and
  `cylinderFiltrationEquiv`.
* `constantSubshift`: concrete nontrivial witness on `Bool` over `ℚ`.
-/

public section

noncomputable section

open Set DirectSum SymbolicDynamics.FullShift

namespace PaperLib.Algebra

/-! ### Carrier and topological equivalence -/

/-- The convolution algebra (Steinberg algebra) attached to the transformation groupoid `ℤ × X`
of a `ℤ`-subshift `X`: functions `ℤ × X → R` locally constant on each integer slice and nonzero on
only finitely many slices. -/
structure SubshiftConvolutionAlgebra (R : Type*) [Zero R] {α : Type*} [TopologicalSpace α]
    (X : Subshift α ℤ) where
  /-- Underlying function on `ℤ × X`. -/
  toFun : ℤ × X → R
  /-- Each integer slice `x ↦ toFun (n, x)` is locally constant on `X`. -/
  locallyConstant_slice : ∀ n : ℤ, IsLocallyConstant (fun x : X ↦ toFun (n, x))
  /-- Only finitely many integer slices carry a nonzero value. -/
  finite_support_slice : {n : ℤ | ∃ x : X, toFun (n, x) ≠ 0}.Finite

namespace SubshiftConvolutionAlgebra

section Carrier
variable {R : Type*} [Zero R] {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ}

/-- Coercion to functions `ℤ × X → R`. -/
instance instFunLike : FunLike (SubshiftConvolutionAlgebra R X) (ℤ × X) R where
  coe := SubshiftConvolutionAlgebra.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SubshiftConvolutionAlgebra R X`. -/
@[ext] theorem ext {f g : SubshiftConvolutionAlgebra R X} (h : ∀ p : ℤ × X, f p = g p) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (toFun : ℤ × X → R)
    (hlc : ∀ n : ℤ, IsLocallyConstant (fun x : X ↦ toFun (n, x)))
    (hfin : {n : ℤ | ∃ x : X, toFun (n, x) ≠ 0}.Finite) (p : ℤ × X) :
    (⟨toFun, hlc, hfin⟩ : SubshiftConvolutionAlgebra R X) p = toFun p := rfl

/-- The finite set of integer slices on which `f` takes at least one nonzero value. -/
def supportSlice (f : SubshiftConvolutionAlgebra R X) : Finset ℤ := f.finite_support_slice.toFinset

theorem supportSlice_def (f : SubshiftConvolutionAlgebra R X) :
    f.supportSlice = f.finite_support_slice.toFinset := by rfl

@[grind =] theorem mem_supportSlice_iff {f : SubshiftConvolutionAlgebra R X} {n : ℤ} :
    n ∈ f.supportSlice ↔ ∃ x : X, f (n, x) ≠ 0 := f.finite_support_slice.mem_toFinset

/-- On any slice outside `f.supportSlice`, `f` vanishes identically. -/
theorem apply_eq_zero_of_notMem_supportSlice {f : SubshiftConvolutionAlgebra R X} {n : ℤ}
    (hn : n ∉ f.supportSlice) (x : X) : f (n, x) = 0 := by
  by_contra h; exact hn (mem_supportSlice_iff.mpr ⟨x, h⟩)

/-- **Topological characterization**: when `R` is discrete and `X` is compact, `f : ℤ × X → R` is
continuous with compact support iff each slice is locally constant and finitely many slices are
nonzero. -/
theorem continuous_and_hasCompactSupport_iff [TopologicalSpace R] [DiscreteTopology R]
    [CompactSpace X] {f : ℤ × X → R} : (Continuous f ∧ HasCompactSupport f) ↔
      (∀ n : ℤ, IsLocallyConstant (fun x : X ↦ f (n, x))) ∧
        {n : ℤ | ∃ x : X, f (n, x) ≠ 0}.Finite :=
  ⟨fun ⟨hf, hcs⟩ ↦ ⟨fun n ↦ (IsLocallyConstant.iff_continuous _).mpr
      (hf.comp (continuous_const.prodMk continuous_id)),
    (hcs.image continuous_fst).finite_of_discrete.subset fun n ⟨x, hx⟩ ↦
      ⟨(n, x), subset_tsupport f hx, rfl⟩⟩, fun ⟨hlc, hfin⟩ ↦
    ⟨(IsLocallyConstant.iff_continuous f).mp <| (IsLocallyConstant.iff_exists_open _).mpr
      fun ⟨n, x⟩ ↦ by
        obtain ⟨U, hUo, hxU, hUe⟩ := (hlc n).exists_open x
        exact ⟨({n} : Set ℤ) ×ˢ U, (isOpen_discrete _).prod hUo, ⟨rfl, hxU⟩,
          fun ⟨m, y⟩ ⟨hm, hy⟩ ↦ (show m = n from hm) ▸ hUe y hy⟩,
      (hfin.toFinset.finite_toSet.isCompact.prod isCompact_univ).of_isClosed_subset isClosed_closure
        (closure_minimal (fun ⟨n, x⟩ hx ↦ ⟨hfin.mem_toFinset.mpr ⟨x, hx⟩, trivial⟩)
          ((isClosed_discrete _).prod isClosed_univ))⟩⟩

/-- Every element of `SubshiftConvolutionAlgebra R X` is continuous when `R` is discrete. -/
theorem continuous [TopologicalSpace R] [DiscreteTopology R] [CompactSpace X]
    (f : SubshiftConvolutionAlgebra R X) : Continuous f :=
  (continuous_and_hasCompactSupport_iff.mpr ⟨f.locallyConstant_slice, f.finite_support_slice⟩).1

/-- Every element has compact support when `R` is discrete and `X` is compact. -/
theorem hasCompactSupport [TopologicalSpace R] [DiscreteTopology R] [CompactSpace X]
    (f : SubshiftConvolutionAlgebra R X) : HasCompactSupport f :=
  (continuous_and_hasCompactSupport_iff.mpr ⟨f.locallyConstant_slice, f.finite_support_slice⟩).2
end Carrier

/-! ### Algebraic structure: additive group, module, ring, and `R`-algebra -/

section AlgebraInstances
variable {R : Type*} {α : Type*} [TopologicalSpace α] {X : Subshift α ℤ}

/-- Zero element of `SubshiftConvolutionAlgebra R X`. -/
instance instZero [Zero R] : Zero (SubshiftConvolutionAlgebra R X) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ IsLocallyConstant.of_constant _ fun _ _ ↦ rfl, by simp⟩

@[simp, grind =] theorem zero_apply [Zero R] (p : ℤ × X) :
    (0 : SubshiftConvolutionAlgebra R X) p = 0 := rfl

@[simp] theorem supportSlice_zero [Zero R] :
    (0 : SubshiftConvolutionAlgebra R X).supportSlice = ∅ := by
  ext n; simp [mem_supportSlice_iff]

@[simp] theorem supportSlice_eq_empty_iff [Zero R] {f : SubshiftConvolutionAlgebra R X} :
    f.supportSlice = ∅ ↔ f = 0 :=
  ⟨fun h ↦ by ext ⟨n, x⟩; exact apply_eq_zero_of_notMem_supportSlice (by simp [h]) x,
    by rintro rfl; exact supportSlice_zero⟩

/-- Nontriviality whenever `R` is nontrivial and `X` is nonempty. -/
instance instNontrivial [Zero R] [Nontrivial R] [Nonempty X] :
    Nontrivial (SubshiftConvolutionAlgebra R X) := by
  obtain ⟨r, hr⟩ := exists_ne (0 : R); obtain ⟨x₀⟩ := ‹Nonempty X›
  let f : SubshiftConvolutionAlgebra R X := ⟨fun p ↦ if p.1 = 0 then r else 0,
    fun _ ↦ IsLocallyConstant.of_constant _ fun _ _ ↦ rfl,
    (finite_singleton 0).subset fun n ⟨_, hx⟩ ↦ by
      by_contra hne; exact hx (ite_eq_right (by simpa using hne))⟩
  exact ⟨f, 0, fun h ↦ hr (by simpa [f] using DFunLike.congr_fun h (0, x₀))⟩

/-- Pointwise scalar multiplication by any `S` with `[SMulZeroClass S R]`. -/
instance instSMul {S : Type*} [Zero R] [SMulZeroClass S R] :
    SMul S (SubshiftConvolutionAlgebra R X) where
  smul s f := ⟨fun p ↦ s • f p, fun n ↦ (f.locallyConstant_slice n).comp (s • ·),
    f.finite_support_slice.subset fun n ⟨x, hx⟩ ↦
      ⟨x, fun h ↦ hx (by have h' : f (n, x) = 0 := h; rw [h', smul_zero])⟩⟩

@[simp, grind =] theorem smul_apply {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (f : SubshiftConvolutionAlgebra R X) (p : ℤ × X) : (s • f) p = s • f p := rfl

/-- Slice support of a scalar multiple is contained in the slice support of the original element. -/
theorem supportSlice_smul_subset {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (f : SubshiftConvolutionAlgebra R X) : (s • f).supportSlice ⊆ f.supportSlice := fun n hn ↦ by
  obtain ⟨x, hx⟩ := mem_supportSlice_iff.mp hn
  exact mem_supportSlice_iff.mpr ⟨x, fun h ↦ hx (by rw [smul_apply, h, smul_zero])⟩

/-- Pointwise addition on `SubshiftConvolutionAlgebra R X`. -/
instance instAdd [AddZeroClass R] : Add (SubshiftConvolutionAlgebra R X) where
  add f g := ⟨fun p ↦ f p + g p,
    fun n ↦ (f.locallyConstant_slice n).comp₂ (g.locallyConstant_slice n) (· + ·),
    (f.finite_support_slice.union g.finite_support_slice).subset fun n ⟨x, hx⟩ ↦ by
      by_contra h; simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_not] at h
      have h1 : f (n, x) = 0 := h.1 x; have h2 : g (n, x) = 0 := h.2 x
      exact hx (by rw [h1, h2, add_zero])⟩

@[simp, grind =] theorem add_apply [AddZeroClass R] (f g : SubshiftConvolutionAlgebra R X)
    (p : ℤ × X) : (f + g) p = f p + g p := rfl

/-- Slice support of a sum is contained in the union of the slice supports. -/
theorem supportSlice_add_subset [AddZeroClass R] (f g : SubshiftConvolutionAlgebra R X) :
    (f + g).supportSlice ⊆ f.supportSlice ∪ g.supportSlice := fun n hn ↦ by
  rw [Finset.mem_union, mem_supportSlice_iff, mem_supportSlice_iff]
  obtain ⟨x, hx⟩ := mem_supportSlice_iff.mp hn
  by_contra h; push Not at h; exact hx (by rw [add_apply, h.1 x, h.2 x, add_zero])

/-- Additive commutative monoid structure on `SubshiftConvolutionAlgebra R X`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (SubshiftConvolutionAlgebra R X) where
  add_assoc _ _ _ := by ext p; exact add_assoc _ _ _
  zero_add _ := by ext p; exact zero_add _
  add_zero _ := by ext p; exact add_zero _
  add_comm _ _ := by ext p; exact add_comm _ _
  nsmul := (· • ·)
  nsmul_zero _ := by ext p; exact zero_nsmul _
  nsmul_succ _ _ := by ext p; exact succ_nsmul _ _

@[simp] theorem sum_apply [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → SubshiftConvolutionAlgebra R X) (p : ℤ × X) : (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise negation on `SubshiftConvolutionAlgebra R X`. -/
instance instNeg [AddGroup R] : Neg (SubshiftConvolutionAlgebra R X) where
  neg f := ⟨fun p ↦ -f p, fun n ↦ (f.locallyConstant_slice n).comp (- ·),
    f.finite_support_slice.subset fun n ⟨x, hx⟩ ↦
      ⟨x, fun h ↦ hx (by have h' : f (n, x) = 0 := h; rw [h', neg_zero])⟩⟩

@[simp, grind =] theorem neg_apply [AddGroup R] (f : SubshiftConvolutionAlgebra R X)
    (p : ℤ × X) : (-f) p = -f p := rfl

/-- Pointwise subtraction on `SubshiftConvolutionAlgebra R X`. -/
instance instSub [AddGroup R] : Sub (SubshiftConvolutionAlgebra R X) where
  sub f g := ⟨fun p ↦ f p - g p,
    fun n ↦ (f.locallyConstant_slice n).comp₂ (g.locallyConstant_slice n) (· - ·),
    (f.finite_support_slice.union g.finite_support_slice).subset fun n ⟨x, hx⟩ ↦ by
      by_contra h; simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_not] at h
      have h1 : f (n, x) = 0 := h.1 x; have h2 : g (n, x) = 0 := h.2 x
      exact hx (by rw [h1, h2, sub_zero])⟩

@[simp, grind =] theorem sub_apply [AddGroup R] (f g : SubshiftConvolutionAlgebra R X)
    (p : ℤ × X) : (f - g) p = f p - g p := rfl

/-- Additive commutative group structure on `SubshiftConvolutionAlgebra R X`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (SubshiftConvolutionAlgebra R X) where
  neg_add_cancel _ := by ext p; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext p; exact sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by ext p; exact zero_zsmul _
  zsmul_succ' n f := by ext p; exact SubNegMonoid.zsmul_succ' n (f p)
  zsmul_neg' n f := by ext p; exact SubNegMonoid.zsmul_neg' n (f p)

/-- Module structure over any `S` acting on `R`. -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (SubshiftConvolutionAlgebra R X) where
  one_smul _ := by ext p; exact one_smul S _
  mul_smul r s _ := by ext p; exact mul_smul r s _
  smul_zero r := by ext p; exact smul_zero r
  smul_add r _ _ := by ext p; exact smul_add r _ _
  add_smul r s _ := by ext p; exact add_smul r s _
  zero_smul _ := by ext p; exact zero_smul S _

/-- Multiplicative identity `1`, equal to `1` on `{0} × X` and `0` elsewhere. -/
instance instOne [Zero R] [One R] : One (SubshiftConvolutionAlgebra R X) where
  one := ⟨fun p ↦ if p.1 = 0 then 1 else 0, fun _ ↦ IsLocallyConstant.of_constant _ fun _ _ ↦ rfl,
    (finite_singleton 0).subset fun n ⟨_, hx⟩ ↦ by
      by_contra hne; exact hx (ite_eq_right (by simpa using hne))⟩

@[simp, grind =] theorem one_apply [Zero R] [One R] (p : ℤ × X) :
    (1 : SubshiftConvolutionAlgebra R X) p = if p.1 = 0 then 1 else 0 := rfl

/-- The slice support of `1` is contained in `{0}`. -/
theorem supportSlice_one_subset [Zero R] [One R] :
    (1 : SubshiftConvolutionAlgebra R X).supportSlice ⊆ {0} := fun n hn ↦ by
  obtain ⟨_, hx⟩ := mem_supportSlice_iff.mp hn
  by_contra hne; exact hx (ite_eq_right fun h ↦ hne (Finset.mem_singleton.mpr h))

/-- Groupoid convolution product corresponding to `(p, T^q x) · (q, x) = (p + q, x)` on `ℤ × X`. -/
instance instMul [NonUnitalNonAssocSemiring R] : Mul (SubshiftConvolutionAlgebra R X) where
  mul f g := ⟨fun p ↦ ∑ m ∈ f.supportSlice, f (m, X.restrictShift (p.1 - m) p.2) * g (p.1 - m, p.2),
    fun n ↦ by
      induction f.supportSlice using Finset.induction_on with
      | empty => simpa using IsLocallyConstant.of_constant (fun _ : X ↦ (0 : R)) fun _ _ ↦ rfl
      | insert a t ha ih =>
        have hterm : IsLocallyConstant
            (fun x : X ↦ f (a, X.restrictShift (n - a) x) * g (n - a, x)) :=
          ((f.locallyConstant_slice a).comp_continuous
            (X.continuous_restrictShift (n - a))).comp₂ (g.locallyConstant_slice (n - a)) (· * ·)
        simpa only [Finset.sum_insert ha] using hterm.comp₂ ih (· + ·),
    (f.supportSlice.biUnion fun m ↦ g.supportSlice.image (m + ·)).finite_toSet.subset
      fun n ⟨x, hx⟩ ↦ by
        obtain ⟨m, hm, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr
          ⟨n - m, mem_supportSlice_iff.mpr ⟨x, right_ne_zero_of_mul hterm⟩, add_sub_cancel m n⟩⟩⟩

@[simp, grind =] theorem mul_apply [NonUnitalNonAssocSemiring R]
    (f g : SubshiftConvolutionAlgebra R X) (n : ℤ) (x : X) : (f * g) (n, x) =
      ∑ m ∈ f.supportSlice, f (m, X.restrictShift (n - m) x) * g (n - m, x) := rfl

/-- Convolution evaluated over any finite superset `s` of `f.supportSlice`. -/
theorem mul_apply_eq_sum [NonUnitalNonAssocSemiring R] {f g : SubshiftConvolutionAlgebra R X}
    {s : Finset ℤ} (hs : f.supportSlice ⊆ s) (n : ℤ) (x : X) :
    (f * g) (n, x) = ∑ m ∈ s, f (m, X.restrictShift (n - m) x) * g (n - m, x) :=
  Finset.sum_subset hs fun _ _ hm ↦ by rw [apply_eq_zero_of_notMem_supportSlice hm, zero_mul]

/-- Dual convolution formula summing over any finite superset `s` of `g.supportSlice`. -/
theorem mul_apply_eq_sum_right [NonUnitalNonAssocSemiring R]
    {f g : SubshiftConvolutionAlgebra R X} {s : Finset ℤ} (hs : g.supportSlice ⊆ s)
    (n : ℤ) (x : X) : (f * g) (n, x) = ∑ q ∈ s, f (n - q, X.restrictShift q x) * g (q, x) := by
  let S₁ : Finset ℤ := f.supportSlice ∪ s.image (n - ·)
  let S₂ : Finset ℤ := s ∪ f.supportSlice.image (n - ·)
  have hbij : ∑ m ∈ S₁, f (m, X.restrictShift (n - m) x) * g (n - m, x) =
      ∑ q ∈ S₂, f (n - q, X.restrictShift q x) * g (q, x) :=
    Finset.sum_bij (fun m _ ↦ n - m)
      (fun m hm ↦ (Finset.mem_union.mp hm).elim
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, h, rfl⟩))
        (fun h ↦ by obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
                    rw [sub_sub_cancel]; exact Finset.mem_union_left _ hq))
      (fun _ _ _ _ h ↦ by omega)
      (fun q hq ↦ ⟨n - q, (Finset.mem_union.mp hq).elim
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, h, rfl⟩))
        (fun h ↦ by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
                    rw [sub_sub_cancel]; exact Finset.mem_union_left _ hm), sub_sub_cancel n q⟩)
      (fun _ _ ↦ by rw [sub_sub_cancel])
  rw [mul_apply_eq_sum Finset.subset_union_left (s := S₁), hbij]
  exact (Finset.sum_subset Finset.subset_union_left fun q _ hq ↦ by
    rw [apply_eq_zero_of_notMem_supportSlice (fun hmem ↦ hq (hs hmem)), mul_zero]).symm

/-- Semiring structure on `SubshiftConvolutionAlgebra R X` under groupoid convolution. -/
instance instSemiring [Semiring R] : Semiring (SubshiftConvolutionAlgebra R X) where
  zero_mul _ := by ext ⟨n, x⟩; simp
  mul_zero _ := by ext ⟨n, x⟩; simp
  left_distrib _ _ _ := by
    ext ⟨n, x⟩; simp only [add_apply, mul_apply, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext ⟨n, x⟩
    rw [add_apply, mul_apply_eq_sum (supportSlice_add_subset f g),
      mul_apply_eq_sum Finset.subset_union_left, mul_apply_eq_sum Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_apply, add_mul]
  one_mul _ := by ext ⟨n, x⟩; rw [mul_apply_eq_sum supportSlice_one_subset]; simp
  mul_one _ := by ext ⟨n, x⟩; rw [mul_apply_eq_sum_right supportSlice_one_subset]; simp
  mul_assoc f g h := by
    ext ⟨n, x⟩; rw [mul_apply_eq_sum_right subset_rfl, mul_apply_eq_sum subset_rfl]
    calc
      ∑ r ∈ h.supportSlice, (f * g) (n - r, X.restrictShift r x) * h (r, x)
          = ∑ r ∈ h.supportSlice, ∑ p ∈ f.supportSlice, f (p, X.restrictShift (n - p) x) *
              (g ((n - p) - r, X.restrictShift r x) * h (r, x)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Subshift.restrictShift_add, show r + (n - r - p) = n - p by omega,
            show n - r - p = n - p - r by omega, mul_assoc]
      _ = ∑ p ∈ f.supportSlice, ∑ r ∈ h.supportSlice, f (p, X.restrictShift (n - p) x) *
            (g ((n - p) - r, X.restrictShift r x) * h (r, x)) := Finset.sum_comm
      _ = ∑ p ∈ f.supportSlice, f (p, X.restrictShift (n - p) x) * (g * h) (n - p, x) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum, ← mul_apply_eq_sum_right subset_rfl]

/-- Ring structure on `SubshiftConvolutionAlgebra R X` when `R` is a ring. -/
instance instRing [Ring R] : Ring (SubshiftConvolutionAlgebra R X) where
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  zsmul := (· • ·)
  zsmul_zero' := zero_zsmul
  zsmul_succ' n f := by ext p; exact SubNegMonoid.zsmul_succ' n (f p)
  zsmul_neg' n f := by ext p; exact SubNegMonoid.zsmul_neg' n (f p)

/-- `R`-algebra structure embedding `r ∈ R` as `r • 1`. -/
instance instAlgebra [CommSemiring R] : Algebra R (SubshiftConvolutionAlgebra R X) where
  algebraMap := { toFun := fun r ↦ r • (1 : SubshiftConvolutionAlgebra R X)
                  map_one' := one_smul R _
                  map_mul' := fun r s ↦ by
                    ext ⟨n, x⟩
                    rw [mul_apply_eq_sum ((supportSlice_smul_subset r 1).trans
                      supportSlice_one_subset)]
                    by_cases hn : n = 0 <;> simp [hn]
                  map_zero' := zero_smul R _
                  map_add' := fun r s ↦ add_smul r s _ }
  commutes' r f := by
    ext ⟨n, x⟩; change (r • (1 : SubshiftConvolutionAlgebra R X) * f) (n, x) =
      (f * (r • (1 : SubshiftConvolutionAlgebra R X))) (n, x)
    rw [mul_apply_eq_sum ((supportSlice_smul_subset r 1).trans supportSlice_one_subset),
      mul_apply_eq_sum_right ((supportSlice_smul_subset r 1).trans supportSlice_one_subset)]
    simp [mul_comm]
  smul_def' r f := by
    ext ⟨n, x⟩; change (r • f) (n, x) = (r • (1 : SubshiftConvolutionAlgebra R X) * f) (n, x)
    rw [mul_apply_eq_sum ((supportSlice_smul_subset r 1).trans supportSlice_one_subset)]; simp

@[simp, grind =] theorem algebraMap_apply [CommSemiring R] (r : R) (p : ℤ × X) :
    (algebraMap R (SubshiftConvolutionAlgebra R X) r) p = if p.1 = 0 then r else 0 := by
  change (r • (1 : SubshiftConvolutionAlgebra R X)) p = if p.1 = 0 then r else 0
  by_cases hp : p.1 = 0 <;> simp [hp]
end AlgebraInstances

/-! ### Slice indicators, cylinders, and generators -/

section IndicatorsAndGenerators
variable (R : Type*) {α : Type*} [TopologicalSpace α] (X : Subshift α ℤ)

/-- Every single-coordinate cylinder `{x ∈ X | x(d) = a}` is clopen when `α` is discrete. -/
theorem isClopen_coord_eq [DiscreteTopology α] (d : ℤ) (a : α) : IsClopen {x : X | x.1 d = a} :=
  (isClopen_discrete ({a} : Set α)).preimage ((continuous_apply d).comp continuous_subtype_val)

section BasicIndicators
variable [Zero R] [One R]
/-- Characteristic function of the clopen slice `{n} × s ⊆ ℤ × X`. -/
def sliceIndicator (n : ℤ) (s : Set X) (hs : IsClopen s) : SubshiftConvolutionAlgebra R X where
  toFun p := if p.1 = n then s.indicator (fun _ ↦ (1 : R)) p.2 else 0
  locallyConstant_slice m := by
    by_cases hm : m = n
    · refine (IsLocallyConstant.iff_exists_open _).mpr fun x ↦ ?_
      by_cases hx : x ∈ s
      · exact ⟨s, hs.isOpen, hx, fun y hy ↦ by simp [hm, hx, hy]⟩
      · exact ⟨sᶜ, hs.isClosed.isOpen_compl, hx,
          fun y hy ↦ by simp [hm, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]⟩
    · exact IsLocallyConstant.of_constant _ fun _ _ ↦ by simp [hm]
  finite_support_slice := (finite_singleton n).subset fun m ⟨_, hx⟩ ↦ by
    by_contra hne; exact hx (ite_eq_right (by simpa using hne))

theorem sliceIndicator_def (n : ℤ) (s : Set X) (hs : IsClopen s) :
    (sliceIndicator R X n s hs : ℤ × X → R) =
      fun p ↦ if p.1 = n then s.indicator (fun _ ↦ (1 : R)) p.2 else 0 := by rfl

@[simp, grind =] theorem sliceIndicator_apply (n : ℤ) (s : Set X) (hs : IsClopen s) (p : ℤ × X) :
    sliceIndicator R X n s hs p =
      if p.1 = n then s.indicator (fun _ ↦ (1 : R)) p.2 else 0 := by rfl

/-- The slice support of `sliceIndicator R X n s hs` is contained in `{n}`. -/
theorem supportSlice_sliceIndicator_subset (n : ℤ) (s : Set X) (hs : IsClopen s) :
    (sliceIndicator R X n s hs).supportSlice ⊆ {n} := fun m hm ↦ by
  obtain ⟨_, hx⟩ := mem_supportSlice_iff.mp hm
  by_contra hne; exact hx (ite_eq_right fun h ↦ hne (Finset.mem_singleton.mpr h))

@[simp] theorem sliceIndicator_empty (n : ℤ) : sliceIndicator R X n ∅ isClopen_empty = 0 := by
  ext ⟨m, x⟩; by_cases hm : m = n <;> simp [hm]

@[simp] theorem sliceIndicator_univ_zero : sliceIndicator R X 0 univ isClopen_univ = 1 := by
  ext ⟨m, x⟩; by_cases hm : m = 0 <;> simp [hm]

/-- The `n`-th shift generator `1_{{n} × X}`. -/
def shiftPow (n : ℤ) : SubshiftConvolutionAlgebra R X := sliceIndicator R X n univ isClopen_univ

theorem shiftPow_def (n : ℤ) : shiftPow R X n = sliceIndicator R X n univ isClopen_univ := by rfl

@[simp, grind =] theorem shiftPow_apply (n : ℤ) (p : ℤ × X) :
    shiftPow R X n p = if p.1 = n then 1 else 0 := by
  by_cases hp : p.1 = n <;> simp [shiftPow, hp]

/-- The positive shift generator `t = 1_{{1} × X}`. -/
def shiftGen : SubshiftConvolutionAlgebra R X := shiftPow R X 1

theorem shiftGen_def : shiftGen R X = shiftPow R X 1 := by rfl

@[simp, grind =] theorem shiftGen_apply (p : ℤ × X) :
    shiftGen R X p = if p.1 = 1 then 1 else 0 := shiftPow_apply R X 1 p

/-- The inverse shift generator `t⁻¹ = 1_{{-1} × X}`. -/
def shiftInvGen : SubshiftConvolutionAlgebra R X := shiftPow R X (-1)

theorem shiftInvGen_def : shiftInvGen R X = shiftPow R X (-1) := by rfl

@[simp, grind =] theorem shiftInvGen_apply (p : ℤ × X) :
    shiftInvGen R X p = if p.1 = -1 then 1 else 0 := shiftPow_apply R X (-1) p

@[simp] theorem shiftPow_zero : shiftPow R X 0 = 1 := sliceIndicator_univ_zero R X

/-- Every shift generator `shiftPow R X n` is nonzero when `1 ≠ 0` in `R` and `X` is nonempty. -/
theorem shiftPow_ne_zero [NeZero (1 : R)] [Nonempty X] (n : ℤ) : shiftPow R X n ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›; intro h; have hval := DFunLike.congr_fun h (n, x)
  simp only [shiftPow_apply, ↓reduceIte, zero_apply] at hval; exact one_ne_zero hval

/-- The symbol idempotent `e_a = 1_{{0} × {x ∈ X | x(0) = a}}` for `a : α`. -/
def symbolGen [DiscreteTopology α] (a : α) : SubshiftConvolutionAlgebra R X :=
  sliceIndicator R X 0 {x : X | x.1 0 = a} (isClopen_coord_eq X 0 a)

theorem symbolGen_def [DiscreteTopology α] (a : α) :
    symbolGen R X a = sliceIndicator R X 0 {x : X | x.1 0 = a} (isClopen_coord_eq X 0 a) := by rfl

@[simp, grind =] theorem symbolGen_apply [DiscreteTopology α] (a : α) (p : ℤ × X) :
    symbolGen R X a p =
      if p.1 = 0 then Set.indicator {x : X | x.1 0 = a} (fun _ ↦ (1 : R)) p.2 else 0 := by rfl
end BasicIndicators

/-- The cylinder set of configurations in `X` matching `w : List α` starting at index `a`. -/
def cylinderSet (a : ℤ) (w : List α) : Set X := {x : X | ∀ k : Fin w.length, x.1 (a + k) = w[k]}

theorem cylinderSet_def (a : ℤ) (w : List α) :
    cylinderSet X a w = {x : X | ∀ k : Fin w.length, x.1 (a + k) = w[k]} := by rfl

@[grind =] theorem mem_cylinderSet_iff {a : ℤ} {w : List α} {x : X} :
    x ∈ cylinderSet X a w ↔ ∀ k : Fin w.length, x.1 (a + k) = w[k] := Iff.rfl

@[simp] theorem cylinderSet_nil (a : ℤ) : cylinderSet X a ([] : List α) = univ := by
  ext x; simp [mem_cylinderSet_iff]

/-- Decomposition of a nonempty cylinder set into its leading coordinate and shifted tail. -/
theorem cylinderSet_cons (a : ℤ) (c : α) (w : List α) :
    cylinderSet X a (c :: w) = {x : X | x.1 a = c} ∩ cylinderSet X (a + 1) w := by
  ext x; simp only [mem_cylinderSet_iff, mem_inter_iff, mem_ofPred_eq, List.length_cons]
  refine ⟨fun h ↦ ⟨by simpa using h ⟨0, Nat.zero_lt_succ _⟩, fun k ↦ ?_⟩,
    fun ⟨hc, hw⟩ k ↦ Fin.cases (by simpa using hc) (fun j ↦ ?_) k⟩
  · have hk := h k.succ
    rw [show a + ((k.succ : ℕ) : ℤ) = a + 1 + (k : ℕ) by simp [Fin.val_succ]; omega] at hk
    simpa using hk
  · have hj := hw j
    rw [show a + ((j.succ : ℕ) : ℤ) = a + 1 + (j : ℕ) by simp [Fin.val_succ]; omega]; simpa using hj

/-- Every cylinder set determined by a finite word over a discrete alphabet is clopen in `X`. -/
theorem isClopen_cylinderSet [DiscreteTopology α] (a : ℤ) (w : List α) :
    IsClopen (cylinderSet X a w) := by
  induction w generalizing a with
  | nil => rw [cylinderSet_nil]; exact isClopen_univ
  | cons c ws ih => rw [cylinderSet_cons]; exact (isClopen_coord_eq X a c).inter (ih (a + 1))

/-- Characteristic function of `{n} × cylinderSet X a w`. -/
def cylinderIndicator [Zero R] [One R] [DiscreteTopology α] (n a : ℤ) (w : List α) :
    SubshiftConvolutionAlgebra R X :=
  sliceIndicator R X n (cylinderSet X a w) (isClopen_cylinderSet X a w)

theorem cylinderIndicator_def [Zero R] [One R] [DiscreteTopology α] (n a : ℤ) (w : List α) :
    cylinderIndicator R X n a w =
      sliceIndicator R X n (cylinderSet X a w) (isClopen_cylinderSet X a w) := by rfl

@[simp, grind =] theorem cylinderIndicator_apply [Zero R] [One R] [DiscreteTopology α]
    (n a : ℤ) (w : List α) (p : ℤ × X) : cylinderIndicator R X n a w p =
      if p.1 = n then Set.indicator (cylinderSet X a w) (fun _ ↦ (1 : R)) p.2 else 0 := by rfl

@[simp] theorem cylinderIndicator_nil [Zero R] [One R] [DiscreteTopology α] (n a : ℤ) :
    cylinderIndicator R X n a ([] : List α) = shiftPow R X n := by
  ext ⟨m, x⟩; by_cases hm : m = n <;> simp [hm]

section SemiringIdentities
variable [Semiring R]
/-- Fundamental convolution identity:
`1_{{p} × s} * 1_{{q} × t} = 1_{{p + q} × (t ∩ T^{-q}(s))}`. -/
theorem sliceIndicator_mul_sliceIndicator (p q : ℤ) {s t : Set X}
    (hs : IsClopen s) (ht : IsClopen t) :
    sliceIndicator R X p s hs * sliceIndicator R X q t ht =
      sliceIndicator R X (p + q) (t ∩ X.restrictShift q ⁻¹' s)
        (ht.inter (hs.preimage (X.continuous_restrictShift q))) := by
  ext ⟨n, x⟩; rw [mul_apply_eq_sum (supportSlice_sliceIndicator_subset R X p s hs)]
  simp only [Finset.sum_singleton, sliceIndicator_apply, ↓reduceIte]
  by_cases hnq : n - p = q
  · obtain rfl : n = p + q := by omega
    simp only [add_sub_cancel_left, ↓reduceIte]
    by_cases hxt : x ∈ t <;> by_cases hxs : X.restrictShift q x ∈ s <;> simp [hxt, hxs]
  · simp [hnq, show n ≠ p + q by omega]

/-- Shift generators multiply additively in the integer exponent. -/
theorem shiftPow_add (m n : ℤ) : shiftPow R X (m + n) = shiftPow R X m * shiftPow R X n := by
  simpa [shiftPow] using
    (sliceIndicator_mul_sliceIndicator R X m n isClopen_univ isClopen_univ).symm

@[simp] theorem shiftGen_mul_shiftInvGen : shiftGen R X * shiftInvGen R X = 1 := by
  rw [shiftGen, shiftInvGen, ← shiftPow_add, add_neg_cancel, shiftPow_zero]

@[simp] theorem shiftInvGen_mul_shiftGen : shiftInvGen R X * shiftGen R X = 1 := by
  rw [shiftGen, shiftInvGen, ← shiftPow_add, neg_add_cancel, shiftPow_zero]

/-- Nonnegative powers of `shiftGen` coincide with `shiftPow`. -/
theorem shiftGen_pow (k : ℕ) : shiftGen R X ^ k = shiftPow R X k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, shiftGen, ← shiftPow_add]; push_cast; rfl

/-- Nonnegative powers of `shiftInvGen` coincide with negative `shiftPow`. -/
theorem shiftInvGen_pow (k : ℕ) : shiftInvGen R X ^ k = shiftPow R X (-k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, shiftInvGen, ← shiftPow_add]; push_cast; ring_nf

/-- All nonnegative powers of `shiftGen` are nonzero when `R` is nontrivial and `X` is nonempty. -/
theorem shiftGen_pow_ne_zero [Nontrivial R] [Nonempty X] (k : ℕ) : shiftGen R X ^ k ≠ 0 := by
  rw [shiftGen_pow]; exact shiftPow_ne_zero R X k

/-- Left multiplication by `shiftPow R X m` shifts the slice coordinate by `m`. -/
theorem shiftPow_mul (m : ℤ) (f : SubshiftConvolutionAlgebra R X) (n : ℤ) (x : X) :
    (shiftPow R X m * f) (n, x) = f (n - m, x) := by
  rw [shiftPow_def, mul_apply_eq_sum (supportSlice_sliceIndicator_subset R X m univ isClopen_univ)]
  simp

/-- Right multiplication by `shiftPow R X m` shifts both the slice coordinate and the point. -/
theorem mul_shiftPow (f : SubshiftConvolutionAlgebra R X) (m : ℤ) (n : ℤ) (x : X) :
    (f * shiftPow R X m) (n, x) = f (n - m, X.restrictShift m x) := by
  rw [shiftPow_def,
    mul_apply_eq_sum_right (supportSlice_sliceIndicator_subset R X m univ isClopen_univ)]; simp

/-- Left multiplication of a slice indicator by `shiftPow m` translates its slice index by `m`. -/
theorem shiftPow_mul_sliceIndicator (m n : ℤ) {s : Set X} (hs : IsClopen s) :
    shiftPow R X m * sliceIndicator R X n s hs = sliceIndicator R X (m + n) s hs := by
  simpa [shiftPow] using sliceIndicator_mul_sliceIndicator R X m n isClopen_univ hs

/-- Right multiplication of a slice indicator by `shiftPow m` shifts both its slice and support. -/
theorem sliceIndicator_mul_shiftPow (n m : ℤ) {s : Set X} (hs : IsClopen s) :
    sliceIndicator R X n s hs * shiftPow R X m =
      sliceIndicator R X (n + m) (X.restrictShift m ⁻¹' s)
        (hs.preimage (X.continuous_restrictShift m)) := by
  simpa [shiftPow] using sliceIndicator_mul_sliceIndicator R X n m hs isClopen_univ

/-- Each symbol generator `e_a` is idempotent. -/
theorem symbolGen_mul_self [DiscreteTopology α] (a : α) :
    symbolGen R X a * symbolGen R X a = symbolGen R X a := by
  ext ⟨n, x⟩; rw [symbolGen_def, sliceIndicator_mul_sliceIndicator]
  by_cases hn : n = 0 <;> simp [hn]

/-- Distinct symbol generators are mutually orthogonal. -/
theorem symbolGen_mul_of_ne [DiscreteTopology α] {a b : α} (hab : a ≠ b) :
    symbolGen R X a * symbolGen R X b = 0 := by
  ext ⟨n, x⟩; rw [symbolGen_def, symbolGen_def, sliceIndicator_mul_sliceIndicator]
  by_cases hn : n = 0
  · subst hn; simp only [add_zero, sliceIndicator_apply, zero_apply, ↓reduceIte]
    refine Set.indicator_of_notMem ?_ _; rintro ⟨hb, ha⟩; exact hab (ha.symm.trans hb)
  · simp [hn]

/-- Orthogonality and idempotence of symbol generators. -/
theorem symbolGen_mul_symbolGen [DiscreteTopology α] [DecidableEq α] (a b : α) :
    symbolGen R X a * symbolGen R X b = if a = b then symbolGen R X a else 0 := by
  by_cases hab : a = b
  · subst hab; simp [symbolGen_mul_self]
  · simp [hab, symbolGen_mul_of_ne R X hab]

/-- Partition of unity: over a finite discrete alphabet, the symbol idempotents sum to `1`. -/
theorem sum_symbolGen [DiscreteTopology α] [Fintype α] : ∑ a : α, symbolGen R X a = 1 := by
  classical
  ext ⟨n, x⟩; rw [sum_apply, one_apply]
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, symbolGen_apply]
    have hsum : ∑ a : α, Set.indicator {y : X | y.1 0 = a} (fun _ : X ↦ (1 : R)) x =
        ∑ a : α, if a = x.1 0 then (1 : R) else 0 := Finset.sum_congr rfl fun a _ ↦ by
      by_cases h : a = x.1 0 <;> simp [h, Ne.symm]
    rw [hsum, Finset.sum_ite_eq']; simp
  · simp [hn]

/-- Right multiplication of `symbolGen a` by `shiftPow d` yields the indicator of
`{d} × {x ∈ X | x(d) = a}`. -/
theorem symbolGen_mul_shiftPow [DiscreteTopology α] (d : ℤ) (a : α) :
    symbolGen R X a * shiftPow R X d =
      sliceIndicator R X d {x : X | x.1 d = a} (isClopen_coord_eq X d a) := by
  rw [symbolGen_def, sliceIndicator_mul_shiftPow]
  have hset : X.restrictShift d ⁻¹' {x : X | x.1 0 = a} = {x : X | x.1 d = a} := by ext x; simp
  ext ⟨n, x⟩; simp [hset]

/-- Conjugating `symbolGen a` by `shiftPow d` yields
`t^{-d} * e_a * t^d = 1_{{0} × {x ∈ X | x(d) = a}}`. -/
theorem conj_symbolGen [DiscreteTopology α] (d : ℤ) (a : α) :
    shiftPow R X (-d) * symbolGen R X a * shiftPow R X d =
      sliceIndicator R X 0 {x : X | x.1 d = a} (isClopen_coord_eq X d a) := by
  rw [mul_assoc, symbolGen_mul_shiftPow, shiftPow_mul_sliceIndicator]; congr 1; omega

/-- Inductive factorization of a degree-`0` cylinder indicator by its leading symbol. -/
theorem cylinderIndicator_zero_cons [DiscreteTopology α] (a : ℤ) (c : α) (w : List α) :
    cylinderIndicator R X 0 a (c :: w) =
      (shiftPow R X (-a) * symbolGen R X c * shiftPow R X a) *
        cylinderIndicator R X 0 (a + 1) w := by
  rw [conj_symbolGen, cylinderIndicator_def, cylinderIndicator_def,
    sliceIndicator_mul_sliceIndicator]
  ext ⟨m, x⟩; simp only [add_zero, sliceIndicator_apply, cylinderSet_cons]
  rw [show cylinderSet X (a + 1) w ∩ X.restrictShift 0 ⁻¹' {y : X | y.1 a = c} =
      {y : X | y.1 a = c} ∩ cylinderSet X (a + 1) w by ext y; simp [and_comm]]

private theorem cylinderIndicator_zero_eq_prod [DiscreteTopology α] (a : ℤ) (w : List α) :
    cylinderIndicator R X 0 a w = (List.ofFn fun k : Fin w.length ↦
      shiftPow R X (-(a + k)) * symbolGen R X w[k] * shiftPow R X (a + k)).prod := by
  induction w generalizing a with
  | nil => simp
  | cons c ws ih =>
    rw [cylinderIndicator_zero_cons, ih (a + 1), List.ofFn_succ, List.prod_cons]
    refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_)))
    rw [show a + ((k.succ : ℕ) : ℤ) = (a + 1) + (k : ℕ) by simp [Fin.val_succ]; omega]; rfl

/-- Product formula: every cylinder indicator factors as `shiftPow n` times the product
of conjugated symbol idempotents. -/
theorem cylinderIndicator_eq_prod [DiscreteTopology α] (n a : ℤ) (w : List α) :
    cylinderIndicator R X n a w = shiftPow R X n * (List.ofFn fun k : Fin w.length ↦
      shiftPow R X (-(a + k)) * symbolGen R X w[k] * shiftPow R X (a + k)).prod := by
  rw [← cylinderIndicator_zero_eq_prod, cylinderIndicator_def, cylinderIndicator_def,
    shiftPow_mul_sliceIndicator, add_zero]
end SemiringIdentities
end IndicatorsAndGenerators

/-! ### `ℤ`-grading (`GradedAlgebra`) and polynomial embedding -/

section Grading
variable (R : Type*) {α : Type*} [TopologicalSpace α] (X : Subshift α ℤ)

/-- Projection of an element `f` onto its `n`-th integer slice. -/
def sliceProj [Zero R] (n : ℤ) (f : SubshiftConvolutionAlgebra R X) :
    SubshiftConvolutionAlgebra R X where
  toFun p := if p.1 = n then f p else 0
  locallyConstant_slice m := by
    by_cases hm : m = n
    · subst hm; simp only [↓reduceIte]; exact f.locallyConstant_slice m
    · exact IsLocallyConstant.of_constant _ fun _ _ ↦ by simp [hm]
  finite_support_slice := (finite_singleton n).subset fun m ⟨_, hx⟩ ↦ by
    by_contra hne; exact hx (ite_eq_right (by simpa using hne))

theorem sliceProj_def [Zero R] (n : ℤ) (f : SubshiftConvolutionAlgebra R X) :
    (sliceProj R X n f : ℤ × X → R) = fun p ↦ if p.1 = n then f p else 0 := by rfl

@[simp, grind =] theorem sliceProj_apply [Zero R] (n : ℤ) (f : SubshiftConvolutionAlgebra R X)
    (p : ℤ × X) : sliceProj R X n f p = if p.1 = n then f p else 0 := by rfl

/-- Every element is the finite sum of its slice projections over `f.supportSlice`. -/
theorem sum_sliceProj [AddCommMonoid R] (f : SubshiftConvolutionAlgebra R X) :
    ∑ n ∈ f.supportSlice, sliceProj R X n f = f := by
  ext ⟨m, x⟩; rw [sum_apply]
  by_cases hm : m ∈ f.supportSlice
  · rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Ne.symm hnm]) (fun h ↦ (h hm).elim)]; simp
  · rw [apply_eq_zero_of_notMem_supportSlice hm]
    exact Finset.sum_eq_zero fun n hn ↦ by simp [show m ≠ n from fun h ↦ hm (h ▸ hn)]

section CommSemiringGrading
variable [CommSemiring R]
/-- The degree-`n` homogeneous `R`-submodule consisting of functions supported on `{n} × X`. -/
def homogeneousSubmodule (n : ℤ) : Submodule R (SubshiftConvolutionAlgebra R X) where
  carrier := {f | ∀ m : ℤ, m ≠ n → ∀ x : X, f (m, x) = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {f g} hf hg m hm x := by rw [add_apply, hf m hm x, hg m hm x, add_zero]
  smul_mem' r {f} hf m hm x := by rw [smul_apply, hf m hm x, smul_zero]

theorem homogeneousSubmodule_def (n : ℤ) :
    (homogeneousSubmodule R X n : Set (SubshiftConvolutionAlgebra R X)) =
      {f | ∀ m : ℤ, m ≠ n → ∀ x : X, f (m, x) = 0} := by rfl

@[grind =] theorem mem_homogeneousSubmodule_iff {n : ℤ}
    {f : SubshiftConvolutionAlgebra R X} :
    f ∈ homogeneousSubmodule R X n ↔ ∀ m : ℤ, m ≠ n → ∀ x : X, f (m, x) = 0 := Iff.rfl

/-- Slice projections are homogeneous of their slice degree. -/
theorem sliceProj_mem_homogeneousSubmodule (n : ℤ) (f : SubshiftConvolutionAlgebra R X) :
    sliceProj R X n f ∈ homogeneousSubmodule R X n := fun _ hm _ ↦ by simp [hm]

/-- Slice indicators are homogeneous of their slice degree. -/
theorem sliceIndicator_mem_homogeneousSubmodule (n : ℤ) {s : Set X} (hs : IsClopen s) :
    sliceIndicator R X n s hs ∈ homogeneousSubmodule R X n := fun _ hm _ ↦ by simp [hm]

/-- `shiftPow n` is homogeneous of degree `n`. -/
theorem shiftPow_mem_homogeneousSubmodule (n : ℤ) :
    shiftPow R X n ∈ homogeneousSubmodule R X n :=
  sliceIndicator_mem_homogeneousSubmodule R X n isClopen_univ

/-- Every symbol generator `symbolGen a` is homogeneous of degree `0`. -/
theorem symbolGen_mem_homogeneousSubmodule [DiscreteTopology α] (a : α) :
    symbolGen R X a ∈ homogeneousSubmodule R X 0 := sliceIndicator_mem_homogeneousSubmodule R X 0 _

/-- The homogeneous submodules satisfy `SetLike.GradedMonoid`. -/
instance instGradedMonoid : SetLike.GradedMonoid (homogeneousSubmodule R X) where
  one_mem := fun _ hm _ ↦ by simp [hm]
  mul_mem i j f g hf hg m hm x := by
    have hsub : f.supportSlice ⊆ {i} := fun k hk ↦ by
      obtain ⟨y, hy⟩ := mem_supportSlice_iff.mp hk
      by_contra hne; exact hy (hf k (by simpa using hne) y)
    rw [mul_apply_eq_sum hsub, Finset.sum_singleton, hg (m - i) (by omega) x, mul_zero]

/-- Explicit decomposition map sending `f` to the direct sum of its slice projections. -/
def sliceDecompose (f : SubshiftConvolutionAlgebra R X) : ⨁ i : ℤ, homogeneousSubmodule R X i :=
  ∑ n ∈ f.supportSlice, DirectSum.of (fun i ↦ homogeneousSubmodule R X i) n
    ⟨sliceProj R X n f, sliceProj_mem_homogeneousSubmodule R X n f⟩

/-- The `n`-th homogeneous component of `sliceDecompose R X f` coerces to `sliceProj R X n f`. -/
theorem sliceDecompose_apply_coe (f : SubshiftConvolutionAlgebra R X) (n : ℤ) :
    ((sliceDecompose R X f n : homogeneousSubmodule R X n) : SubshiftConvolutionAlgebra R X) =
      sliceProj R X n f := by
  rw [sliceDecompose, DirectSum.sum_apply, Submodule.coe_sum]
  by_cases hn : n ∈ f.supportSlice
  · rw [Finset.sum_eq_single n
      (fun k _ hkn ↦ by rw [DirectSum.of_eq_of_ne k n _ hkn.symm]; rfl) (fun h ↦ (h hn).elim)]; simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [DirectSum.of_eq_of_ne k n _ (fun h ↦ hn (h ▸ hk))]; rfl]
    ext ⟨m, x⟩; by_cases hm : m = n
    · subst hm; simp [apply_eq_zero_of_notMem_supportSlice hn]
    · simp [hm]

/-- Internal direct-sum decomposition of `SubshiftConvolutionAlgebra R X` by integer slice. -/
instance instDecomposition : DirectSum.Decomposition (homogeneousSubmodule R X) where
  decompose' := sliceDecompose R X
  left_inv f := by
    simp only [sliceDecompose, map_sum, DirectSum.coeAddMonoidHom_of]; exact sum_sliceProj R X f
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      refine DFinsupp.ext fun i ↦ Subtype.ext ?_
      rw [map_zero, sliceDecompose_apply_coe, DirectSum.zero_apply, Submodule.coe_zero]
      ext ⟨m, y⟩; by_cases hm : m = i <;> simp [hm]
    | of i x =>
      refine DFinsupp.ext fun j ↦ Subtype.ext ?_
      rw [DirectSum.coeAddMonoidHom_of, sliceDecompose_apply_coe]
      by_cases hij : i = j
      · subst hij; rw [DirectSum.of_eq_same]; ext ⟨m, y⟩; by_cases hm : m = i <;> simp [hm, x.2 m]
      · rw [DirectSum.of_eq_of_ne (β := fun k ↦ homogeneousSubmodule R X k) i j x (Ne.symm hij)]
        ext ⟨m, y⟩; by_cases hm : m = j
        · subst hm; simp [x.2 m (Ne.symm hij) y]
        · simp [hm]
    | add d₁ d₂ ih₁ ih₂ =>
      refine DFinsupp.ext fun j ↦ Subtype.ext ?_
      rw [map_add, sliceDecompose_apply_coe, DirectSum.add_apply, Submodule.coe_add]
      have h1 := congrArg (fun z : ⨁ i, homogeneousSubmodule R X i ↦
        (z j : SubshiftConvolutionAlgebra R X)) ih₁
      have h2 := congrArg (fun z : ⨁ i, homogeneousSubmodule R X i ↦
        (z j : SubshiftConvolutionAlgebra R X)) ih₂
      rw [sliceDecompose_apply_coe] at h1 h2; rw [← h1, ← h2]
      ext ⟨m, y⟩; by_cases hm : m = j <;> simp [hm]

/-- `SubshiftConvolutionAlgebra R X` is canonically a `ℤ`-graded `R`-algebra. -/
instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule R X) where

/-- Evaluation of the `R`-algebra map `Polynomial.aeval (shiftGen R X)` at `(n, x)`. -/
theorem aeval_shiftGen_apply (p : Polynomial R) (n : ℤ) (x : X) :
    Polynomial.aeval (shiftGen R X) p (n, x) = if 0 ≤ n then p.coeff n.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, add_apply, ihp, ihq, Polynomial.coeff_add]; by_cases hn : 0 ≤ n <;> simp [hn]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, shiftGen_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_apply, shiftPow_apply, Polynomial.coeff_monomial]
    by_cases hn : 0 ≤ n
    · simp only [hn, ↓reduceIte]
      by_cases hkn : k = n.toNat
      · subst hkn; have hnk : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn; simp [hnk]
      · simp [hkn, show n ≠ (k : ℤ) by omega]
    · simp [hn, show n ≠ (k : ℤ) by omega]

/-- Whenever `X` is nonempty, `Polynomial.aeval (shiftGen R X)` is an injective `R`-algebra map
`Polynomial R →ₐ[R] SubshiftConvolutionAlgebra R X`. -/
theorem injective_aeval_shiftGen [Nonempty X] :
    Function.Injective (Polynomial.aeval (R := R) (shiftGen R X)) := by
  obtain ⟨x⟩ := ‹Nonempty X›; intro p q hpq; ext k
  have h := DFunLike.congr_fun hpq ((k : ℤ), x)
  rw [aeval_shiftGen_apply, aeval_shiftGen_apply] at h; simpa using h
end CommSemiringGrading
end Grading

/-! ### Standard generating subspace `V` and cylinder filtration `W_N` -/

section Filtration
variable (R : Type*) [CommSemiring R] {α : Type*} [TopologicalSpace α] (X : Subshift α ℤ)

/-- Standard generating `R`-submodule `V = span_R {1, t, t⁻¹, e_a (a ∈ α)}`. -/
def genSubspace [DiscreteTopology α] : Submodule R (SubshiftConvolutionAlgebra R X) :=
  Submodule.span R ({1, shiftGen R X, shiftInvGen R X} ∪ range (symbolGen R X))

theorem genSubspace_def [DiscreteTopology α] : genSubspace R X =
    Submodule.span R ({1, shiftGen R X, shiftInvGen R X} ∪ range (symbolGen R X)) := by rfl

/-- `1` lies in `genSubspace R X`. -/
theorem one_mem_genSubspace [DiscreteTopology α] :
    (1 : SubshiftConvolutionAlgebra R X) ∈ genSubspace R X :=
  Submodule.subset_span (Or.inl (by simp))

/-- `shiftGen R X` lies in `genSubspace R X`. -/
theorem shiftGen_mem_genSubspace [DiscreteTopology α] : shiftGen R X ∈ genSubspace R X :=
  Submodule.subset_span (Or.inl (by simp))

/-- `shiftInvGen R X` lies in `genSubspace R X`. -/
theorem shiftInvGen_mem_genSubspace [DiscreteTopology α] : shiftInvGen R X ∈ genSubspace R X :=
  Submodule.subset_span (Or.inl (by simp))

/-- Every symbol generator `symbolGen R X a` lies in `genSubspace R X`. -/
theorem symbolGen_mem_genSubspace [DiscreteTopology α] (a : α) :
    symbolGen R X a ∈ genSubspace R X := Submodule.subset_span (Or.inr ⟨a, rfl⟩)

/-- Over a finite discrete alphabet, `genSubspace R X` is a finitely generated `R`-module. -/
instance instModuleFinite_genSubspace [Finite α] [DiscreteTopology α] :
    Module.Finite R (genSubspace R X) := by
  have hfin : ({1, shiftGen R X, shiftInvGen R X} ∪ range (symbolGen R X)).Finite :=
    (((finite_singleton _).insert _).insert _).union (finite_range _)
  exact Module.Finite.iff_fg.mpr ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

private theorem mul_mem_pow_add {M : Submodule R (SubshiftConvolutionAlgebra R X)} {m n : ℕ}
    {f g : SubshiftConvolutionAlgebra R X} (hf : f ∈ M ^ m) (hg : g ∈ M ^ n) :
    f * g ∈ M ^ (m + n) := by
  by_cases hn : n = 0
  · subst hn; rw [Submodule.pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hg
    obtain ⟨r, rfl⟩ := hg; rw [add_zero, mul_smul_comm, mul_one]; exact (M ^ m).smul_mem r hf
  · rw [Submodule.pow_add M hn]; exact Submodule.mul_mem_mul hf hg

/-- Powers of `genSubspace R X` are monotone in the exponent. -/
theorem genSubspace_pow_mono [DiscreteTopology α] {m n : ℕ} (h : m ≤ n) :
    genSubspace R X ^ m ≤ genSubspace R X ^ n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact fun f hf ↦ by simpa [Submodule.pow_succ] using
      Submodule.mul_mem_mul (ih hf) (one_mem_genSubspace R X)

/-- `shiftPow R X n` belongs to `genSubspace R X ^ n.natAbs`. -/
theorem shiftPow_mem_genSubspace_pow [DiscreteTopology α] (n : ℤ) :
    shiftPow R X n ∈ genSubspace R X ^ n.natAbs := by
  rcases Int.natAbs_eq n with h | h
  · rw [show shiftPow R X n = shiftGen R X ^ n.natAbs by rw [shiftGen_pow, ← h]]
    exact Submodule.pow_mem_pow (genSubspace R X) (shiftGen_mem_genSubspace R X) n.natAbs
  · rw [show shiftPow R X n = shiftInvGen R X ^ n.natAbs by
      rw [shiftInvGen_pow]; exact congrArg (shiftPow R X) h]
    exact Submodule.pow_mem_pow (genSubspace R X) (shiftInvGen_mem_genSubspace R X) n.natAbs

/-- Bilateral cylinder filtration `W_N`: functions supported on `|n| ≤ N` whose value at `(n, x)`
depends only on the coordinates of `x` in `[-N, N]`. -/
def cylinderFiltration (N : ℕ) : Submodule R (SubshiftConvolutionAlgebra R X) where
  carrier := {f | (∀ n : ℤ, ∀ x : X, N < n.natAbs → f (n, x) = 0) ∧
    (∀ n : ℤ, ∀ x y : X, (∀ i : ℤ, i.natAbs ≤ N → x.1 i = y.1 i) → f (n, x) = f (n, y))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun n x hn ↦ by rw [add_apply, hf.1 n x hn, hg.1 n x hn, add_zero],
      fun n x y hxy ↦ by rw [add_apply, add_apply, hf.2 n x y hxy, hg.2 n x y hxy]⟩
  smul_mem' r {f} hf :=
    ⟨fun n x hn ↦ by rw [smul_apply, hf.1 n x hn, smul_zero],
      fun n x y hxy ↦ by rw [smul_apply, smul_apply, hf.2 n x y hxy]⟩

theorem cylinderFiltration_def (N : ℕ) :
    (cylinderFiltration R X N : Set (SubshiftConvolutionAlgebra R X)) =
      {f | (∀ n : ℤ, ∀ x : X, N < n.natAbs → f (n, x) = 0) ∧
        (∀ n : ℤ, ∀ x y : X, (∀ i : ℤ, i.natAbs ≤ N → x.1 i = y.1 i) → f (n, x) = f (n, y))} := by
  rfl

@[grind =] theorem mem_cylinderFiltration_iff {N : ℕ} {f : SubshiftConvolutionAlgebra R X} :
    f ∈ cylinderFiltration R X N ↔ (∀ n : ℤ, ∀ x : X, N < n.natAbs → f (n, x) = 0) ∧
      (∀ n : ℤ, ∀ x y : X, (∀ i : ℤ, i.natAbs ≤ N → x.1 i = y.1 i) → f (n, x) = f (n, y)) := Iff.rfl

/-- `1` lies in every filtration piece `W_N`. -/
theorem one_mem_cylinderFiltration (N : ℕ) :
    (1 : SubshiftConvolutionAlgebra R X) ∈ cylinderFiltration R X N :=
  ⟨fun n _ hn ↦ by simp [show n ≠ 0 from fun h ↦ by simp [h] at hn], fun _ _ _ _ ↦ rfl⟩

/-- Monotonicity of the cylinder filtration: `N ≤ M → W_N ≤ W_M`. -/
theorem cylinderFiltration_mono {N M : ℕ} (h : N ≤ M) :
    cylinderFiltration R X N ≤ cylinderFiltration R X M := fun _ hf ↦
  ⟨fun n x hn ↦ hf.1 n x (lt_of_le_of_lt h hn),
    fun n x y hxy ↦ hf.2 n x y fun i hi ↦ hxy i (le_trans hi h)⟩

/-- Submultiplicativity of the cylinder filtration: `W_N * W_M ≤ W_{N + M}`. -/
theorem mul_mem_cylinderFiltration {N M : ℕ} {f g : SubshiftConvolutionAlgebra R X}
    (hf : f ∈ cylinderFiltration R X N) (hg : g ∈ cylinderFiltration R X M) :
    f * g ∈ cylinderFiltration R X (N + M) := by
  refine ⟨fun n x hn ↦ ?_, fun n x y hxy ↦ ?_⟩
  · rw [mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : N < m.natAbs
    · rw [hf.1 m _ hm, zero_mul]
    · rw [hg.1 (n - m) x (by omega), mul_zero]
  · rw [mul_apply, mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hnm : M < (n - m).natAbs
    · rw [hg.1 (n - m) x hnm, hg.1 (n - m) y hnm, mul_zero, mul_zero]
    · rw [hf.2 m (X.restrictShift (n - m) x) (X.restrictShift (n - m) y)
          (fun i hi ↦ hxy ((n - m) + i) (by omega)),
        hg.2 (n - m) x y fun i hi ↦ hxy i (by omega)]

/-- Submodule product form of submultiplicativity: `W_N * W_M ≤ W_{N + M}`. -/
theorem cylinderFiltration_mul_le (N M : ℕ) :
    cylinderFiltration R X N * cylinderFiltration R X M ≤ cylinderFiltration R X (N + M) :=
  Submodule.mul_le.mpr fun _ hf _ hg ↦ mul_mem_cylinderFiltration R X hf hg

/-- The generating subspace `V` lies in `W_1`. -/
theorem genSubspace_le_cylinderFiltration_one [DiscreteTopology α] :
    genSubspace R X ≤ cylinderFiltration R X 1 := Submodule.span_le.mpr fun f hf ↦ by
  rcases hf with hf | ⟨a, rfl⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact one_mem_cylinderFiltration R X 1
    · exact ⟨fun n _ hn ↦ by simp [show n ≠ 1 by omega], fun _ _ _ _ ↦ rfl⟩
    · exact ⟨fun n _ hn ↦ by simp [show n ≠ -1 by omega], fun _ _ _ _ ↦ rfl⟩
  · refine ⟨fun n _ hn ↦ by simp [show n ≠ 0 by omega], fun n x y hxy ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn; have h0 : x.1 0 = y.1 0 := hxy 0 (by simp)
      by_cases h : x.1 0 = a <;> simp [h, ← h0]
    · simp [hn]

/-- Every power of the generating subspace is bounded by the cylinder filtration: `V ^ N ≤ W_N`. -/
theorem genSubspace_pow_le_cylinderFiltration [DiscreteTopology α] (N : ℕ) :
    genSubspace R X ^ N ≤ cylinderFiltration R X N := by
  induction N with
  | zero => rw [Submodule.pow_zero]; exact Submodule.one_le.mpr (one_mem_cylinderFiltration R X 0)
  | succ N ih =>
    rw [Submodule.pow_succ]
    exact (mul_le_mul' ih (genSubspace_le_cylinderFiltration_one R X)).trans
      (cylinderFiltration_mul_le R X N 1)

private def alternatingSymbolProd [DiscreteTopology α] : List α → SubshiftConvolutionAlgebra R X
  | [] => 1
  | [c] => symbolGen R X c
  | c :: d :: ws => symbolGen R X c * shiftInvGen R X * alternatingSymbolProd (d :: ws)

private theorem cylinderIndicator_eq_telescoping [DiscreteTopology α]
    (n a : ℤ) (c : α) (ws : List α) : cylinderIndicator R X n a (c :: ws) =
      shiftPow R X (n - a) * alternatingSymbolProd R X (c :: ws) *
        shiftPow R X (a + ws.length) := by
  induction ws generalizing n a c with
  | nil =>
    rw [cylinderIndicator_eq_prod]
    simp only [List.length_singleton, List.ofFn_succ, Fin.isValue, Fin.val_zero, Nat.cast_zero,
      add_zero, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, alternatingSymbolProd,
      List.length_nil]
    rw [← mul_assoc, ← mul_assoc, ← shiftPow_add, sub_eq_add_neg]; rfl
  | cons d rest ih =>
    rw [show cylinderIndicator R X n a (c :: d :: rest) =
          shiftPow R X n * cylinderIndicator R X 0 a (c :: d :: rest) by
        rw [cylinderIndicator_def, cylinderIndicator_def, shiftPow_mul_sliceIndicator, add_zero],
      cylinderIndicator_zero_cons, ih 0 (a + 1) d]
    have h1 : shiftPow R X n * shiftPow R X (-a) = shiftPow R X (n - a) := by
      rw [← shiftPow_add, sub_eq_add_neg]
    have h2 : shiftPow R X a * shiftPow R X (-(a + 1)) = shiftInvGen R X := by
      rw [shiftInvGen, ← shiftPow_add]; congr 1; omega
    simp only [zero_sub, alternatingSymbolProd, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show a + 1 + (rest.length : ℤ) = a + ((rest.length : ℤ) + 1) by omega]
    calc
      shiftPow R X n * ((shiftPow R X (-a) * symbolGen R X c * shiftPow R X a) *
          (shiftPow R X (-(a + 1)) * alternatingSymbolProd R X (d :: rest) *
            shiftPow R X (a + ((rest.length : ℤ) + 1))))
          = ((shiftPow R X n * shiftPow R X (-a)) * symbolGen R X c) *
              (shiftPow R X a * shiftPow R X (-(a + 1))) *
              alternatingSymbolProd R X (d :: rest) *
              shiftPow R X (a + ((rest.length : ℤ) + 1)) := by simp only [mul_assoc]
      _ = _ := by rw [h1, h2]; simp only [mul_assoc]

private theorem alternatingSymbolProd_mem_genSubspace_pow [DiscreteTopology α]
    (c : α) (ws : List α) :
    alternatingSymbolProd R X (c :: ws) ∈ genSubspace R X ^ (2 * ws.length + 1) := by
  induction ws generalizing c with
  | nil => simpa [alternatingSymbolProd, Submodule.pow_one] using symbolGen_mem_genSubspace R X c
  | cons d rest ih =>
    have hc : symbolGen R X c ∈ genSubspace R X ^ 1 := by
      simpa [Submodule.pow_one] using symbolGen_mem_genSubspace R X c
    have ht : shiftInvGen R X ∈ genSubspace R X ^ 1 := by
      simpa [Submodule.pow_one] using shiftInvGen_mem_genSubspace R X
    have hexp : 2 + (2 * rest.length + 1) = 2 * (rest.length + 1) + 1 := by omega
    simpa [alternatingSymbolProd, List.length_cons, hexp] using
      mul_mem_pow_add R X (mul_mem_pow_add R X hc ht) (ih d)

/-- Telescoping bound for any cylinder indicator on `[-N, N]`:
`cylinderIndicator n (-N) w ∈ V ^ (n.natAbs + 6 * N + 1)`. -/
theorem cylinderIndicator_mem_genSubspace_pow_general [DiscreteTopology α]
    (n : ℤ) (N : ℕ) {w : List α} (hw : w.length = 2 * N + 1) :
    cylinderIndicator R X n (-(N : ℤ)) w ∈ genSubspace R X ^ (n.natAbs + 6 * N + 1) := by
  cases w with
  | nil => simp at hw
  | cons c ws =>
    have hlen : ws.length = 2 * N := by simp at hw; omega
    rw [cylinderIndicator_eq_telescoping]
    refine genSubspace_pow_mono R X (by omega) <| mul_mem_pow_add R X
      (mul_mem_pow_add R X (shiftPow_mem_genSubspace_pow R X (n - -(N : ℤ)))
        (alternatingSymbolProd_mem_genSubspace_pow R X c ws))
      (shiftPow_mem_genSubspace_pow R X (-(N : ℤ) + ws.length))

/-- Telescoping bound for cylinder indicators with `|n| ≤ N`: membership in `V ^ (7 * N + 1)`. -/
theorem cylinderIndicator_mem_genSubspace_pow [DiscreteTopology α]
    {N : ℕ} {n : ℤ} (hn : n.natAbs ≤ N) {w : List α} (hw : w.length = 2 * N + 1) :
    cylinderIndicator R X n (-(N : ℤ)) w ∈ genSubspace R X ^ (7 * N + 1) :=
  genSubspace_pow_mono R X (by omega) (cylinderIndicator_mem_genSubspace_pow_general R X n N hw)

private lemma mem_cylinderSet_ofFn_iff {N : ℕ} {w : Fin (2 * N + 1) → α} {y : X} :
    y ∈ cylinderSet X (-(N : ℤ)) (List.ofFn w) ↔
      ∀ k : Fin (2 * N + 1), y.1 (-(N : ℤ) + k) = w k :=
  ⟨fun h k ↦ by
      simpa only [Fin.getElem_fin, List.getElem_ofFn] using
        h (⟨k.1, by rw [List.length_ofFn]; exact k.2⟩ : Fin (List.ofFn w).length),
    fun h k ↦ by
      have hlt : k.1 < 2 * N + 1 := by simpa [List.length_ofFn] using k.2
      rw [show (List.ofFn w)[k] = w ⟨k.1, hlt⟩ by simp only [Fin.getElem_fin, List.getElem_ofFn]]
      exact h ⟨k.1, hlt⟩⟩

/-- Upper comparison bound valid for all `N : ℕ`: `W_N ≤ V ^ (7 * N + 1)`. -/
theorem cylinderFiltration_le_genSubspace_pow_seven [Finite α] [DiscreteTopology α] (N : ℕ) :
    cylinderFiltration R X N ≤ genSubspace R X ^ (7 * N + 1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro f hf
  let term : ℤ → (Fin (2 * N + 1) → α) → SubshiftConvolutionAlgebra R X := fun n w ↦
    if hw : ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k then
      f (n, hw.choose) • cylinderIndicator R X n (-(N : ℤ)) (List.ofFn w) else 0
  have hzero : ∀ (n m : ℤ) (w : Fin (2 * N + 1) → α) (y : X), m ≠ n → term n w (m, y) = 0 :=
    fun n m w y hmn ↦ by
      dsimp only [term]; by_cases hw : ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k
      · rw [dite_eq_left hw, smul_apply, cylinderIndicator_apply, ite_eq_right hmn, smul_zero]
      · rw [dite_eq_right hw, zero_apply]
  have hdecomp : f = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ∑ w : Fin (2 * N + 1) → α, term n w := by
    ext ⟨m, y⟩; simp only [sum_apply]
    by_cases hm : m.natAbs ≤ N
    · rw [Finset.sum_eq_single m (fun n _ hne ↦ Finset.sum_eq_zero fun w _ ↦
          hzero n m w y (Ne.symm hne)) (fun h ↦ (h (Finset.mem_Icc.mpr (by omega))).elim)]
      let w₀ : Fin (2 * N + 1) → α := fun k ↦ y.1 (-(N : ℤ) + k)
      have hw₀ : ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w₀ k := ⟨y, fun _ ↦ rfl⟩
      rw [Finset.sum_eq_single w₀ _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · dsimp only [term]
        rw [dite_eq_left hw₀, smul_apply, cylinderIndicator_apply, ite_eq_left rfl,
          Set.indicator_of_mem ((mem_cylinderSet_ofFn_iff (X := X)).mpr fun _ ↦ rfl),
          smul_eq_mul, mul_one]
        exact hf.2 m y hw₀.choose fun i hi ↦ by
          have hspec := hw₀.choose_spec ⟨(i + (N : ℤ)).toNat, by omega⟩
          dsimp only [w₀] at hspec; rw [show -(N : ℤ) + ((i + (N : ℤ)).toNat : ℤ) = i by omega]
            at hspec; exact hspec.symm
      · intro w _ hne; dsimp only [term]
        by_cases hw : ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k
        · have hny : y ∉ cylinderSet X (-(N : ℤ)) (List.ofFn w) := fun hmem ↦
            hne <| funext fun k ↦ ((mem_cylinderSet_ofFn_iff (X := X)).mp hmem k).symm
          rw [dite_eq_left hw, smul_apply, cylinderIndicator_apply, ite_eq_left rfl,
            Set.indicator_of_notMem hny, smul_zero]
        · rw [dite_eq_right hw, zero_apply]
    · rw [hf.1 m y (by omega)]
      exact (Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun w _ ↦
        hzero n m w y (by have := Finset.mem_Icc.mp hn; omega)).symm
  rw [hdecomp]; refine Submodule.sum_mem _ fun n hn ↦ Submodule.sum_mem _ fun w _ ↦ ?_
  have hn' := Finset.mem_Icc.mp hn; dsimp only [term]
  by_cases hw : ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k
  · rw [dite_eq_left hw]; exact Submodule.smul_mem _ _
      (cylinderIndicator_mem_genSubspace_pow R X (by omega) List.length_ofFn)
  · rw [dite_eq_right hw]; exact Submodule.zero_mem _

/-- Base-case upper comparison bound: `W_0 ≤ V ^ 1`. -/
theorem cylinderFiltration_zero_le_genSubspace_one [Finite α] [DiscreteTopology α] :
    cylinderFiltration R X 0 ≤ genSubspace R X ^ 1 :=
  cylinderFiltration_le_genSubspace_pow_seven R X 0

/-- Upper comparison bound: `W_N ≤ V ^ (8 * N)` for all `1 ≤ N`. -/
theorem cylinderFiltration_le_genSubspace_pow [Finite α] [DiscreteTopology α] {N : ℕ}
    (hN : 1 ≤ N) : cylinderFiltration R X N ≤ genSubspace R X ^ (8 * N) :=
  (cylinderFiltration_le_genSubspace_pow_seven R X N).trans (genSubspace_pow_mono R X (by omega))

/-- Explicit linear equivalence identifying `W_N` with functions on pairs `(n, w)` of a slice
`|n| ≤ N` and a realized word `w` of length `2 * N + 1` occurring in `X`. -/
def cylinderFiltrationEquiv [DiscreteTopology α] (N : ℕ) :
    cylinderFiltration R X N ≃ₗ[R] ({n : ℤ // n.natAbs ≤ N} ×
      {w : Fin (2 * N + 1) → α //
        ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k} → R) where
  toFun f p := f.1 (p.1.1, p.2.2.choose)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨⟨fun p ↦ if hm : p.1.natAbs ≤ N then
        g (⟨p.1, hm⟩, ⟨fun k ↦ p.2.1 (-(N : ℤ) + k), ⟨p.2, fun _ ↦ rfl⟩⟩) else 0,
      fun m ↦ by
        by_cases hm : m.natAbs ≤ N
        · refine (IsLocallyConstant.iff_exists_open _).mpr fun y ↦ ⟨cylinderSet X (-(N : ℤ))
              (List.ofFn fun k : Fin (2 * N + 1) ↦ y.1 (-(N : ℤ) + k)),
            (isClopen_cylinderSet X _ _).isOpen,
            (mem_cylinderSet_ofFn_iff (X := X)).mpr fun _ ↦ rfl, fun z hz ↦ ?_⟩
          have hw : (fun k : Fin (2 * N + 1) ↦ z.1 (-(N : ℤ) + k)) =
              (fun k : Fin (2 * N + 1) ↦ y.1 (-(N : ℤ) + k)) :=
            funext fun k ↦ (mem_cylinderSet_ofFn_iff (X := X)).mp hz k
          simp only [dite_eq_left hm]; congr 1; exact Prod.ext rfl (Subtype.ext hw)
        · exact IsLocallyConstant.of_constant _ fun _ _ ↦ by simp [hm],
      (Finset.Icc (-(N : ℤ)) N).finite_toSet.subset fun m ⟨_, hx⟩ ↦ by
        by_contra hmem
        exact hx (dite_eq_right (by simp only [Finset.mem_coe, Finset.mem_Icc] at hmem; omega))⟩,
    ⟨fun m _ hm ↦ dite_eq_right (show ¬ m.natAbs ≤ N by omega), fun m x y hxy ↦ by
      by_cases hm : m.natAbs ≤ N
      · have hw : (fun k : Fin (2 * N + 1) ↦ x.1 (-(N : ℤ) + k)) =
            (fun k : Fin (2 * N + 1) ↦ y.1 (-(N : ℤ) + k)) :=
          funext fun k ↦ hxy (-(N : ℤ) + k) (by omega)
        simp only [coe_mk, dite_eq_left hm]; congr 1; exact Prod.ext rfl (Subtype.ext hw)
      · simp [hm]⟩⟩
  left_inv f := Subtype.ext <| by
    ext ⟨m, y⟩
    by_cases hm : m.natAbs ≤ N
    · simp only [coe_mk, dite_eq_left hm]; refine f.2.2 m _ y fun i hi ↦ ?_
      have hw : ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = y.1 (-(N : ℤ) + k) :=
        ⟨y, fun _ ↦ rfl⟩
      have hspec := hw.choose_spec ⟨(i + (N : ℤ)).toNat, by omega⟩
      rwa [show -(N : ℤ) + ((i + (N : ℤ)).toNat : ℤ) = i by omega] at hspec
    · simp only [coe_mk, dite_eq_right hm]; exact (f.2.1 m y (by omega)).symm
  right_inv g := funext fun ⟨n₀, w₀⟩ ↦ by
    simp only [coe_mk, dite_eq_left n₀.2]
    congr 1; exact Prod.ext rfl (Subtype.ext (funext fun k ↦ w₀.2.choose_spec k))

@[simp] theorem cylinderFiltrationEquiv_apply [DiscreteTopology α] (N : ℕ)
    (f : cylinderFiltration R X N)
    (p : {n : ℤ // n.natAbs ≤ N} ×
      {w : Fin (2 * N + 1) → α // ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k}) :
    cylinderFiltrationEquiv R X N f p = f.1 (p.1.1, p.2.2.choose) := by rfl

@[simp] theorem cylinderFiltrationEquiv_symm_apply [DiscreteTopology α] (N : ℕ)
    (g : {n : ℤ // n.natAbs ≤ N} ×
      {w : Fin (2 * N + 1) → α // ∃ x : X, ∀ k : Fin (2 * N + 1), x.1 (-(N : ℤ) + k) = w k} → R)
    (p : ℤ × X) : ((cylinderFiltrationEquiv R X N).symm g : SubshiftConvolutionAlgebra R X) p =
      if hm : p.1.natAbs ≤ N then
        g (⟨p.1, hm⟩, ⟨fun k ↦ p.2.1 (-(N : ℤ) + k), ⟨p.2, fun _ ↦ rfl⟩⟩) else 0 := by rfl

omit [CommSemiring R] in
private theorem exists_window_of_isLocallyConstant [CompactSpace X] {g : X → R}
    (hg : IsLocallyConstant g) :
    ∃ M : ℕ, ∀ x y : X, (∀ i : ℤ, i.natAbs ≤ M → x.1 i = y.1 i) → g x = g y := by
  classical
  have hlocal : ∀ x : X, ∃ (I : Finset ℤ) (u : ℤ → Set α),
      (∀ i ∈ I, IsOpen (u i) ∧ x.1 i ∈ u i) ∧
        ∀ y : X, (∀ i ∈ I, y.1 i ∈ u i) → g y = g x := fun x ↦ by
    obtain ⟨U, hUopen, hxU, hUeq⟩ := hg.exists_open x
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hUopen
    obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hVopen x.1 hxU
    exact ⟨I, u, hu, fun y hy ↦ hUeq y (hpi fun i hi ↦ hy i (Finset.mem_coe.mp hi))⟩
  choose I u hu hgeq using hlocal
  let W : X → Set X := fun x ↦ Subtype.val ⁻¹' ((I x : Set ℤ).pi (u x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W
    (fun x ↦ (isOpen_set_pi (I x).finite_toSet fun i hi ↦ (hu x i hi).1).preimage
      continuous_subtype_val)
    fun x _ ↦ mem_iUnion.mpr ⟨x, fun i hi ↦ (hu x i (Finset.mem_coe.mp hi)).2⟩
  refine ⟨t.sup fun x ↦ (I x).sup Int.natAbs, fun y z hyz ↦ ?_⟩
  obtain ⟨x, hx, hyW⟩ := mem_iUnion₂.mp (ht (mem_univ y))
  have hzW : z ∈ W x := fun i hi ↦ by
    rw [← hyz i (le_trans (Finset.le_sup (f := Int.natAbs) (Finset.mem_coe.mp hi))
      (Finset.le_sup (f := fun w ↦ (I w).sup Int.natAbs) hx))]; exact hyW i hi
  exact (hgeq x y fun i hi ↦ hyW i (Finset.mem_coe.mpr hi)).trans
    (hgeq x z fun i hi ↦ hzW i (Finset.mem_coe.mpr hi)).symm

/-- Exhaustiveness of the cylinder filtration over any compact subshift `X`. -/
theorem exists_mem_cylinderFiltration [CompactSpace X] (f : SubshiftConvolutionAlgebra R X) :
    ∃ N : ℕ, f ∈ cylinderFiltration R X N := by
  classical
  choose M hM using fun n : ℤ ↦
    exists_window_of_isLocallyConstant R X (f.locallyConstant_slice n)
  let N : ℕ := max (f.supportSlice.sup Int.natAbs) (f.supportSlice.sup M)
  refine ⟨N, fun n x hn ↦ apply_eq_zero_of_notMem_supportSlice (fun hmem ↦ ?_) x,
    fun n x y hxy ↦ ?_⟩
  · have hle : n.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hmem) (le_max_left _ _)
    omega
  · by_cases hn : n ∈ f.supportSlice
    · exact hM n x y fun i hi ↦
        hxy i (le_trans hi (le_trans (Finset.le_sup (f := M) hn) (le_max_right _ _)))
    · rw [apply_eq_zero_of_notMem_supportSlice hn x, apply_eq_zero_of_notMem_supportSlice hn y]

/-- The powers of `genSubspace R X` exhaust `SubshiftConvolutionAlgebra R X` when the alphabet is
finite and discrete. -/
theorem iSup_genSubspace_pow_eq_top [Finite α] [DiscreteTopology α] :
    ⨆ N : ℕ, genSubspace R X ^ N = ⊤ := by
  refine le_antisymm le_top fun f _ ↦ ?_
  obtain ⟨N, hN⟩ := exists_mem_cylinderFiltration R X f
  exact Submodule.mem_iSup_of_mem (7 * N + 1)
    (cylinderFiltration_le_genSubspace_pow_seven R X N hN)

/-- Over a finite discrete alphabet, `SubshiftConvolutionAlgebra R X` is of `FiniteType`. -/
instance instFiniteType [Finite α] [DiscreteTopology α] :
    Algebra.FiniteType R (SubshiftConvolutionAlgebra R X) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : Finset (SubshiftConvolutionAlgebra R X) :=
    {shiftGen R X, shiftInvGen R X} ∪ Finset.univ.image (symbolGen R X)
  let A : Subalgebra R (SubshiftConvolutionAlgebra R X) := Algebra.adjoin R (S : Set _)
  refine ⟨⟨S, le_antisymm le_top fun f _ ↦ ?_⟩⟩
  have hV : genSubspace R X ≤ A.toSubmodule := Submodule.span_le.mpr fun g hg ↦ by
    rcases hg with hg | ⟨a, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact A.one_mem
      · exact Algebra.subset_adjoin (by simp [S])
      · exact Algebra.subset_adjoin (by simp [S])
    · exact Algebra.subset_adjoin (by simp [S])
  have hpow : ∀ N : ℕ, genSubspace R X ^ N ≤ A.toSubmodule := fun N ↦ by
    induction N with
    | zero => rw [Submodule.pow_zero]; exact Submodule.one_le.mpr A.one_mem
    | succ N ih =>
      rw [Submodule.pow_succ]; exact Submodule.mul_le.mpr fun a ha b hb ↦ A.mul_mem (ih ha) (hV hb)
  exact (iSup_le hpow) (by rw [iSup_genSubspace_pow_eq_top]; trivial)
end Filtration

/-! ### Nontriviality witnesses -/

section Witness
/-- The singleton constant subshift consisting solely of `fun _ ↦ a`, for any `T1Space` `α`. -/
def constantSubshift {α : Type*} [TopologicalSpace α] [T1Space α] (a : α) : Subshift α ℤ where
  carrier := {fun _ ↦ a}
  isClosed := isClosed_singleton
  mapsTo _ _ hx := by simp only [mem_singleton_iff] at hx ⊢; ext h; simp [hx]

theorem constantSubshift_def {α : Type*} [TopologicalSpace α] [T1Space α] (a : α) :
    (constantSubshift a : Set (ℤ → α)) = {fun _ ↦ a} := by rfl

@[simp, grind =] theorem mem_constantSubshift_iff {α : Type*} [TopologicalSpace α] [T1Space α]
    {a : α} {x : ℤ → α} : x ∈ constantSubshift a ↔ x = fun _ ↦ a := Iff.rfl

/-- Every singleton constant subshift is nonempty. -/
instance instNonempty_constantSubshift {α : Type*} [TopologicalSpace α] [T1Space α] (a : α) :
    Nonempty (constantSubshift a) := ⟨⟨fun _ ↦ a, rfl⟩⟩

/-- Concrete nontrivial witness: `SubshiftConvolutionAlgebra ℚ (constantSubshift false)`. -/
theorem nontrivial_rat_constantFalse :
    Nontrivial (SubshiftConvolutionAlgebra ℚ (constantSubshift false)) := instNontrivial

/-- On the constant-`false` subshift over `ℚ`, `shiftGen ≠ 0`. -/
theorem shiftGen_rat_constantFalse_ne_zero : shiftGen ℚ (constantSubshift false) ≠ 0 :=
  shiftPow_ne_zero ℚ (constantSubshift false) 1

/-- On the constant-`false` subshift over `ℚ`, `symbolGen false = 1`. -/
theorem symbolGen_rat_constantFalse_false : symbolGen ℚ (constantSubshift false) false = 1 := by
  ext ⟨n, x⟩; have hx : x.1 = fun _ ↦ false := x.2; by_cases hn : n = 0 <;> simp [hn, hx]

/-- On the constant-`false` subshift over `ℚ`, `symbolGen true = 0`. -/
theorem symbolGen_rat_constantFalse_true : symbolGen ℚ (constantSubshift false) true = 0 := by
  ext ⟨n, x⟩; have hx : x.1 = fun _ ↦ false := x.2; by_cases hn : n = 0 <;> simp [hn, hx]

/-- Negative filtration witness: `shiftPow 2` does not belong to `W_1`. -/
theorem shiftPow_two_notMem_cylinderFiltration_one :
    shiftPow ℚ (constantSubshift false) 2 ∉ cylinderFiltration ℚ (constantSubshift false) 1 := by
  intro h; have hval := h.1 2 ⟨fun _ ↦ false, rfl⟩ (by decide); simp at hval

/-- Negative grading witness: `shiftGen` does not belong to the degree-`0` homogeneous piece. -/
theorem shiftGen_notMem_homogeneousSubmodule_zero :
    shiftGen ℚ (constantSubshift false) ∉ homogeneousSubmodule ℚ (constantSubshift false) 0 := by
  intro h; have hval := h 1 (by decide) ⟨fun _ ↦ false, rfl⟩; simp at hval
end Witness

end SubshiftConvolutionAlgebra

end PaperLib.Algebra
