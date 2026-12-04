module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
# Persistence Landscape Space, Inner Product, and $L^p$ / Supremum Norms

This module formalizes the ambient persistence landscape space $\mathcal{L}$ of finitely many
non-zero compactly supported continuous real-valued layer functions
$\mathbb{N}_+ \to_0 C_c(\mathbb{R}, \mathbb{R})$, equips it with its real vector space and
inner product space structure, develops the $L^p$-norm (including the Minkowski triangle inequality
for $1 \le p$) and supremum norm, establishes disjoint-support orthogonal norm identities, and
defines the persistence landscape cone `PaperLib.AlgebraicTopology.IsPersistenceLandscape`.

## Main declarations

- `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace`: finitely supported sequences
  $\mathbb{N}_+ \to_0 C_c(\mathbb{R}, \mathbb{R})$ with `AddCommGroup`, `Module ℝ`, `Nontrivial`,
  `ofFinsupp`, `single`, `layer`, `layerSupport`, and `toFinsuppLinearEquiv`.
- `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.innerVal`,
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.instNormedAddCommGroup`,
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.instInnerProductSpace`: $L^2$ inner product
  and `InnerProductSpace ℝ PersistenceLandscapeSpace` built via `InnerProductSpace.Core`.
- `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.lpNorm`,
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.lpNorm_add_le`,
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.lpNorm_two_eq_norm`,
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.supNorm`: $L^p$ norms (with Minkowski
  inequality for $1 \le p$), equality of $L^2$ and Hilbert norms, and supremum norm.
- `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.inner_eq_zero_of_mul_eq_zero`,
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.lpNorm_sub_rpow_eq_add_of_mul_eq_zero`, and
  `PaperLib.AlgebraicTopology.PersistenceLandscapeSpace.supNorm_sub_eq_max_of_nonneg_of_mul_eq_zero`
  (disjoint-support orthogonal inner product and norm identities).
- `PaperLib.AlgebraicTopology.IsPersistenceLandscape`:
  persistence landscape cone predicate.
-/

public section

open MeasureTheory
open scoped CompactlySupported ENNReal InnerProductSpace

namespace PaperLib.AlgebraicTopology

/-- Ambient vector space $\mathcal{L}$ of persistence landscape sequences, modeled as finitely
supported functions $\mathbb{N}_+ \to_0 C_c(\mathbb{R}, \mathbb{R})$ of compactly supported
continuous real-valued layer functions. -/
@[ext]
structure PersistenceLandscapeSpace : Type where
  /-- Underlying finitely supported sequence of compactly supported continuous layer functions. -/
  toFinsupp : ℕ+ →₀ C_c(ℝ, ℝ)

namespace PersistenceLandscapeSpace

section Carrier

/-- Construct a `PersistenceLandscapeSpace` element from `f : ℕ+ →₀ C_c(ℝ, ℝ)`. -/
@[expose]
def ofFinsupp (f : ℕ+ →₀ C_c(ℝ, ℝ)) : PersistenceLandscapeSpace := ⟨f⟩

/-- Definitional unfolding of `PersistenceLandscapeSpace.ofFinsupp`. -/
lemma ofFinsupp_def (f : ℕ+ →₀ C_c(ℝ, ℝ)) : ofFinsupp f = ⟨f⟩ := rfl

/-- Projecting `ofFinsupp f` recovers `f`. -/
@[simp, grind =]
lemma toFinsupp_ofFinsupp (f : ℕ+ →₀ C_c(ℝ, ℝ)) : (ofFinsupp f).toFinsupp = f := rfl

/-- Wrapping `f.toFinsupp` via `ofFinsupp` recovers `f`. -/
@[simp, grind =]
lemma ofFinsupp_toFinsupp (f : PersistenceLandscapeSpace) : ofFinsupp f.toFinsupp = f := rfl

/-- Injectivity of `PersistenceLandscapeSpace.toFinsupp`. -/
lemma toFinsupp_injective : Function.Injective toFinsupp :=
  fun _ _ h ↦ PersistenceLandscapeSpace.ext h

/-- Injectivity of `PersistenceLandscapeSpace.ofFinsupp`. -/
lemma ofFinsupp_injective : Function.Injective ofFinsupp := fun _ _ h ↦ congrArg toFinsupp h

/-- The $j$-th layer function $\lambda_j \in C_c(\mathbb{R}, \mathbb{R})$ of
$f \in \mathcal{L}$. -/
@[expose]
def layer (f : PersistenceLandscapeSpace) (j : ℕ+) : C_c(ℝ, ℝ) := f.toFinsupp j

/-- Definitional unfolding of `PersistenceLandscapeSpace.layer`. -/
lemma layer_def (f : PersistenceLandscapeSpace) (j : ℕ+) : f.layer j = f.toFinsupp j := rfl

/-- Evaluating the $j$-th layer of `ofFinsupp f`. -/
@[simp, grind =]
lemma layer_ofFinsupp (f : ℕ+ →₀ C_c(ℝ, ℝ)) (j : ℕ+) : (ofFinsupp f).layer j = f j := rfl

/-- Layerwise extensionality for `PersistenceLandscapeSpace`. -/
@[ext]
lemma ext_layer {f g : PersistenceLandscapeSpace} (h : ∀ j : ℕ+, f.layer j = g.layer j) :
    f = g :=
  PersistenceLandscapeSpace.ext (Finsupp.ext h)

/-- Characterization of equality in `PersistenceLandscapeSpace` by equality of all layers. -/
lemma ext_iff_layer {f g : PersistenceLandscapeSpace} : f = g ↔ ∀ j : ℕ+, f.layer j = g.layer j :=
  ⟨fun h _ ↦ h ▸ rfl, ext_layer⟩

/-- The finite support $\{j \in \mathbb{N}_+ \mid f.\mathrm{layer}\ j \neq 0\}$ of layers of
$f \in \mathcal{L}$. -/
@[expose]
def layerSupport (f : PersistenceLandscapeSpace) : Finset ℕ+ := f.toFinsupp.support

/-- Definitional unfolding of `PersistenceLandscapeSpace.layerSupport`. -/
lemma layerSupport_def (f : PersistenceLandscapeSpace) :
    f.layerSupport = f.toFinsupp.support := rfl

/-- Membership in `layerSupport` characterizes nonzero layers. -/
@[simp, grind =]
lemma mem_layerSupport_iff (f : PersistenceLandscapeSpace) (j : ℕ+) :
    j ∈ f.layerSupport ↔ f.layer j ≠ 0 :=
  Finsupp.mem_support_iff

/-- Any layer outside `f.layerSupport` vanishes identically. -/
lemma layer_eq_zero_of_notMem_layerSupport {f : PersistenceLandscapeSpace} {j : ℕ+}
    (hj : j ∉ f.layerSupport) : f.layer j = 0 :=
  Finsupp.notMem_support_iff.mp hj

/-- Zero element of `PersistenceLandscapeSpace`. -/
instance instZero : Zero PersistenceLandscapeSpace := ⟨⟨0⟩⟩

/-- Inhabited instance for `PersistenceLandscapeSpace`. -/
instance instInhabited : Inhabited PersistenceLandscapeSpace := ⟨0⟩

/-- Pointwise layer addition on `PersistenceLandscapeSpace`. -/
noncomputable instance instAdd : Add PersistenceLandscapeSpace :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩

/-- Pointwise layer negation on `PersistenceLandscapeSpace`. -/
noncomputable instance instNeg : Neg PersistenceLandscapeSpace := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩

/-- Pointwise layer subtraction on `PersistenceLandscapeSpace`. -/
noncomputable instance instSub : Sub PersistenceLandscapeSpace :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

/-- Natural scalar multiplication on `PersistenceLandscapeSpace`. -/
noncomputable instance instSMulNat : SMul ℕ PersistenceLandscapeSpace :=
  ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩

/-- Integer scalar multiplication on `PersistenceLandscapeSpace`. -/
noncomputable instance instSMulInt : SMul ℤ PersistenceLandscapeSpace :=
  ⟨fun z f ↦ ⟨z • f.toFinsupp⟩⟩

/-- Real scalar multiplication on `PersistenceLandscapeSpace`. -/
noncomputable instance instSMulReal : SMul ℝ PersistenceLandscapeSpace :=
  ⟨fun r f ↦ ⟨r • f.toFinsupp⟩⟩

@[simp, grind =]
lemma toFinsupp_zero : (0 : PersistenceLandscapeSpace).toFinsupp = 0 := rfl

@[simp, grind =]
lemma toFinsupp_add (f g : PersistenceLandscapeSpace) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl

@[simp, grind =]
lemma toFinsupp_neg (f : PersistenceLandscapeSpace) : (-f).toFinsupp = -f.toFinsupp := rfl

@[simp, grind =]
lemma toFinsupp_sub (f g : PersistenceLandscapeSpace) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl

@[simp, grind =]
lemma toFinsupp_nsmul (n : ℕ) (f : PersistenceLandscapeSpace) :
    (n • f).toFinsupp = n • f.toFinsupp := rfl

@[simp, grind =]
lemma toFinsupp_zsmul (z : ℤ) (f : PersistenceLandscapeSpace) :
    (z • f).toFinsupp = z • f.toFinsupp := rfl

@[simp, grind =]
lemma toFinsupp_smul (c : ℝ) (f : PersistenceLandscapeSpace) :
    (c • f).toFinsupp = c • f.toFinsupp := rfl

/-- Additive commutative group structure on `PersistenceLandscapeSpace`, inherited from
`ℕ+ →₀ C_c(ℝ, ℝ)`. -/
noncomputable instance instAddCommGroup : AddCommGroup PersistenceLandscapeSpace :=
  toFinsupp_injective.addCommGroup toFinsupp toFinsupp_zero toFinsupp_add toFinsupp_neg
    toFinsupp_sub (fun f n ↦ toFinsupp_nsmul n f) (fun f z ↦ toFinsupp_zsmul z f)

/-- Real vector space structure on `PersistenceLandscapeSpace`, inherited from
`ℕ+ →₀ C_c(ℝ, ℝ)`. -/
noncomputable instance instModuleReal : Module ℝ PersistenceLandscapeSpace :=
  toFinsupp_injective.module ℝ
    { toFun := toFinsupp, map_zero' := toFinsupp_zero, map_add' := toFinsupp_add }
    toFinsupp_smul

/-- The `0` element of `PersistenceLandscapeSpace` has zero $j$-th layer. -/
@[simp, grind =]
lemma layer_zero (j : ℕ+) : (0 : PersistenceLandscapeSpace).layer j = 0 := rfl

/-- Layer evaluation distributes over addition. -/
@[simp, grind =]
lemma layer_add (f g : PersistenceLandscapeSpace) (j : ℕ+) :
    (f + g).layer j = f.layer j + g.layer j := rfl

/-- Layer evaluation commutes with negation. -/
@[simp, grind =]
lemma layer_neg (f : PersistenceLandscapeSpace) (j : ℕ+) : (-f).layer j = -f.layer j := rfl

/-- Layer evaluation distributes over subtraction. -/
@[simp, grind =]
lemma layer_sub (f g : PersistenceLandscapeSpace) (j : ℕ+) :
    (f - g).layer j = f.layer j - g.layer j := rfl

/-- Layer evaluation commutes with scalar multiplication. -/
@[simp, grind =]
lemma layer_smul (c : ℝ) (f : PersistenceLandscapeSpace) (j : ℕ+) :
    (c • f).layer j = c • f.layer j := rfl

/-- Layer support of `0` is empty. -/
@[simp, grind =]
lemma layerSupport_zero : (0 : PersistenceLandscapeSpace).layerSupport = ∅ :=
  Finsupp.support_zero

/-- Layer support of `f + g` is contained in the union of the supports of `f` and `g`. -/
lemma layerSupport_add_subset (f g : PersistenceLandscapeSpace) :
    (f + g).layerSupport ⊆ f.layerSupport ∪ g.layerSupport := by
  classical
  exact Finsupp.support_add

/-- Negation preserves layer support. -/
@[simp, grind =]
lemma layerSupport_neg (f : PersistenceLandscapeSpace) : (-f).layerSupport = f.layerSupport :=
  Finsupp.support_neg f.toFinsupp

/-- Layer support of `f - g` is contained in the union of the supports of `f` and `g`. -/
lemma layerSupport_sub_subset (f g : PersistenceLandscapeSpace) :
    (f - g).layerSupport ⊆ f.layerSupport ∪ g.layerSupport := by
  simpa [sub_eq_add_neg] using layerSupport_add_subset f (-g)

/-- Scalar multiplication does not enlarge layer support. -/
lemma layerSupport_smul_subset (c : ℝ) (f : PersistenceLandscapeSpace) :
    (c • f).layerSupport ⊆ f.layerSupport :=
  Finsupp.support_smul

/-- Canonical `ℝ`-linear equivalence `PersistenceLandscapeSpace ≃ₗ[ℝ] (ℕ+ →₀ C_c(ℝ, ℝ))`. -/
@[expose]
noncomputable def toFinsuppLinearEquiv : PersistenceLandscapeSpace ≃ₗ[ℝ] (ℕ+ →₀ C_c(ℝ, ℝ)) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma toFinsuppLinearEquiv_apply (f : PersistenceLandscapeSpace) :
    toFinsuppLinearEquiv f = f.toFinsupp := rfl

@[simp, grind =]
lemma toFinsuppLinearEquiv_symm_apply (f : ℕ+ →₀ C_c(ℝ, ℝ)) :
    toFinsuppLinearEquiv.symm f = ofFinsupp f := rfl

@[simp, grind =]
lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → PersistenceLandscapeSpace) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum toFinsuppLinearEquiv f s

@[simp, grind =]
lemma layer_sum {ι : Type*} (s : Finset ι) (f : ι → PersistenceLandscapeSpace) (j : ℕ+) :
    (∑ i ∈ s, f i).layer j = ∑ i ∈ s, (f i).layer j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Single-layer element supported at layer `j` with value `g : C_c(ℝ, ℝ)`. -/
@[expose]
noncomputable def single (j : ℕ+) (g : C_c(ℝ, ℝ)) : PersistenceLandscapeSpace :=
  ⟨Finsupp.single j g⟩

/-- Definitional unfolding of `PersistenceLandscapeSpace.single`. -/
lemma single_def (j : ℕ+) (g : C_c(ℝ, ℝ)) : single j g = ofFinsupp (Finsupp.single j g) := rfl

@[simp, grind =]
lemma toFinsupp_single (j : ℕ+) (g : C_c(ℝ, ℝ)) :
    (single j g).toFinsupp = Finsupp.single j g := rfl

@[simp, grind =]
lemma layer_single_same (j : ℕ+) (g : C_c(ℝ, ℝ)) : (single j g).layer j = g :=
  Finsupp.single_eq_same

@[simp, grind =]
lemma layer_single_of_ne {j k : ℕ+} (h : k ≠ j) (g : C_c(ℝ, ℝ)) : (single j g).layer k = 0 :=
  Finsupp.single_eq_of_ne h

/-- Layer evaluation at `k` of `single j g` via `if j = k then g else 0`. -/
lemma layer_single (j k : ℕ+) (g : C_c(ℝ, ℝ)) [Decidable (j = k)] :
    (single j g).layer k = if j = k then g else 0 :=
  Finsupp.single_apply

@[simp, grind =]
lemma single_zero (j : ℕ+) : single j 0 = 0 :=
  PersistenceLandscapeSpace.ext (Finsupp.single_zero j)

/-- `single j` preserves addition. -/
lemma single_add (j : ℕ+) (g₁ g₂ : C_c(ℝ, ℝ)) :
    single j (g₁ + g₂) = single j g₁ + single j g₂ :=
  PersistenceLandscapeSpace.ext (Finsupp.single_add j g₁ g₂)

/-- `single j` commutes with negation. -/
lemma single_neg (j : ℕ+) (g : C_c(ℝ, ℝ)) : single j (-g) = -(single j g) :=
  PersistenceLandscapeSpace.ext (Finsupp.single_neg j g)

/-- `single j` preserves subtraction. -/
lemma single_sub (j : ℕ+) (g₁ g₂ : C_c(ℝ, ℝ)) :
    single j (g₁ - g₂) = single j g₁ - single j g₂ :=
  PersistenceLandscapeSpace.ext (Finsupp.single_sub j g₁ g₂)

/-- `single j` commutes with scalar multiplication. -/
lemma single_smul (j : ℕ+) (c : ℝ) (g : C_c(ℝ, ℝ)) : single j (c • g) = c • single j g :=
  PersistenceLandscapeSpace.ext (Finsupp.smul_single c j g).symm

/-- Layer support of `single j g` is contained in `{j}`. -/
lemma layerSupport_single_subset (j : ℕ+) (g : C_c(ℝ, ℝ)) : (single j g).layerSupport ⊆ {j} :=
  Finsupp.support_single_subset

/-- Layer support of `single j g` equals `{j}` whenever `g ≠ 0`. -/
lemma layerSupport_single {j : ℕ+} {g : C_c(ℝ, ℝ)} (hg : g ≠ 0) :
    (single j g).layerSupport = {j} := by
  classical
  simp [layerSupport_def, Finsupp.support_single, hg]

end Carrier

/-! ### Inner product and Hilbert-space structure -/

section InnerProduct

/-- $L^2$ inner product $\langle f, g \rangle = \sum_{j=1}^{\infty} \int_{\mathbb{R}}
f_j(t)\, g_j(t)\, dt$ on `PersistenceLandscapeSpace`. -/
@[expose]
noncomputable def innerVal (f g : PersistenceLandscapeSpace) : ℝ :=
  ∑' j : ℕ+, ∫ t : ℝ, f.layer j t * g.layer j t

/-- Definitional unfolding of `PersistenceLandscapeSpace.innerVal`. -/
lemma innerVal_def (f g : PersistenceLandscapeSpace) :
    f.innerVal g = ∑' j : ℕ+, ∫ t : ℝ, f.layer j t * g.layer j t := rfl

private lemma layer_mul_integrable (f g : PersistenceLandscapeSpace) (j : ℕ+) :
    Integrable (fun t : ℝ ↦ f.layer j t * g.layer j t) :=
  (f.layer j * g.layer j).integrable

/-- For any finite set `s` containing `f.layerSupport ∩ g.layerSupport`, `f.innerVal g` reduces to a
finite sum over `s`. -/
lemma innerVal_eq_sum_of_subset (f g : PersistenceLandscapeSpace) {s : Finset ℕ+}
    (hs : f.layerSupport ∩ g.layerSupport ⊆ s) :
    f.innerVal g = ∑ j ∈ s, ∫ t : ℝ, f.layer j t * g.layer j t := by
  rw [innerVal_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hjnot : j ∉ f.layerSupport ∩ g.layerSupport := fun hmem ↦ hj (hs hmem)
  rw [Finset.mem_inter, not_and_or] at hjnot
  rcases hjnot with hnf | hng
  · simp [layer_eq_zero_of_notMem_layerSupport hnf]
  · simp [layer_eq_zero_of_notMem_layerSupport hng]

/-- Finite-sum formula for `innerVal` over `f.layerSupport`. -/
theorem innerVal_eq_sum (f g : PersistenceLandscapeSpace) :
    f.innerVal g = ∑ j ∈ f.layerSupport, ∫ t : ℝ, f.layer j t * g.layer j t :=
  innerVal_eq_sum_of_subset f g Finset.inter_subset_left

/-- Symmetry of `innerVal`. -/
theorem innerVal_symm (f g : PersistenceLandscapeSpace) : f.innerVal g = g.innerVal f := by
  simp only [innerVal_def, mul_comm]

/-- Nonnegativity of `f.innerVal f`. -/
theorem innerVal_self_nonneg (f : PersistenceLandscapeSpace) : 0 ≤ f.innerVal f := by
  rw [innerVal_def]
  exact tsum_nonneg fun j ↦ integral_nonneg fun t ↦ mul_self_nonneg (f.layer j t)

/-- Left additivity of `innerVal`. -/
theorem innerVal_add_left (f₁ f₂ g : PersistenceLandscapeSpace) :
    (f₁ + f₂).innerVal g = f₁.innerVal g + f₂.innerVal g := by
  let s : Finset ℕ+ := f₁.layerSupport ∪ f₂.layerSupport
  have h0 : (f₁ + f₂).layerSupport ∩ g.layerSupport ⊆ s :=
    Finset.inter_subset_left.trans (layerSupport_add_subset f₁ f₂)
  have h1 : f₁.layerSupport ∩ g.layerSupport ⊆ s :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have h2 : f₂.layerSupport ∩ g.layerSupport ⊆ s :=
    Finset.inter_subset_left.trans Finset.subset_union_right
  rw [innerVal_eq_sum_of_subset (f₁ + f₂) g h0, innerVal_eq_sum_of_subset f₁ g h1,
    innerVal_eq_sum_of_subset f₂ g h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd : (fun t : ℝ ↦ (f₁ + f₂).layer j t * g.layer j t) =
      fun t : ℝ ↦ f₁.layer j t * g.layer j t + f₂.layer j t * g.layer j t := by
    ext t
    simp [add_mul]
  rw [hadd]
  exact integral_add (layer_mul_integrable f₁ g j) (layer_mul_integrable f₂ g j)

/-- Left homogeneity of `innerVal`. -/
theorem innerVal_smul_left (c : ℝ) (f g : PersistenceLandscapeSpace) :
    (c • f).innerVal g = c * f.innerVal g := by
  have h0 : (c • f).layerSupport ∩ g.layerSupport ⊆ f.layerSupport :=
    Finset.inter_subset_left.trans (layerSupport_smul_subset c f)
  rw [innerVal_eq_sum_of_subset (c • f) g h0, innerVal_eq_sum f g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : (fun t : ℝ ↦ (c • f).layer j t * g.layer j t) =
      fun t : ℝ ↦ c * (f.layer j t * g.layer j t) := by
    ext t
    simp [smul_eq_mul, mul_assoc]
  rw [hsmul, integral_const_mul]

/-- Positive definiteness of `innerVal`: `f.innerVal f = 0 ↔ f = 0`. -/
theorem innerVal_self_eq_zero_iff (f : PersistenceLandscapeSpace) : f.innerVal f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [innerVal_eq_sum] at h
    have hterm : ∀ j ∈ f.layerSupport, ∫ t : ℝ, f.layer j t * f.layer j t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        integral_nonneg fun t ↦ mul_self_nonneg (f.layer j t)).mp h
    ext j t
    by_cases hj : j ∈ f.layerSupport
    · by_contra ht
      have hpos : 0 < ∫ x : ℝ, f.layer j x * f.layer j x :=
        Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
          (f.layer j * f.layer j).continuous
          (f.layer j * f.layer j).hasCompactSupport
          (fun x ↦ mul_self_nonneg (f.layer j x))
          (mul_self_ne_zero.mpr ht)
      linarith [hterm j hj]
    · simp [layer_eq_zero_of_notMem_layerSupport hj]
  · rintro rfl
    simp [innerVal_def]

/-- `InnerProductSpace.Core` induced by `innerVal` on `PersistenceLandscapeSpace`. -/
@[expose, instance_reducible]
noncomputable def innerProductCore : InnerProductSpace.Core ℝ PersistenceLandscapeSpace where
  inner := innerVal
  conj_inner_symm f g := by simpa using innerVal_symm g f
  re_inner_nonneg f := by simpa using innerVal_self_nonneg f
  definite f h := (innerVal_self_eq_zero_iff f).mp h
  add_left := innerVal_add_left
  smul_left f g r := by simpa using innerVal_smul_left r f g

/-- Normed additive commutative group structure on `PersistenceLandscapeSpace` induced by the
$L^2$ inner product. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup PersistenceLandscapeSpace :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ PersistenceLandscapeSpace _ _ _ innerProductCore

/-- Real inner product space structure on `PersistenceLandscapeSpace`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ PersistenceLandscapeSpace :=
  InnerProductSpace.ofCore innerProductCore.toCore

/-- Unfolding of the real inner product on `PersistenceLandscapeSpace` as a series of integrals. -/
theorem inner_eq_tsum_integral (f g : PersistenceLandscapeSpace) :
    ⟪f, g⟫_ℝ = ∑' j : ℕ+, ∫ t : ℝ, f.layer j t * g.layer j t := rfl

/-- Finite-sum formula for the real inner product on `PersistenceLandscapeSpace`. -/
theorem inner_eq_sum (f g : PersistenceLandscapeSpace) :
    ⟪f, g⟫_ℝ = ∑ j ∈ f.layerSupport, ∫ t : ℝ, f.layer j t * g.layer j t :=
  innerVal_eq_sum f g

/-- Finite-sum formula for `⟪f, g⟫_ℝ` over any finite superset of `f.layerSupport ∩ g.layerSupport`.
-/
theorem inner_eq_sum_of_subset (f g : PersistenceLandscapeSpace) {s : Finset ℕ+}
    (hs : f.layerSupport ∩ g.layerSupport ⊆ s) :
    ⟪f, g⟫_ℝ = ∑ j ∈ s, ∫ t : ℝ, f.layer j t * g.layer j t :=
  innerVal_eq_sum_of_subset f g hs

/-- Squared-norm series formula $\|f\|^2 = \sum_{j=1}^{\infty} \int_{\mathbb{R}} f_j(t)^2\, dt$. -/
theorem norm_sq_eq_tsum_integral (f : PersistenceLandscapeSpace) :
    ‖f‖ ^ 2 = ∑' j : ℕ+, ∫ t : ℝ, f.layer j t ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) f, RCLike.re_to_real, inner_eq_tsum_integral]
  simp_rw [sq]

/-- Finite-sum formula for $\|f\|^2$ over `f.layerSupport`. -/
theorem norm_sq_eq_sum (f : PersistenceLandscapeSpace) :
    ‖f‖ ^ 2 = ∑ j ∈ f.layerSupport, ∫ t : ℝ, f.layer j t ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) f, RCLike.re_to_real, inner_eq_sum]
  simp_rw [sq]

/-- Nonnegative layer functions have nonnegative inner product. -/
theorem inner_nonneg_of_nonneg {f g : PersistenceLandscapeSpace}
    (hf : ∀ j : ℕ+, ∀ t : ℝ, 0 ≤ f.layer j t) (hg : ∀ j : ℕ+, ∀ t : ℝ, 0 ≤ g.layer j t) :
    0 ≤ ⟪f, g⟫_ℝ := by
  rw [inner_eq_tsum_integral]
  exact tsum_nonneg fun j ↦ integral_nonneg fun t ↦ mul_nonneg (hf j t) (hg j t)

end InnerProduct

/-! ### $L^p$ norms and supremum norm -/

section Norms

/-- The $L^p$-norm $\|f\|_p = \left(\sum_{j=1}^{\infty} \int_{\mathbb{R}} |f_j(t)|^p\, dt
\right)^{1/p}$ on `PersistenceLandscapeSpace`. -/
@[expose]
noncomputable def lpNorm (p : ℝ) (f : PersistenceLandscapeSpace) : ℝ :=
  (∑' j : ℕ+, ∫ t : ℝ, |f.layer j t| ^ p) ^ (1 / p)

/-- Definitional unfolding of `PersistenceLandscapeSpace.lpNorm`. -/
lemma lpNorm_def (p : ℝ) (f : PersistenceLandscapeSpace) :
    lpNorm p f = (∑' j : ℕ+, ∫ t : ℝ, |f.layer j t| ^ p) ^ (1 / p) := rfl

private lemma continuous_abs_layer_rpow {p : ℝ} (hp : 0 < p) (f : PersistenceLandscapeSpace)
    (j : ℕ+) : Continuous fun t : ℝ ↦ |f.layer j t| ^ p :=
  (f.layer j).continuous.abs.rpow_const fun _ ↦ Or.inr hp.le

private lemma hasCompactSupport_abs_layer_rpow {p : ℝ} (hp : 0 < p)
    (f : PersistenceLandscapeSpace) (j : ℕ+) :
    HasCompactSupport fun t : ℝ ↦ |f.layer j t| ^ p := by
  change HasCompactSupport ((fun y : ℝ ↦ |y| ^ p) ∘ ⇑(f.layer j))
  exact (f.layer j).hasCompactSupport.comp_left (by simp [hp.ne'])

private lemma integrable_abs_layer_rpow {p : ℝ} (hp : 0 < p) (f : PersistenceLandscapeSpace)
    (j : ℕ+) : Integrable (fun t : ℝ ↦ |f.layer j t| ^ p) :=
  (continuous_abs_layer_rpow hp f j).integrable_of_hasCompactSupport
    (hasCompactSupport_abs_layer_rpow hp f j)

private lemma tsum_integral_abs_rpow_nonneg (p : ℝ) (f : PersistenceLandscapeSpace) :
    0 ≤ ∑' j : ℕ+, ∫ t : ℝ, |f.layer j t| ^ p :=
  tsum_nonneg fun j ↦ integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg (f.layer j t)) p

/-- Nonnegativity of `lpNorm p f` for every real exponent `p`. -/
theorem lpNorm_nonneg (p : ℝ) (f : PersistenceLandscapeSpace) : 0 ≤ lpNorm p f :=
  Real.rpow_nonneg (tsum_integral_abs_rpow_nonneg p f) (1 / p)

/-- The $L^p$-norm of `0` vanishes for every nonzero exponent `p`. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : p ≠ 0) : lpNorm p 0 = 0 := by
  rw [lpNorm_def]
  simp [Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- Negation invariance of `lpNorm p`. -/
@[simp, grind =]
theorem lpNorm_neg (p : ℝ) (f : PersistenceLandscapeSpace) : lpNorm p (-f) = lpNorm p f := by
  simp [lpNorm_def]

/-- For `0 < p` and any finite superset `s` of `f.layerSupport`, the $p$-th power of `lpNorm p f`
equals the finite sum of layer integrals over `s`. -/
lemma lpNorm_rpow_eq_sum_of_subset {p : ℝ} (hp : 0 < p) (f : PersistenceLandscapeSpace)
    {s : Finset ℕ+} (hs : f.layerSupport ⊆ s) :
    lpNorm p f ^ p = ∑ j ∈ s, ∫ t : ℝ, |f.layer j t| ^ p := by
  rw [lpNorm_def, ← Real.rpow_mul (tsum_integral_abs_rpow_nonneg p f),
    one_div_mul_cancel hp.ne', Real.rpow_one]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hnot : j ∉ f.layerSupport := fun hmem ↦ hj (hs hmem)
  simp [layer_eq_zero_of_notMem_layerSupport hnot, Real.zero_rpow hp.ne']

/-- For `0 < p`, the $p$-th power of `lpNorm p f` equals the series of layer $L^p$ integrals. -/
theorem lpNorm_rpow_eq_tsum_integral {p : ℝ} (hp : 0 < p) (f : PersistenceLandscapeSpace) :
    lpNorm p f ^ p = ∑' j : ℕ+, ∫ t : ℝ, |f.layer j t| ^ p := by
  rw [lpNorm_def, ← Real.rpow_mul (tsum_integral_abs_rpow_nonneg p f),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Finite-sum formula for `lpNorm p f ^ p` over `f.layerSupport`. -/
theorem lpNorm_rpow_eq_sum {p : ℝ} (hp : 0 < p) (f : PersistenceLandscapeSpace) :
    lpNorm p f ^ p = ∑ j ∈ f.layerSupport, ∫ t : ℝ, |f.layer j t| ^ p :=
  lpNorm_rpow_eq_sum_of_subset hp f (Finset.Subset.refl _)

/-- Positive homogeneity of `lpNorm p` for `0 < p`. -/
theorem lpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (f : PersistenceLandscapeSpace) :
    lpNorm p (c • f) = |c| * lpNorm p f := by
  refine (Real.rpow_left_inj (lpNorm_nonneg p (c • f))
    (mul_nonneg (abs_nonneg c) (lpNorm_nonneg p f)) hp.ne').mp ?_
  rw [Real.mul_rpow (abs_nonneg c) (lpNorm_nonneg p f),
    lpNorm_rpow_eq_sum_of_subset hp (c • f) (layerSupport_smul_subset c f),
    lpNorm_rpow_eq_sum hp f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (fun t : ℝ ↦ |(c • f).layer j t| ^ p) =
      fun t : ℝ ↦ |c| ^ p * |f.layer j t| ^ p := by
    ext t
    simp [smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f.layer j t))]
  rw [hmul, integral_const_mul]

/-- The $L^2$-norm coincides with the inner product norm on `PersistenceLandscapeSpace`. -/
theorem lpNorm_two_eq_norm (f : PersistenceLandscapeSpace) : lpNorm 2 f = ‖f‖ := by
  refine (sq_eq_sq₀ (lpNorm_nonneg 2 f) (norm_nonneg f)).mp ?_
  have h2 : lpNorm 2 f ^ 2 = lpNorm 2 f ^ (2 : ℝ) := by norm_cast
  rw [h2, lpNorm_rpow_eq_tsum_integral (by positivity), norm_sq_eq_tsum_integral]
  refine tsum_congr fun j ↦ integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_two, sq_abs]

/-- Positive definiteness of `lpNorm p` for `0 < p`: `lpNorm p f = 0 ↔ f = 0`. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {f : PersistenceLandscapeSpace} :
    lpNorm p f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hrpow : lpNorm p f ^ p = 0 := by rw [h, Real.zero_rpow hp.ne']
    rw [lpNorm_rpow_eq_sum hp f] at hrpow
    have hterm : ∀ j ∈ f.layerSupport, ∫ t : ℝ, |f.layer j t| ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) p).mp hrpow
    ext j t
    by_cases hj : j ∈ f.layerSupport
    · by_contra ht
      have hpos : 0 < ∫ x : ℝ, |f.layer j x| ^ p :=
        Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
          (continuous_abs_layer_rpow hp f j)
          (hasCompactSupport_abs_layer_rpow hp f j)
          (fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_pos_of_pos (abs_pos.mpr ht) p).ne'
      linarith [hterm j hj]
    · simp [layer_eq_zero_of_notMem_layerSupport hj]
  · rintro rfl
    exact lpNorm_zero hp.ne'

/-- **Minkowski triangle inequality** for `lpNorm p` when `1 ≤ p`. -/
theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : PersistenceLandscapeSpace) :
    lpNorm p (f + g) ≤ lpNorm p f + lpNorm p g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by positivity
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  have hqreal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hlayer_lp : ∀ (h : PersistenceLandscapeSpace) (j : ℕ+),
      MeasureTheory.lpNorm (h.layer j) q volume = (∫ t : ℝ, |h.layer j t| ^ p) ^ (1 / p) := by
    intro h j
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop
      (map_continuous (h.layer j)).aestronglyMeasurable, hqreal, one_div]
    simp_rw [Real.norm_eq_abs]
  have hlayer_tri : ∀ j : ℕ+,
      (∫ t : ℝ, |(f + g).layer j t| ^ p) ^ (1 / p) ≤
        (∫ t : ℝ, |f.layer j t| ^ p) ^ (1 / p) + (∫ t : ℝ, |g.layer j t| ^ p) ^ (1 / p) := by
    intro j
    have hfj : MemLp (f.layer j) q volume :=
      (map_continuous (f.layer j)).memLp_of_hasCompactSupport (f.layer j).hasCompactSupport
    have htri := MeasureTheory.lpNorm_add_le hfj hq1 (g := g.layer j)
    have hadd_coe : ((f + g).layer j : ℝ → ℝ) = (f.layer j : ℝ → ℝ) + (g.layer j : ℝ → ℝ) := rfl
    rw [← hlayer_lp f j, ← hlayer_lp g j, ← hlayer_lp (f + g) j, hadd_coe]
    exact htri
  let a : PersistenceLandscapeSpace → ℕ+ → ℝ := fun h j ↦
    (∫ t : ℝ, |h.layer j t| ^ p) ^ (1 / p)
  have ha_nonneg : ∀ h j, 0 ≤ a h j := fun h j ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)
  have ha_rpow : ∀ h j, a h j ^ p = ∫ t : ℝ, |h.layer j t| ^ p := fun h j ↦ by
    dsimp [a]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  let s : Finset ℕ+ := f.layerSupport ∪ g.layerSupport
  have hsum_le : ∑ j ∈ s, ∫ t : ℝ, |(f + g).layer j t| ^ p ≤
      ∑ j ∈ s, (a f j + a g j) ^ p := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hrpow := Real.rpow_le_rpow (ha_nonneg (f + g) j) (hlayer_tri j) hp0.le
    rwa [← ha_rpow (f + g) j]
  have hp_rpow : ∀ h : PersistenceLandscapeSpace, lpNorm p h = (lpNorm p h ^ p) ^ (1 / p) :=
    fun h ↦ by rw [← Real.rpow_mul (lpNorm_nonneg p h), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h1 : lpNorm p (f + g) = (∑ j ∈ s, ∫ t : ℝ, |(f + g).layer j t| ^ p) ^ (1 / p) := by
    rw [hp_rpow (f + g), lpNorm_rpow_eq_sum_of_subset hp0 (f + g) (layerSupport_add_subset f g)]
  have hf_eq : lpNorm p f = (∑ j ∈ s, a f j ^ p) ^ (1 / p) := by
    rw [hp_rpow f, lpNorm_rpow_eq_sum_of_subset hp0 f (s := s) Finset.subset_union_left]
    simp_rw [ha_rpow]
  have hg_eq : lpNorm p g = (∑ j ∈ s, a g j ^ p) ^ (1 / p) := by
    rw [hp_rpow g, lpNorm_rpow_eq_sum_of_subset hp0 g (s := s) Finset.subset_union_right]
    simp_rw [ha_rpow]
  rw [h1, hf_eq, hg_eq]
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) p) hsum_le
    (one_div_nonneg.mpr hp0.le)) ?_
  exact Real.Lp_add_le_of_nonneg s hp (fun j _ ↦ ha_nonneg f j) (fun j _ ↦ ha_nonneg g j)

/-- The supremum norm $\|f\|_{\infty} = \sup_{(j, t) \in \mathbb{N}_+ \times \mathbb{R}}
|f_j(t)|$ on `PersistenceLandscapeSpace`. -/
@[expose]
noncomputable def supNorm (f : PersistenceLandscapeSpace) : ℝ :=
  sSup (Set.range fun q : ℕ+ × ℝ ↦ |f.layer q.1 q.2|)

/-- Definitional unfolding of `PersistenceLandscapeSpace.supNorm`. -/
lemma supNorm_def (f : PersistenceLandscapeSpace) :
    supNorm f = sSup (Set.range fun q : ℕ+ × ℝ ↦ |f.layer q.1 q.2|) := rfl

private lemma bddAbove_layer_abs (f : PersistenceLandscapeSpace) (j : ℕ+) :
    BddAbove (Set.range fun t : ℝ ↦ |f.layer j t|) :=
  ((f.layer j).hasCompactSupport.comp_left abs_zero).isCompact_range
    (f.layer j).continuous.abs |>.bddAbove

/-- The set of absolute values $\{|f_j(t)| \mid j \in \mathbb{N}_+, t \in \mathbb{R}\}$ is bounded
above. -/
theorem bddAbove_range_abs (f : PersistenceLandscapeSpace) :
    BddAbove (Set.range fun q : ℕ+ × ℝ ↦ |f.layer q.1 q.2|) := by
  let M : ℕ+ → ℝ := fun j ↦ sSup (Set.range fun t : ℝ ↦ |f.layer j t|)
  have hM_nonneg : ∀ j : ℕ+, 0 ≤ M j := fun j ↦
    (abs_nonneg (f.layer j 0)).trans (le_csSup (bddAbove_layer_abs f j) ⟨0, rfl⟩)
  refine ⟨∑ j ∈ f.layerSupport, M j, ?_⟩
  rintro _ ⟨⟨j, t⟩, rfl⟩
  by_cases hj : j ∈ f.layerSupport
  · exact (le_csSup (bddAbove_layer_abs f j) ⟨t, rfl⟩).trans
      (Finset.single_le_sum (fun k _ ↦ hM_nonneg k) hj)
  · simp only [layer_eq_zero_of_notMem_layerSupport hj, CompactlySupportedContinuousMap.zero_apply,
      abs_zero]
    exact Finset.sum_nonneg fun k _ ↦ hM_nonneg k

/-- Pointwise bound $|f_j(t)| \le \|f\|_{\infty}$ for every layer `j` and `t : ℝ`. -/
theorem abs_layer_le_supNorm (f : PersistenceLandscapeSpace) (j : ℕ+) (t : ℝ) :
    |f.layer j t| ≤ supNorm f :=
  le_csSup (bddAbove_range_abs f) ⟨(j, t), rfl⟩

/-- Nonnegativity of `supNorm`. -/
theorem supNorm_nonneg (f : PersistenceLandscapeSpace) : 0 ≤ supNorm f :=
  (abs_nonneg (f.layer 1 0)).trans (abs_layer_le_supNorm f 1 0)

/-- Characterization of `supNorm f ≤ C` for `0 ≤ C`. -/
theorem supNorm_le_iff {f : PersistenceLandscapeSpace} {C : ℝ} (hC : 0 ≤ C) :
    supNorm f ≤ C ↔ ∀ j : ℕ+, ∀ t : ℝ, |f.layer j t| ≤ C := by
  constructor
  · intro h j t
    exact (abs_layer_le_supNorm f j t).trans h
  · intro h
    refine Real.sSup_le ?_ hC
    rintro _ ⟨⟨j, t⟩, rfl⟩
    exact h j t

/-- The supremum norm of `0` is `0`. -/
@[simp, grind =]
theorem supNorm_zero : supNorm 0 = 0 :=
  le_antisymm ((supNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (supNorm_nonneg 0)

/-- Negation invariance of `supNorm`. -/
@[simp, grind =]
theorem supNorm_neg (f : PersistenceLandscapeSpace) : supNorm (-f) = supNorm f := by
  simp [supNorm_def]

/-- Homogeneity of `supNorm` under scalar multiplication. -/
theorem supNorm_smul (c : ℝ) (f : PersistenceLandscapeSpace) :
    supNorm (c • f) = |c| * supNorm f := by
  apply le_antisymm
  · refine (supNorm_le_iff (mul_nonneg (abs_nonneg c) (supNorm_nonneg f))).mpr fun j t ↦ ?_
    simpa [smul_eq_mul, abs_mul] using mul_le_mul_of_nonneg_left (abs_layer_le_supNorm f j t)
      (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hca : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hca]
      refine (supNorm_le_iff (div_nonneg (supNorm_nonneg (c • f)) hca.le)).mpr fun j t ↦ ?_
      rw [le_div_iff₀' hca]
      simpa [smul_eq_mul, abs_mul] using abs_layer_le_supNorm (c • f) j t

/-- Triangle inequality for `supNorm`. -/
theorem supNorm_add_le (f g : PersistenceLandscapeSpace) :
    supNorm (f + g) ≤ supNorm f + supNorm g :=
  (supNorm_le_iff (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g))).mpr fun j t ↦
    (abs_add_le (f.layer j t) (g.layer j t)).trans
      (add_le_add (abs_layer_le_supNorm f j t) (abs_layer_le_supNorm g j t))

/-- Positive definiteness of `supNorm`: `supNorm f = 0 ↔ f = 0`. -/
@[simp, grind =]
theorem supNorm_eq_zero_iff {f : PersistenceLandscapeSpace} : supNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext j t
    have hle : |f.layer j t| ≤ 0 := (supNorm_le_iff le_rfl).mp h.le j t
    exact abs_nonpos_iff.mp hle
  · rintro rfl
    exact supNorm_zero

end Norms

/-! ### Disjoint-support orthogonal identities -/

section Orthogonality

/-- If `f` and `g` have pointwise disjoint layer supports (`f.layer j t * g.layer j t = 0` for
all `j, t`), then their inner product vanishes. -/
theorem inner_eq_zero_of_mul_eq_zero {f g : PersistenceLandscapeSpace}
    (h : ∀ j : ℕ+, ∀ t : ℝ, f.layer j t * g.layer j t = 0) : ⟪f, g⟫_ℝ = 0 := by
  rw [inner_eq_tsum_integral]
  simp [h]

/-- For nonnegative `f` and `g`, `⟪f, g⟫_ℝ = 0` holds if and only if all pointwise layer products
vanish. -/
theorem inner_eq_zero_iff_mul_eq_zero_of_nonneg {f g : PersistenceLandscapeSpace}
    (hf : ∀ j : ℕ+, ∀ t : ℝ, 0 ≤ f.layer j t) (hg : ∀ j : ℕ+, ∀ t : ℝ, 0 ≤ g.layer j t) :
    ⟪f, g⟫_ℝ = 0 ↔ ∀ j : ℕ+, ∀ t : ℝ, f.layer j t * g.layer j t = 0 := by
  refine ⟨fun h0 j t ↦ ?_, inner_eq_zero_of_mul_eq_zero⟩
  by_cases hj : j ∈ f.layerSupport ∩ g.layerSupport
  · rw [inner_eq_sum_of_subset f g (Finset.Subset.refl _)] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      integral_nonneg fun x ↦ mul_nonneg (hf k x) (hg k x)).mp h0 j hj
    by_contra hne
    have hpos : 0 < ∫ x : ℝ, f.layer j x * g.layer j x :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (f.layer j * g.layer j).continuous
        (f.layer j * g.layer j).hasCompactSupport
        (fun x ↦ mul_nonneg (hf j x) (hg j x))
        hne
    linarith
  · rw [Finset.mem_inter, not_and_or] at hj
    rcases hj with hnf | hng
    · simp [layer_eq_zero_of_notMem_layerSupport hnf]
    · simp [layer_eq_zero_of_notMem_layerSupport hng]

/-- For nonnegative `f` and `g` with pointwise disjoint layer supports,
$\|f - g\|_{\infty} = \max(\|f\|_{\infty}, \|g\|_{\infty})$. -/
theorem supNorm_sub_eq_max_of_nonneg_of_mul_eq_zero {f g : PersistenceLandscapeSpace}
    (hf : ∀ j : ℕ+, ∀ t : ℝ, 0 ≤ f.layer j t) (hg : ∀ j : ℕ+, ∀ t : ℝ, 0 ≤ g.layer j t)
    (h : ∀ j : ℕ+, ∀ t : ℝ, f.layer j t * g.layer j t = 0) :
    supNorm (f - g) = max (supNorm f) (supNorm g) := by
  apply le_antisymm
  · refine (supNorm_le_iff (le_max_of_le_left (supNorm_nonneg f))).mpr fun j t ↦ ?_
    rcases mul_eq_zero.mp (h j t) with hfj | hgj
    · have hle : g.layer j t ≤ supNorm g := by
        simpa [abs_of_nonneg (hg j t)] using abs_layer_le_supNorm g j t
      simpa [hfj, abs_of_nonneg (hg j t)] using le_max_of_le_right hle
    · have hle : f.layer j t ≤ supNorm f := by
        simpa [abs_of_nonneg (hf j t)] using abs_layer_le_supNorm f j t
      simpa [hgj, abs_of_nonneg (hf j t)] using le_max_of_le_left hle
  · refine max_le ?_ ?_
    · refine (supNorm_le_iff (supNorm_nonneg (f - g))).mpr fun j t ↦ ?_
      rcases mul_eq_zero.mp (h j t) with hfj | hgj
      · simp [hfj, supNorm_nonneg]
      · simpa [hgj] using abs_layer_le_supNorm (f - g) j t
    · refine (supNorm_le_iff (supNorm_nonneg (f - g))).mpr fun j t ↦ ?_
      rcases mul_eq_zero.mp (h j t) with hfj | hgj
      · simpa [hfj] using abs_layer_le_supNorm (f - g) j t
      · simp [hgj, supNorm_nonneg]

/-- For `0 < p` and `f, g` with pointwise disjoint layer supports,
$\|f - g\|_p^p = \|f\|_p^p + \|g\|_p^p$. -/
theorem lpNorm_sub_rpow_eq_add_of_mul_eq_zero {p : ℝ} (hp : 0 < p)
    {f g : PersistenceLandscapeSpace}
    (h : ∀ j : ℕ+, ∀ t : ℝ, f.layer j t * g.layer j t = 0) :
    lpNorm p (f - g) ^ p = lpNorm p f ^ p + lpNorm p g ^ p := by
  rw [lpNorm_rpow_eq_sum_of_subset hp (f - g) (layerSupport_sub_subset f g),
    lpNorm_rpow_eq_sum_of_subset hp f Finset.subset_union_left,
    lpNorm_rpow_eq_sum_of_subset hp g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpoint : (fun t : ℝ ↦ |(f - g).layer j t| ^ p) =
      fun t : ℝ ↦ |f.layer j t| ^ p + |g.layer j t| ^ p := by
    ext t
    rcases mul_eq_zero.mp (h j t) with hfj | hgj
    · simp [hfj, Real.zero_rpow hp.ne']
    · simp [hgj, Real.zero_rpow hp.ne']
  rw [hpoint]
  exact integral_add (integrable_abs_layer_rpow hp f j) (integrable_abs_layer_rpow hp g j)

end Orthogonality

/-! ### Persistence landscape cone and concrete witnesses -/

section Witnesses

/-- Concrete unit tent function $t \mapsto \max(1 - |t|, 0)$ in $C_c(\mathbb{R}, \mathbb{R})$,
supported on $[-1, 1]$ with peak value $1$ at $t = 0$. -/
private noncomputable def unitTent : C_c(ℝ, ℝ) where
  toFun t := max (1 - |t|) 0
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    have hK : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
    refine HasCompactSupport.intro hK fun t ht ↦ ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have hge : 1 ≤ |t| := by
      rcases ht with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact le_trans hgt.le (le_abs_self t)
    exact max_eq_right (sub_nonpos.mpr hge)

@[local simp]
private lemma unitTent_apply (t : ℝ) : unitTent t = max (1 - |t|) 0 := rfl

/-- Pointwise nonnegativity of `unitTent`. -/
private lemma unitTent_nonneg (t : ℝ) : 0 ≤ unitTent t := le_max_right _ _

private lemma unitTent_zero : unitTent 0 = 1 := by simp [unitTent_apply]

/-- `unitTent` is a nonzero element of `C_c(ℝ, ℝ)`. -/
private lemma unitTent_ne_zero : unitTent ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp at h0

/-- `PersistenceLandscapeSpace` is nontrivial, witnessed by `single 1 unitTent ≠ 0`. -/
@[expose]
instance instNontrivial : Nontrivial PersistenceLandscapeSpace := by
  refine ⟨single 1 unitTent, 0, ?_⟩
  intro h
  have h1 := congrArg (fun x ↦ x.layer 1 0) h
  simp at h1

end Witnesses

end PersistenceLandscapeSpace

section ConePredicate

open PersistenceLandscapeSpace

/-- Persistence landscape cone predicate on `PersistenceLandscapeSpace`: every layer function is
pointwise nonnegative and layers are pointwise nonincreasing in index $j \in \mathbb{N}_+$. -/
@[expose]
def IsPersistenceLandscape (f : PersistenceLandscapeSpace) : Prop :=
  (∀ j : ℕ+, ∀ t : ℝ, 0 ≤ f.layer j t) ∧
    (∀ j₁ j₂ : ℕ+, j₁ ≤ j₂ → ∀ t : ℝ, f.layer j₂ t ≤ f.layer j₁ t)

/-- Characterization of `IsPersistenceLandscape`. -/
@[grind =]
theorem isPersistenceLandscape_iff (f : PersistenceLandscapeSpace) :
    IsPersistenceLandscape f ↔
      (∀ j : ℕ+, ∀ t : ℝ, 0 ≤ f.layer j t) ∧
        (∀ j₁ j₂ : ℕ+, j₁ ≤ j₂ → ∀ t : ℝ, f.layer j₂ t ≤ f.layer j₁ t) :=
  Iff.rfl

/-- The zero landscape belongs to the persistence landscape cone. -/
theorem isPersistenceLandscape_zero : IsPersistenceLandscape 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩

/-- The persistence landscape cone is closed under addition. -/
theorem isPersistenceLandscape_add {f g : PersistenceLandscapeSpace}
    (hf : IsPersistenceLandscape f) (hg : IsPersistenceLandscape g) :
    IsPersistenceLandscape (f + g) := by
  refine ⟨fun j t ↦ add_nonneg (hf.1 j t) (hg.1 j t), fun j₁ j₂ hij t ↦ ?_⟩
  exact add_le_add (hf.2 j₁ j₂ hij t) (hg.2 j₁ j₂ hij t)

/-- The persistence landscape cone is closed under nonnegative scalar multiplication. -/
theorem isPersistenceLandscape_smul {c : ℝ} (hc : 0 ≤ c) {f : PersistenceLandscapeSpace}
    (hf : IsPersistenceLandscape f) : IsPersistenceLandscape (c • f) := by
  refine ⟨fun j t ↦ mul_nonneg hc (hf.1 j t), fun j₁ j₂ hij t ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hf.2 j₁ j₂ hij t) hc

/-- Two persistence landscapes are orthogonal if and only if the pointwise product of their first
layers vanishes identically. -/
theorem inner_eq_zero_iff_layer_one_mul_eq_zero {f g : PersistenceLandscapeSpace}
    (hf : IsPersistenceLandscape f) (hg : IsPersistenceLandscape g) :
    ⟪f, g⟫_ℝ = 0 ↔ ∀ t : ℝ, f.layer 1 t * g.layer 1 t = 0 := by
  rw [inner_eq_zero_iff_mul_eq_zero_of_nonneg hf.1 hg.1]
  refine ⟨fun h t ↦ h 1 t, fun h j t ↦ ?_⟩
  have h1j : (1 : ℕ+) ≤ j := one_le
  have hle : f.layer j t * g.layer j t ≤ f.layer 1 t * g.layer 1 t :=
    mul_le_mul (hf.2 1 j h1j t) (hg.2 1 j h1j t) (hg.1 j t) (hf.1 1 t)
  exact le_antisymm (h t ▸ hle) (mul_nonneg (hf.1 j t) (hg.1 j t))

/-- Positive witness: `single 1 unitTent` is a nonzero persistence landscape. -/
private theorem isPersistenceLandscape_single_one_unitTent :
    single 1 unitTent ≠ 0 ∧ IsPersistenceLandscape (single 1 unitTent) := by
  refine ⟨fun h ↦ by simpa [unitTent_zero] using congrArg (fun x ↦ x.layer 1 0) h, ?_, ?_⟩
  · intro j t
    by_cases hj : j = 1
    · subst hj
      simp [unitTent_nonneg]
    · simp [hj]
  · intro j₁ j₂ hij t
    by_cases hj₂ : j₂ = 1
    · have hj₁ : j₁ = 1 := le_antisymm (hj₂ ▸ hij) one_le
      rw [hj₁, hj₂]
    · rw [layer_single_of_ne hj₂]
      by_cases hj₁ : j₁ = 1
      · subst hj₁
        simp [unitTent_nonneg]
      · simp [hj₁]

/-- Negative witness (sign violation): `-(single 1 unitTent)` violates nonnegativity and fails
`IsPersistenceLandscape`. -/
private theorem not_isPersistenceLandscape_neg_single_one_unitTent :
    ¬ IsPersistenceLandscape (-(single 1 unitTent)) := by
  intro h
  have h0 := h.1 1 0
  simp [unitTent_zero] at h0
  linarith

/-- Negative witness (layer-monotonicity violation): `single 2 unitTent` is pointwise nonnegative
yet violates layer monotonicity and fails `IsPersistenceLandscape`. -/
private theorem not_isPersistenceLandscape_single_two_unitTent :
    (∀ j : ℕ+, ∀ t : ℝ, 0 ≤ (single 2 unitTent).layer j t) ∧
      ¬ IsPersistenceLandscape (single 2 unitTent) := by
  refine ⟨fun j t ↦ ?_, fun h ↦ ?_⟩
  · by_cases hj : j = 2
    · subst hj
      simp [unitTent_nonneg]
    · simp [hj]
  · have hle := h.2 1 2 (by decide) 0
    have h12 : (1 : ℕ+) ≠ 2 := by decide
    rw [layer_single_same, layer_single_of_ne h12] at hle
    simp [unitTent_zero] at hle
    linarith

end ConePredicate

end PaperLib.AlgebraicTopology
