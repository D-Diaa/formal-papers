module

public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Paracomplex Vector Spaces, Paracomplexification, Shirokov Realizations, and Peirce Reflections

Linear-algebraic foundations of paracomplex geometry over the split-complex numbers
$\mathfrak{A} = \mathrm{SplitComplex}\,\mathbb{R} = \mathbb{R}[\omega]/(\omega^2 - 1)$:

1. **Linear paracomplex structures (`PaperLib.Paracomplex.LinearStructure`)**: real-linear
   involutions $\mathfrak{K} : V \to V$ with $\mathfrak{K}^2 = \mathrm{id}_V$, their
   $\pm 1$-eigenspace splitting $V = V_+ \oplus V_-$, canonical complementary projections, and
   balanced paracomplex vector spaces (`IsBalanced`, yielding
   $\dim_{\mathbb{R}} V = 2 \dim_{\mathbb{R}} V_+$).
2. **Paracomplexification (`PaperLib.Paracomplex.Paracomplexification`)**: the $\mathfrak{A}$-module
   $V_{\mathfrak{A}} = \mathrm{SplitComplex}\,\mathbb{R} \otimes_{\mathbb{R}} V$ equipped with the
   $\mathfrak{A}$-linear extension $\mathfrak{K}_{\mathfrak{A}} = \mathrm{id} \otimes \mathfrak{K}$
   and its $\pm\omega$-eigenspace decomposition $V_{\mathfrak{A}} = E^{1,0} \oplus E^{0,1}$ with
   $E^{1,0} = \{v + \omega \mathfrak{K}_{\mathfrak{A}} v\}$ and
   $E^{0,1} = \{v - \omega \mathfrak{K}_{\mathfrak{A}} v\}$.
3. **Shirokov real realization and Peirce mirror**: the $\mathbb{R}$-linear isomorphism
   `PaperLib.Paracomplex.shirokovEquiv` identifying $\mathfrak{A}^m \simeq_{\mathbb{R}}
   \mathbb{R}^m \times \mathbb{R}^m$ via $x^i = x_+^i e_+ + x_-^i e_-$, the neutral split-signature
   quadratic form `PaperLib.Paracomplex.splitQuadraticForm` ($Q_{\mathrm{split}}(x_+, x_-) =
   \sum_i x_+^i x_-^i$), and the Peirce mirror involution `PaperLib.Paracomplex.peirceMirrorEquiv`
   swapping $e_+ \mathfrak{A}^m$ and $e_- \mathfrak{A}^m$ while preserving $Q_{\mathrm{split}}$.
4. **Jordan Peirce reflections (`PaperLib.CommJordan.peirceReflection`)**: for any idempotent
   $e = e^2$ in a unital commutative Jordan $R$-algebra with $2 \in R^\times$, the involution
   $u = 2e - 1$ satisfies $u \circ u = 1$ and $U_u = P_1(e) - P_{1/2}(e) + P_0(e)$ with
   $U_u^2 = \mathrm{id}_J$.
5. **Concrete nontrivial witnesses**: explicit verification on $\mathbb{R} \times \mathbb{R}$,
   $\mathfrak{A}^2$, and $\mathrm{Mat}_2(\mathbb{R})^{\mathrm{sym}}$.

## Main declarations

- `PaperLib.Paracomplex.LinearStructure`,
  `PaperLib.Paracomplex.LinearStructure.eigenspacePos`,
  `PaperLib.Paracomplex.LinearStructure.eigenspaceNeg`,
  `PaperLib.Paracomplex.LinearStructure.projPos`,
  `PaperLib.Paracomplex.LinearStructure.projNeg`,
  `PaperLib.Paracomplex.LinearStructure.eigenspacePos_sup_eigenspaceNeg`,
  `PaperLib.Paracomplex.LinearStructure.disjoint_eigenspacePos_eigenspaceNeg`,
  `PaperLib.Paracomplex.LinearStructure.eigenspaceSplitEquiv`,
  `PaperLib.Paracomplex.LinearStructure.IsBalanced`,
  `PaperLib.Paracomplex.LinearStructure.finrank_eq_two_mul_of_isBalanced`,
  `PaperLib.Paracomplex.LinearStructure.swap`,
  `PaperLib.Paracomplex.LinearStructure.isBalanced_swap`.
- `PaperLib.Paracomplex.Paracomplexification`, `PaperLib.Paracomplex.paracomplexifyEnd`,
  `PaperLib.Paracomplex.paracomplexEigPos`, `PaperLib.Paracomplex.paracomplexEigNeg`,
  `PaperLib.Paracomplex.paracomplexProjPos`, `PaperLib.Paracomplex.paracomplexProjNeg`,
  `PaperLib.Paracomplex.paracomplexEigPos_eq_range`,
  `PaperLib.Paracomplex.paracomplexEigNeg_eq_range`,
  `PaperLib.Paracomplex.paracomplexEigPos_sup_paracomplexEigNeg`,
  `PaperLib.Paracomplex.disjoint_paracomplexEigPos_paracomplexEigNeg`,
  `PaperLib.Paracomplex.paracomplexEigSplitEquiv`.
- `PaperLib.Paracomplex.shirokovEquiv`, `PaperLib.Paracomplex.splitQuadraticForm`,
  `PaperLib.Paracomplex.peirceMirrorEquiv`, `PaperLib.Paracomplex.nullSubmodulePlus`,
  `PaperLib.Paracomplex.nullSubmoduleMinus`,
  `PaperLib.Paracomplex.nullSubmodulePlus_sup_nullSubmoduleMinus`,
  `PaperLib.Paracomplex.disjoint_nullSubmodulePlus_nullSubmoduleMinus`,
  `PaperLib.Paracomplex.map_peirceMirrorEquiv_nullSubmodulePlus`,
  `PaperLib.Paracomplex.map_peirceMirrorEquiv_nullSubmoduleMinus`,
  `PaperLib.Paracomplex.splitQuadraticForm_shirokovEquiv_peirceMirrorEquiv`.
- `PaperLib.CommJordan.peirceReflection`, `PaperLib.CommJordan.two_smul_sub_one_mul_self`,
  `PaperLib.CommJordan.peirceReflection_eq_peirceProjOne_sub_peirceProjHalf_add_peirceProjZero`,
  `PaperLib.CommJordan.peirceReflection_apply_of_mem_peirceOne`,
  `PaperLib.CommJordan.peirceReflection_apply_of_mem_peirceHalf`,
  `PaperLib.CommJordan.peirceReflection_apply_of_mem_peirceZero`,
  `PaperLib.CommJordan.peirceReflection_mul_self`, `PaperLib.CommJordan.peirceReflectionEquiv`.

## References

- V. Cruceanu, P. Fortuny, and P. M. Gadea, *A Survey on Paracomplex Geometry*, Rocky Mountain J.
  Math. **26** (1996), no. 1, 83–115, DOI: `10.1216/rmjm/1181072105`.
- V. Cortés, C. Mayer, T. Mohaupt, and F. Saueressig, *Special Geometry of Euclidean
  Supersymmetry I: Vector Multiplets*, J. High Energy Phys. **2004** (2004), no. 3, 028,
  DOI: `10.1088/1126-6708/2004/03/028`.
- D. V. Alekseevsky, C. Medori, and A. Tomassini, *Homogeneous para-Kähler Einstein manifolds*,
  Russian Math. Surveys **64** (2009), no. 1, 1–43, DOI: `10.1070/rm2009v064n01abeh004591`.
- K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Springer, 1996, DOI: `10.1007/978-94-017-2089-2`.
-/

public section

namespace PaperLib.Paracomplex

open scoped TensorProduct

/-! ### 1. Linear paracomplex structures and `±1`-eigenspace decompositions -/

/-- A linear paracomplex structure on a real vector space `V` is an `ℝ`-linear endomorphism
$\mathfrak{K} : V \to V$ satisfying $\mathfrak{K}^2 = \mathrm{id}_V$. -/
structure LinearStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying `ℝ`-linear endomorphism $\mathfrak{K} : V \to V$. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- The defining involution property $\mathfrak{K} \circ \mathfrak{K} = \mathrm{id}_V$. -/
  comp_self : toLinearMap.comp toLinearMap = LinearMap.id

namespace LinearStructure

section BasicAPI

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The underlying linear map determines a linear paracomplex structure. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : LinearStructure V → (V →ₗ[ℝ] V)) := by
  rintro ⟨L, _⟩ ⟨L', _⟩ h; subst h; rfl

/-- Coercion from a linear paracomplex structure to its underlying function. -/
instance : CoeFun (LinearStructure V) fun _ ↦ V → V := ⟨fun K ↦ K.toLinearMap⟩

@[ext] lemma ext {K₁ K₂ : LinearStructure V} (h : ∀ v, K₁ v = K₂ v) : K₁ = K₂ :=
  toLinearMap_injective (LinearMap.ext h)

@[simp] lemma apply_add (K : LinearStructure V) (u v : V) : K (u + v) = K u + K v :=
  K.toLinearMap.map_add u v

@[simp] lemma apply_sub (K : LinearStructure V) (u v : V) : K (u - v) = K u - K v :=
  K.toLinearMap.map_sub u v

lemma apply_smul (K : LinearStructure V) (c : ℝ) (v : V) : K (c • v) = c • K v :=
  K.toLinearMap.map_smul c v

@[simp] lemma apply_zero (K : LinearStructure V) : K 0 = 0 :=
  K.toLinearMap.map_zero

/-- Applying a linear paracomplex structure twice recovers the original vector. -/
@[simp, grind =] lemma apply_apply (K : LinearStructure V) (v : V) : K (K v) = v := by
  simpa using DFunLike.congr_fun K.comp_self v

/-- Multiplicative form $\mathfrak{K}^2 = 1$ in $\mathrm{End}_{\mathbb{R}}(V)$. -/
theorem toLinearMap_mul_self (K : LinearStructure V) :
    (K.toLinearMap : Module.End ℝ V) * K.toLinearMap = 1 :=
  K.comp_self

/-- The opposite linear paracomplex structure $-\mathfrak{K}$. -/
@[expose] def neg (K : LinearStructure V) : LinearStructure V where
  toLinearMap := -K.toLinearMap
  comp_self := LinearMap.ext fun v ↦ by simp

instance : Neg (LinearStructure V) := ⟨neg⟩

@[simp] lemma neg_toLinearMap (K : LinearStructure V) : (-K).toLinearMap = -K.toLinearMap := by rfl

lemma neg_apply (K : LinearStructure V) (v : V) : (-K) v = -K v := by rfl

/-- The involutive `ℝ`-linear automorphism associated to a linear paracomplex structure. -/
def toLinearEquiv (K : LinearStructure V) : V ≃ₗ[ℝ] V where
  toLinearMap := K.toLinearMap
  invFun := K.toLinearMap
  left_inv := K.apply_apply
  right_inv := K.apply_apply

@[simp] lemma toLinearEquiv_apply (K : LinearStructure V) (v : V) :
    K.toLinearEquiv v = K v := by rfl

@[simp] lemma toLinearEquiv_symm_apply (K : LinearStructure V) (v : V) :
    K.toLinearEquiv.symm v = K v := by rfl

end BasicAPI

section ProductAndSwap

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

/-- Direct sum of two linear paracomplex structures on `V₁ × V₂`. -/
def prod (K₁ : LinearStructure V₁) (K₂ : LinearStructure V₂) :
    LinearStructure (V₁ × V₂) where
  toLinearMap := K₁.toLinearMap.prodMap K₂.toLinearMap
  comp_self := LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, apply_apply, LinearMap.id_apply]

@[simp] lemma prod_apply (K₁ : LinearStructure V₁) (K₂ : LinearStructure V₂) (u : V₁ × V₂) :
    K₁.prod K₂ u = (K₁ u.1, K₂ u.2) := by rfl

/-- The canonical coordinate-swap linear paracomplex structure $(u, v) \mapsto (v, u)$ on
$W \times W$. -/
def swap (W : Type*) [AddCommGroup W] [Module ℝ W] : LinearStructure (W × W) where
  toLinearMap :=
    { toFun := fun u ↦ (u.2, u.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  comp_self := LinearMap.ext fun _ ↦ rfl

@[simp] lemma swap_apply {W : Type*} [AddCommGroup W] [Module ℝ W] (u : W × W) :
    swap W u = (u.2, u.1) := by rfl

end ProductAndSwap

section Eigenspaces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The $+1$-eigenspace $V_+ = \ker(\mathfrak{K} - \mathrm{id}_V)$ of a linear paracomplex
structure $\mathfrak{K}$. -/
def eigenspacePos (K : LinearStructure V) : Submodule ℝ V :=
  LinearMap.ker (K.toLinearMap - LinearMap.id)

lemma eigenspacePos_def (K : LinearStructure V) :
    K.eigenspacePos = LinearMap.ker (K.toLinearMap - LinearMap.id) := by rfl

/-- Membership characterization for `K.eigenspacePos`: $v \in V_+ \iff \mathfrak{K} v = v$. -/
@[simp, grind =] lemma mem_eigenspacePos_iff (K : LinearStructure V) (v : V) :
    v ∈ K.eigenspacePos ↔ K v = v := by
  rw [eigenspacePos_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The $-1$-eigenspace $V_- = \ker(\mathfrak{K} + \mathrm{id}_V)$ of a linear paracomplex
structure $\mathfrak{K}$. -/
def eigenspaceNeg (K : LinearStructure V) : Submodule ℝ V :=
  LinearMap.ker (K.toLinearMap + LinearMap.id)

lemma eigenspaceNeg_def (K : LinearStructure V) :
    K.eigenspaceNeg = LinearMap.ker (K.toLinearMap + LinearMap.id) := by rfl

/-- Membership characterization for `K.eigenspaceNeg`: $v \in V_- \iff \mathfrak{K} v = -v$. -/
@[simp, grind =] lemma mem_eigenspaceNeg_iff (K : LinearStructure V) (v : V) :
    v ∈ K.eigenspaceNeg ↔ K v = -v := by
  rw [eigenspaceNeg_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Canonical projection $\pi_+ = \frac{1}{2}(\mathrm{id}_V + \mathfrak{K})$ onto $V_+$. -/
noncomputable def projPos (K : LinearStructure V) : V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • (LinearMap.id + K.toLinearMap)

@[simp, grind =] lemma projPos_apply (K : LinearStructure V) (v : V) :
    K.projPos v = (1 / 2 : ℝ) • (v + K v) := by rfl

/-- Canonical projection $\pi_- = \frac{1}{2}(\mathrm{id}_V - \mathfrak{K})$ onto $V_-$. -/
noncomputable def projNeg (K : LinearStructure V) : V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • (LinearMap.id - K.toLinearMap)

@[simp, grind =] lemma projNeg_apply (K : LinearStructure V) (v : V) :
    K.projNeg v = (1 / 2 : ℝ) • (v - K v) := by rfl

theorem projPos_add_projNeg (K : LinearStructure V) (v : V) :
    K.projPos v + K.projNeg v = v := by
  simp only [projPos_apply, projNeg_apply]; module

theorem projPos_mem_eigenspacePos (K : LinearStructure V) (v : V) :
    K.projPos v ∈ K.eigenspacePos := by
  rw [mem_eigenspacePos_iff, projPos_apply, K.apply_smul, K.apply_add, K.apply_apply, add_comm]

theorem projNeg_mem_eigenspaceNeg (K : LinearStructure V) (v : V) :
    K.projNeg v ∈ K.eigenspaceNeg := by
  rw [mem_eigenspaceNeg_iff, projNeg_apply, K.apply_smul, K.apply_sub, K.apply_apply, ← smul_neg,
    neg_sub]

theorem projPos_eq_self_of_mem_eigenspacePos (K : LinearStructure V) {v : V}
    (hv : v ∈ K.eigenspacePos) : K.projPos v = v := by
  rw [projPos_apply, (K.mem_eigenspacePos_iff v).mp hv]; module

theorem projPos_eq_zero_of_mem_eigenspaceNeg (K : LinearStructure V) {v : V}
    (hv : v ∈ K.eigenspaceNeg) : K.projPos v = 0 := by
  rw [projPos_apply, (K.mem_eigenspaceNeg_iff v).mp hv, add_neg_cancel, smul_zero]

theorem projNeg_eq_self_of_mem_eigenspaceNeg (K : LinearStructure V) {v : V}
    (hv : v ∈ K.eigenspaceNeg) : K.projNeg v = v := by
  rw [projNeg_apply, (K.mem_eigenspaceNeg_iff v).mp hv]; module

theorem projNeg_eq_zero_of_mem_eigenspacePos (K : LinearStructure V) {v : V}
    (hv : v ∈ K.eigenspacePos) : K.projNeg v = 0 := by
  rw [projNeg_apply, (K.mem_eigenspacePos_iff v).mp hv, sub_self, smul_zero]

/-- Spanning property $V_+ \sqcup V_- = \top$ of the $\pm 1$-eigenspaces of $\mathfrak{K}$. -/
theorem eigenspacePos_sup_eigenspaceNeg (K : LinearStructure V) :
    K.eigenspacePos ⊔ K.eigenspaceNeg = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← K.projPos_add_projNeg v]
  exact Submodule.add_mem_sup (K.projPos_mem_eigenspacePos v) (K.projNeg_mem_eigenspaceNeg v)

/-- Disjointness $V_+ \cap V_- = \{0\}$ of the $\pm 1$-eigenspaces of $\mathfrak{K}$. -/
theorem disjoint_eigenspacePos_eigenspaceNeg (K : LinearStructure V) :
    Disjoint K.eigenspacePos K.eigenspaceNeg := by
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  rw [← K.projPos_eq_self_of_mem_eigenspacePos hv₁, K.projPos_eq_zero_of_mem_eigenspaceNeg hv₂]

/-- The direct-sum decomposition $V_+ \times V_- \xrightarrow{\sim}_{\mathbb{R}} V$ induced by a
linear paracomplex structure $\mathfrak{K}$. -/
noncomputable def eigenspaceSplitEquiv (K : LinearStructure V) :
    (K.eigenspacePos × K.eigenspaceNeg) ≃ₗ[ℝ] V where
  toFun p := p.1.1 + p.2.1
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
  map_smul' c p := by
    change c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1)
    rw [smul_add]
  invFun v := (⟨K.projPos v, K.projPos_mem_eigenspacePos v⟩,
    ⟨K.projNeg v, K.projNeg_mem_eigenspaceNeg v⟩)
  left_inv p := by
    ext
    · change K.projPos (p.1.1 + p.2.1) = p.1.1
      rw [map_add, K.projPos_eq_self_of_mem_eigenspacePos p.1.2,
        K.projPos_eq_zero_of_mem_eigenspaceNeg p.2.2, add_zero]
    · change K.projNeg (p.1.1 + p.2.1) = p.2.1
      rw [map_add, K.projNeg_eq_zero_of_mem_eigenspacePos p.1.2,
        K.projNeg_eq_self_of_mem_eigenspaceNeg p.2.2, zero_add]
  right_inv v := K.projPos_add_projNeg v

@[simp] lemma eigenspaceSplitEquiv_apply (K : LinearStructure V)
    (p : K.eigenspacePos × K.eigenspaceNeg) : K.eigenspaceSplitEquiv p = p.1.1 + p.2.1 := by rfl

/-- Real dimension formula $\dim_{\mathbb{R}} V = \dim_{\mathbb{R}} V_+ + \dim_{\mathbb{R}} V_-$
on a finite-dimensional real vector space $V$. -/
theorem finrank_eq_finrank_eigenspacePos_add_finrank_eigenspaceNeg [FiniteDimensional ℝ V]
    (K : LinearStructure V) :
    Module.finrank ℝ V =
      Module.finrank ℝ K.eigenspacePos + Module.finrank ℝ K.eigenspaceNeg := by
  rw [← K.eigenspaceSplitEquiv.finrank_eq, Module.finrank_prod]

/-- A linear paracomplex structure $\mathfrak{K}$ on $V$ is *balanced* if its $+1$- and
$-1$-eigenspaces are `ℝ`-linearly isomorphic: $V_+ \simeq_{\mathbb{R}} V_-$. -/
def IsBalanced (K : LinearStructure V) : Prop :=
  Nonempty (K.eigenspacePos ≃ₗ[ℝ] K.eigenspaceNeg)

lemma isBalanced_def (K : LinearStructure V) :
    K.IsBalanced ↔ Nonempty (K.eigenspacePos ≃ₗ[ℝ] K.eigenspaceNeg) := Iff.rfl

/-- For a balanced linear paracomplex structure, $\dim_{\mathbb{R}} V_+ = \dim_{\mathbb{R}} V_-$. -/
theorem finrank_eigenspacePos_eq_finrank_eigenspaceNeg_of_isBalanced {K : LinearStructure V}
    (hK : K.IsBalanced) : Module.finrank ℝ K.eigenspacePos = Module.finrank ℝ K.eigenspaceNeg := by
  let ⟨e⟩ := hK
  exact e.finrank_eq

/-- For a balanced linear paracomplex structure on $V$,
$\dim_{\mathbb{R}} V = 2 \dim_{\mathbb{R}} V_+$. -/
theorem finrank_eq_two_mul_of_isBalanced [FiniteDimensional ℝ V] {K : LinearStructure V}
    (hK : K.IsBalanced) :
    Module.finrank ℝ V = 2 * Module.finrank ℝ K.eigenspacePos := by
  rw [K.finrank_eq_finrank_eigenspacePos_add_finrank_eigenspaceNeg,
    K.finrank_eigenspacePos_eq_finrank_eigenspaceNeg_of_isBalanced hK, two_mul]

/-- Every balanced paracomplex vector space has even real `finrank`. -/
theorem even_finrank_of_isBalanced [FiniteDimensional ℝ V] {K : LinearStructure V}
    (hK : K.IsBalanced) :
    Even (Module.finrank ℝ V) :=
  ⟨Module.finrank ℝ K.eigenspacePos, by rw [K.finrank_eq_two_mul_of_isBalanced hK, two_mul]⟩

/-- On a finite-dimensional real vector space, a linear paracomplex structure is balanced iff its
$+1$- and $-1$-eigenspaces have equal real dimension. -/
theorem isBalanced_iff_finrank_eq [FiniteDimensional ℝ V] (K : LinearStructure V) :
    K.IsBalanced ↔ Module.finrank ℝ K.eigenspacePos = Module.finrank ℝ K.eigenspaceNeg :=
  ⟨fun h ↦ K.finrank_eigenspacePos_eq_finrank_eigenspaceNeg_of_isBalanced h,
    fun h ↦ ⟨LinearEquiv.ofFinrankEq K.eigenspacePos K.eigenspaceNeg h⟩⟩

/-- The coordinate-swap paracomplex structure on $W \times W$ is balanced for every real vector
space $W$. -/
theorem isBalanced_swap (W : Type*) [AddCommGroup W] [Module ℝ W] :
    (swap W).IsBalanced := by
  refine ⟨{
    toFun := fun u ↦ ⟨(u.1.1, -u.1.2), by
      have hu : u.1.2 = u.1.1 := congrArg Prod.fst ((swap W).mem_eigenspacePos_iff u.1 |>.mp u.2)
      rw [mem_eigenspaceNeg_iff, swap_apply, hu]; ext <;> simp⟩
    map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext rfl (neg_add _ _)
    map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext rfl (by simp)
    invFun := fun u ↦ ⟨(u.1.1, -u.1.2), by
      have hu : u.1.2 = -u.1.1 := congrArg Prod.fst ((swap W).mem_eigenspaceNeg_iff u.1 |>.mp u.2)
      rw [mem_eigenspacePos_iff, swap_apply, hu]; ext <;> simp⟩
    left_inv := fun _ ↦ Subtype.ext <| Prod.ext rfl (neg_neg _)
    right_inv := fun _ ↦ Subtype.ext <| Prod.ext rfl (neg_neg _) }⟩

end Eigenspaces

end LinearStructure

/-! ### 2. Paracomplexification and `±ω`-eigenspace splitting -/

section Paracomplexification

/-- The paracomplexification
$V_{\mathfrak{A}} = \mathrm{SplitComplex}\,\mathbb{R} \otimes_{\mathbb{R}} V$
of a real vector space $V$. -/
abbrev Paracomplexification (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  SplitComplex ℝ ⊗[ℝ] V

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The unique `SplitComplex ℝ`-linear extension $\mathfrak{K}_{\mathfrak{A}}$ of a linear
paracomplex structure $\mathfrak{K}$ to `Paracomplexification V`, acting on pure tensors by
$\mathfrak{K}_{\mathfrak{A}}(a \otimes v) = a \otimes (\mathfrak{K} v)$. -/
noncomputable def paracomplexifyEnd (K : LinearStructure V) :
    Module.End (SplitComplex ℝ) (Paracomplexification V) :=
  K.toLinearMap.baseChange (SplitComplex ℝ)

@[simp, grind =] lemma paracomplexifyEnd_tmul (K : LinearStructure V)
    (a : SplitComplex ℝ) (v : V) :
    paracomplexifyEnd K (a ⊗ₜ[ℝ] v) = a ⊗ₜ[ℝ] K v :=
  LinearMap.baseChange_tmul K.toLinearMap a v

/-- $\mathfrak{K}_{\mathfrak{A}}$ is an involution:
$\mathfrak{K}_{\mathfrak{A}} \circ \mathfrak{K}_{\mathfrak{A}} =
\mathrm{id}_{V_{\mathfrak{A}}}$. -/
theorem paracomplexifyEnd_comp_self (K : LinearStructure V) :
    (paracomplexifyEnd K).comp (paracomplexifyEnd K) = LinearMap.id :=
  LinearMap.ext fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply] at hx hy ⊢
      rw [hx, hy]

@[simp, grind =] lemma paracomplexifyEnd_apply_apply (K : LinearStructure V)
    (w : Paracomplexification V) : paracomplexifyEnd K (paracomplexifyEnd K w) = w := by
  simpa using DFunLike.congr_fun (paracomplexifyEnd_comp_self K) w

theorem paracomplexifyEnd_mul_self (K : LinearStructure V) :
    paracomplexifyEnd K * paracomplexifyEnd K = 1 :=
  paracomplexifyEnd_comp_self K

/-- The $+\omega$-eigenspace
$E^{1,0} = \{w \in V_{\mathfrak{A}} \mid \mathfrak{K}_{\mathfrak{A}} w = \omega w\}$ of
$\mathfrak{K}_{\mathfrak{A}}$. -/
noncomputable def paracomplexEigPos (K : LinearStructure V) :
    Submodule (SplitComplex ℝ) (Paracomplexification V) :=
  LinearMap.ker (paracomplexifyEnd K - (QuadraticAlgebra.omega : SplitComplex ℝ) • LinearMap.id)

lemma paracomplexEigPos_def (K : LinearStructure V) :
    paracomplexEigPos K =
      LinearMap.ker
        (paracomplexifyEnd K - (QuadraticAlgebra.omega : SplitComplex ℝ) • LinearMap.id) := by rfl

@[simp, grind =] lemma mem_paracomplexEigPos_iff (K : LinearStructure V)
    (w : Paracomplexification V) :
    w ∈ paracomplexEigPos K ↔
      paracomplexifyEnd K w = (QuadraticAlgebra.omega : SplitComplex ℝ) • w := by
  rw [paracomplexEigPos_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- The $-\omega$-eigenspace
$E^{0,1} = \{w \in V_{\mathfrak{A}} \mid \mathfrak{K}_{\mathfrak{A}} w = -\omega w\}$ of
$\mathfrak{K}_{\mathfrak{A}}$. -/
noncomputable def paracomplexEigNeg (K : LinearStructure V) :
    Submodule (SplitComplex ℝ) (Paracomplexification V) :=
  LinearMap.ker (paracomplexifyEnd K + (QuadraticAlgebra.omega : SplitComplex ℝ) • LinearMap.id)

lemma paracomplexEigNeg_def (K : LinearStructure V) :
    paracomplexEigNeg K =
      LinearMap.ker
        (paracomplexifyEnd K + (QuadraticAlgebra.omega : SplitComplex ℝ) • LinearMap.id) := by rfl

@[simp, grind =] lemma mem_paracomplexEigNeg_iff (K : LinearStructure V)
    (w : Paracomplexification V) :
    w ∈ paracomplexEigNeg K ↔
      paracomplexifyEnd K w = -(QuadraticAlgebra.omega : SplitComplex ℝ) • w := by
  rw [paracomplexEigNeg_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  exact iff_of_eq (congrArg (paracomplexifyEnd K w = ·) (neg_smul _ _).symm)

/-- Half of the multiplicative identity in `SplitComplex ℝ`. -/
noncomputable def halfSplit : SplitComplex ℝ := ⟨1 / 2, 0⟩

lemma halfSplit_add_halfSplit : halfSplit + halfSplit = 1 := by
  ext <;> simp [halfSplit, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  norm_num

/-- The canonical projection $\pi_+ = \frac{1}{2}(\mathrm{id} + \omega \mathfrak{K}_{\mathfrak{A}})$
onto $E^{1,0}$. -/
noncomputable def paracomplexProjPos (K : LinearStructure V) :
    Module.End (SplitComplex ℝ) (Paracomplexification V) :=
  halfSplit •
    (LinearMap.id + (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K)

@[simp, grind =] lemma paracomplexProjPos_apply (K : LinearStructure V)
    (w : Paracomplexification V) :
    paracomplexProjPos K w =
      halfSplit • (w + (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K w) := by
  rfl

/-- The canonical projection $\pi_- = \frac{1}{2}(\mathrm{id} - \omega \mathfrak{K}_{\mathfrak{A}})$
onto $E^{0,1}$. -/
noncomputable def paracomplexProjNeg (K : LinearStructure V) :
    Module.End (SplitComplex ℝ) (Paracomplexification V) :=
  halfSplit •
    (LinearMap.id - (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K)

@[simp, grind =] lemma paracomplexProjNeg_apply (K : LinearStructure V)
    (w : Paracomplexification V) :
    paracomplexProjNeg K w =
      halfSplit • (w - (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K w) := by
  rfl

theorem paracomplexProjPos_add_paracomplexProjNeg (K : LinearStructure V)
    (w : Paracomplexification V) :
    paracomplexProjPos K w + paracomplexProjNeg K w = w := by
  rw [paracomplexProjPos_apply, paracomplexProjNeg_apply, ← smul_add, add_add_sub_cancel,
    smul_add, ← add_smul, halfSplit_add_halfSplit, one_smul]

theorem add_omega_smul_paracomplexifyEnd_mem_paracomplexEigPos (K : LinearStructure V)
    (v : Paracomplexification V) :
    v + (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K v ∈
      paracomplexEigPos K := by
  rw [mem_paracomplexEigPos_iff, map_add, map_smul, paracomplexifyEnd_apply_apply,
    smul_add, smul_smul, SplitComplex.omega_mul_omega, one_smul, add_comm]

theorem sub_omega_smul_paracomplexifyEnd_mem_paracomplexEigNeg (K : LinearStructure V)
    (v : Paracomplexification V) :
    v - (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K v ∈
      paracomplexEigNeg K := by
  rw [mem_paracomplexEigNeg_iff, map_sub, map_smul, paracomplexifyEnd_apply_apply]
  calc paracomplexifyEnd K v - (QuadraticAlgebra.omega : SplitComplex ℝ) • v
      = -((QuadraticAlgebra.omega : SplitComplex ℝ) • v -
          (QuadraticAlgebra.omega : SplitComplex ℝ) •
            ((QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K v)) := by
          rw [smul_smul, SplitComplex.omega_mul_omega, one_smul, neg_sub]
    _ = -((QuadraticAlgebra.omega : SplitComplex ℝ) •
          (v - (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K v)) := by
          rw [smul_sub]
    _ = -(QuadraticAlgebra.omega : SplitComplex ℝ) •
          (v - (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K v) :=
          (neg_smul _ _).symm

theorem paracomplexProjPos_mem_paracomplexEigPos (K : LinearStructure V)
    (w : Paracomplexification V) : paracomplexProjPos K w ∈ paracomplexEigPos K := by
  rw [paracomplexProjPos_apply]
  exact (paracomplexEigPos K).smul_mem halfSplit
    (add_omega_smul_paracomplexifyEnd_mem_paracomplexEigPos K w)

theorem paracomplexProjNeg_mem_paracomplexEigNeg (K : LinearStructure V)
    (w : Paracomplexification V) : paracomplexProjNeg K w ∈ paracomplexEigNeg K := by
  rw [paracomplexProjNeg_apply]
  exact (paracomplexEigNeg K).smul_mem halfSplit
    (sub_omega_smul_paracomplexifyEnd_mem_paracomplexEigNeg K w)

theorem paracomplexProjPos_eq_self_of_mem_paracomplexEigPos (K : LinearStructure V)
    {w : Paracomplexification V} (hw : w ∈ paracomplexEigPos K) :
    paracomplexProjPos K w = w := by
  rw [paracomplexProjPos_apply, (mem_paracomplexEigPos_iff K w).mp hw, smul_smul,
    SplitComplex.omega_mul_omega, one_smul, smul_add, ← add_smul, halfSplit_add_halfSplit,
    one_smul]

theorem paracomplexProjPos_eq_zero_of_mem_paracomplexEigNeg (K : LinearStructure V)
    {w : Paracomplexification V} (hw : w ∈ paracomplexEigNeg K) :
    paracomplexProjPos K w = 0 := by
  rw [paracomplexProjPos_apply, (mem_paracomplexEigNeg_iff K w).mp hw, smul_smul, mul_neg,
    SplitComplex.omega_mul_omega, neg_smul, one_smul, add_neg_cancel, smul_zero]

theorem paracomplexProjNeg_eq_self_of_mem_paracomplexEigNeg (K : LinearStructure V)
    {w : Paracomplexification V} (hw : w ∈ paracomplexEigNeg K) :
    paracomplexProjNeg K w = w := by
  rw [paracomplexProjNeg_apply, (mem_paracomplexEigNeg_iff K w).mp hw, smul_smul, mul_neg,
    SplitComplex.omega_mul_omega, neg_smul, one_smul, sub_neg_eq_add, smul_add, ← add_smul,
    halfSplit_add_halfSplit, one_smul]

theorem paracomplexProjNeg_eq_zero_of_mem_paracomplexEigPos (K : LinearStructure V)
    {w : Paracomplexification V} (hw : w ∈ paracomplexEigPos K) :
    paracomplexProjNeg K w = 0 := by
  rw [paracomplexProjNeg_apply, (mem_paracomplexEigPos_iff K w).mp hw, smul_smul,
    SplitComplex.omega_mul_omega, one_smul, sub_self, smul_zero]

/-- Range characterization $E^{1,0} = \{v + \omega \mathfrak{K}_{\mathfrak{A}} v \mid
v \in V_{\mathfrak{A}}\}$. -/
theorem paracomplexEigPos_eq_range (K : LinearStructure V) :
    paracomplexEigPos K =
      LinearMap.range
        (LinearMap.id + (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K) := by
  ext w
  rw [LinearMap.mem_range]
  constructor
  · intro hw
    refine ⟨halfSplit • w, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [map_smul, (mem_paracomplexEigPos_iff K w).mp hw, smul_smul, smul_smul,
      mul_comm (QuadraticAlgebra.omega : SplitComplex ℝ) halfSplit, mul_assoc,
      SplitComplex.omega_mul_omega, mul_one, ← add_smul, halfSplit_add_halfSplit, one_smul]
  · rintro ⟨v, rfl⟩
    exact add_omega_smul_paracomplexifyEnd_mem_paracomplexEigPos K v

/-- Range characterization $E^{0,1} = \{v - \omega \mathfrak{K}_{\mathfrak{A}} v \mid
v \in V_{\mathfrak{A}}\}$. -/
theorem paracomplexEigNeg_eq_range (K : LinearStructure V) :
    paracomplexEigNeg K =
      LinearMap.range
        (LinearMap.id - (QuadraticAlgebra.omega : SplitComplex ℝ) • paracomplexifyEnd K) := by
  ext w
  rw [LinearMap.mem_range]
  constructor
  · intro hw
    refine ⟨halfSplit • w, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [map_smul, (mem_paracomplexEigNeg_iff K w).mp hw, smul_smul, smul_smul,
      mul_comm (QuadraticAlgebra.omega : SplitComplex ℝ) halfSplit, mul_neg, mul_assoc,
      SplitComplex.omega_mul_omega, mul_one, neg_smul, sub_neg_eq_add, ← add_smul,
      halfSplit_add_halfSplit, one_smul]
  · rintro ⟨v, rfl⟩
    exact sub_omega_smul_paracomplexifyEnd_mem_paracomplexEigNeg K v

/-- Spanning property $E^{1,0} \sqcup E^{0,1} = \top$ of the $\pm\omega$-eigenspaces on
`Paracomplexification V`. -/
theorem paracomplexEigPos_sup_paracomplexEigNeg (K : LinearStructure V) :
    paracomplexEigPos K ⊔ paracomplexEigNeg K = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [← paracomplexProjPos_add_paracomplexProjNeg K w]
  exact Submodule.add_mem_sup (paracomplexProjPos_mem_paracomplexEigPos K w)
    (paracomplexProjNeg_mem_paracomplexEigNeg K w)

/-- Disjointness $E^{1,0} \cap E^{0,1} = \{0\}$ of the $\pm\omega$-eigenspaces on
`Paracomplexification V`. -/
theorem disjoint_paracomplexEigPos_paracomplexEigNeg (K : LinearStructure V) :
    Disjoint (paracomplexEigPos K) (paracomplexEigNeg K) := by
  rw [Submodule.disjoint_def]
  intro w hw₁ hw₂
  rw [← paracomplexProjPos_eq_self_of_mem_paracomplexEigPos K hw₁,
    paracomplexProjPos_eq_zero_of_mem_paracomplexEigNeg K hw₂]

/-- Direct-sum decomposition $E^{1,0} \times E^{0,1} \xrightarrow{\sim}_{\mathfrak{A}}
V_{\mathfrak{A}}$ as `SplitComplex ℝ`-modules. -/
noncomputable def paracomplexEigSplitEquiv (K : LinearStructure V) :
    (paracomplexEigPos K × paracomplexEigNeg K) ≃ₗ[SplitComplex ℝ] Paracomplexification V where
  toFun p := p.1.1 + p.2.1
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; module
  map_smul' c p := by
    change c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1)
    rw [smul_add]
  invFun w := (⟨paracomplexProjPos K w, paracomplexProjPos_mem_paracomplexEigPos K w⟩,
    ⟨paracomplexProjNeg K w, paracomplexProjNeg_mem_paracomplexEigNeg K w⟩)
  left_inv p := by
    ext
    · change paracomplexProjPos K (p.1.1 + p.2.1) = p.1.1
      rw [map_add, paracomplexProjPos_eq_self_of_mem_paracomplexEigPos K p.1.2,
        paracomplexProjPos_eq_zero_of_mem_paracomplexEigNeg K p.2.2, add_zero]
    · change paracomplexProjNeg K (p.1.1 + p.2.1) = p.2.1
      rw [map_add, paracomplexProjNeg_eq_zero_of_mem_paracomplexEigPos K p.1.2,
        paracomplexProjNeg_eq_self_of_mem_paracomplexEigNeg K p.2.2, zero_add]
  right_inv w := paracomplexProjPos_add_paracomplexProjNeg K w

end Paracomplexification

/-! ### 3. Shirokov real realization and Peirce mirror -/

section ShirokovRealization

/-- Left scalar multiplication by $e_+$ as an `ℝ`-linear endomorphism of $M$. -/
noncomputable def lsmulEPlus (M : Type*) [AddCommGroup M] [Module (SplitComplex ℝ) M]
    [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] : M →ₗ[ℝ] M where
  toFun x := (SplitComplex.ePlus : SplitComplex ℝ) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' r x := by
    simp only [RingHom.id_apply]
    symm
    rw [← smul_assoc, Algebra.smul_def r SplitComplex.ePlus, mul_comm, mul_smul, algebraMap_smul]

/-- Left scalar multiplication by $e_-$ as an `ℝ`-linear endomorphism of $M$. -/
noncomputable def lsmulEMinus (M : Type*) [AddCommGroup M] [Module (SplitComplex ℝ) M]
    [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] : M →ₗ[ℝ] M where
  toFun x := (SplitComplex.eMinus : SplitComplex ℝ) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' r x := by
    simp only [RingHom.id_apply]
    symm
    rw [← smul_assoc, Algebra.smul_def r SplitComplex.eMinus, mul_comm, mul_smul, algebraMap_smul]

/-- The positive null submodule $e_+ M = \{e_+ x \mid x \in M\}$ of a
`SplitComplex ℝ`-module $M$, viewed as an `ℝ`-submodule. -/
noncomputable def nullSubmodulePlus (M : Type*) [AddCommGroup M] [Module (SplitComplex ℝ) M]
    [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] : Submodule ℝ M :=
  LinearMap.range (lsmulEPlus M)

/-- The negative null submodule $e_- M = \{e_- x \mid x \in M\}$ of a
`SplitComplex ℝ`-module $M$, viewed as an `ℝ`-submodule. -/
noncomputable def nullSubmoduleMinus (M : Type*) [AddCommGroup M] [Module (SplitComplex ℝ) M]
    [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] : Submodule ℝ M :=
  LinearMap.range (lsmulEMinus M)

@[grind =] lemma mem_nullSubmodulePlus_iff {M : Type*} [AddCommGroup M]
    [Module (SplitComplex ℝ) M] [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] (y : M) :
    y ∈ nullSubmodulePlus M ↔ ∃ x : M, (SplitComplex.ePlus : SplitComplex ℝ) • x = y := Iff.rfl

@[grind =] lemma mem_nullSubmoduleMinus_iff {M : Type*} [AddCommGroup M]
    [Module (SplitComplex ℝ) M] [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] (y : M) :
    y ∈ nullSubmoduleMinus M ↔ ∃ x : M, (SplitComplex.eMinus : SplitComplex ℝ) • x = y := Iff.rfl

/-- Spanning property $e_+ M \sqcup e_- M = \top$ for any `SplitComplex ℝ`-module $M$. -/
theorem nullSubmodulePlus_sup_nullSubmoduleMinus (M : Type*) [AddCommGroup M]
    [Module (SplitComplex ℝ) M] [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] :
    nullSubmodulePlus M ⊔ nullSubmoduleMinus M = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (SplitComplex.ePlus : SplitComplex ℝ) • x +
      (SplitComplex.eMinus : SplitComplex ℝ) • x := by
    rw [← add_smul, add_comm, SplitComplex.eMinus_add_ePlus, one_smul]
  rw [hx]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

/-- Disjointness $e_+ M \cap e_- M = \{0\}$ for any `SplitComplex ℝ`-module $M$. -/
theorem disjoint_nullSubmodulePlus_nullSubmoduleMinus (M : Type*) [AddCommGroup M]
    [Module (SplitComplex ℝ) M] [Module ℝ M] [IsScalarTower ℝ (SplitComplex ℝ) M] :
    Disjoint (nullSubmodulePlus M) (nullSubmoduleMinus M) := by
  rw [Submodule.disjoint_def]
  rintro y ⟨a, rfl⟩ ⟨b, hb⟩
  have h1 : (SplitComplex.ePlus : SplitComplex ℝ) •
      ((SplitComplex.ePlus : SplitComplex ℝ) • a) =
      (SplitComplex.ePlus : SplitComplex ℝ) • ((SplitComplex.eMinus : SplitComplex ℝ) • b) :=
    congrArg ((SplitComplex.ePlus : SplitComplex ℝ) • ·) hb.symm
  rw [smul_smul, SplitComplex.isIdempotentElem_ePlus.eq, smul_smul,
    SplitComplex.ePlus_mul_eMinus, zero_smul] at h1
  exact h1

/-- Shirokov's real realization $\mathfrak{A}^m \xrightarrow{\sim}_{\mathbb{R}} \mathbb{R}^m \times
\mathbb{R}^m$ via $x^i = x_+^i e_+ + x_-^i e_-$, sending $x \mapsto (x_+, x_-)$ with
$x_+^i = x^i.\mathrm{re} + x^i.\mathrm{im}$ and $x_-^i = x^i.\mathrm{re} - x^i.\mathrm{im}$. -/
noncomputable def shirokovEquiv (m : ℕ) :
    (Fin m → SplitComplex ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) where
  toFun x := (fun i ↦ (x i).re + (x i).im, fun i ↦ (x i).re - (x i).im)
  map_add' x y := Prod.ext (funext fun i ↦ by simp; ring) (funext fun i ↦ by simp; ring)
  map_smul' r x := Prod.ext (funext fun i ↦ by simp; ring) (funext fun i ↦ by simp; ring)
  invFun p i := p.1 i • (SplitComplex.ePlus : SplitComplex ℝ) + p.2 i • SplitComplex.eMinus
  left_inv x := funext fun i ↦ by
    dsimp only
    rw [add_comm]
    exact (SplitComplex.eq_smul_eMinus_add_smul_ePlus (x i)).symm
  right_inv p := Prod.ext
    (funext fun i ↦ by
      change (p.1 i * ⅟(2 : ℝ) + p.2 i * ⅟(2 : ℝ)) +
        (p.1 i * ⅟(2 : ℝ) + p.2 i * (-⅟(2 : ℝ))) = p.1 i
      linear_combination p.1 i * invOf_mul_self (2 : ℝ))
    (funext fun i ↦ by
      change (p.1 i * ⅟(2 : ℝ) + p.2 i * ⅟(2 : ℝ)) -
        (p.1 i * ⅟(2 : ℝ) + p.2 i * (-⅟(2 : ℝ))) = p.2 i
      linear_combination p.2 i * invOf_mul_self (2 : ℝ))

@[simp, grind =] lemma shirokovEquiv_apply (m : ℕ) (x : Fin m → SplitComplex ℝ) :
    shirokovEquiv m x = (fun i ↦ (x i).re + (x i).im, fun i ↦ (x i).re - (x i).im) := by rfl

@[simp, grind =] lemma shirokovEquiv_symm_apply (m : ℕ)
    (p : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    (shirokovEquiv m).symm p i =
      p.1 i • (SplitComplex.ePlus : SplitComplex ℝ) + p.2 i • SplitComplex.eMinus := by rfl

/-- The neutral split-signature quadratic form $Q_{\mathrm{split}}(x_+, x_-) = \sum_{i} x_+^i x_-^i$
on $(\mathbb{R}^m) \times (\mathbb{R}^m)$. -/
def splitQuadraticForm {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  ∑ i, p.1 i * p.2 i

@[grind =] lemma splitQuadraticForm_apply {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    splitQuadraticForm p = ∑ i, p.1 i * p.2 i := by rfl

theorem splitQuadraticForm_swap {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    splitQuadraticForm (Prod.swap p) = splitQuadraticForm p := by
  simp only [splitQuadraticForm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]

theorem splitQuadraticForm_shirokovEquiv (m : ℕ) (x : Fin m → SplitComplex ℝ) :
    splitQuadraticForm (shirokovEquiv m x) = ∑ i, QuadraticAlgebra.norm (x i) := by
  simp only [splitQuadraticForm_apply, shirokovEquiv_apply, SplitComplex.norm_eq_sub_mul_add,
    mul_comm]

/-- The Peirce mirror involution $\sigma : \mathfrak{A}^m \xrightarrow{\sim}_{\mathbb{R}}
\mathfrak{A}^m$ acting componentwise as split-complex conjugation `star`. -/
def peirceMirrorEquiv (m : ℕ) :
    (Fin m → SplitComplex ℝ) ≃ₗ[ℝ] (Fin m → SplitComplex ℝ) where
  toFun x i := star (x i)
  map_add' x y := funext fun i ↦ star_add (x i) (y i)
  map_smul' r x := funext fun i ↦ by ext <;> simp
  invFun x i := star (x i)
  left_inv x := funext fun i ↦ star_star (x i)
  right_inv x := funext fun i ↦ star_star (x i)

@[simp, grind =] lemma peirceMirrorEquiv_apply (m : ℕ) (x : Fin m → SplitComplex ℝ) (i : Fin m) :
    peirceMirrorEquiv m x i = star (x i) := by rfl

@[simp] lemma peirceMirrorEquiv_symm (m : ℕ) :
    (peirceMirrorEquiv m).symm = peirceMirrorEquiv m := by rfl

@[simp, grind =] lemma peirceMirrorEquiv_peirceMirrorEquiv (m : ℕ) (x : Fin m → SplitComplex ℝ) :
    peirceMirrorEquiv m (peirceMirrorEquiv m x) = x :=
  funext fun i ↦ star_star (x i)

/-- Under `PaperLib.Paracomplex.shirokovEquiv`, the Peirce mirror acts as coordinate swap
$(x_+, x_-) \mapsto (x_-, x_+)$. -/
theorem shirokovEquiv_peirceMirrorEquiv (m : ℕ) (x : Fin m → SplitComplex ℝ) :
    shirokovEquiv m (peirceMirrorEquiv m x) = Prod.swap (shirokovEquiv m x) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]

/-- The Peirce mirror preserves the neutral split-signature quadratic form `splitQuadraticForm`. -/
theorem splitQuadraticForm_shirokovEquiv_peirceMirrorEquiv (m : ℕ) (x : Fin m → SplitComplex ℝ) :
    splitQuadraticForm (shirokovEquiv m (peirceMirrorEquiv m x)) =
      splitQuadraticForm (shirokovEquiv m x) := by
  rw [shirokovEquiv_peirceMirrorEquiv, splitQuadraticForm_swap]

/-- `PaperLib.Paracomplex.peirceMirrorEquiv` maps $e_+ \mathfrak{A}^m$ onto $e_- \mathfrak{A}^m$. -/
theorem map_peirceMirrorEquiv_nullSubmodulePlus (m : ℕ) :
    (nullSubmodulePlus (Fin m → SplitComplex ℝ)).map (peirceMirrorEquiv m).toLinearMap =
      nullSubmoduleMinus (Fin m → SplitComplex ℝ) := by
  ext y
  rw [Submodule.mem_map, mem_nullSubmoduleMinus_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨peirceMirrorEquiv m x, funext fun i ↦ ?_⟩
    change (SplitComplex.eMinus : SplitComplex ℝ) * star (x i) =
      star ((SplitComplex.ePlus : SplitComplex ℝ) * x i)
    rw [star_mul, mul_comm, SplitComplex.star_ePlus]
  · rintro ⟨x, rfl⟩
    refine ⟨(SplitComplex.ePlus : SplitComplex ℝ) • peirceMirrorEquiv m x,
      ⟨peirceMirrorEquiv m x, rfl⟩, funext fun i ↦ ?_⟩
    change star ((SplitComplex.ePlus : SplitComplex ℝ) * star (x i)) =
      SplitComplex.eMinus * x i
    rw [star_mul, star_star, mul_comm, SplitComplex.star_ePlus]

/-- `PaperLib.Paracomplex.peirceMirrorEquiv` maps $e_- \mathfrak{A}^m$ onto $e_+ \mathfrak{A}^m$. -/
theorem map_peirceMirrorEquiv_nullSubmoduleMinus (m : ℕ) :
    (nullSubmoduleMinus (Fin m → SplitComplex ℝ)).map (peirceMirrorEquiv m).toLinearMap =
      nullSubmodulePlus (Fin m → SplitComplex ℝ) := by
  ext y
  rw [Submodule.mem_map, mem_nullSubmodulePlus_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨peirceMirrorEquiv m x, funext fun i ↦ ?_⟩
    change (SplitComplex.ePlus : SplitComplex ℝ) * star (x i) =
      star ((SplitComplex.eMinus : SplitComplex ℝ) * x i)
    rw [star_mul, mul_comm, SplitComplex.star_eMinus]
  · rintro ⟨x, rfl⟩
    refine ⟨(SplitComplex.eMinus : SplitComplex ℝ) • peirceMirrorEquiv m x,
      ⟨peirceMirrorEquiv m x, rfl⟩, funext fun i ↦ ?_⟩
    change star ((SplitComplex.eMinus : SplitComplex ℝ) * star (x i)) =
      SplitComplex.ePlus * x i
    rw [star_mul, star_star, mul_comm, SplitComplex.star_eMinus]

/-- The `ℝ`-linear isomorphism $e_+ \mathfrak{A}^m \xrightarrow{\sim}_{\mathbb{R}}
e_- \mathfrak{A}^m$ induced by the Peirce mirror involution. -/
def peirceMirrorNullEquiv (m : ℕ) :
    nullSubmodulePlus (Fin m → SplitComplex ℝ) ≃ₗ[ℝ]
      nullSubmoduleMinus (Fin m → SplitComplex ℝ) where
  toFun y := ⟨peirceMirrorEquiv m y.1,
    (map_peirceMirrorEquiv_nullSubmodulePlus m) ▸ Submodule.mem_map_of_mem y.2⟩
  map_add' _ _ := Subtype.ext ((peirceMirrorEquiv m).map_add _ _)
  map_smul' _ _ := Subtype.ext ((peirceMirrorEquiv m).map_smul _ _)
  invFun y := ⟨peirceMirrorEquiv m y.1,
    (map_peirceMirrorEquiv_nullSubmoduleMinus m) ▸ Submodule.mem_map_of_mem y.2⟩
  left_inv y := Subtype.ext (peirceMirrorEquiv_peirceMirrorEquiv m y.1)
  right_inv y := Subtype.ext (peirceMirrorEquiv_peirceMirrorEquiv m y.1)

end ShirokovRealization

end PaperLib.Paracomplex

/-! ### 4. Jordan Peirce reflections -/

namespace PaperLib.CommJordan

open _root_.CommJordan

section PeirceReflection

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- The Peirce reflection $U_{2e - 1} \in \mathrm{End}_R(J)$ associated to an element `e : J`
in a unital commutative nonassociative `R`-algebra `J`. -/
def peirceReflection (e : J) : Module.End R J :=
  quadOp R ((2 : R) • e - 1)

theorem peirceReflection_def (e : J) :
    peirceReflection R e = quadOp R ((2 : R) • e - 1) := by rfl

@[grind =] theorem peirceReflection_apply (e x : J) :
    peirceReflection R e x =
      (2 : R) • (((2 : R) • e - 1) * (((2 : R) • e - 1) * x)) -
        ((2 : R) • e - 1) * ((2 : R) • e - 1) * x :=
  quadOp_apply R ((2 : R) • e - 1) x

/-- For an idempotent $e = e \circ e$, the reflection element $u = 2e - 1$ satisfies
$(2e - 1) \circ (2e - 1) = 1$ ($u^2 = 1$ in the nonassociative ring $J$). -/
theorem two_smul_sub_one_mul_self {e : J} (he : IsIdempotentElem e) :
    ((2 : R) • e - 1) * ((2 : R) • e - 1) = 1 := by
  have : IsScalarTower R J J :=
    ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  have h4 : (2 : R) * (2 : R) = 4 := by norm_num
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_sub, smul_mul_assoc, mul_smul_comm,
    smul_smul, he.eq, h4]
  module

/-- Peirce reflection across the complement $1 - e$ agrees with Peirce reflection across $e$. -/
theorem peirceReflection_one_sub (e : J) :
    peirceReflection R (1 - e) = peirceReflection R e := by
  have h : (2 : R) • (1 - e) - 1 = -((2 : R) • e - 1) := by module
  rw [peirceReflection_def, h, quadOp_neg, ← peirceReflection_def]

/-- For an idempotent $e = e \circ e$, McCrimmon's quadratic operator $U_{2e - 1}$ decomposes as
$P_1(e) - P_{1/2}(e) + P_0(e)$. -/
theorem peirceReflection_eq_peirceProjOne_sub_peirceProjHalf_add_peirceProjZero
    {e : J} (he : IsIdempotentElem e) :
    peirceReflection R e = peirceProjOne R e - peirceProjHalf R e + peirceProjZero R e := by
  have : IsScalarTower R J J :=
    ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  have hsq := two_smul_sub_one_mul_self R he
  have h4 : (2 : R) * (2 : R) = 4 := by norm_num
  have h8 : (2 : R) * (4 : R) = 8 := by norm_num
  ext x
  rw [peirceReflection_apply, hsq, one_mul]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, peirceProjOne_apply, peirceProjHalf_apply,
    peirceProjZero_apply, sub_mul, mul_sub, one_mul, smul_sub, smul_mul_assoc, mul_smul_comm,
    smul_smul, h4, h8]
  module

/-- The Peirce reflection $U_{2e - 1}$ fixes elements of the Peirce $1$-submodule $J_1(e)$. -/
theorem peirceReflection_apply_of_mem_peirceOne {e x : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceOne R e) : peirceReflection R e x = x := by
  rw [peirceReflection_eq_peirceProjOne_sub_peirceProjHalf_add_peirceProjZero R he]
  simp only [LinearMap.add_apply, LinearMap.sub_apply,
    peirceProjOne_eq_self_of_mem_peirceOne R hx,
    peirceProjHalf_eq_zero_of_mem_peirceOne R hx,
    peirceProjZero_eq_zero_of_mem_peirceOne R hx, sub_zero, add_zero]

/-- The Peirce reflection $U_{2e - 1}$ negates elements of the Peirce $1/2$-submodule
$J_{1/2}(e)$ when $2$ is invertible in $R$. -/
theorem peirceReflection_apply_of_mem_peirceHalf [Invertible (2 : R)] {e x : J}
    (he : IsIdempotentElem e) (hx : x ∈ peirceHalf R e) :
    peirceReflection R e x = -x := by
  rw [peirceReflection_eq_peirceProjOne_sub_peirceProjHalf_add_peirceProjZero R he]
  simp only [LinearMap.add_apply, LinearMap.sub_apply,
    peirceProjOne_eq_zero_of_mem_peirceHalf R hx,
    peirceProjHalf_eq_self_of_mem_peirceHalf R hx,
    peirceProjZero_eq_zero_of_mem_peirceHalf R hx, zero_sub, add_zero]

/-- The Peirce reflection $U_{2e - 1}$ fixes elements of the Peirce $0$-submodule $J_0(e)$. -/
theorem peirceReflection_apply_of_mem_peirceZero {e x : J} (he : IsIdempotentElem e)
    (hx : x ∈ peirceZero R e) : peirceReflection R e x = x := by
  rw [peirceReflection_eq_peirceProjOne_sub_peirceProjHalf_add_peirceProjZero R he]
  simp only [LinearMap.add_apply, LinearMap.sub_apply,
    peirceProjOne_eq_zero_of_mem_peirceZero R hx,
    peirceProjHalf_eq_zero_of_mem_peirceZero R hx,
    peirceProjZero_eq_self_of_mem_peirceZero R hx, sub_zero, zero_add]

/-- In a unital commutative Jordan $R$-algebra with $2 \in R^\times$, the Peirce reflection
$U_{2e - 1}$ of any idempotent $e$ is an involution: $U_{2e - 1} \cdot U_{2e - 1} = 1$. -/
theorem peirceReflection_mul_self [IsCommJordan J] [Invertible (2 : R)]
    {e : J} (he : IsIdempotentElem e) :
    peirceReflection R e * peirceReflection R e = 1 := by
  ext x
  change peirceReflection R e (peirceReflection R e x) = x
  conv_lhs => rw [eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e x]
  simp only [map_add,
    peirceReflection_apply_of_mem_peirceOne R he (peirceProjOne_mem_peirceOne R he x),
    peirceReflection_apply_of_mem_peirceHalf R he (peirceProjHalf_mem_peirceHalf R he x),
    peirceReflection_apply_of_mem_peirceZero R he (peirceProjZero_mem_peirceZero R he x),
    map_neg, neg_neg]
  exact (eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero R e x).symm

theorem peirceReflection_sq [IsCommJordan J] [Invertible (2 : R)]
    {e : J} (he : IsIdempotentElem e) :
    peirceReflection R e ^ 2 = 1 := by
  rw [sq, peirceReflection_mul_self R he]

@[grind =] theorem peirceReflection_apply_apply [IsCommJordan J] [Invertible (2 : R)]
    {e : J} (he : IsIdempotentElem e) (x : J) :
    peirceReflection R e (peirceReflection R e x) = x := by
  simpa using DFunLike.congr_fun (peirceReflection_mul_self R he) x

/-- The involutive $R$-linear automorphism of $J$ induced by the Peirce reflection $U_{2e - 1}$. -/
def peirceReflectionEquiv [IsCommJordan J] [Invertible (2 : R)]
    {e : J} (he : IsIdempotentElem e) : J ≃ₗ[R] J where
  toLinearMap := peirceReflection R e
  invFun := peirceReflection R e
  left_inv := peirceReflection_apply_apply R he
  right_inv := peirceReflection_apply_apply R he

@[simp] lemma peirceReflectionEquiv_apply [IsCommJordan J] [Invertible (2 : R)]
    {e : J} (he : IsIdempotentElem e) (x : J) :
    peirceReflectionEquiv R he x = peirceReflection R e x := by rfl

end PeirceReflection

end PaperLib.CommJordan

/-! ### 5. Concrete nontrivial witnesses -/

section Witnesses

open scoped TensorProduct

namespace PaperLib.Paracomplex

/-- Concrete nontrivial witness on `ℝ × ℝ`: `LinearStructure.swap ℝ` has distinct nontrivial
$+1$-eigenvector `(1, 1)` and $-1$-eigenvector `(1, -1)`, is balanced with
`finrank ℝ (ℝ × ℝ) = 2 * finrank ℝ K.eigenspacePos`, and its paracomplexification admits explicit
nonzero $+\omega$- and $-\omega$-eigenvectors. -/
private theorem paracomplex_prod_real_witness :
    let K := LinearStructure.swap ℝ
    K (1, 0) = (0, 1) ∧
      ((1 : ℝ), (1 : ℝ)) ∈ K.eigenspacePos ∧
      ((1 : ℝ), (-1 : ℝ)) ∈ K.eigenspaceNeg ∧
      K.IsBalanced ∧
      Module.finrank ℝ (ℝ × ℝ) = 2 * Module.finrank ℝ K.eigenspacePos ∧
      ∃ wPos wNeg : Paracomplexification (ℝ × ℝ),
        wPos ≠ 0 ∧ wPos ∈ paracomplexEigPos K ∧
        wNeg ≠ 0 ∧ wNeg ∈ paracomplexEigNeg K := by
  intro K
  have hbal : K.IsBalanced := LinearStructure.isBalanced_swap ℝ
  let fstLm : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let φ : Paracomplexification (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    TensorProduct.lift
      { toFun := fun a ↦ (QuadraticAlgebra.re a) • fstLm
        map_add' := fun a b ↦ LinearMap.ext fun u ↦ by simp [add_mul]
        map_smul' := fun r a ↦ LinearMap.ext fun u ↦ by simp [mul_assoc] }
  let wPos : Paracomplexification (ℝ × ℝ) :=
    (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) +
      (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ))
  let wNeg : Paracomplexification (ℝ × ℝ) :=
    (1 : SplitComplex ℝ) ⊗ₜ[ℝ] ((1 : ℝ), (0 : ℝ)) -
      (QuadraticAlgebra.omega : SplitComplex ℝ) ⊗ₜ[ℝ] ((0 : ℝ), (1 : ℝ))
  refine ⟨rfl, ?_, ?_, hbal, K.finrank_eq_two_mul_of_isBalanced hbal, wPos, wNeg, ?_, ?_, ?_, ?_⟩
  · rw [LinearStructure.mem_eigenspacePos_iff]; rfl
  · rw [LinearStructure.mem_eigenspaceNeg_iff]; dsimp only [K]; ext <;> simp
  · intro h
    have h1 : φ wPos = 0 := by rw [h, map_zero]
    simp only [wPos, φ, fstLm, map_add, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, LinearMap.fst_apply, QuadraticAlgebra.re_one,
      QuadraticAlgebra.re_omega, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact one_ne_zero h1
  · rw [mem_paracomplexEigPos_iff]
    dsimp only [K]
    simp only [wPos, map_add, paracomplexifyEnd_tmul, LinearStructure.swap_apply, smul_add,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, SplitComplex.omega_mul_omega, add_comm]
  · intro h
    have h1 : φ wNeg = 0 := by rw [h, map_zero]
    simp only [wNeg, φ, fstLm, map_sub, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, LinearMap.fst_apply, QuadraticAlgebra.re_one,
      QuadraticAlgebra.re_omega, smul_eq_mul, mul_one, mul_zero, sub_zero] at h1
    exact one_ne_zero h1
  · rw [mem_paracomplexEigNeg_iff]
    dsimp only [K]
    simp only [wNeg, map_sub, paracomplexifyEnd_tmul, LinearStructure.swap_apply, neg_smul,
      smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, SplitComplex.omega_mul_omega]
    abel

/-- Concrete nontrivial witness on `Fin 2 → SplitComplex ℝ`: for `x = ![⟨2, 1⟩, ⟨3, -1⟩]`,
`shirokovEquiv 2 x` has null coordinates `(![3, 2], ![1, 4])` with split-signature quadratic form
value `11`, `peirceMirrorEquiv 2` swaps the null coordinates while preserving the value `11`, and
maps `ePlus • x ≠ 0` into `nullSubmoduleMinus (Fin 2 → SplitComplex ℝ)`. -/
private theorem shirokov_fin_two_witness :
    let x : Fin 2 → SplitComplex ℝ := ![⟨2, 1⟩, ⟨3, -1⟩]
    (shirokovEquiv 2 x).1 0 = 3 ∧
      (shirokovEquiv 2 x).1 1 = 2 ∧
      (shirokovEquiv 2 x).2 0 = 1 ∧
      (shirokovEquiv 2 x).2 1 = 4 ∧
      splitQuadraticForm (shirokovEquiv 2 x) = 11 ∧
      peirceMirrorEquiv 2 x ≠ x ∧
      splitQuadraticForm (shirokovEquiv 2 (peirceMirrorEquiv 2 x)) = 11 ∧
      (SplitComplex.ePlus : SplitComplex ℝ) • x ≠ 0 ∧
      peirceMirrorEquiv 2 ((SplitComplex.ePlus : SplitComplex ℝ) • x) ∈
        nullSubmoduleMinus (Fin 2 → SplitComplex ℝ) := by
  intro x
  refine ⟨by norm_num [x], by norm_num [x], by norm_num [x], by norm_num [x], ?_, ?_, ?_, ?_, ?_⟩
  · simp [splitQuadraticForm_apply, Fin.sum_univ_two, x]; norm_num
  · intro h
    have h0 := congrArg (fun f : Fin 2 → SplitComplex ℝ ↦ (f 0).im) h
    simp [x] at h0
    norm_num at h0
  · rw [splitQuadraticForm_shirokovEquiv_peirceMirrorEquiv]
    simp [splitQuadraticForm_apply, Fin.sum_univ_two, x]; norm_num
  · intro h
    have h0 := congrArg (fun f : Fin 2 → SplitComplex ℝ ↦ (f 0).re) h
    change (SplitComplex.ePlus * (⟨2, 1⟩ : SplitComplex ℝ)).re = 0 at h0
    simp at h0
    norm_num at h0
  · rw [← map_peirceMirrorEquiv_nullSubmodulePlus 2]
    exact Submodule.mem_map_of_mem ⟨x, rfl⟩

end PaperLib.Paracomplex

namespace PaperLib.CommJordan

open _root_.CommJordan

/-- Concrete nontrivial Jordan Peirce reflection witness on the symmetrized $2 \times 2$ real
matrix Jordan algebra `SymAlg (Matrix (Fin 2) (Fin 2) ℝ)` at the rank-$1$ idempotent
$e = \mathrm{sym}(E_{00})$: `peirceReflection` fixes $E_{00} \in J_1(e)$ and
$E_{11} \in J_0(e)$, negates the nonzero off-diagonal element $E_{01} + E_{10} \in J_{1/2}(e)$,
and squares to the identity operator. -/
private theorem peirceReflection_symAlg_matrix_witness :
    let _ : Invertible (2 : Matrix (Fin 2) (Fin 2) ℝ) :=
      have h2 : (2 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • 1 := by
        ext i j; simp [Matrix.ofNat_apply, Matrix.one_apply]
      ⟨(1 / 2 : ℝ) • 1,
        by
          rw [h2]
          ext i j
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp,
        by
          rw [h2]
          ext i j
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp⟩
    let e : (Matrix (Fin 2) (Fin 2) ℝ)ˢʸᵐ := SymAlg.sym !![1, 0; 0, 0]
    let xHalf : (Matrix (Fin 2) (Fin 2) ℝ)ˢʸᵐ := SymAlg.sym !![0, 1; 1, 0]
    let xZero : (Matrix (Fin 2) (Fin 2) ℝ)ˢʸᵐ := SymAlg.sym !![0, 0; 0, 1]
    IsIdempotentElem e ∧
      xHalf ≠ 0 ∧
      xHalf ∈ peirceHalf ℝ e ∧
      xZero ∈ peirceZero ℝ e ∧
      peirceReflection ℝ e e = e ∧
      peirceReflection ℝ e xHalf = -xHalf ∧
      peirceReflection ℝ e xZero = xZero ∧
      peirceReflection ℝ e * peirceReflection ℝ e = 1 := by
  intro _ e xHalf xZero
  have he : IsIdempotentElem e := by
    change e * e = e
    apply SymAlg.unsym_injective
    rw [SymAlg.unsym_mul]
    change ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (!![1, 0; 0, 0] * !![1, 0; 0, 0] + !![1, 0; 0, 0] * !![1, 0; 0, 0]) = !![1, 0; 0, 0]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp; norm_num
  have hxHalf_ne : xHalf ≠ 0 := by
    intro h
    have h01 := congrArg (fun a : (Matrix (Fin 2) (Fin 2) ℝ)ˢʸᵐ ↦ SymAlg.unsym a 0 1) h
    simp [xHalf] at h01
  have hxHalf_mem : xHalf ∈ peirceHalf ℝ e := by
    rw [mem_peirceHalf_iff]
    apply SymAlg.unsym_injective
    rw [SymAlg.unsym_mul, SymAlg.unsym_smul]
    change ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (!![1, 0; 0, 0] * !![0, 1; 1, 0] + !![0, 1; 1, 0] * !![1, 0; 0, 0]) =
      ⅟(2 : ℝ) • !![0, 1; 1, 0]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hxZero_mem : xZero ∈ peirceZero ℝ e := by
    rw [mem_peirceZero_iff]
    apply SymAlg.unsym_injective
    rw [SymAlg.unsym_mul, SymAlg.unsym_zero]
    change ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (!![1, 0; 0, 0] * !![0, 0; 0, 1] + !![0, 0; 0, 1] * !![1, 0; 0, 0]) = 0
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, Fin.sum_univ_two, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have he_mem : e ∈ peirceOne ℝ e := (mem_peirceOne_iff ℝ).mpr he.eq
  refine ⟨he, hxHalf_ne, hxHalf_mem, hxZero_mem,
    peirceReflection_apply_of_mem_peirceOne ℝ he he_mem,
    peirceReflection_apply_of_mem_peirceHalf ℝ he hxHalf_mem,
    peirceReflection_apply_of_mem_peirceZero ℝ he hxZero_mem,
    peirceReflection_mul_self ℝ he⟩

end PaperLib.CommJordan

end Witnesses
