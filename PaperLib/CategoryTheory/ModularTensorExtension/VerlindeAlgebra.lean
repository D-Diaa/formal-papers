module

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.CrossedGroupAlgebra
public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.DijkgraafWitten
public import PaperLib.CategoryTheory.ModularTensorExtension.BosonCondensation
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.ModularTensorExtension.SpecialTriples
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import PaperLib.CategoryTheory.ModularTensorExtension.OrderTwoAlgebra
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Verlinde Frobenius Algebras, Simple-Current Groups, and Equivariant Verlinde Spaces

Develops the algebraic, representation-theoretic, and equivariant theory associated with modular
Verlinde fusion rings (`ModularFusionRing`):

1. **Verlinde commutative Frobenius algebra** (`VerlindeAlgebra M`): the finite-dimensional
   commutative $\mathbb{C}$-algebra on the basis of simple labels with structure constants
   $N_{i, j}^k$, its explicit Verlinde diagonalization `verlindeDiagEquiv M`, rank formula
   $\dim_{\mathbb{C}} \mathrm{Ver}(M) = \lvert I \rvert$, unit-coefficient Frobenius trace
   `verlindeTrace M` satisfying `LinearMap.IsSymmetricFrobeniusFunctional`, functoriality under
   modular fusion ring equivalences (`VerlindeAlgebra.ofEquiv`), braiding reversal
   (`verlindeRevEquiv`), Deligne tensor products (`verlindeDeligneProdEquiv`), pointed
   group-algebra identification (`verlindeEquivMonoidAlgebra`), and nondegenerate crossed
   $G$-algebra embedding (`verlindeCrossedGroupAlgebra`).
2. **Simple-current group and monodromy characters** (`SimpleCurrent M`, `monodromyPhase`,
   `monodromyChar`): the finite abelian group structure on simple currents of a modular fusion ring,
   their permutation action on simple labels, ribbon-balancing characterization of simple-current
   $S$-matrix rows, unit-circle monodromy phases $Q_J(x)$, group characters
   $\mathrm{SimpleCurrent}(M) \to S^1$, and fusion multiplicativity on nonzero channels.
3. **Equivariant Verlinde spaces and orbit-stabilizer decompositions**
   (`equivariantVerlindeSpace`, `orbitStabilizerEquiv`, `orbitEquivOfStabilizerBot`,
   `freeOrbitModuleEquiv`, `directSumEquivOrbitSum`, `orbitSectorEquivStabilizerSum`,
   `equivariantVerlindeEquivTwisted`): orbit-stabilizer linear equivalences for arbitrary group
   actions, canonical trivial-stabilizer specializations, free rank-$1$ $\mathbb{C}[G]$-module
   equivalences on free transitive orbits, orbit decompositions for free invariant subsets of
   product label sets, and the twisted-sector fixed-point isomorphism.
4. **Concrete witnesses**: explicit multiplication, rank-$2$, Frobenius nondegeneracy, and
   simple-current / monodromy verifications on `ModularFusionRing.fibonacci` and
   `ModularFusionRing.semion`.

## Main declarations

- `CategoryTheory.ModularFusionRing.VerlindeAlgebra`, `VerlindeAlgebra.basis`,
  `VerlindeAlgebra.basis_mul_basis`, `verlindeDiagEquiv`, `finrank_verlindeAlgebra`,
  `verlindeTrace`, `verlindeTrace_basis`, `verlindeTrace_basis_mul_basis`,
  `isSymmetricFrobeniusFunctional_verlindeTrace`, `VerlindeAlgebra.ofEquiv`,
  `verlindeRevEquiv`, `verlindeDeligneProdEquiv`, `verlindeEquivMonoidAlgebra`,
  `verlindeCrossedGroupAlgebra`.
- `CategoryTheory.ModularFusionRing.SimpleCurrent`, `SimpleCurrent.act`,
  `SimpleCurrent.instCommGroup`, `SimpleCurrent.instMulAction`, `monodromyPhase`,
  `sMatrix_simpleCurrent_eq`, `monodromyPhase_eq_star_sMatrix_div_qdim`,
  `norm_monodromyPhase`, `monodromyPhase_mul`, `monodromyChar`, `monodromyPhase_fusion`.
- `CategoryTheory.equivariantVerlindeSpace`, `CategoryTheory.orbitStabilizerEquiv`,
  `CategoryTheory.orbitEquivOfStabilizerBot`, `CategoryTheory.freeOrbitModuleEquiv`,
  `CategoryTheory.finrank_freeOrbitModule`, `CategoryTheory.directSumEquivOrbitSum`,
  `CategoryTheory.orbitSectorFreeRankOne`, `CategoryTheory.orbitProjSnd`,
  `CategoryTheory.orbitSectorEquivStabilizerSum`,
  `CategoryTheory.equivariantVerlindeEquivTwisted`.
- `CategoryTheory.ModularFusionRing.finrank_verlindeAlgebra_fibonacci`,
  `CategoryTheory.ModularFusionRing.fibonacci_tau_mul_tau`,
  `CategoryTheory.ModularFusionRing.isSymmetricFrobeniusFunctional_verlindeTrace_fibonacci`,
  `CategoryTheory.ModularFusionRing.finrank_verlindeAlgebra_semion`,
  `CategoryTheory.ModularFusionRing.semion_basis_one_mul_self`,
  `CategoryTheory.ModularFusionRing.semion_isSimpleCurrent_one`,
  `CategoryTheory.ModularFusionRing.monodromyPhase_semion_one_one`.
-/

public section

open scoped TensorProduct BigOperators

namespace CategoryTheory

/-! ### 1. Verlinde Commutative Frobenius Algebra -/

namespace ModularFusionRing

section VerlindeAlgebraCore

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The complex Verlinde algebra of a modular fusion ring `M`, whose elements are formal
`ℂ`-linear combinations of simple labels `i : I` with fusion multiplication `N_{i, j}^k`. -/
@[ext]
structure VerlindeAlgebra (M : ModularFusionRing I) where
  /-- Coordinate function assigning to each simple label `i : I` its complex coefficient. -/
  coeff : I → ℂ

namespace VerlindeAlgebra

variable (M : ModularFusionRing I)

/-- The canonical basis element `b_i` of `VerlindeAlgebra M` supported at a simple label `i`. -/
@[expose] def basis (i : I) : VerlindeAlgebra M := ⟨fun k ↦ if k = i then 1 else 0⟩

variable {M}

/-- Coordinate evaluation of a canonical basis element `VerlindeAlgebra.basis M i`. -/
@[simp, grind =]
lemma basis_coeff (i k : I) : (basis M i).coeff k = if k = i then 1 else 0 := rfl

private noncomputable def diagFn (x : VerlindeAlgebra M) (a : I) : ℂ :=
  ∑ i : I, x.coeff i * (M.sMatrix i a / (M.qdim a : ℂ))

private noncomputable def diagInvFn (y : I → ℂ) : VerlindeAlgebra M :=
  ⟨fun i ↦ (M.globalDim : ℂ)⁻¹ * ∑ a : I, y a * (M.qdim a : ℂ) * star (M.sMatrix i a)⟩

private lemma diagInvFn_diagFn (x : VerlindeAlgebra M) : diagInvFn (diagFn x) = x := by
  ext i
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  calc (M.globalDim : ℂ)⁻¹ * ∑ a : I,
          (∑ j : I, x.coeff j * (M.sMatrix j a / (M.qdim a : ℂ))) *
            (M.qdim a : ℂ) * star (M.sMatrix i a)
      = (M.globalDim : ℂ)⁻¹ *
          ∑ j : I, x.coeff j * ∑ a : I, M.sMatrix j a * star (M.sMatrix i a) := by
        congr 1
        have h1 :
            ∑ a : I, (∑ j : I, x.coeff j * (M.sMatrix j a / (M.qdim a : ℂ))) *
                (M.qdim a : ℂ) * star (M.sMatrix i a) =
              ∑ a : I, ∑ j : I, x.coeff j * (M.sMatrix j a * star (M.sMatrix i a)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hq : (M.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero a)
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hq]
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = (M.globalDim : ℂ)⁻¹ * (x.coeff i * (M.globalDim : ℂ)) := by
        congr 1
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
          fun j _ hji ↦ by rw [M.sMatrix_orthog j i]; simp [hji], M.sMatrix_orthog i i,
          ← globalDim_def]; simp
    _ = x.coeff i := by field_simp [hD]

private lemma diagFn_diagInvFn (y : I → ℂ) : diagFn (diagInvFn (M := M) y) = y := by
  funext b
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hqb : (M.qdim b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero b)
  calc ∑ i : I, ((M.globalDim : ℂ)⁻¹ * ∑ a : I, y a * (M.qdim a : ℂ) * star (M.sMatrix i a)) *
            (M.sMatrix i b / (M.qdim b : ℂ))
      = (M.globalDim : ℂ)⁻¹ * (M.qdim b : ℂ)⁻¹ *
          ∑ a : I, y a * (M.qdim a : ℂ) * ∑ i : I, star (M.sMatrix i a) * M.sMatrix i b := by
        rw [Finset.mul_sum]
        trans ∑ i : I, ∑ a : I, (M.globalDim : ℂ)⁻¹ * (M.qdim b : ℂ)⁻¹ *
            (y a * (M.qdim a : ℂ) * (star (M.sMatrix i a) * M.sMatrix i b))
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    _ = (M.globalDim : ℂ)⁻¹ * (M.qdim b : ℂ)⁻¹ * (y b * (M.qdim b : ℂ) * (M.globalDim : ℂ)) := by
        congr 1
        rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
          fun a _ hab ↦ by rw [M.sMatrix_col_orthog a b]; simp [hab], M.sMatrix_col_orthog b b]
        simp
    _ = y b := by field_simp [hD, hqb]

private lemma diagFn_injective : Function.Injective (diagFn (M := M)) :=
  Function.LeftInverse.injective diagInvFn_diagFn

private lemma diagFn_zero : diagFn (⟨0⟩ : VerlindeAlgebra M) = 0 := by
  funext a; simp [diagFn]

private lemma diagFn_add (x y : VerlindeAlgebra M) :
    diagFn (⟨fun k ↦ x.coeff k + y.coeff k⟩ : VerlindeAlgebra M) = diagFn x + diagFn y := by
  funext a; simp only [diagFn, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma diagFn_smul (c : ℂ) (x : VerlindeAlgebra M) :
    diagFn (⟨fun k ↦ c * x.coeff k⟩ : VerlindeAlgebra M) = fun a ↦ c * diagFn x a := by
  funext a; simp only [diagFn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma diagFn_one : diagFn (basis M M.unit) = 1 := by
  funext a
  have hqa : (M.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero a)
  rw [diagFn, Finset.sum_eq_single M.unit]
  · simp [M.sMatrix_unit_left, div_self hqa]
  · intro i _ hi; simp [hi]
  · intro h; exact (h (Finset.mem_univ M.unit)).elim

private lemma diagFn_mul (x y : VerlindeAlgebra M) :
    diagFn (⟨fun k ↦ ∑ i : I, ∑ j : I, x.coeff i * y.coeff j * (M.fusion i j k : ℂ)⟩ :
      VerlindeAlgebra M) = diagFn x * diagFn y := by
  funext a
  have hqa : (M.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero a)
  simp only [diagFn, Pi.mul_apply]
  calc ∑ k : I, (∑ i : I, ∑ j : I, x.coeff i * y.coeff j * (M.fusion i j k : ℂ)) *
          (M.sMatrix k a / (M.qdim a : ℂ))
      = ∑ i : I, ∑ j : I, x.coeff i * y.coeff j *
          ((∑ k : I, (M.fusion i j k : ℂ) * M.sMatrix k a) / (M.qdim a : ℂ)) := by
        trans ∑ k : I, ∑ i : I, ∑ j : I,
            x.coeff i * y.coeff j * ((M.fusion i j k : ℂ) * M.sMatrix k a / (M.qdim a : ℂ))
        · refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp_rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_div, Finset.mul_sum]
    _ = ∑ i : I, ∑ j : I,
          (x.coeff i * (M.sMatrix i a / (M.qdim a : ℂ))) *
            (y.coeff j * (M.sMatrix j a / (M.qdim a : ℂ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hchar : ∑ k : I, (M.fusion i j k : ℂ) * M.sMatrix k a =
            M.sMatrix i a * M.sMatrix j a / (M.qdim a : ℂ) := by
          rw [eq_div_iff hqa, mul_comm, ← M.verlinde_character_law i j a]
        rw [hchar]; field_simp [hqa]
    _ = (∑ i : I, x.coeff i * (M.sMatrix i a / (M.qdim a : ℂ))) *
          (∑ j : I, y.coeff j * (M.sMatrix j a / (M.qdim a : ℂ))) :=
        (Finset.sum_mul_sum ..).symm

/-- Commutative ring structure on `VerlindeAlgebra M` under fusion multiplication. -/
instance instCommRing : CommRing (VerlindeAlgebra M) where
  zero := ⟨0⟩
  add x y := ⟨fun k ↦ x.coeff k + y.coeff k⟩
  neg x := ⟨fun k ↦ -x.coeff k⟩
  sub x y := ⟨fun k ↦ x.coeff k - y.coeff k⟩
  one := basis M M.unit
  mul x y := ⟨fun k ↦ ∑ i : I, ∑ j : I, x.coeff i * y.coeff j * (M.fusion i j k : ℂ)⟩
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  add_comm _ _ := by ext k; exact add_comm _ _
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext k; exact sub_eq_add_neg _ _
  nsmul n x := ⟨fun k ↦ (n : ℂ) * x.coeff k⟩
  nsmul_zero x := by ext k; change ((0 : ℕ) : ℂ) * x.coeff k = 0; simp
  nsmul_succ n x := by
    ext k; change ((n + 1 : ℕ) : ℂ) * x.coeff k = (n : ℂ) * x.coeff k + x.coeff k
    push_cast; ring
  zsmul z x := ⟨fun k ↦ (z : ℂ) * x.coeff k⟩
  zsmul_zero' x := by ext k; change ((0 : ℤ) : ℂ) * x.coeff k = 0; simp
  zsmul_succ' n x := by
    ext k; change ((n.succ : ℤ) : ℂ) * x.coeff k = (n : ℂ) * x.coeff k + x.coeff k
    push_cast; ring
  zsmul_neg' n x := by
    ext k; change ((Int.negSucc n : ℤ) : ℂ) * x.coeff k = -((n.succ : ℂ) * x.coeff k)
    push_cast; ring
  left_distrib a b c := by exact diagFn_injective <| (diagFn_mul a _).trans <|
    (congrArg (diagFn a * ·) (diagFn_add b c)).trans <| (left_distrib _ _ _).trans <|
    (congrArg₂ (· + ·) (diagFn_mul a b).symm (diagFn_mul a c).symm).trans (diagFn_add _ _).symm
  right_distrib a b c := by exact diagFn_injective <| (diagFn_mul _ c).trans <|
    (congrArg (· * diagFn c) (diagFn_add a b)).trans <| (right_distrib _ _ _).trans <|
    (congrArg₂ (· + ·) (diagFn_mul a c).symm (diagFn_mul b c).symm).trans (diagFn_add _ _).symm
  zero_mul a := by exact diagFn_injective <| (diagFn_mul _ a).trans <|
    (congrArg (· * diagFn a) diagFn_zero).trans <| (zero_mul _).trans diagFn_zero.symm
  mul_zero a := by exact diagFn_injective <| (diagFn_mul a _).trans <|
    (congrArg (diagFn a * ·) diagFn_zero).trans <| (mul_zero _).trans diagFn_zero.symm
  mul_assoc a b c := by exact diagFn_injective <| (diagFn_mul _ c).trans <|
    (congrArg (· * diagFn c) (diagFn_mul a b)).trans <| (mul_assoc _ _ _).trans <|
    (congrArg (diagFn a * ·) (diagFn_mul b c).symm).trans (diagFn_mul a _).symm
  one_mul a := by exact diagFn_injective <| (diagFn_mul _ a).trans <|
    (congrArg (· * diagFn a) diagFn_one).trans (one_mul _)
  mul_one a := by exact diagFn_injective <| (diagFn_mul a _).trans <|
    (congrArg (diagFn a * ·) diagFn_one).trans (mul_one _)
  mul_comm a b := by exact diagFn_injective <| (diagFn_mul a b).trans <|
    (mul_comm _ _).trans (diagFn_mul b a).symm
  npow n x := Nat.rec (basis M M.unit)
    (fun _ acc ↦ ⟨fun k ↦ ∑ i : I, ∑ j : I, acc.coeff i * x.coeff j * (M.fusion i j k : ℂ)⟩) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

/-- Commutative `ℂ`-algebra structure on `VerlindeAlgebra M`. -/
instance instAlgebra : Algebra ℂ (VerlindeAlgebra M) where
  smul c x := ⟨fun k ↦ c * x.coeff k⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨fun k ↦ c * (basis M M.unit).coeff k⟩
      map_one' := by ext k; exact one_mul _
      map_mul' := fun a b ↦ by
        apply diagFn_injective; funext k
        have hL : diagFn (⟨fun j ↦ (a * b) * (basis M M.unit).coeff j⟩ : VerlindeAlgebra M) k =
            a * b := by rw [diagFn_smul, diagFn_one]; simp
        have hR : diagFn ((⟨fun j ↦ a * (basis M M.unit).coeff j⟩ : VerlindeAlgebra M) *
            ⟨fun j ↦ b * (basis M M.unit).coeff j⟩) k = a * b := by
          rw [show diagFn (_ * _) = diagFn _ * diagFn _ from diagFn_mul _ _,
            Pi.mul_apply, diagFn_smul, diagFn_smul, diagFn_one]; simp
        exact hL.trans hR.symm
      map_zero' := by ext k; exact zero_mul _
      map_add' := fun a b ↦ by ext k; exact add_mul a b _ }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    apply diagFn_injective; funext k
    have hL : diagFn (⟨fun j ↦ c * x.coeff j⟩ : VerlindeAlgebra M) k = c * diagFn x k := by
      rw [diagFn_smul]
    have hR : diagFn ((⟨fun j ↦ c * (basis M M.unit).coeff j⟩ : VerlindeAlgebra M) * x) k =
        c * diagFn x k := by
      rw [show diagFn (_ * _) = diagFn _ * diagFn _ from diagFn_mul _ _,
        Pi.mul_apply, diagFn_smul, diagFn_one]; simp
    exact hL.trans hR.symm

@[simp, grind =] lemma zero_coeff (k : I) : (0 : VerlindeAlgebra M).coeff k = 0 := by rfl

@[simp, grind =] lemma add_coeff (x y : VerlindeAlgebra M) (k : I) :
    (x + y).coeff k = x.coeff k + y.coeff k := by rfl

@[simp, grind =] lemma neg_coeff (x : VerlindeAlgebra M) (k : I) :
    (-x).coeff k = -x.coeff k := by rfl

@[simp, grind =] lemma sub_coeff (x y : VerlindeAlgebra M) (k : I) :
    (x - y).coeff k = x.coeff k - y.coeff k := by rfl

@[simp, grind =] lemma smul_coeff (c : ℂ) (x : VerlindeAlgebra M) (k : I) :
    (c • x).coeff k = c * x.coeff k := by rfl

/-- The multiplicative unit of `VerlindeAlgebra M` is the basis element at `M.unit`. -/
theorem one_eq_basis_unit : (1 : VerlindeAlgebra M) = basis M M.unit := by rfl

/-- Coordinate formula for the multiplicative identity of `VerlindeAlgebra M`. -/
@[simp, grind =]
lemma one_coeff (k : I) : (1 : VerlindeAlgebra M).coeff k = if k = M.unit then 1 else 0 := by rfl

/-- Coordinate formula for fusion multiplication in `VerlindeAlgebra M`. -/
lemma mul_coeff (x y : VerlindeAlgebra M) (k : I) :
    (x * y).coeff k = ∑ i : I, ∑ j : I, x.coeff i * y.coeff j * (M.fusion i j k : ℂ) := by rfl

/-- Coordinate evaluation commutes with finite sums in `VerlindeAlgebra M`. -/
@[simp]
lemma sum_coeff {α : Type*} (s : Finset α) (f : α → VerlindeAlgebra M) (k : I) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every element of `VerlindeAlgebra M` expands uniquely in the canonical label basis. -/
theorem eq_sum_coeff_smul_basis (x : VerlindeAlgebra M) :
    x = ∑ i : I, x.coeff i • basis M i := by
  ext k
  rw [sum_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun _ _ h ↦ by simp [Ne.symm h]]
  simp

/-- Fusion multiplication law on canonical basis elements:
`b_i * b_j = ∑ k, N_{i, j}^k • b_k`. -/
theorem basis_mul_basis (i j : I) :
    basis M i * basis M j = ∑ k : I, (M.fusion i j k : ℂ) • basis M k := by
  ext l
  rw [mul_coeff, sum_coeff,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ h ↦ by simp [h],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun _ _ h ↦ by simp [h],
    Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun _ _ h ↦ by simp [Ne.symm h]]
  simp

end VerlindeAlgebra

end VerlindeAlgebraCore

/-! ### Verlinde Diagonalization, Rank, and Frobenius Trace -/

section VerlindeDiagAndTrace

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- **Verlinde diagonalization**: explicit `ℂ`-algebra isomorphism
`VerlindeAlgebra M ≃ₐ[ℂ] (I → ℂ)` sending `b_i` to the normalized $S$-matrix character
`a ↦ S_{i, a} / d_a`, with explicit inverse built from row Hermitian orthogonality of `S`. -/
noncomputable def verlindeDiagEquiv : VerlindeAlgebra M ≃ₐ[ℂ] (I → ℂ) where
  toFun := VerlindeAlgebra.diagFn
  invFun := VerlindeAlgebra.diagInvFn
  left_inv := VerlindeAlgebra.diagInvFn_diagFn
  right_inv := VerlindeAlgebra.diagFn_diagInvFn
  map_mul' := VerlindeAlgebra.diagFn_mul
  map_add' := VerlindeAlgebra.diagFn_add
  commutes' c := by
    funext a
    change VerlindeAlgebra.diagFn (⟨fun k ↦ c * (VerlindeAlgebra.basis M M.unit).coeff k⟩ :
      VerlindeAlgebra M) a = c
    rw [VerlindeAlgebra.diagFn_smul, VerlindeAlgebra.diagFn_one]; simp

/-- Pointwise evaluation formula for `verlindeDiagEquiv`. -/
lemma verlindeDiagEquiv_apply (x : VerlindeAlgebra M) (a : I) :
    verlindeDiagEquiv M x a = ∑ i : I, x.coeff i * (M.sMatrix i a / (M.qdim a : ℂ)) := by rfl

/-- Verlinde diagonalization maps each canonical basis element `b_i` to `a ↦ S_{i, a} / d_a`. -/
@[simp]
theorem verlindeDiagEquiv_basis (i a : I) :
    verlindeDiagEquiv M (VerlindeAlgebra.basis M i) a = M.sMatrix i a / (M.qdim a : ℂ) := by
  rw [verlindeDiagEquiv_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ h ↦ by simp [h]]
  simp

/-- Coordinate evaluation of the inverse Verlinde diagonalization map. -/
lemma verlindeDiagEquiv_symm_coeff (y : I → ℂ) (i : I) :
    ((verlindeDiagEquiv M).symm y).coeff i =
      (M.globalDim : ℂ)⁻¹ * ∑ a : I, y a * (M.qdim a : ℂ) * star (M.sMatrix i a) := by rfl

/-- `VerlindeAlgebra M` is finite-dimensional over `ℂ`. -/
instance VerlindeAlgebra.instFiniteDimensional : FiniteDimensional ℂ (VerlindeAlgebra M) :=
  Module.Finite.equiv (verlindeDiagEquiv M).toLinearEquiv.symm

/-- The complex dimension of `VerlindeAlgebra M` equals the number of simple labels `|I|`. -/
@[simp]
theorem finrank_verlindeAlgebra : Module.finrank ℂ (VerlindeAlgebra M) = Fintype.card I := by
  rw [(verlindeDiagEquiv M).toLinearEquiv.finrank_eq, Module.finrank_pi]

/-- The canonical Verlinde Frobenius trace `τ(x) = x.coeff M.unit : VerlindeAlgebra M →ₗ[ℂ] ℂ`. -/
def verlindeTrace : VerlindeAlgebra M →ₗ[ℂ] ℂ where
  toFun x := x.coeff M.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `verlindeTrace`. -/
lemma verlindeTrace_apply (x : VerlindeAlgebra M) : verlindeTrace M x = x.coeff M.unit := by rfl

/-- On canonical basis elements, `verlindeTrace` is the Kronecker delta at `M.unit`. -/
@[simp]
theorem verlindeTrace_basis (i : I) :
    verlindeTrace M (VerlindeAlgebra.basis M i) = if i = M.unit then 1 else 0 := by
  simp [verlindeTrace_apply, eq_comm]

/-- `verlindeTrace` evaluates to `1` on the multiplicative unit. -/
@[simp]
theorem verlindeTrace_one : verlindeTrace M 1 = 1 := by
  rw [VerlindeAlgebra.one_eq_basis_unit, verlindeTrace_basis]; simp

/-- Frobenius pairing of canonical basis elements: `τ(b_i * b_j) = δ_{j, i*}`. -/
theorem verlindeTrace_basis_mul_basis (i j : I) :
    verlindeTrace M (VerlindeAlgebra.basis M i * VerlindeAlgebra.basis M j) =
      if j = M.dual i then 1 else 0 := by
  rw [verlindeTrace_apply, VerlindeAlgebra.mul_coeff,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ h ↦ by simp [h],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun _ _ h ↦ by simp [h]]
  simp [M.fusion_dual i j]

/-- Pairing any element `x` against the dual basis element `b_{i*}` recovers `x.coeff i`. -/
theorem verlindeTrace_mul_basis_dual (x : VerlindeAlgebra M) (i : I) :
    verlindeTrace M (x * VerlindeAlgebra.basis M (M.dual i)) = x.coeff i := by
  rw [verlindeTrace_apply, VerlindeAlgebra.mul_coeff]
  have hdual_eq (a : I) : M.dual i = M.dual a ↔ a = i :=
    ⟨fun h ↦ by simpa [M.dual_dual] using congrArg M.dual h.symm, fun h ↦ by rw [h]⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem (M.dual i) (Finset.mem_univ _) fun _ _ h ↦ by simp [h]]
    simp [M.fusion_dual i (M.dual i)]
  · intro a _ hai
    rw [Finset.sum_eq_single_of_mem (M.dual i) (Finset.mem_univ _) fun _ _ h ↦ by simp [h]]
    simp [M.fusion_dual a (M.dual i), hdual_eq a, hai]

/-- The Verlinde trace `verlindeTrace M` is a Frobenius functional on `VerlindeAlgebra M`. -/
theorem isFrobeniusFunctional_verlindeTrace :
    (verlindeTrace M).IsFrobeniusFunctional := by
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · ext i; rw [← verlindeTrace_mul_basis_dual M a i, ha, VerlindeAlgebra.zero_coeff]
  · ext i; rw [← verlindeTrace_mul_basis_dual M b i, mul_comm, hb, VerlindeAlgebra.zero_coeff]

/-- The Verlinde trace `verlindeTrace M` is a symmetric Frobenius functional on
`VerlindeAlgebra M`. -/
theorem isSymmetricFrobeniusFunctional_verlindeTrace :
    (verlindeTrace M).IsSymmetricFrobeniusFunctional :=
  ⟨isFrobeniusFunctional_verlindeTrace M, fun a b ↦ by rw [mul_comm]⟩

end VerlindeDiagAndTrace

/-! ### Functoriality, Reversal, Deligne Product, and Frobenius Bridges -/

section FunctorialityAndBridges

variable {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I]
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

/-- Functoriality of `VerlindeAlgebra`: an equivalence `e : M₁.Equiv M₂` induces a `ℂ`-algebra
isomorphism `VerlindeAlgebra M₁ ≃ₐ[ℂ] VerlindeAlgebra M₂`. -/
def VerlindeAlgebra.ofEquiv {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    (e : M₁.Equiv M₂) : VerlindeAlgebra M₁ ≃ₐ[ℂ] VerlindeAlgebra M₂ where
  toFun x := ⟨fun j ↦ x.coeff (e.toEquiv.symm j)⟩
  invFun y := ⟨fun i ↦ y.coeff (e.toEquiv i)⟩
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_mul' x y := by
    ext k
    simp only [VerlindeAlgebra.mul_coeff]
    refine Fintype.sum_equiv e.toEquiv _ _ fun i₁ ↦ Fintype.sum_equiv e.toEquiv _ _ fun i₂ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    have hk := e.map_fusion i₁ i₂ (e.toEquiv.symm k)
    rw [Equiv.apply_symm_apply] at hk
    rw [hk]
  map_add' _ _ := rfl
  commutes' c := by
    ext j
    change c * (if e.toEquiv.symm j = M₁.unit then 1 else 0) =
      c * (if j = M₂.unit then 1 else 0)
    simp only [Equiv.symm_apply_eq, e.map_unit]

/-- `VerlindeAlgebra.ofEquiv e` sends `basis M₁ i` to `basis M₂ (e.toEquiv i)`. -/
@[simp]
theorem VerlindeAlgebra.ofEquiv_basis {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    (e : M₁.Equiv M₂) (i : I₁) :
    VerlindeAlgebra.ofEquiv e (VerlindeAlgebra.basis M₁ i) =
      VerlindeAlgebra.basis M₂ (e.toEquiv i) := by
  ext j
  change (if e.toEquiv.symm j = i then (1 : ℂ) else 0) = if j = e.toEquiv i then 1 else 0
  simp only [Equiv.symm_apply_eq]

/-- `VerlindeAlgebra.ofEquiv e` preserves the Verlinde Frobenius trace. -/
@[simp]
theorem verlindeTrace_ofEquiv {M₁ : ModularFusionRing I₁} {M₂ : ModularFusionRing I₂}
    (e : M₁.Equiv M₂) (x : VerlindeAlgebra M₁) :
    verlindeTrace M₂ (VerlindeAlgebra.ofEquiv e x) = verlindeTrace M₁ x := by
  change x.coeff (e.toEquiv.symm M₂.unit) = x.coeff M₁.unit
  rw [← e.map_unit, Equiv.symm_apply_apply]

/-- Braiding reversal leaves the Verlinde algebra canonically isomorphic to `VerlindeAlgebra M`. -/
def verlindeRevEquiv (M : ModularFusionRing I) :
    VerlindeAlgebra M.rev ≃ₐ[ℂ] VerlindeAlgebra M where
  toFun x := ⟨x.coeff⟩
  invFun y := ⟨y.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `verlindeRevEquiv M` maps `basis M.rev i` to `basis M i`. -/
@[simp]
theorem verlindeRevEquiv_basis (M : ModularFusionRing I) (i : I) :
    verlindeRevEquiv M (VerlindeAlgebra.basis M.rev i) = VerlindeAlgebra.basis M i := by rfl

/-- `verlindeRevEquiv M` preserves the Verlinde Frobenius trace. -/
@[simp]
theorem verlindeTrace_verlindeRevEquiv (M : ModularFusionRing I) (x : VerlindeAlgebra M.rev) :
    verlindeTrace M (verlindeRevEquiv M x) = verlindeTrace M.rev x := by rfl

private lemma diag_deligneProd_mk (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)
    (x : VerlindeAlgebra M₁) (y : VerlindeAlgebra M₂) (a : I₁ × I₂) :
    verlindeDiagEquiv (M₁.deligneProd M₂) ⟨fun p ↦ x.coeff p.1 * y.coeff p.2⟩ a =
      verlindeDiagEquiv M₁ x a.1 * verlindeDiagEquiv M₂ y a.2 := by
  rw [verlindeDiagEquiv_apply, verlindeDiagEquiv_apply, verlindeDiagEquiv_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [deligneProd_sMatrix, deligneProd_qdim, Complex.ofReal_mul]; ring

private def deligneInl (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂) :
    VerlindeAlgebra M₁ →ₐ[ℂ] VerlindeAlgebra (M₁.deligneProd M₂) where
  toFun x := ⟨fun p ↦ x.coeff p.1 * (1 : VerlindeAlgebra M₂).coeff p.2⟩
  map_one' := (verlindeDiagEquiv _).injective <| funext fun _ ↦ by
    rw [diag_deligneProd_mk, map_one, map_one, map_one]; simp
  map_mul' _ _ := (verlindeDiagEquiv _).injective <| funext fun _ ↦ by
    rw [map_mul, Pi.mul_apply, diag_deligneProd_mk, diag_deligneProd_mk, diag_deligneProd_mk,
      map_mul, map_one, Pi.mul_apply, Pi.one_apply, mul_one, mul_one, mul_one]
  map_zero' := by ext p; simp
  map_add' _ _ := by ext p; simp only [VerlindeAlgebra.add_coeff]; ring
  commutes' _ := (verlindeDiagEquiv _).injective <| funext fun _ ↦ by
    rw [diag_deligneProd_mk, AlgEquiv.commutes, AlgEquiv.commutes, map_one, Pi.one_apply, mul_one]
    rfl

private def deligneInr (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂) :
    VerlindeAlgebra M₂ →ₐ[ℂ] VerlindeAlgebra (M₁.deligneProd M₂) where
  toFun y := ⟨fun p ↦ (1 : VerlindeAlgebra M₁).coeff p.1 * y.coeff p.2⟩
  map_one' := (verlindeDiagEquiv _).injective <| funext fun _ ↦ by
    rw [diag_deligneProd_mk, map_one, map_one, map_one]; simp
  map_mul' _ _ := (verlindeDiagEquiv _).injective <| funext fun _ ↦ by
    rw [map_mul, Pi.mul_apply, diag_deligneProd_mk, diag_deligneProd_mk, diag_deligneProd_mk,
      map_mul, map_one, Pi.mul_apply, Pi.one_apply, one_mul, one_mul, one_mul]
  map_zero' := by ext p; simp
  map_add' _ _ := by ext p; simp only [VerlindeAlgebra.add_coeff]; ring
  commutes' _ := (verlindeDiagEquiv _).injective <| funext fun _ ↦ by
    rw [diag_deligneProd_mk, AlgEquiv.commutes, AlgEquiv.commutes, map_one, Pi.one_apply, one_mul]
    rfl

private lemma deligneInl_mul_deligneInr (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)
    (x : VerlindeAlgebra M₁) (y : VerlindeAlgebra M₂) :
    deligneInl M₁ M₂ x * deligneInr M₁ M₂ y = ⟨fun p ↦ x.coeff p.1 * y.coeff p.2⟩ := by
  apply (verlindeDiagEquiv (M₁.deligneProd M₂)).injective; funext a
  rw [map_mul, Pi.mul_apply]
  change verlindeDiagEquiv (M₁.deligneProd M₂)
        ⟨fun p ↦ x.coeff p.1 * (1 : VerlindeAlgebra M₂).coeff p.2⟩ a *
      verlindeDiagEquiv (M₁.deligneProd M₂)
        ⟨fun p ↦ (1 : VerlindeAlgebra M₁).coeff p.1 * y.coeff p.2⟩ a = _
  rw [diag_deligneProd_mk, diag_deligneProd_mk, diag_deligneProd_mk, map_one, map_one,
    Pi.one_apply, Pi.one_apply, mul_one, one_mul]

/-- **Deligne tensor product equivalence**: the Verlinde algebra of `M₁.deligneProd M₂` is
canonically isomorphic as a `ℂ`-algebra to `VerlindeAlgebra M₁ ⊗[ℂ] VerlindeAlgebra M₂`. -/
noncomputable def verlindeDeligneProdEquiv (M₁ : ModularFusionRing I₁)
    (M₂ : ModularFusionRing I₂) :
    VerlindeAlgebra (M₁.deligneProd M₂) ≃ₐ[ℂ] VerlindeAlgebra M₁ ⊗[ℂ] VerlindeAlgebra M₂ :=
  let liftHom : VerlindeAlgebra M₁ ⊗[ℂ] VerlindeAlgebra M₂ →ₐ[ℂ]
      VerlindeAlgebra (M₁.deligneProd M₂) :=
    Algebra.TensorProduct.lift (deligneInl M₁ M₂) (deligneInr M₁ M₂) fun _ _ ↦ Commute.all _ _
  let toTensor : VerlindeAlgebra (M₁.deligneProd M₂) →ₗ[ℂ]
      VerlindeAlgebra M₁ ⊗[ℂ] VerlindeAlgebra M₂ :=
    { toFun := fun z ↦ ∑ p : I₁ × I₂,
        z.coeff p • (VerlindeAlgebra.basis M₁ p.1 ⊗ₜ[ℂ] VerlindeAlgebra.basis M₂ p.2)
      map_add' := fun _ _ ↦ by
        simp only [VerlindeAlgebra.add_coeff, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [VerlindeAlgebra.smul_coeff, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let revEquiv : VerlindeAlgebra M₁ ⊗[ℂ] VerlindeAlgebra M₂ ≃ₐ[ℂ]
      VerlindeAlgebra (M₁.deligneProd M₂) :=
    { liftHom with
      invFun := toTensor
      left_inv := fun t ↦ by
        have hcomp : toTensor.comp liftHom.toLinearMap = LinearMap.id := by
          apply TensorProduct.ext
          refine LinearMap.ext₂ fun x y ↦ ?_
          change ∑ p : I₁ × I₂, (deligneInl M₁ M₂ x * deligneInr M₁ M₂ y).coeff p •
              (VerlindeAlgebra.basis M₁ p.1 ⊗ₜ[ℂ] VerlindeAlgebra.basis M₂ p.2) = x ⊗ₜ[ℂ] y
          rw [deligneInl_mul_deligneInr, Fintype.sum_prod_type]
          calc ∑ i₁ : I₁, ∑ i₂ : I₂, (x.coeff i₁ * y.coeff i₂) •
                  (VerlindeAlgebra.basis M₁ i₁ ⊗ₜ[ℂ] VerlindeAlgebra.basis M₂ i₂)
              = ∑ i₁ : I₁, (x.coeff i₁ • VerlindeAlgebra.basis M₁ i₁) ⊗ₜ[ℂ]
                  (∑ i₂ : I₂, y.coeff i₂ • VerlindeAlgebra.basis M₂ i₂) := by
                refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
                rw [TensorProduct.tmul_sum]
                refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
                rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
            _ = (∑ i₁ : I₁, x.coeff i₁ • VerlindeAlgebra.basis M₁ i₁) ⊗ₜ[ℂ] y := by
                rw [← VerlindeAlgebra.eq_sum_coeff_smul_basis y, TensorProduct.sum_tmul]
            _ = x ⊗ₜ[ℂ] y := by rw [← VerlindeAlgebra.eq_sum_coeff_smul_basis x]
        exact LinearMap.congr_fun hcomp t
      right_inv := fun z ↦ by
        ext q
        change (liftHom (∑ p : I₁ × I₂, z.coeff p •
          (VerlindeAlgebra.basis M₁ p.1 ⊗ₜ[ℂ] VerlindeAlgebra.basis M₂ p.2))).coeff q = z.coeff q
        rw [map_sum, VerlindeAlgebra.sum_coeff, Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
        · rw [map_smul, VerlindeAlgebra.smul_coeff]
          change z.coeff q * (deligneInl M₁ M₂ (VerlindeAlgebra.basis M₁ q.1) *
            deligneInr M₁ M₂ (VerlindeAlgebra.basis M₂ q.2)).coeff q = z.coeff q
          rw [deligneInl_mul_deligneInr]; simp
        · intro p _ hpq
          rw [map_smul, VerlindeAlgebra.smul_coeff]
          change z.coeff p * (deligneInl M₁ M₂ (VerlindeAlgebra.basis M₁ p.1) *
            deligneInr M₁ M₂ (VerlindeAlgebra.basis M₂ p.2)).coeff q = 0
          rw [deligneInl_mul_deligneInr]; dsimp only
          rw [VerlindeAlgebra.basis_coeff, VerlindeAlgebra.basis_coeff]
          by_cases h1 : q.1 = p.1
          · have h2 : q.2 ≠ p.2 := fun h2 ↦ hpq (Prod.ext h1.symm h2.symm)
            simp [h1, h2]
          · simp [h1] }
  revEquiv.symm

/-- `verlindeDeligneProdEquiv` maps `basis (M₁.deligneProd M₂) (i, j)` to
`basis M₁ i ⊗ₜ basis M₂ j`. -/
@[simp]
theorem verlindeDeligneProdEquiv_basis (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)
    (i : I₁) (j : I₂) :
    verlindeDeligneProdEquiv M₁ M₂ (VerlindeAlgebra.basis (M₁.deligneProd M₂) (i, j)) =
      VerlindeAlgebra.basis M₁ i ⊗ₜ[ℂ] VerlindeAlgebra.basis M₂ j := by
  change ∑ p : I₁ × I₂, (VerlindeAlgebra.basis (M₁.deligneProd M₂) (i, j)).coeff p •
      (VerlindeAlgebra.basis M₁ p.1 ⊗ₜ[ℂ] VerlindeAlgebra.basis M₂ p.2) = _
  rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_univ _) fun _ _ h ↦ by simp [h]]; simp

/-- Inverse evaluation of `verlindeDeligneProdEquiv` on pure tensors gives the coordinate product.
-/
lemma verlindeDeligneProdEquiv_symm_tmul_coeff (M₁ : ModularFusionRing I₁)
    (M₂ : ModularFusionRing I₂) (x : VerlindeAlgebra M₁) (y : VerlindeAlgebra M₂)
    (p : I₁ × I₂) :
    ((verlindeDeligneProdEquiv M₁ M₂).symm (x ⊗ₜ[ℂ] y)).coeff p = x.coeff p.1 * y.coeff p.2 := by
  change (deligneInl M₁ M₂ x * deligneInr M₁ M₂ y).coeff p = _
  rw [deligneInl_mul_deligneInr]

/-- `verlindeDeligneProdEquiv` intertwines the Deligne-product Verlinde trace with the product of
factor traces on pure tensors. -/
theorem verlindeTrace_verlindeDeligneProdEquiv_symm_tmul (M₁ : ModularFusionRing I₁)
    (M₂ : ModularFusionRing I₂) (x : VerlindeAlgebra M₁) (y : VerlindeAlgebra M₂) :
    verlindeTrace (M₁.deligneProd M₂) ((verlindeDeligneProdEquiv M₁ M₂).symm (x ⊗ₜ[ℂ] y)) =
      verlindeTrace M₁ x * verlindeTrace M₂ y :=
  verlindeDeligneProdEquiv_symm_tmul_coeff M₁ M₂ x y (M₁.unit, M₂.unit)

/-- For any pointed modular fusion ring `M` on an additive group `G` (`M.unit = 0` and
`M.fusion a b c = δ_{a + b, c}`), `VerlindeAlgebra M` is canonically isomorphic as a `ℂ`-algebra
to the group algebra `MonoidAlgebra ℂ (Multiplicative G)`. -/
noncomputable def verlindeEquivMonoidAlgebra {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (M : ModularFusionRing G) (hunit : M.unit = 0)
    (hfusion : ∀ a b c : G, M.fusion a b c = if a + b = c then 1 else 0) :
    VerlindeAlgebra M ≃ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative G) :=
  let basisHom : Multiplicative G →* VerlindeAlgebra M :=
    { toFun := fun m ↦ VerlindeAlgebra.basis M m.toAdd
      map_one' := by rw [toAdd_one, ← hunit, VerlindeAlgebra.one_eq_basis_unit]
      map_mul' := fun a b ↦ by
        rw [VerlindeAlgebra.basis_mul_basis,
          Finset.sum_eq_single_of_mem (a.toAdd + b.toAdd) (Finset.mem_univ _)
            fun _ _ hk ↦ by rw [hfusion]; simp [Ne.symm hk]]
        rw [hfusion]; simp [toAdd_mul] }
  let liftHom : MonoidAlgebra ℂ (Multiplicative G) →ₐ[ℂ] VerlindeAlgebra M :=
    MonoidAlgebra.lift ℂ (VerlindeAlgebra M) (Multiplicative G) basisHom
  let invLin : VerlindeAlgebra M → MonoidAlgebra ℂ (Multiplicative G) :=
    fun x ↦ ∑ g : G, MonoidAlgebra.single (Multiplicative.ofAdd g) (x.coeff g)
  let revEquiv : MonoidAlgebra ℂ (Multiplicative G) ≃ₐ[ℂ] VerlindeAlgebra M :=
    { liftHom with
      invFun := invLin
      left_inv := fun y ↦ by
        change invLin (liftHom y) = y
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp [invLin]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [map_add]; dsimp only [invLin]
          simp only [VerlindeAlgebra.add_coeff, MonoidAlgebra.single_add, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) hy₁ hy₂
        | single m c =>
          have hlift : liftHom (MonoidAlgebra.single m c) =
              c • VerlindeAlgebra.basis M m.toAdd := by
            simp [liftHom, basisHom, MonoidAlgebra.lift_single, Algebra.smul_def]
          rw [hlift]; dsimp only [invLin]
          rw [Finset.sum_eq_single_of_mem m.toAdd (Finset.mem_univ _) fun _ _ h ↦ by simp [h]]
          simp
      right_inv := fun x ↦ by
        change liftHom (invLin x) = x
        dsimp only [invLin]; rw [map_sum]
        conv_rhs => rw [VerlindeAlgebra.eq_sum_coeff_smul_basis x]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp [liftHom, basisHom, MonoidAlgebra.lift_single, Algebra.smul_def] }
  revEquiv.symm

/-- Under `verlindeEquivMonoidAlgebra`, `PaperLib.MonoidAlgebra.identityTrace` agrees with
`verlindeTrace M`. -/
theorem identityTrace_verlindeEquivMonoidAlgebra {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (M : ModularFusionRing G) (hunit : M.unit = 0)
    (hfusion : ∀ a b c : G, M.fusion a b c = if a + b = c then 1 else 0)
    (x : VerlindeAlgebra M) :
    PaperLib.MonoidAlgebra.identityTrace ℂ (Multiplicative G)
        (verlindeEquivMonoidAlgebra M hunit hfusion x) =
      verlindeTrace M x := by
  change PaperLib.MonoidAlgebra.identityTrace ℂ (Multiplicative G)
      (∑ g : G, MonoidAlgebra.single (Multiplicative.ofAdd g) (x.coeff g)) = x.coeff M.unit
  rw [map_sum, Finset.sum_eq_single_of_mem (0 : G) (Finset.mem_univ 0)]
  · rw [ofAdd_zero,
      PaperLib.MonoidAlgebra.identityTrace_single_of_eq_one (R := ℂ) (G := Multiplicative G) rfl,
      hunit]
  · intro g _ hg
    have hne : Multiplicative.ofAdd g ≠ (1 : Multiplicative G) := fun h ↦
      hg (by simpa using congrArg Multiplicative.toAdd h)
    exact PaperLib.MonoidAlgebra.identityTrace_single_of_ne_one (R := ℂ) (G := Multiplicative G) hne
      (x.coeff g)

/-- Neutral-sector `PaperLib.CrossedGroupAlgebra` structure on `VerlindeAlgebra M` for any group
`G`, concentrated in degree `1` with trivial `G`-action and Frobenius pairing `(x, y) ↦ τ(x y)`. -/
def verlindeCrossedGroupAlgebra (M : ModularFusionRing I) (G : Type*) [Group G] [DecidableEq G] :
    PaperLib.CrossedGroupAlgebra G ℂ (VerlindeAlgebra M) where
  grade g := if g = 1 then ⊤ else ⊥
  eta := (LinearMap.mul ℂ (VerlindeAlgebra M)).compr₂ (verlindeTrace M)
  act := 1
  one_mem' := by simp
  mul_mem' {α β _ _} hx hy := by by_cases hα : α = 1 <;> by_cases hβ : β = 1 <;> simp_all
  eta_ortho' {α β _ _} hx hy hne := by by_cases hα : α = 1 <;> by_cases hβ : β = 1 <;> simp_all
  eta_symm' _ _ := by simp [mul_comm]
  eta_mul_assoc' _ _ _ := by simp [mul_assoc]
  act_mem' α _ {_} hx := by by_cases hα : α = 1 <;> simp_all
  eta_act' _ _ _ := rfl
  act_self' _ _ := by simp
  twisted_comm' _ _ _ _ := by simp [mul_comm]

/-- The neutral-sector `PaperLib.CrossedGroupAlgebra` on `VerlindeAlgebra M` is nondegenerate. -/
theorem verlindeCrossedGroupAlgebra_isNondegenerate (M : ModularFusionRing I) (G : Type*)
    [Group G] [DecidableEq G] :
    (verlindeCrossedGroupAlgebra M G).IsNondegenerate := by
  rw [PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_isSymmetricFrobeniusFunctional]
  have htr : (verlindeCrossedGroupAlgebra M G).trace = verlindeTrace M := by
    ext x; simp [verlindeCrossedGroupAlgebra]
  rw [htr]
  exact isSymmetricFrobeniusFunctional_verlindeTrace M

end FunctorialityAndBridges

/-! ### 2. Simple-Current Group and Monodromy Characters -/

section SimpleCurrentGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The type of simple currents of a modular fusion ring `M`. -/
abbrev SimpleCurrent (M : ModularFusionRing I) := {b : I // M.IsSimpleCurrent b}

namespace SimpleCurrent

variable {M : ModularFusionRing I}

/-- The fusion translation action `x ↦ J ⋆ x` of a simple current `J` on simple labels `I`. -/
noncomputable def act (J : SimpleCurrent M) (x : I) : I := Classical.choose (J.2.2 x)

/-- Fusion with a simple current `J` is a Kronecker delta at `J.act x`. -/
theorem fusion_simpleCurrent_eq (J : SimpleCurrent M) (x z : I) :
    M.fusion J.1 x z = if z = J.act x then 1 else 0 :=
  (Classical.choose_spec (J.2.2 x)).1 z

/-- Any nonzero fusion output of `J ⊗ x` equals `J.act x`. -/
theorem act_eq_of_fusion_ne_zero (J : SimpleCurrent M) {x y : I}
    (h : M.fusion J.1 x y ≠ 0) : J.act x = y := by
  rw [J.fusion_simpleCurrent_eq x y] at h; by_contra hne; simp [Ne.symm hne] at h

/-- Acting by a simple current preserves quantum dimensions. -/
@[simp]
theorem qdim_act (J : SimpleCurrent M) (x : I) : M.qdim (J.act x) = M.qdim x := by
  have hmul := M.qdim_mul J.1 x
  rw [J.2.1, one_mul, Finset.sum_eq_single_of_mem (J.act x) (Finset.mem_univ _)
    fun m _ hm ↦ by rw [J.fusion_simpleCurrent_eq x m]; simp [hm]] at hmul
  rw [J.fusion_simpleCurrent_eq x (J.act x)] at hmul; simpa using hmul.symm

/-- Acting by a simple current `J` on the tensor unit yields `J.1`. -/
@[simp]
theorem act_unit (J : SimpleCurrent M) : J.act M.unit = J.1 :=
  J.act_eq_of_fusion_ne_zero (by rw [M.fusion_comm, M.fusion_unit_left]; simp)

private lemma fusion_act_eq (J₁ J₂ : SimpleCurrent M) (x z : I) :
    M.fusion (J₁.act J₂.1) x z = if z = J₁.act (J₂.act x) then 1 else 0 := by
  have hassoc := M.fusion_assoc J₁.1 J₂.1 x z
  rw [Finset.sum_eq_single_of_mem (J₁.act J₂.1) (Finset.mem_univ _)
    fun m _ hm ↦ by rw [J₁.fusion_simpleCurrent_eq J₂.1 m]; simp [hm]] at hassoc
  rw [J₁.fusion_simpleCurrent_eq J₂.1 (J₁.act J₂.1), ite_eq_left rfl, one_mul] at hassoc
  rw [hassoc, Finset.sum_eq_single_of_mem (J₂.act x) (Finset.mem_univ _)
    fun m _ hm ↦ by rw [J₂.fusion_simpleCurrent_eq x m]; simp [hm],
    J₂.fusion_simpleCurrent_eq x (J₂.act x), ite_eq_left rfl, mul_one,
    J₁.fusion_simpleCurrent_eq (J₂.act x) z]

/-- Simple currents are closed under fusion translation: `J₁.act J₂.1` is a simple current. -/
theorem isSimpleCurrent_act (J₁ J₂ : SimpleCurrent M) : M.IsSimpleCurrent (J₁.act J₂.1) := by
  refine ⟨by rw [J₁.qdim_act, J₂.2.1], fun x ↦ ⟨J₁.act (J₂.act x), fusion_act_eq J₁ J₂ x, ?_⟩⟩
  intro y hy; have h := hy y; rw [fusion_act_eq J₁ J₂ x y] at h; by_contra hne; simp [hne] at h

/-- Simple currents are closed under duality: `M.dual J.1` is a simple current. -/
theorem isSimpleCurrent_dual (J : SimpleCurrent M) : M.IsSimpleCurrent (M.dual J.1) := by
  refine ⟨by rw [M.qdim_dual, J.2.1], fun x ↦ ?_⟩
  have hcard : (Finset.univ.filter fun z : I ↦ J.act z = x).card = 1 := by
    have hmul := M.qdim_mul (M.dual J.1) x
    rw [M.qdim_dual, J.2.1, one_mul] at hmul
    have hsum :
        ∑ z : I, (M.fusion (M.dual J.1) x z : ℝ) * M.qdim z =
          ((Finset.univ.filter fun z : I ↦ J.act z = x).card : ℝ) * M.qdim x := by
      calc ∑ z : I, (M.fusion (M.dual J.1) x z : ℝ) * M.qdim z
          = ∑ z : I, if J.act z = x then M.qdim x else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [← M.fusion_dual_adj J.1 z x, J.fusion_simpleCurrent_eq z x]
            by_cases hz : J.act z = x
            · have hq : M.qdim z = M.qdim x := by rw [← J.qdim_act z, hz]
              rw [ite_eq_left hz.symm, Nat.cast_one, one_mul, hq, ite_eq_left hz]
            · rw [ite_eq_right (Ne.symm hz), Nat.cast_zero, zero_mul, ite_eq_right hz]
        _ = ∑ _z ∈ Finset.univ.filter (fun z : I ↦ J.act z = x), M.qdim x := by
            rw [Finset.sum_filter]
        _ = ((Finset.univ.filter fun z : I ↦ J.act z = x).card : ℝ) * M.qdim x := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at hmul
    have hcardR : ((Finset.univ.filter fun z : I ↦ J.act z = x).card : ℝ) = 1 :=
      mul_right_cancel₀ (M.qdim_ne_zero x) (by linarith)
    exact_mod_cast hcardR
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hmem (z : I) : J.act z = x ↔ z = y := by
    simpa [Finset.mem_filter, Finset.mem_singleton] using Finset.ext_iff.mp hy z
  have hfus (z : I) : M.fusion (M.dual J.1) x z = if z = y then 1 else 0 := by
    rw [← M.fusion_dual_adj J.1 z x, J.fusion_simpleCurrent_eq z x]
    by_cases hz : z = y
    · rw [ite_eq_left ((hmem z).mpr hz).symm, ite_eq_left hz]
    · rw [ite_eq_right (fun h ↦ hz ((hmem z).mp h.symm)), ite_eq_right hz]
  refine ⟨y, hfus, fun y' hy' ↦ ?_⟩
  have h := hy' y'; rw [hfus y'] at h; by_contra hne; simp [hne] at h

/-- Commutative group structure on `SimpleCurrent M` under fusion product. -/
noncomputable instance instCommGroup : CommGroup (SimpleCurrent M) where
  one := ⟨M.unit, isSimpleCurrent_unit M⟩
  mul J₁ J₂ := ⟨J₁.act J₂.1, isSimpleCurrent_act J₁ J₂⟩
  inv J := ⟨M.dual J.1, isSimpleCurrent_dual J⟩
  mul_assoc J₁ J₂ J₃ := by
    apply Subtype.ext
    exact act_eq_of_fusion_ne_zero ⟨J₁.act J₂.1, isSimpleCurrent_act J₁ J₂⟩
      (by change M.fusion (J₁.act J₂.1) J₃.1 (J₁.act (J₂.act J₃.1)) ≠ 0
          rw [fusion_act_eq]; simp)
  one_mul J := by
    apply Subtype.ext
    exact act_eq_of_fusion_ne_zero ⟨M.unit, isSimpleCurrent_unit M⟩
      (by rw [M.fusion_unit_left]; simp)
  mul_one J := Subtype.ext J.act_unit
  inv_mul_cancel J := by
    apply Subtype.ext
    exact act_eq_of_fusion_ne_zero ⟨M.dual J.1, isSimpleCurrent_dual J⟩
      (by change M.fusion (M.dual J.1) J.1 M.unit ≠ 0; rw [M.fusion_comm, M.fusion_dual]; simp)
  mul_comm J₁ J₂ := by
    apply Subtype.ext
    change J₁.act J₂.1 = J₂.act J₁.1
    exact (J₂.act_eq_of_fusion_ne_zero
      (by rw [M.fusion_comm, J₁.fusion_simpleCurrent_eq]; simp)).symm

/-- Underlying label of `1 : SimpleCurrent M` is `M.unit`. -/
@[simp] lemma coe_one : ((1 : SimpleCurrent M) : I) = M.unit := rfl

/-- Underlying label of `J₁ * J₂` is `J₁.act J₂.1`. -/
@[simp] lemma coe_mul (J₁ J₂ : SimpleCurrent M) :
    ((J₁ * J₂ : SimpleCurrent M) : I) = J₁.act J₂.1 := rfl

/-- Underlying label of `J⁻¹` is `M.dual J.1`. -/
@[simp] lemma coe_inv (J : SimpleCurrent M) : ((J⁻¹ : SimpleCurrent M) : I) = M.dual J.1 := rfl

/-- Multiplicative action of the simple-current group `SimpleCurrent M` on the label set `I`. -/
noncomputable instance instMulAction : MulAction (SimpleCurrent M) I where
  smul J x := J.act x
  one_smul x :=
    act_eq_of_fusion_ne_zero (1 : SimpleCurrent M) (by rw [coe_one, M.fusion_unit_left]; simp)
  mul_smul J₁ J₂ x :=
    (J₁ * J₂).act_eq_of_fusion_ne_zero (by
      change M.fusion (J₁.act J₂.1) x (J₁.act (J₂.act x)) ≠ 0
      rw [fusion_act_eq]; simp)

/-- Pointwise evaluation of the simple-current group action on `I`. -/
lemma smul_def (J : SimpleCurrent M) (x : I) : J • x = J.act x := rfl

end SimpleCurrent

variable (M : ModularFusionRing I)

/-- The monodromy phase `exp(2πi Q_J(x)) = θ_J θ_x / θ_{J ⋆ x}` of a simple current `J` acting on
a simple label `x`. -/
noncomputable def monodromyPhase (J : SimpleCurrent M) (x : I) : ℂ :=
  M.twist J.1 * M.twist x / M.twist (J • x)

/-- Ribbon-balancing formula for the $S$-matrix row of an arbitrary simple current `J`:
`S_{J, x} = (θ_{J ⋆ x} / (θ_J θ_x)) d_x`. -/
theorem sMatrix_simpleCurrent_eq (J : SimpleCurrent M) (x : I) :
    M.sMatrix J.1 x = M.twist (J • x) / (M.twist J.1 * M.twist x) * (M.qdim x : ℂ) := by
  rw [M.balancing J.1 x, Finset.sum_eq_single_of_mem (J.act x) (Finset.mem_univ _)
    fun k _ hk ↦ by rw [J.fusion_simpleCurrent_eq x k, ite_eq_right hk]; simp,
    J.fusion_simpleCurrent_eq x (J.act x), ite_eq_left rfl, Nat.cast_one, one_mul,
    J.qdim_act x, ← SimpleCurrent.smul_def]
  ring

/-- The monodromy phase equals the complex conjugate of the normalized $S$-matrix entry
`S_{J, x} / d_x`. -/
theorem monodromyPhase_eq_star_sMatrix_div_qdim (J : SimpleCurrent M) (x : I) :
    monodromyPhase M J x = star (M.sMatrix J.1 x / (M.qdim x : ℂ)) := by
  have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
  rw [sMatrix_simpleCurrent_eq, mul_div_cancel_right₀ _ hq]
  simp only [monodromyPhase, Complex.star_def, map_div₀, map_mul]
  have h1 : (starRingEnd ℂ) (M.twist (J • x)) = (M.twist (J • x))⁻¹ := M.star_twist (J • x)
  have h2 : (starRingEnd ℂ) (M.twist J.1) = (M.twist J.1)⁻¹ := M.star_twist J.1
  have h3 : (starRingEnd ℂ) (M.twist x) = (M.twist x)⁻¹ := M.star_twist x
  rw [h1, h2, h3]
  field_simp [M.twist_ne_zero J.1, M.twist_ne_zero x, M.twist_ne_zero (J • x)]

/-- Every monodromy phase lies on the unit circle (`‖monodromyPhase M J x‖ = 1`). -/
@[simp]
theorem norm_monodromyPhase (J : SimpleCurrent M) (x : I) :
    ‖monodromyPhase M J x‖ = 1 := by
  rw [monodromyPhase, norm_div, norm_mul, M.norm_twist, M.norm_twist, M.norm_twist]
  norm_num

/-- The trivial simple current has monodromy phase `1`. -/
@[simp]
theorem monodromyPhase_one (x : I) : monodromyPhase M 1 x = 1 := by
  rw [monodromyPhase, SimpleCurrent.coe_one, M.twist_unit, one_mul, one_smul,
    div_self (M.twist_ne_zero x)]

/-- Monodromy phases are multiplicative in the simple current `J`. -/
theorem monodromyPhase_mul (J₁ J₂ : SimpleCurrent M) (x : I) :
    monodromyPhase M (J₁ * J₂) x = monodromyPhase M J₁ x * monodromyPhase M J₂ x := by
  have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
  rw [monodromyPhase_eq_star_sMatrix_div_qdim, monodromyPhase_eq_star_sMatrix_div_qdim,
    monodromyPhase_eq_star_sMatrix_div_qdim, ← star_mul']
  congr 1
  have hchar := M.verlinde_character_law J₁.1 J₂.1 x
  rw [Finset.sum_eq_single_of_mem (J₁.act J₂.1) (Finset.mem_univ _)
    fun m _ hm ↦ by rw [J₁.fusion_simpleCurrent_eq J₂.1 m, ite_eq_right hm]; simp,
    J₁.fusion_simpleCurrent_eq J₂.1 (J₁.act J₂.1), ite_eq_left rfl, Nat.cast_one, one_mul] at hchar
  rw [SimpleCurrent.coe_mul]
  exact (by field_simp [hq]; linear_combination hchar :
    M.sMatrix J₁.1 x / (M.qdim x : ℂ) * (M.sMatrix J₂.1 x / (M.qdim x : ℂ)) =
      M.sMatrix (J₁.act J₂.1) x / (M.qdim x : ℂ)).symm

/-- The monodromy character `J ↦ exp(2πi Q_J(x))` as a group homomorphism
`SimpleCurrent M →* Circle`. -/
noncomputable def monodromyChar (x : I) : SimpleCurrent M →* Circle where
  toFun J := ⟨monodromyPhase M J x, mem_sphere_zero_iff_norm.mpr (norm_monodromyPhase M J x)⟩
  map_one' := Circle.ext (monodromyPhase_one M x)
  map_mul' J₁ J₂ := Circle.ext (monodromyPhase_mul M J₁ J₂ x)

/-- Underlying complex value of `monodromyChar M x J`. -/
@[simp]
lemma coe_monodromyChar (x : I) (J : SimpleCurrent M) :
    ((monodromyChar M x J : Circle) : ℂ) = monodromyPhase M J x := by rfl

/-- Monodromy phases are multiplicative across every nonzero fusion channel:
`N_{x, y}^z ≠ 0 → monodromyPhase M J z = monodromyPhase M J x * monodromyPhase M J y`. -/
theorem monodromyPhase_fusion (J : SimpleCurrent M) {x y z : I} (hxyz : M.fusion x y z ≠ 0) :
    monodromyPhase M J z = monodromyPhase M J x * monodromyPhase M J y := by
  let lam (w : I) : ℂ := M.sMatrix J.1 w / (M.qdim w : ℂ)
  have hlam_star (w : I) : star (lam w) = monodromyPhase M J w :=
    (monodromyPhase_eq_star_sMatrix_div_qdim M J w).symm
  have hlam_norm (w : I) : ‖lam w‖ = 1 := by rw [← norm_star, hlam_star, norm_monodromyPhase]
  have hlam_mul (w : I) : M.sMatrix w J.1 = lam w * (M.qdim w : ℂ) := by
    rw [M.sMatrix_symm w J.1, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero w))]
  let u (m : I) : ℂ := star (lam x * lam y) * lam m
  have hu_norm (m : I) : ‖u m‖ = 1 := by simp only [u, norm_mul, norm_star, hlam_norm, mul_one]
  have hchar := M.verlinde_character_law x y J.1
  rw [J.2.1, Complex.ofReal_one, one_mul, hlam_mul x, hlam_mul y] at hchar
  simp_rw [hlam_mul] at hchar
  have hunit_xy : star (lam x * lam y) * (lam x * lam y) = 1 := by
    have hnorm_xy : ‖lam x * lam y‖ = 1 := by rw [norm_mul, hlam_norm, hlam_norm, mul_one]
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm_xy]; norm_num
  have hre_sum :
      M.qdim x * M.qdim y = ∑ m : I, (M.fusion x y m : ℝ) * (u m).re * M.qdim m := by
    have hmul := congrArg (star (lam x * lam y) * ·) hchar
    have hlhs : star (lam x * lam y) * (lam x * (M.qdim x : ℂ) * (lam y * (M.qdim y : ℂ))) =
        ((M.qdim x * M.qdim y : ℝ) : ℂ) := by
      calc star (lam x * lam y) * (lam x * (M.qdim x : ℂ) * (lam y * (M.qdim y : ℂ)))
          = (star (lam x * lam y) * (lam x * lam y)) * ((M.qdim x * M.qdim y : ℝ) : ℂ) := by
            push_cast; ring
        _ = ((M.qdim x * M.qdim y : ℝ) : ℂ) := by rw [hunit_xy, one_mul]
    have hrhs :
        star (lam x * lam y) * ∑ m : I, (M.fusion x y m : ℂ) * (lam m * (M.qdim m : ℂ)) =
          ∑ m : I, ((M.fusion x y m : ℝ) * M.qdim m : ℂ) * u m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [u]; push_cast; ring
    rw [hlhs, hrhs] at hmul
    have hre := congrArg Complex.re hmul
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcast : (((M.fusion x y m : ℝ) * M.qdim m : ℝ) : ℂ) =
        ((M.fusion x y m : ℝ) : ℂ) * (M.qdim m : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.re_ofReal_mul]; ring
  have hdiff : ∑ m : I, (M.fusion x y m : ℝ) * (1 - (u m).re) * M.qdim m = 0 := by
    have hq := M.qdim_mul x y
    calc ∑ m : I, (M.fusion x y m : ℝ) * (1 - (u m).re) * M.qdim m
        = (∑ m : I, (M.fusion x y m : ℝ) * M.qdim m) -
            ∑ m : I, (M.fusion x y m : ℝ) * (u m).re * M.qdim m := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [← hq, ← hre_sum, sub_self]
  have hnonneg : ∀ m ∈ (Finset.univ : Finset I),
      0 ≤ (M.fusion x y m : ℝ) * (1 - (u m).re) * M.qdim m := fun m _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr <|
        (le_abs_self _).trans ((Complex.abs_re_le_norm (u m)).trans (hu_norm m).le)))
      (M.qdim_pos m).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff z (Finset.mem_univ z)
  have hre_z : (u z).re = 1 := by
    have h1 := (mul_eq_zero.mp hzero).resolve_right (M.qdim_ne_zero z)
    have h2 := (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hxyz)
    linarith
  have him_z : (u z).im = 0 := by
    have hsq : (u z).re ^ 2 + (u z).im ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) (hu_norm z)
      rw [Complex.sq_norm, Complex.normSq_apply] at hn; simpa [sq] using hn
    rw [hre_z] at hsq; nlinarith
  have huz : u z = 1 := Complex.ext hre_z him_z
  have hlam_z : lam z = lam x * lam y := by
    calc lam z = (lam x * lam y) * u z := by
          dsimp only [u]; rw [← mul_assoc, mul_comm (lam x * lam y), hunit_xy, one_mul]
      _ = lam x * lam y := by rw [huz, mul_one]
  rw [← hlam_star z, ← hlam_star x, ← hlam_star y, hlam_z, star_mul', mul_comm]

end SimpleCurrentGroup

end ModularFusionRing

/-! ### 3. Equivariant Verlinde Spaces and Orbit-Stabilizer Decompositions -/

section EquivariantVerlinde

/-- The equivariant Verlinde vector space `⨁_{μ ∈ I} ℂ[Stab_G(μ)]` associated with a group `G`
acting on a label type `I`. -/
abbrev equivariantVerlindeSpace (I G : Type*) [Group G] [MulAction G I] :=
  DirectSum I (fun μ : I ↦ MonoidAlgebra ℂ (MulAction.stabilizer G μ))

/-- Underlying orbit-stabilizer bijection `G ≃ Σ μ' ∈ orbit_G(μ), Stab_G(μ')` constructed from a
chosen orbit transversal. -/
noncomputable def orbitStabilizerIndexEquiv (G I : Type*) [Group G] [MulAction G I] (μ : I) :
    G ≃ Σ μ' : MulAction.orbit G μ, MulAction.stabilizer G μ'.1 :=
  let t (μ' : MulAction.orbit G μ) : G := Classical.choose μ'.2
  have ht (μ' : MulAction.orbit G μ) : t μ' • μ = μ'.1 := Classical.choose_spec μ'.2
  { toFun := fun g ↦
      let μ' : MulAction.orbit G μ := ⟨g • μ, MulAction.mem_orbit μ g⟩
      ⟨μ', ⟨g * (t μ')⁻¹, by
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        have hinv : (t μ')⁻¹ • μ'.1 = μ := by rw [← ht μ', inv_smul_smul]
        rw [hinv]⟩⟩
    invFun := fun p ↦ p.2.1 * t p.1
    left_inv := fun g ↦ by dsimp only; exact inv_mul_cancel_right g _
    right_inv := fun ⟨μ', s⟩ ↦ by
      have hact : (s.1 * t μ') • μ = μ'.1 := by
        rw [mul_smul, ht μ']; exact MulAction.mem_stabilizer_iff.mp s.2
      have hμeq :
          (⟨(s.1 * t μ') • μ, MulAction.mem_orbit μ (s.1 * t μ')⟩ : MulAction.orbit G μ) = μ' :=
        Subtype.ext hact
      refine Sigma.ext hμeq ?_
      refine (Subtype.heq_iff_coe_eq (fun g ↦ by dsimp only; rw [hact])).mpr ?_
      dsimp only
      rw [hμeq, mul_inv_cancel_right] }

/-- **Orbit-stabilizer linear equivalence**: for any group `G` acting on `I` and any `μ : I`,
`ℂ[G] ≃ₗ[ℂ] ⨁_{μ' ∈ orbit_G(μ)} ℂ[Stab_G(μ')]`. -/
noncomputable def orbitStabilizerEquiv (G I : Type*) [Group G] [MulAction G I] (μ : I) :
    MonoidAlgebra ℂ G ≃ₗ[ℂ]
      DirectSum (MulAction.orbit G μ) (fun μ' ↦ MonoidAlgebra ℂ (MulAction.stabilizer G μ'.1)) :=
  (MonoidAlgebra.coeffLinearEquiv ℂ).trans <|
    (Finsupp.domLCongr (orbitStabilizerIndexEquiv G I μ)).trans <|
      (sigmaFinsuppLequivDFinsupp ℂ).trans <|
        DFinsupp.mapRange.linearEquiv fun _ ↦ (MonoidAlgebra.coeffLinearEquiv ℂ).symm

/-- Canonical orbit bijection `G ≃ orbit_G(μ)` when the stabilizer of `μ` is trivial. -/
noncomputable def orbitIndexEquivOfStabilizerBot (G I : Type*) [Group G] [MulAction G I] {μ : I}
    (hstab : MulAction.stabilizer G μ = ⊥) : G ≃ MulAction.orbit G μ :=
  Equiv.ofBijective (fun g ↦ ⟨g • μ, MulAction.mem_orbit μ g⟩)
    ⟨fun g₁ g₂ h ↦ by
      have hsmul : g₁ • μ = g₂ • μ := congrArg Subtype.val h
      have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G μ := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hsmul, inv_smul_smul]
      rw [hstab, Subgroup.mem_bot] at hmem
      exact (inv_mul_eq_one.mp hmem).symm,
     fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩

/-- **Canonical trivial-stabilizer orbit equivalence**: when `MulAction.stabilizer G μ = ⊥`,
`ℂ[G]` is canonically `ℂ`-linearly equivalent to `⨁_{μ' ∈ orbit_G(μ)} ℂ` via
`single g 1 ↦ (g • μ, 1)`. -/
noncomputable def orbitEquivOfStabilizerBot (G I : Type*) [Group G] [MulAction G I] {μ : I}
    (hstab : MulAction.stabilizer G μ = ⊥) :
    MonoidAlgebra ℂ G ≃ₗ[ℂ] DirectSum (MulAction.orbit G μ) (fun _ ↦ ℂ) := by
  classical
  exact (MonoidAlgebra.coeffLinearEquiv ℂ).trans <|
    (Finsupp.domLCongr (orbitIndexEquivOfStabilizerBot G I hstab)).trans
      (finsuppLequivDFinsupp ℂ)

/-- Evaluation of `orbitEquivOfStabilizerBot` on group basis elements `single g c`. -/
@[simp]
theorem orbitEquivOfStabilizerBot_single (G I : Type*) [Group G] [MulAction G I] [DecidableEq I]
    {μ : I} (hstab : MulAction.stabilizer G μ = ⊥) (g : G) (c : ℂ) :
    orbitEquivOfStabilizerBot G I hstab (MonoidAlgebra.single g c) =
      DirectSum.of (fun _ : MulAction.orbit G μ ↦ ℂ) ⟨g • μ, MulAction.mem_orbit μ g⟩ c := by
  classical
  unfold orbitEquivOfStabilizerBot
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single]
  exact Finsupp.toDFinsupp_single _ _

private noncomputable def freeOrbitIndexEquiv {G O : Type*} [Group G] [MulAction G O]
    [MulAction.IsPretransitive G O] (x₀ : O) (hfree : MulAction.stabilizer G x₀ = ⊥) : G ≃ O :=
  Equiv.ofBijective (fun g ↦ g • x₀)
    ⟨fun g₁ g₂ h ↦ by
      dsimp only at h
      have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G x₀ := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
      rw [hfree, Subgroup.mem_bot] at hmem
      exact (inv_mul_eq_one.mp hmem).symm,
     fun y ↦ MulAction.exists_smul_eq G x₀ y⟩

/-- **Free rank-$1$ `ℂ[G]`-module equivalence** on any free transitive `G`-orbit `O` with chosen
basepoint `x₀ : O`, identifying `(Representation.ofMulAction ℂ G O).asModule` with the regular
module `MonoidAlgebra ℂ G`. -/
noncomputable def freeOrbitModuleEquiv {G O : Type*} [Group G] [MulAction G O]
    [MulAction.IsPretransitive G O] (x₀ : O) (hfree : MulAction.stabilizer G x₀ = ⊥) :
    (Representation.ofMulAction ℂ G O).asModule ≃ₗ[MonoidAlgebra ℂ G] MonoidAlgebra ℂ G :=
  let eG : G ≃ O := freeOrbitIndexEquiv x₀ hfree
  let linC : (Representation.ofMulAction ℂ G O).asModule ≃ₗ[ℂ] MonoidAlgebra ℂ G :=
    (Representation.ofMulAction ℂ G O).asModuleEquiv.trans
      (MonoidAlgebra.mapDomainLinearEquiv ℂ ℂ eG.symm)
  { toAddEquiv := linC.toAddEquiv
    map_smul' := fun a v ↦ by
      change linC (a • v) = a * linC v
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => simp [add_smul, add_mul, ha₁, ha₂]
      | single g r =>
        let w : MonoidAlgebra ℂ O := (Representation.ofMulAction ℂ G O).asModuleEquiv v
        have hvw : v = (Representation.ofMulAction ℂ G O).asModuleEquiv.symm w := rfl
        rw [hvw]
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, smul_add, map_add, map_add, mul_add, hw₁, hw₂]
        | single x c =>
          obtain ⟨h, rfl⟩ := eG.surjective x
          have hsmul_eG : g • eG h = eG (g * h) := by
            change g • (h • x₀) = (g * h) • x₀; rw [mul_smul]
          have hact :
              (Representation.ofMulAction ℂ G O).asModuleEquiv
                (MonoidAlgebra.single g r •
                  (Representation.ofMulAction ℂ G O).asModuleEquiv.symm
                    (MonoidAlgebra.single (eG h) c)) =
                MonoidAlgebra.single (eG (g * h)) (r * c) := by
            rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
              Representation.asAlgebraHom_single, LinearMap.smul_apply,
              Representation.ofMulAction_single, MonoidAlgebra.smul_single', hsmul_eG]
          have h1 : linC (MonoidAlgebra.single g r •
              (Representation.ofMulAction ℂ G O).asModuleEquiv.symm
                (MonoidAlgebra.single (eG h) c)) =
              MonoidAlgebra.single (g * h) (r * c) := by
            dsimp only [linC]
            rw [LinearEquiv.trans_apply, hact, MonoidAlgebra.mapDomainLinearEquiv_single,
              Equiv.symm_apply_apply]
          have h2 : linC ((Representation.ofMulAction ℂ G O).asModuleEquiv.symm
              (MonoidAlgebra.single (eG h) c)) = MonoidAlgebra.single h c := by
            dsimp only [linC]
            rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
              MonoidAlgebra.mapDomainLinearEquiv_single, Equiv.symm_apply_apply]
          rw [h1, h2, MonoidAlgebra.single_mul_single] }

/-- Evaluation of `(freeOrbitModuleEquiv x₀ hfree).symm` on group basis elements `single g c`. -/
@[simp]
theorem freeOrbitModuleEquiv_symm_single {G O : Type*} [Group G] [MulAction G O]
    [MulAction.IsPretransitive G O] (x₀ : O) (hfree : MulAction.stabilizer G x₀ = ⊥)
    (g : G) (c : ℂ) :
    (freeOrbitModuleEquiv x₀ hfree).symm (MonoidAlgebra.single g c) =
      (Representation.ofMulAction ℂ G O).asModuleEquiv.symm
        (MonoidAlgebra.single (g • x₀) c) := by
  unfold freeOrbitModuleEquiv
  change (Representation.ofMulAction ℂ G O).asModuleEquiv.symm
    ((MonoidAlgebra.mapDomainLinearEquiv ℂ ℂ (freeOrbitIndexEquiv x₀ hfree).symm).symm
      (MonoidAlgebra.single g c)) = _
  rw [MonoidAlgebra.symm_mapDomainLinearEquiv, Equiv.symm_symm,
    MonoidAlgebra.mapDomainLinearEquiv_single]
  rfl

/-- The permutation module of a free transitive `G`-orbit is a free `MonoidAlgebra ℂ G`-module. -/
theorem freeOrbitModule_free {G O : Type*} [Group G] [MulAction G O]
    [MulAction.IsPretransitive G O] (x₀ : O) (hfree : MulAction.stabilizer G x₀ = ⊥) :
    Module.Free (MonoidAlgebra ℂ G) (Representation.ofMulAction ℂ G O).asModule :=
  Module.Free.of_equiv (freeOrbitModuleEquiv x₀ hfree).symm

/-- For a finite group `G`, the complex dimension of a free transitive `G`-orbit permutation module
equals `Fintype.card G`. -/
theorem finrank_freeOrbitModule {G O : Type*} [Group G] [Fintype G] [MulAction G O]
    [MulAction.IsPretransitive G O] (x₀ : O) (hfree : MulAction.stabilizer G x₀ = ⊥) :
    Module.finrank ℂ (Representation.ofMulAction ℂ G O).asModule = Fintype.card G := by
  let lin : (Representation.ofMulAction ℂ G O).asModule ≃ₗ[ℂ] (G → ℂ) :=
    (Representation.ofMulAction ℂ G O).asModuleEquiv.trans <|
      (MonoidAlgebra.mapDomainLinearEquiv ℂ ℂ (freeOrbitIndexEquiv x₀ hfree).symm).trans <|
        (MonoidAlgebra.coeffLinearEquiv ℂ).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G)
  rw [lin.finrank_eq, Module.finrank_pi]

section ProductOrbitDecomposition

variable {G I₁ I₂ : Type*} [Group G] [MulAction G I₁] [MulAction G I₂]

/-- Orbit decomposition of `DirectSum E (fun _ ↦ ℂ)` for any `G`-invariant subset
`E : SubMulAction G (I₁ × I₂)` into the direct sum of orbit permutation modules over `E / G`. -/
noncomputable def directSumEquivOrbitSum (E : SubMulAction G (I₁ × I₂)) :
    DirectSum E (fun _ ↦ ℂ) ≃ₗ[ℂ]
      DirectSum (MulAction.orbitRel.Quotient G E)
        (fun r ↦ (Representation.ofMulAction ℂ G r.orbit).asModule) := by
  classical
  exact (finsuppLequivDFinsupp ℂ).symm.trans <|
    (Finsupp.domLCongr (MulAction.selfEquivSigmaOrbits' G E)).trans <|
      (sigmaFinsuppLequivDFinsupp ℂ).trans <|
        DFinsupp.mapRange.linearEquiv fun r ↦
          (MonoidAlgebra.coeffLinearEquiv ℂ).symm.trans
            (Representation.ofMulAction ℂ G r.orbit).asModuleEquiv.symm

/-- The second-coordinate projection `π₂(O_r) ⊆ I₂` of an orbit `r : E / G` inside a
`G`-invariant subset `E : SubMulAction G (I₁ × I₂)`. -/
def orbitProjSnd {E : SubMulAction G (I₁ × I₂)}
    (r : MulAction.orbitRel.Quotient G E) : Set I₂ :=
  (fun x : E ↦ x.1.2) '' r.orbit

private lemma orbit_isPretransitive {α : Type*} [MulAction G α]
    (r : MulAction.orbitRel.Quotient G α) : MulAction.IsPretransitive G r.orbit := by
  refine ⟨fun x y ↦ ?_⟩
  have hx : Quotient.mk'' x.1 = r := MulAction.orbitRel.Quotient.mem_orbit.mp x.2
  have hy : Quotient.mk'' y.1 = r := MulAction.orbitRel.Quotient.mem_orbit.mp y.2
  obtain ⟨g, hg⟩ : MulAction.orbitRel G α y.1 x.1 := Quotient.exact' (hy.trans hx.symm)
  exact ⟨g, Subtype.ext hg⟩

/-- On a `G`-invariant subset `E ⊆ I₁ × I₂` with free `G`-action, every orbit sector
`(Representation.ofMulAction ℂ G r.orbit).asModule` is a free rank-$1$ `MonoidAlgebra ℂ G`-module.
-/
theorem orbitSectorFreeRankOne {E : SubMulAction G (I₁ × I₂)}
    (hfree : ∀ (g : G) (x : E), g • x = x → g = 1) (r : MulAction.orbitRel.Quotient G E) :
    Nonempty ((Representation.ofMulAction ℂ G r.orbit).asModule ≃ₗ[MonoidAlgebra ℂ G]
      MonoidAlgebra ℂ G) := by
  have _ : MulAction.IsPretransitive G r.orbit := orbit_isPretransitive r
  obtain ⟨x₀, hx₀⟩ := r.nonempty_orbit
  have hstab : MulAction.stabilizer G (⟨x₀, hx₀⟩ : r.orbit) = ⊥ := by
    ext g; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    exact ⟨fun h ↦ hfree g x₀ (congrArg Subtype.val h), fun h ↦ by subst h; simp⟩
  exact ⟨freeOrbitModuleEquiv ⟨x₀, hx₀⟩ hstab⟩

/-- On a `G`-invariant subset `E ⊆ I₁ × I₂` with free `G`-action, every orbit sector is
`ℂ`-linearly isomorphic to `⨁_{μ' ∈ π₂(O_r)} ℂ[Stab_G(μ')]`. -/
noncomputable def orbitSectorEquivStabilizerSum {E : SubMulAction G (I₁ × I₂)}
    (hfree : ∀ (g : G) (x : E), g • x = x → g = 1) (r : MulAction.orbitRel.Quotient G E) :
    (Representation.ofMulAction ℂ G r.orbit).asModule ≃ₗ[ℂ]
      DirectSum (orbitProjSnd r) (fun μ' ↦ MonoidAlgebra ℂ (MulAction.stabilizer G μ'.1)) := by
  have _ : MulAction.IsPretransitive G r.orbit := orbit_isPretransitive r
  let x₀ : r.orbit := ⟨r.nonempty_orbit.choose, r.nonempty_orbit.choose_spec⟩
  have hstab : MulAction.stabilizer G x₀ = ⊥ := by
    ext g; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    exact ⟨fun h ↦ hfree g x₀.1 (congrArg Subtype.val h), fun h ↦ by subst h; simp⟩
  have hproj : orbitProjSnd r = MulAction.orbit G x₀.1.1.2 := by
    ext μ'; simp only [orbitProjSnd, Set.mem_image, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ ⟨x, hx⟩
      exact ⟨g, congrArg (fun z : r.orbit ↦ z.1.1.2) hg⟩
    · rintro ⟨g, rfl⟩; exact ⟨(g • x₀).1, (g • x₀).2, rfl⟩
  let e1 : (Representation.ofMulAction ℂ G r.orbit).asModule ≃ₗ[ℂ] MonoidAlgebra ℂ G :=
    (freeOrbitModuleEquiv x₀ hstab).restrictScalars ℂ
  let e2 := orbitStabilizerEquiv G I₂ x₀.1.1.2
  let eIdx : (Σ μ' : MulAction.orbit G x₀.1.1.2, MulAction.stabilizer G μ'.1) ≃
      Σ μ' : orbitProjSnd r, MulAction.stabilizer G μ'.1 :=
    { toFun := fun ⟨⟨μ', hμ⟩, s⟩ ↦ ⟨⟨μ', hproj.symm ▸ hμ⟩, s⟩
      invFun := fun ⟨⟨μ', hμ⟩, s⟩ ↦ ⟨⟨μ', hproj ▸ hμ⟩, s⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e3 :
      DirectSum (MulAction.orbit G x₀.1.1.2)
          (fun μ' ↦ MonoidAlgebra ℂ (MulAction.stabilizer G μ'.1)) ≃ₗ[ℂ]
        DirectSum (orbitProjSnd r) (fun μ' ↦ MonoidAlgebra ℂ (MulAction.stabilizer G μ'.1)) :=
    (DFinsupp.mapRange.linearEquiv fun _ ↦ MonoidAlgebra.coeffLinearEquiv ℂ).trans <|
      (sigmaFinsuppLequivDFinsupp ℂ).symm.trans <|
        (Finsupp.domLCongr eIdx).trans <|
          (sigmaFinsuppLequivDFinsupp ℂ).trans <|
            DFinsupp.mapRange.linearEquiv fun _ ↦ (MonoidAlgebra.coeffLinearEquiv ℂ).symm
  exact e1.trans (e2.trans e3)

end ProductOrbitDecomposition

private def swapStabFixedEquiv (I G : Type*) [Group G] [MulAction G I] :
    (Σ μ : I, MulAction.stabilizer G μ) ≃ Σ g : G, {μ : I // g • μ = μ} where
  toFun := fun ⟨μ, ⟨g, hg⟩⟩ ↦ ⟨g, ⟨μ, MulAction.mem_stabilizer_iff.mp hg⟩⟩
  invFun := fun ⟨g, ⟨μ, hg⟩⟩ ↦ ⟨μ, ⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

/-- **Fixed-point / twisted-sector equivalence**: canonical `ℂ`-linear isomorphism between
`equivariantVerlindeSpace I G = ⨁_{μ ∈ I} ℂ[Stab_G(μ)]` and the twisted-sector direct sum
`⨁_{g ∈ G} ({μ : I // g • μ = μ} →₀ ℂ)` indexed by group elements and their fixed points. -/
noncomputable def equivariantVerlindeEquivTwisted (I G : Type*) [Group G] [MulAction G I] :
    equivariantVerlindeSpace I G ≃ₗ[ℂ] DirectSum G (fun g : G ↦ {μ : I // g • μ = μ} →₀ ℂ) :=
  (DFinsupp.mapRange.linearEquiv fun _ ↦ MonoidAlgebra.coeffLinearEquiv ℂ).trans <|
    (sigmaFinsuppLequivDFinsupp ℂ).symm.trans <|
      (Finsupp.domLCongr (swapStabFixedEquiv I G)).trans (sigmaFinsuppLequivDFinsupp ℂ)

/-- Evaluation of `equivariantVerlindeEquivTwisted` on a homogeneous stabilizer basis element. -/
@[simp]
theorem equivariantVerlindeEquivTwisted_of_single (I G : Type*) [Group G] [DecidableEq G]
    [DecidableEq I] [MulAction G I] (μ : I) (g : MulAction.stabilizer G μ) (c : ℂ) :
    equivariantVerlindeEquivTwisted I G
        (DirectSum.of (fun ν : I ↦ MonoidAlgebra ℂ (MulAction.stabilizer G ν)) μ
          (MonoidAlgebra.single g c)) =
      DirectSum.of (fun h : G ↦ {ν : I // h • ν = ν} →₀ ℂ) g.1
        (Finsupp.single ⟨μ, MulAction.mem_stabilizer_iff.mp g.2⟩ c) := by
  classical
  unfold equivariantVerlindeEquivTwisted
  have hmap :
      DFinsupp.mapRange.linearEquiv (R := ℂ) (fun _ ↦ MonoidAlgebra.coeffLinearEquiv ℂ)
          (DirectSum.of (fun ν : I ↦ MonoidAlgebra ℂ (MulAction.stabilizer G ν)) μ
            (MonoidAlgebra.single g c)) =
        DFinsupp.single μ (Finsupp.single g c) := by
    ext ν s
    simp only [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply, DirectSum.of_apply,
      DFinsupp.single_apply]
    by_cases hμν : μ = ν
    · subst hμν; simp
    · simp [hμν]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hmap]
  change sigmaFinsuppLequivDFinsupp ℂ (Finsupp.domCongr (swapStabFixedEquiv I G)
      (sigmaFinsuppEquivDFinsupp.symm (DFinsupp.single μ (Finsupp.single g c)))) = _
  have hsig :
      sigmaFinsuppEquivDFinsupp
          (Finsupp.single (⟨μ, g⟩ : Σ ν : I, MulAction.stabilizer G ν) c) =
        DFinsupp.single μ (Finsupp.single g c) :=
    sigmaFinsuppEquivDFinsupp_single (⟨μ, g⟩ : Σ ν : I, MulAction.stabilizer G ν) c
  rw [← hsig, Equiv.symm_apply_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  exact sigmaFinsuppEquivDFinsupp_single (swapStabFixedEquiv I G ⟨μ, g⟩) c

end EquivariantVerlinde

/-! ### 4. Concrete Non-Degenerate Witnesses -/

namespace ModularFusionRing

section Witnesses

/-- The Fibonacci Verlinde algebra has complex dimension `2`. -/
theorem finrank_verlindeAlgebra_fibonacci :
    Module.finrank ℂ (VerlindeAlgebra fibonacci) = 2 := by
  rw [finrank_verlindeAlgebra]; decide

/-- In `VerlindeAlgebra fibonacci`, the nontrivial object `τ = true` obeys `τ * τ = 1 + τ`. -/
theorem fibonacci_tau_mul_tau :
    VerlindeAlgebra.basis fibonacci true * VerlindeAlgebra.basis fibonacci true =
      1 + VerlindeAlgebra.basis fibonacci true := by
  rw [VerlindeAlgebra.basis_mul_basis, Fintype.sum_bool]
  ext b
  simp only [VerlindeAlgebra.add_coeff, VerlindeAlgebra.smul_coeff, VerlindeAlgebra.one_coeff,
    VerlindeAlgebra.basis_coeff]
  have hf1 : fibonacci.fusion true true true = 1 := rfl
  have hf0 : fibonacci.fusion true true false = 1 := rfl
  have hu : fibonacci.unit = false := rfl
  rw [hf1, hf0, hu]; cases b <;> simp

/-- In `VerlindeAlgebra fibonacci`, the Frobenius trace pairs `τ` with itself to `1`. -/
theorem verlindeTrace_fibonacci_tau_mul_tau :
    verlindeTrace fibonacci
        (VerlindeAlgebra.basis fibonacci true * VerlindeAlgebra.basis fibonacci true) = 1 := by
  have hd : fibonacci.dual true = true := rfl
  rw [verlindeTrace_basis_mul_basis fibonacci true true, hd]; simp

/-- The Verlinde trace on `VerlindeAlgebra fibonacci` is a symmetric Frobenius functional. -/
theorem isSymmetricFrobeniusFunctional_verlindeTrace_fibonacci :
    (verlindeTrace fibonacci).IsSymmetricFrobeniusFunctional :=
  isSymmetricFrobeniusFunctional_verlindeTrace fibonacci

/-- The semion Verlinde algebra has complex dimension `2`. -/
theorem finrank_verlindeAlgebra_semion :
    Module.finrank ℂ (VerlindeAlgebra semion) = 2 := by
  rw [finrank_verlindeAlgebra, ZMod.card]

/-- In `VerlindeAlgebra semion`, the semion generator `1 : ZMod 2` squares to `1`. -/
theorem semion_basis_one_mul_self :
    VerlindeAlgebra.basis semion 1 * VerlindeAlgebra.basis semion 1 = 1 := by
  rw [VerlindeAlgebra.basis_mul_basis]; ext b
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsum (f : ZMod 2 → ℂ) : ∑ k : ZMod 2, f k = f 0 + f 1 := Fin.sum_univ_two f
  have hf0 : semion.fusion 1 1 0 = 1 := by decide
  have hf1 : semion.fusion 1 1 1 = 0 := by decide
  have hu : semion.unit = 0 := rfl
  rw [VerlindeAlgebra.sum_coeff, hsum]
  simp only [VerlindeAlgebra.smul_coeff, VerlindeAlgebra.basis_coeff, VerlindeAlgebra.one_coeff,
    hf0, hf1, hu]
  rcases hz b with rfl | rfl <;> simp

/-- The nontrivial semion `1 : ZMod 2` is a simple current of `ModularFusionRing.semion`. -/
theorem semion_isSimpleCurrent_one : semion.IsSimpleCurrent 1 := by
  refine ⟨rfl, fun x ↦ ⟨1 + x, fun z ↦ ?_, fun y hy ↦ ?_⟩⟩
  · change (if (1 : ZMod 2) + x = z then 1 else 0) = if z = 1 + x then 1 else 0
    by_cases h : z = 1 + x <;> simp [h, eq_comm]
  · have h := hy y; simp only [↓reduceIte] at h
    change (if (1 : ZMod 2) + x = y then 1 else 0) = 1 at h
    by_contra hne; simp [Ne.symm hne] at h

/-- The nontrivial semion has monodromy phase `-1` with itself (`i * i / 1 = -1`). -/
theorem monodromyPhase_semion_one_one :
    monodromyPhase semion ⟨1, semion_isSimpleCurrent_one⟩ 1 = -1 := by
  have hact : (⟨1, semion_isSimpleCurrent_one⟩ : SimpleCurrent semion) • (1 : ZMod 2) = 0 := by
    apply SimpleCurrent.act_eq_of_fusion_ne_zero
    change (if (1 : ZMod 2) + 1 = 0 then 1 else 0) ≠ 0; decide
  have ht0 : semion.twist 0 = 1 := rfl
  have ht1 : semion.twist 1 = Complex.I := by
    change (if (1 : ZMod 2) = 0 then (1 : ℂ) else Complex.I) = Complex.I
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [ite_eq_right h10]
  rw [monodromyPhase, hact, ht1, ht0, div_one, Complex.I_mul_I]

end Witnesses

end ModularFusionRing

end CategoryTheory
