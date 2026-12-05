module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.HsNicholsGrading
public import Mathlib.Algebra.RingQuot

/-!
# Fomin–Kirillov Algebras: Presentation, Reversal, and Yetter–Drinfeld Structure

Under standard Lean axioms, presentation of the Fomin–Kirillov quadratic algebra $\mathcal{E}_n$
over a commutative
ring `K`, with its generating edge module `GenSpace K n`, universal lifting properties, counit,
trivial-square-zero injectivity witness, word-reversal anti-involution, `ℕ`-grading, and
$\mathfrak{S}_n$ Yetter–Drinfeld algebra structure.

## Main declarations

- **Edges and generating module**: `PaperLib.FominKirillov.Edge`,
  `PaperLib.FominKirillov.Edge.perm`,
  `PaperLib.FominKirillov.Edge.support`, `PaperLib.FominKirillov.GenSpace`,
  `PaperLib.FominKirillov.GenSpace.equivFinsupp`,
  `PaperLib.FominKirillov.GenSpace.basis`, `PaperLib.FominKirillov.GenSpace.single`,
  `PaperLib.FominKirillov.GenSpace.gen`,
  `PaperLib.FominKirillov.GenSpace.linearMap_ext`, `PaperLib.FominKirillov.GenSpace.permEquiv`,
  `PaperLib.FominKirillov.GenSpace.instModuleMonoidAlgebra`,
  `PaperLib.FominKirillov.GenSpace.instComodule`,
  `PaperLib.FominKirillov.GenSpace.instYetterDrinfeldModule`.
- **Algebra presentation**: `PaperLib.FominKirillov.Rel`,
  `PaperLib.FominKirillov.FominKirillovAlgebra`,
  `PaperLib.FominKirillov.mk`, `PaperLib.FominKirillov.ι`, `PaperLib.FominKirillov.gen`,
  `PaperLib.FominKirillov.gen_mul_self`,
  `PaperLib.FominKirillov.gen_comm_of_disjoint`, `PaperLib.FominKirillov.gen_three_term`,
  `PaperLib.FominKirillov.liftLinear`,
  `PaperLib.FominKirillov.lift`, `PaperLib.FominKirillov.algHom_ext`,
  `PaperLib.FominKirillov.FominKirillovAlgebra.inductionOn`.
- **Augmentation and reversal**: `PaperLib.FominKirillov.counit`, `PaperLib.FominKirillov.augExt`,
  `PaperLib.FominKirillov.ι_injective`, `PaperLib.FominKirillov.gen_ne_zero`,
  `PaperLib.FominKirillov.reverse`,
  `PaperLib.FominKirillov.reverseLinear`.
- **Grading and Yetter–Drinfeld algebra**: `PaperLib.FominKirillov.degCoact`,
  `PaperLib.FominKirillov.degComodule`,
  `PaperLib.FominKirillov.degSpace`, `PaperLib.FominKirillov.degProj`,
  `PaperLib.FominKirillov.exists_finset_sum_degProj`,
  `PaperLib.FominKirillov.permEquiv`, `PaperLib.FominKirillov.ydCoact`,
  `PaperLib.FominKirillov.instModuleMonoidAlgebra`,
  `PaperLib.FominKirillov.instComodule`, `PaperLib.FominKirillov.instYetterDrinfeldModule`,
  `PaperLib.FominKirillov.instIsYDAlgebra`, `PaperLib.FominKirillov.reverseLinear_mem_weightSpace`.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule (weightSpace weightProj mem_weightSpace)

namespace PaperLib

namespace FominKirillov

private lemma conjAct_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    NicholsAlgebra.conjAct σ (Equiv.swap i j) = Equiv.swap (σ i) (σ j) := by
  rw [NicholsAlgebra.conjAct_apply]
  refine Equiv.ext fun x ↦ ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  by_cases h1 : x = σ i
  · subst h1; simp
  · by_cases h2 : x = σ j
    · subst h2; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (by rw [← h, Equiv.apply_symm_apply]))
        (fun h ↦ h2 (by rw [← h, Equiv.apply_symm_apply])),
        Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.apply_symm_apply]

private noncomputable def conjAlg (K : Type*) [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MonoidAlgebra K (Equiv.Perm (Fin n)) →ₐ[K] MonoidAlgebra K (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.mapDomainAlgHom K K
    { toFun := NicholsAlgebra.conjAct σ, map_one' := by simp
      map_mul' := fun x y ↦ by simp [NicholsAlgebra.conjAct_mul_right] }

/-! ### 1. Ordered Edge Basis and Generating Yetter–Drinfeld Module -/

/-- An ordered edge `(i, j)` with `i < j` on `Fin n`, indexing the basis of `GenSpace K n`. -/
@[ext]
structure Edge (n : ℕ) : Type where
  /-- First vertex of the ordered edge. -/
  fst : Fin n
  /-- Second vertex of the ordered edge. -/
  snd : Fin n
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

namespace Edge

/-- The transposition `(i j) ∈ Perm (Fin n)` attached to an ordered edge `e = (i, j)`. -/
def perm {n : ℕ} (e : Edge n) : Equiv.Perm (Fin n) := Equiv.swap e.fst e.snd

lemma perm_def {n : ℕ} (e : Edge n) : e.perm = Equiv.swap e.fst e.snd := by rfl

@[simp] lemma perm_mul_self {n : ℕ} (e : Edge n) : e.perm * e.perm = 1 :=
  Equiv.swap_mul_self e.fst e.snd

@[simp] lemma perm_inv {n : ℕ} (e : Edge n) : e.perm⁻¹ = e.perm := Equiv.swap_inv e.fst e.snd

/-- The two-element support `{i, j} ⊆ Fin n` of an ordered edge `e = (i, j)`. -/
def support {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.fst, e.snd}

lemma support_def {n : ℕ} (e : Edge n) : e.support = {e.fst, e.snd} := by rfl

lemma fst_ne_snd {n : ℕ} (e : Edge n) : e.fst ≠ e.snd := ne_of_lt e.lt

end Edge

/-- The free `K`-module spanned by ordered edges `Edge n`, carrying the generating space of
`FominKirillovAlgebra K n`. -/
@[ext]
structure GenSpace (K : Type*) (n : ℕ) [CommRing K] where
  /-- Underlying finitely supported coefficient function on `Edge n`. -/
  toFinsupp : Edge n →₀ K

namespace GenSpace

section ModuleStructure

variable {K : Type*} [CommRing K] {n : ℕ}

instance instZero : Zero (GenSpace K n) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (GenSpace K n) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

noncomputable instance instNeg : Neg (GenSpace K n) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

noncomputable instance instSub : Sub (GenSpace K n) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

noncomputable instance instSMulNat : SMul ℕ (GenSpace K n) := ⟨fun m x ↦ ⟨m • x.toFinsupp⟩⟩

noncomputable instance instSMulInt : SMul ℤ (GenSpace K n) := ⟨fun m x ↦ ⟨m • x.toFinsupp⟩⟩

noncomputable instance instSMul : SMul K (GenSpace K n) := ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

noncomputable instance instSMulMulOpposite : SMul Kᵐᵒᵖ (GenSpace K n) :=
  ⟨fun r x ↦ ⟨r.unop • x.toFinsupp⟩⟩

@[simp] lemma toFinsupp_zero : (0 : GenSpace K n).toFinsupp = 0 := by rfl

@[simp] lemma toFinsupp_add (x y : GenSpace K n) : (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  by rfl

@[simp] lemma toFinsupp_neg (x : GenSpace K n) : (-x).toFinsupp = -x.toFinsupp := by rfl

@[simp] lemma toFinsupp_sub (x y : GenSpace K n) : (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  by rfl

@[simp] lemma toFinsupp_smul (r : K) (x : GenSpace K n) : (r • x).toFinsupp = r • x.toFinsupp :=
  by rfl

@[simp] lemma toFinsupp_op_smul (r : Kᵐᵒᵖ) (x : GenSpace K n) :
    (r • x).toFinsupp = r.unop • x.toFinsupp := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (GenSpace K n) :=
  Function.Injective.addCommGroup GenSpace.toFinsupp (fun _ _ h ↦ GenSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module K (GenSpace K n) :=
  Function.Injective.module K
    { toFun := GenSpace.toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ GenSpace.ext h) (fun _ _ ↦ rfl)

noncomputable instance instModuleMulOpposite : Module Kᵐᵒᵖ (GenSpace K n) where
  one_smul _ := GenSpace.ext (one_smul K _)
  mul_smul _ _ _ := GenSpace.ext (by simp [MulOpposite.unop_mul, mul_comm, mul_smul])
  smul_zero _ := GenSpace.ext (smul_zero _)
  smul_add _ _ _ := GenSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := GenSpace.ext (add_smul _ _ _)
  zero_smul _ := GenSpace.ext (zero_smul K _)

instance instIsCentralScalar : IsCentralScalar K (GenSpace K n) := ⟨fun _ _ ↦ GenSpace.ext rfl⟩

variable (K n) in
/-- Canonical `K`-linear equivalence `GenSpace K n ≃ₗ[K] (Edge n →₀ K)`. -/
def equivFinsupp : GenSpace K n ≃ₗ[K] (Edge n →₀ K) :=
  { toFun := GenSpace.toFinsupp, invFun := GenSpace.mk, left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma equivFinsupp_apply (v : GenSpace K n) :
    equivFinsupp K n v = v.toFinsupp := by rfl

@[simp, grind =] lemma equivFinsupp_symm_apply (f : Edge n →₀ K) :
    (equivFinsupp K n).symm f = ⟨f⟩ := by rfl

variable (K n) in
/-- Canonical `Edge n`-indexed `K`-basis of `GenSpace K n`. -/
noncomputable def basis : Module.Basis (Edge n) K (GenSpace K n) :=
  Module.Basis.ofRepr (equivFinsupp K n)

/-- Basis scalar multiple `r • e` in `GenSpace K n`. -/
noncomputable def single (e : Edge n) (r : K) : GenSpace K n := ⟨Finsupp.single e r⟩

lemma single_def (e : Edge n) (r : K) : single e r = ⟨Finsupp.single e r⟩ := by rfl

@[simp, grind =] lemma toFinsupp_single (e : Edge n) (r : K) :
    (single e r).toFinsupp = Finsupp.single e r := by rfl

@[simp] lemma basis_apply (e : Edge n) : basis K n e = single e (1 : K) := by rfl

@[simp] lemma single_zero (e : Edge n) : single e (0 : K) = 0 :=
  GenSpace.ext (Finsupp.single_zero e)

lemma single_add (e : Edge n) (r s : K) : single e (r + s) = single e r + single e s :=
  GenSpace.ext (Finsupp.single_add e r s)

@[simp] lemma smul_single (r s : K) (e : Edge n) : r • single e s = single e (r * s) :=
  GenSpace.ext (Finsupp.smul_single r e s)

lemma single_injective (e : Edge n) : Function.Injective (single (K := K) e) := fun _ _ h ↦ by
  simpa using congrArg (fun x : GenSpace K n ↦ x.toFinsupp e) h

/-- Signed generator `x_{i, j}` in `GenSpace K n`, antisymmetric in `i, j` and `0` on the
diagonal. -/
noncomputable def gen (i j : Fin n) : GenSpace K n :=
  if h : i < j then single ⟨i, j, h⟩ 1
  else if h' : j < i then -single ⟨j, i, h'⟩ 1
  else 0

lemma gen_def (i j : Fin n) :
    gen (K := K) i j =
      if h : i < j then single ⟨i, j, h⟩ 1
      else if h' : j < i then -single ⟨j, i, h'⟩ 1
      else 0 := by rfl

@[simp, grind =] lemma gen_self (i : Fin n) : gen (K := K) i i = 0 := by simp [gen]

@[simp, grind =] lemma gen_of_lt {i j : Fin n} (h : i < j) :
    gen (K := K) i j = single ⟨i, j, h⟩ 1 := by simp [gen, h]

lemma gen_of_gt {i j : Fin n} (h : j < i) :
    gen (K := K) i j = -single ⟨j, i, h⟩ 1 := by simp [gen, h, not_lt.mpr (le_of_lt h)]

/-- Antisymmetry `x_{j, i} = -x_{i, j}` of the signed generators of `GenSpace K n`. -/
theorem gen_swap (i j : Fin n) : gen (K := K) j i = -gen i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [gen_of_lt h, gen_of_gt h]
  · simp
  · rw [gen_of_lt h, gen_of_gt h, neg_neg]

/-- Every off-diagonal generator `GenSpace.gen i j` is nonzero over a nontrivial ring. -/
theorem gen_ne_zero [Nontrivial K] {i j : Fin n} (hij : i ≠ j) : gen (K := K) i j ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [gen_of_lt h]
    exact fun h0 ↦ one_ne_zero (single_injective ⟨i, j, h⟩ (h0.trans (single_zero _).symm))
  · rw [gen_of_gt h, ne_eq, neg_eq_zero]
    exact fun h0 ↦ one_ne_zero (single_injective ⟨j, i, h⟩ (h0.trans (single_zero _).symm))

/-- Extensionality for `K`-linear maps out of `GenSpace K n` on signed generators `gen i j`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M] {f g : GenSpace K n →ₗ[K] M}
    (h : ∀ i j : Fin n, f (gen i j) = g (gen i j)) : f = g :=
  (basis K n).ext fun e ↦ by rw [basis_apply, ← gen_of_lt e.lt]; exact h e.fst e.snd

/-- Construct a `K`-linear map out of `GenSpace K n` from its values on ordered edges `Edge n`. -/
noncomputable def liftEdge {M : Type*} [AddCommMonoid M] [Module K M] (f : Edge n → M) :
    GenSpace K n →ₗ[K] M :=
  (Finsupp.linearCombination K f).comp (equivFinsupp K n).toLinearMap

@[simp] lemma liftEdge_single {M : Type*} [AddCommMonoid M] [Module K M]
    (f : Edge n → M) (e : Edge n) (r : K) : liftEdge f (single e r) = r • f e :=
  Finsupp.linearCombination_single K r e

lemma liftEdge_gen_of_antisymm {M : Type*} [AddCommGroup M] [Module K M]
    (f : Fin n → Fin n → M) (hself : ∀ i, f i i = 0) (hswap : ∀ i j, f j i = -f i j)
    (i j : Fin n) :
    liftEdge (K := K) (fun e : Edge n ↦ f e.fst e.snd) (gen i j) = f i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [gen_of_lt h, liftEdge_single, one_smul]
  · rw [gen_self, map_zero, hself]
  · rw [gen_of_gt h, map_neg, liftEdge_single, one_smul, hswap, neg_neg]

end ModuleStructure

section YetterDrinfeld

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma permLinear_gen (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    liftEdge (K := K) (fun e : Edge n ↦ gen (K := K) (σ e.fst) (σ e.snd)) (gen i j) =
      gen (σ i) (σ j) :=
  liftEdge_gen_of_antisymm (fun a b ↦ gen (K := K) (σ a) (σ b))
    (fun a ↦ gen_self (σ a)) (fun a b ↦ gen_swap (σ a) (σ b)) i j

/-- Action of a permutation `σ ∈ Perm (Fin n)` on `GenSpace K n` as a `K`-linear automorphism
sending `gen i j ↦ gen (σ i) (σ j)`. -/
noncomputable def permEquiv (σ : Equiv.Perm (Fin n)) : GenSpace K n ≃ₗ[K] GenSpace K n :=
  LinearEquiv.ofLinearMap
    (liftEdge (K := K) (fun e : Edge n ↦ gen (K := K) (σ e.fst) (σ e.snd)))
    (liftEdge (K := K) (fun e : Edge n ↦ gen (K := K) (σ⁻¹ e.fst) (σ⁻¹ e.snd)))
    (linearMap_ext fun i j ↦ by simp [permLinear_gen])
    (linearMap_ext fun i j ↦ by simp [permLinear_gen])

@[simp, grind =] lemma permEquiv_single (σ : Equiv.Perm (Fin n)) (e : Edge n) (r : K) :
    permEquiv (K := K) σ (single e r) = r • gen (σ e.fst) (σ e.snd) := liftEdge_single _ e r

@[simp, grind =] lemma permEquiv_gen (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permEquiv (K := K) σ (gen i j) = gen (σ i) (σ j) := permLinear_gen σ i j

@[simp] lemma permEquiv_one :
    permEquiv (K := K) (1 : Equiv.Perm (Fin n)) = LinearEquiv.refl K _ :=
  LinearEquiv.toLinearMap_injective (linearMap_ext fun i j ↦ by simp)

lemma permEquiv_mul (σ τ : Equiv.Perm (Fin n)) (v : GenSpace K n) :
    permEquiv (K := K) (σ * τ) v = permEquiv σ (permEquiv τ v) :=
  LinearMap.congr_fun
    (linearMap_ext (f := (permEquiv (K := K) (σ * τ)).toLinearMap)
      (g := (permEquiv (K := K) σ).toLinearMap.comp (permEquiv (K := K) τ).toLinearMap)
      fun i j ↦ by simp) v

/-- Algebra representation `K[Perm (Fin n)] →ₐ[K] End_K(GenSpace K n)`. -/
noncomputable def repAlgHom :
    MonoidAlgebra K (Equiv.Perm (Fin n)) →ₐ[K] Module.End K (GenSpace K n) :=
  MonoidAlgebra.lift K (Module.End K (GenSpace K n)) (Equiv.Perm (Fin n))
    { toFun := fun σ ↦ (permEquiv (K := K) σ).toLinearMap
      map_one' := linearMap_ext fun i j ↦ by simp
      map_mul' := fun σ τ ↦ linearMap_ext fun i j ↦ by simp }

/-- Canonical `K[Perm (Fin n)]`-module structure on `GenSpace K n`. -/
noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra K (Equiv.Perm (Fin n))) (GenSpace K n) :=
  Module.compHom (GenSpace K n) (repAlgHom (K := K) (n := n)).toRingHom

/-- Scalar-tower compatibility between `K` and `K[Perm (Fin n)]` on `GenSpace K n`. -/
instance instIsScalarTowerMonoidAlgebra :
    IsScalarTower K (MonoidAlgebra K (Equiv.Perm (Fin n))) (GenSpace K n) where
  smul_assoc r a v := by change repAlgHom (r • a) v = r • repAlgHom a v; rw [map_smul]; rfl

@[simp] lemma single_one_smul_apply (σ : Equiv.Perm (Fin n)) (v : GenSpace K n) :
    MonoidAlgebra.single σ (1 : K) • v = permEquiv (K := K) σ v := by
  change repAlgHom (MonoidAlgebra.single σ (1 : K)) v = _; simp [repAlgHom]

lemma single_one_smul_gen (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    MonoidAlgebra.single σ (1 : K) • gen (K := K) i j = gen (σ i) (σ j) := by
  rw [single_one_smul_apply, permEquiv_gen]

/-- Coaction linear map `GenSpace K n →ₗ[K] GenSpace K n ⊗[K] K[Perm (Fin n)]`. -/
noncomputable def coactLinear :
    GenSpace K n →ₗ[K] GenSpace K n ⊗[K] MonoidAlgebra K (Equiv.Perm (Fin n)) :=
  liftEdge (fun e ↦ single e (1 : K) ⊗ₜ[K] MonoidAlgebra.single e.perm (1 : K))

lemma coactLinear_gen {i j : Fin n} (hij : i ≠ j) :
    coactLinear (gen (K := K) i j) =
      gen (K := K) i j ⊗ₜ[K] MonoidAlgebra.single (Equiv.swap i j) (1 : K) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [gen_of_lt h, coactLinear, liftEdge_single, one_smul, Edge.perm_def]
  · rw [gen_of_gt h, map_neg, coactLinear, liftEdge_single, one_smul, Edge.perm_def,
      Equiv.swap_comm, TensorProduct.neg_tmul]

/-- Canonical `K[Perm (Fin n)]`-comodule structure on `GenSpace K n`. -/
noncomputable instance instComodule :
    TauCeti.Comodule K (MonoidAlgebra K (Equiv.Perm (Fin n))) (GenSpace K n) where
  coact := coactLinear
  coassoc := linearMap_ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [coactLinear_gen hij]
  lTensor_counit_comp_coact := linearMap_ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [coactLinear_gen hij]

lemma single_mem_weightSpace (e : Edge n) (r : K) :
    single e r ∈ weightSpace K (Equiv.Perm (Fin n)) (GenSpace K n) e.perm := by
  rw [mem_weightSpace]; change coactLinear (single e r) = _
  rw [coactLinear, liftEdge_single, TensorProduct.smul_tmul', smul_single, mul_one]

/-- Every off-diagonal generator `GenSpace.gen i j` lies in the `Equiv.swap i j`-weight space. -/
theorem gen_mem_weightSpace {i j : Fin n} (hij : i ≠ j) :
    gen (K := K) i j ∈ weightSpace K (Equiv.Perm (Fin n)) (GenSpace K n) (Equiv.swap i j) := by
  rw [mem_weightSpace]; exact coactLinear_gen hij

/-- `GenSpace K n` is a group Yetter–Drinfeld module over `K[Perm (Fin n)]`. -/
instance instYetterDrinfeldModule :
    NicholsAlgebra.YetterDrinfeldModule K (Equiv.Perm (Fin n)) (GenSpace K n) where
  smul_mem_weightSpace σ h v hv := by
    have heq : coactLinear.comp (permEquiv (K := K) σ).toLinearMap =
        (TensorProduct.map (permEquiv (K := K) σ).toLinearMap (conjAlg K σ).toLinearMap).comp
          coactLinear := linearMap_ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, permEquiv_gen, coactLinear_gen hσ,
          coactLinear_gen hij, TensorProduct.map_tmul]
        congr 1; simp [conjAlg, MonoidAlgebra.mapDomainAlgHom_apply, conjAct_swap]
    rw [mem_weightSpace] at hv ⊢; rw [single_one_smul_apply]
    change coactLinear (permEquiv (K := K) σ v) = _; change coactLinear v = _ at hv
    rw [show coactLinear (permEquiv (K := K) σ v) = _ from LinearMap.congr_fun heq v,
      LinearMap.comp_apply, hv, TensorProduct.map_tmul]
    congr 1; simp [conjAlg, MonoidAlgebra.mapDomainAlgHom_apply]

end YetterDrinfeld

end GenSpace

/-! ### 2. Presentation and Universal Property of `FominKirillovAlgebra` -/

/-- The defining quadratic relations of the Fomin–Kirillov algebra $\mathcal{E}_n$ in
`TensorAlgebra K (GenSpace K n)`. -/
inductive Rel (K : Type*) [CommRing K] (n : ℕ) :
    TensorAlgebra K (GenSpace K n) → TensorAlgebra K (GenSpace K n) → Prop
  | sq {i j : Fin n} (hij : i ≠ j) :
      Rel K n (TensorAlgebra.ι K (GenSpace.gen i j) * TensorAlgebra.ι K (GenSpace.gen i j)) 0
  | comm {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) :
      Rel K n (TensorAlgebra.ι K (GenSpace.gen i j) * TensorAlgebra.ι K (GenSpace.gen k l))
        (TensorAlgebra.ι K (GenSpace.gen k l) * TensorAlgebra.ι K (GenSpace.gen i j))
  | threeTerm {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      Rel K n
        (TensorAlgebra.ι K (GenSpace.gen i j) * TensorAlgebra.ι K (GenSpace.gen j k) +
          TensorAlgebra.ι K (GenSpace.gen j k) * TensorAlgebra.ι K (GenSpace.gen k i) +
          TensorAlgebra.ι K (GenSpace.gen k i) * TensorAlgebra.ι K (GenSpace.gen i j)) 0

/-- The Fomin–Kirillov quadratic algebra $\mathcal{E}_n$ over a commutative ring `K`. -/
abbrev FominKirillovAlgebra (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  RingQuot (Rel K n)

section BasicPresentation

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
/-- Canonical quotient `K`-algebra map `TensorAlgebra K (GenSpace K n) →ₐ[K] E_n`. -/
noncomputable def mk : TensorAlgebra K (GenSpace K n) →ₐ[K] FominKirillovAlgebra K n :=
  RingQuot.mkAlgHom K (Rel K n)

theorem mk_surjective : Function.Surjective (mk K n) := RingQuot.mkAlgHom_surjective K (Rel K n)

variable (K n) in
/-- Canonical `K`-linear embedding of the generating edge space into `FominKirillovAlgebra K n`. -/
noncomputable def ι : GenSpace K n →ₗ[K] FominKirillovAlgebra K n :=
  (mk K n).toLinearMap.comp (TensorAlgebra.ι K)

@[simp] lemma mk_ι (v : GenSpace K n) : mk K n (TensorAlgebra.ι K v) = ι K n v := by rfl

/-- Signed algebra generator `x_{i, j} ∈ FominKirillovAlgebra K n`. -/
noncomputable def gen (i j : Fin n) : FominKirillovAlgebra K n := ι K n (GenSpace.gen i j)

lemma gen_def (i j : Fin n) : gen (K := K) i j = ι K n (GenSpace.gen i j) := by rfl

@[simp, grind =] lemma gen_self (i : Fin n) : gen (K := K) i i = 0 := by simp [gen]

/-- Antisymmetry `x_{j, i} = -x_{i, j}` of the generators in `FominKirillovAlgebra K n`. -/
theorem gen_swap (i j : Fin n) : gen (K := K) j i = -gen i j := by
  rw [gen, GenSpace.gen_swap, map_neg, gen]

/-- Square-zero relation `x_{i, j}^2 = 0` in `FominKirillovAlgebra K n`. -/
@[simp, grind =] theorem gen_mul_self (i j : Fin n) : gen (K := K) i j * gen i j = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · simpa [mk, gen, ι] using RingQuot.mkAlgHom_rel K (Rel.sq (K := K) hij)

/-- Commutation relation `x_{i, j} x_{k, l} = x_{k, l} x_{i, j}` for disjoint index pairs. -/
theorem gen_comm_of_disjoint {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    gen (K := K) i j * gen k l = gen k l * gen i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hkl : k = l
    · subst hkl; simp
    · simpa [mk, gen, ι] using RingQuot.mkAlgHom_rel K (Rel.comm (K := K) hij hkl hik hil hjk hjl)

/-- Three-term quadratic relation `x_{i, j} x_{j, k} + x_{j, k} x_{k, i} + x_{k, i} x_{i, j} = 0`
in `FominKirillovAlgebra K n`. -/
theorem gen_three_term (i j k : Fin n) :
    gen (K := K) i j * gen j k + gen j k * gen k i + gen k i * gen i j = 0 := by
  by_cases hij : i = j
  · subst hij; simp [gen_swap k i]
  · by_cases hjk : j = k
    · subst hjk; simp [gen_swap j i]
    · by_cases hki : k = i
      · subst hki; simp [gen_swap k j]
      · simpa [mk, gen, ι] using RingQuot.mkAlgHom_rel K (Rel.threeTerm (K := K) hij hjk hki)

/-- Universal lifting of a `K`-linear map `GenSpace K n →ₗ[K] A` satisfying the three
Fomin–Kirillov quadratic relations to a `K`-algebra homomorphism. -/
noncomputable def liftLinear {A : Type*} [Ring A] [Algebra K A]
    (f : GenSpace K n →ₗ[K] A)
    (hsq : ∀ {i j : Fin n}, i ≠ j → f (GenSpace.gen i j) * f (GenSpace.gen i j) = 0)
    (hcomm : ∀ {i j k l : Fin n}, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      f (GenSpace.gen i j) * f (GenSpace.gen k l) = f (GenSpace.gen k l) * f (GenSpace.gen i j))
    (hthree : ∀ {i j k : Fin n}, i ≠ j → j ≠ k → k ≠ i →
      f (GenSpace.gen i j) * f (GenSpace.gen j k) +
        f (GenSpace.gen j k) * f (GenSpace.gen k i) +
        f (GenSpace.gen k i) * f (GenSpace.gen i j) = 0) :
    FominKirillovAlgebra K n →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K f, fun _ _ hr ↦ by
    cases hr with
    | sq hij => simpa using hsq hij
    | comm hij hkl hik hil hjk hjl => simpa using hcomm hij hkl hik hil hjk hjl
    | threeTerm hij hjk hki => simpa using hthree hij hjk hki⟩

@[simp] lemma liftLinear_ι {A : Type*} [Ring A] [Algebra K A]
    (f : GenSpace K n →ₗ[K] A) (hsq hcomm hthree) (v : GenSpace K n) :
    liftLinear f hsq hcomm hthree (ι K n v) = f v := by
  change RingQuot.liftAlgHom K _ (RingQuot.mkAlgHom K (Rel K n) (TensorAlgebra.ι K v)) = f v
  simp

@[simp] lemma liftLinear_gen {A : Type*} [Ring A] [Algebra K A]
    (f : GenSpace K n →ₗ[K] A) (hsq hcomm hthree) (i j : Fin n) :
    liftLinear f hsq hcomm hthree (gen i j) = f (GenSpace.gen i j) :=
  liftLinear_ι f hsq hcomm hthree (GenSpace.gen i j)

/-- Universal lifting of a family `f : Fin n → Fin n → A` satisfying the diagonal, antisymmetry,
and Fomin–Kirillov quadratic relations to a `K`-algebra homomorphism. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra K A]
    (f : Fin n → Fin n → A) (hself : ∀ i, f i i = 0) (hswap : ∀ i j, f j i = -f i j)
    (hsq : ∀ {i j : Fin n}, i ≠ j → f i j * f i j = 0)
    (hcomm : ∀ {i j k l : Fin n}, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      f i j * f k l = f k l * f i j)
    (hthree : ∀ {i j k : Fin n}, i ≠ j → j ≠ k → k ≠ i →
      f i j * f j k + f j k * f k i + f k i * f i j = 0) :
    FominKirillovAlgebra K n →ₐ[K] A :=
  liftLinear (GenSpace.liftEdge (fun e : Edge n ↦ f e.fst e.snd))
    (fun hij ↦ by simp only [GenSpace.liftEdge_gen_of_antisymm f hself hswap]; exact hsq hij)
    (fun hij hkl hik hil hjk hjl ↦ by
      simp only [GenSpace.liftEdge_gen_of_antisymm f hself hswap]
      exact hcomm hij hkl hik hil hjk hjl)
    (fun hij hjk hki ↦ by
      simp only [GenSpace.liftEdge_gen_of_antisymm f hself hswap]; exact hthree hij hjk hki)

lemma lift_gen {A : Type*} [Ring A] [Algebra K A]
    (f : Fin n → Fin n → A) (hself hswap hsq hcomm hthree) (i j : Fin n) :
    lift (K := K) f hself hswap hsq hcomm hthree (gen (K := K) i j) = f i j := by
  rw [lift, liftLinear_gen, GenSpace.liftEdge_gen_of_antisymm f hself hswap]

/-- Extensionality for `K`-algebra homomorphisms out of `FominKirillovAlgebra K n` on `ι`. -/
theorem algHom_ext_ι {A : Type*} [Semiring A] [Algebra K A]
    {f g : FominKirillovAlgebra K n →ₐ[K] A}
    (h : ∀ v : GenSpace K n, f (ι K n v) = g (ι K n v)) : f = g := by
  apply RingQuot.ringQuot_ext'; exact TensorAlgebra.hom_ext (LinearMap.ext h)

/-- Extensionality for `K`-algebra homomorphisms out of `FominKirillovAlgebra K n` on signed
generators `gen i j`. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra K A]
    {f g : FominKirillovAlgebra K n →ₐ[K] A}
    (h : ∀ i j : Fin n, f (gen i j) = g (gen i j)) : f = g :=
  algHom_ext_ι fun v ↦
    LinearMap.congr_fun
      (GenSpace.linearMap_ext (f := f.toLinearMap.comp (ι K n))
        (g := g.toLinearMap.comp (ι K n)) fun i j ↦ h i j) v

/-- Algebra induction principle for `FominKirillovAlgebra K n` generated by scalars and ordered
edge generators `gen i j` with `i < j`. -/
@[elab_as_elim]
theorem FominKirillovAlgebra.inductionOn {motive : FominKirillovAlgebra K n → Prop}
    (algebraMap : ∀ r : K, motive (algebraMap K (FominKirillovAlgebra K n) r))
    (gen : ∀ {i j : Fin n}, i < j → motive (gen i j))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (a : FominKirillovAlgebra K n) : motive a := by
  obtain ⟨u, rfl⟩ := mk_surjective a
  induction u using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact algebraMap r
  | ι v =>
    rw [mk_ι]
    have hv : v = ∑ e ∈ v.toFinsupp.support, v.toFinsupp e • GenSpace.gen e.fst e.snd := by
      apply (GenSpace.equivFinsupp K n).injective
      rw [map_sum, GenSpace.equivFinsupp_apply]
      conv_lhs => rw [← Finsupp.sum_single v.toFinsupp, Finsupp.sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [GenSpace.gen_of_lt e.lt]
    rw [hv, map_sum]
    refine Finset.induction_on v.toFinsupp.support (by simpa using algebraMap 0) fun e s he ih ↦ ?_
    rw [Finset.sum_insert he, map_smul, Algebra.smul_def]
    exact add _ _ (mul _ _ (algebraMap _) (gen e.lt)) ih
  | mul x y ihx ihy => rw [map_mul]; exact mul _ _ ihx ihy
  | add x y ihx ihy => rw [map_add]; exact add _ _ ihx ihy

end BasicPresentation

/-! ### 3. Counit, Trivial-Square-Zero Witness, and Word Reversal -/

section CounitAndReversal

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
/-- Augmentation counit `FominKirillovAlgebra K n →ₐ[K] K` killing every generator. -/
noncomputable def counit : FominKirillovAlgebra K n →ₐ[K] K :=
  liftLinear (0 : GenSpace K n →ₗ[K] K)
    (fun _ ↦ by simp) (fun _ _ _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp] lemma counit_ι (v : GenSpace K n) : counit K n (ι K n v) = 0 := liftLinear_ι _ _ _ _ v

@[simp] lemma counit_gen (i j : Fin n) : counit K n (gen i j) = 0 := liftLinear_gen _ _ _ _ i j

lemma counit_algebraMap (r : K) :
    counit K n (algebraMap K (FominKirillovAlgebra K n) r) = r := AlgHom.commutes (counit K n) r

variable (K n) in
/-- Augmentation algebra map into the trivial square-zero extension `K ⊕ GenSpace K n`,
witnessing injectivity of `ι K n`. -/
noncomputable def augExt : FominKirillovAlgebra K n →ₐ[K] TrivSqZeroExt K (GenSpace K n) :=
  liftLinear (TrivSqZeroExt.inrHom K (GenSpace K n))
    (fun _ ↦ TrivSqZeroExt.inr_mul_inr K _ _)
    (fun _ _ _ _ _ _ ↦ by simp [TrivSqZeroExt.inr_mul_inr])
    (fun _ _ _ ↦ by simp [TrivSqZeroExt.inr_mul_inr])

@[simp] lemma augExt_ι (v : GenSpace K n) : augExt K n (ι K n v) = TrivSqZeroExt.inr v :=
  liftLinear_ι _ _ _ _ v

@[simp] lemma augExt_gen (i j : Fin n) :
    augExt K n (gen i j) = TrivSqZeroExt.inr (GenSpace.gen i j) := liftLinear_gen _ _ _ _ i j

/-- The canonical embedding `ι K n : GenSpace K n →ₗ[K] FominKirillovAlgebra K n` is injective. -/
theorem ι_injective : Function.Injective (ι K n) := fun _ _ h ↦ by
  simpa using congrArg (fun x ↦ TrivSqZeroExt.snd (augExt K n x)) h

/-- Over a nontrivial commutative ring `K`, `FominKirillovAlgebra K n` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (FominKirillovAlgebra K n) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := K) (by simpa using congrArg (counit K n) h)⟩⟩

/-- Every off-diagonal generator `gen i j` is nonzero over a nontrivial ring `K`. -/
theorem gen_ne_zero [Nontrivial K] {i j : Fin n} (hij : i ≠ j) :
    gen (K := K) i j ≠ 0 := fun h ↦
  GenSpace.gen_ne_zero hij (ι_injective (by simpa [gen] using h))

variable (K n) in
/-- Word-reversal algebra homomorphism `E_n →ₐ[K] E_nᵐᵒᵖ` fixing every generator `gen i j`. -/
noncomputable def reverse : FominKirillovAlgebra K n →ₐ[K] (FominKirillovAlgebra K n)ᵐᵒᵖ :=
  lift (fun i j ↦ MulOpposite.op (gen (K := K) i j))
    (fun i ↦ by simp) (fun i j ↦ by rw [gen_swap, MulOpposite.op_neg])
    (fun _ ↦ by rw [← MulOpposite.op_mul, gen_mul_self, MulOpposite.op_zero])
    (fun _ _ hik hil hjk hjl ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, gen_comm_of_disjoint hik hil hjk hjl])
    (fun {i j k} _ _ _ ↦ by
      simp only [← MulOpposite.op_mul, ← MulOpposite.op_add, ← MulOpposite.op_zero]
      congr 1
      have hswap2 : ∀ a b c : Fin n, gen (K := K) a b * gen c a = gen b a * gen a c :=
        fun a b c ↦ by rw [gen_swap a b, gen_swap c a, neg_mul_neg]
      rw [hswap2 j k i, hswap2 k i j, hswap2 i j k]
      calc
        _ = gen (K := K) k j * gen j i + gen j i * gen i k + gen i k * gen k j := by abel
        _ = 0 := gen_three_term k j i)

@[simp] lemma reverse_gen (i j : Fin n) :
    reverse K n (gen i j) = MulOpposite.op (gen i j) := lift_gen _ _ _ _ _ _ i j

@[simp] lemma reverse_ι (v : GenSpace K n) :
    reverse K n (ι K n v) = MulOpposite.op (ι K n v) :=
  LinearMap.congr_fun
    (GenSpace.linearMap_ext (f := (reverse K n).toLinearMap.comp (ι K n))
      (g := (MulOpposite.opLinearEquiv K).toLinearMap.comp (ι K n)) fun i j ↦ by
        change reverse K n (gen i j) = MulOpposite.op (gen i j); exact reverse_gen i j) v

variable (K n) in
/-- Word-reversal `K`-linear anti-involution on `FominKirillovAlgebra K n`. -/
noncomputable def reverseLinear : FominKirillovAlgebra K n →ₗ[K] FominKirillovAlgebra K n :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp (reverse K n).toLinearMap

@[simp] lemma reverseLinear_one : reverseLinear K n 1 = 1 := by simp [reverseLinear]

@[simp] lemma reverseLinear_algebraMap (r : K) :
    reverseLinear K n (algebraMap K (FominKirillovAlgebra K n) r) =
      algebraMap K (FominKirillovAlgebra K n) r := by simp [reverseLinear]

@[simp] lemma reverseLinear_ι (v : GenSpace K n) :
    reverseLinear K n (ι K n v) = ι K n v := by simp [reverseLinear]

@[simp] lemma reverseLinear_gen (i j : Fin n) :
    reverseLinear K n (gen i j) = gen i j := by simp [reverseLinear]

/-- Word reversal reverses multiplication order: `rev (a * b) = rev b * rev a`. -/
theorem reverseLinear_mul (a b : FominKirillovAlgebra K n) :
    reverseLinear K n (a * b) = reverseLinear K n b * reverseLinear K n a := by simp [reverseLinear]

/-- Word reversal is an involution: `rev (rev a) = a`. -/
@[simp] theorem reverseLinear_reverseLinear (a : FominKirillovAlgebra K n) :
    reverseLinear K n (reverseLinear K n a) = a := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp
  | gen _ => simp
  | mul _ _ ihx ihy => rw [reverseLinear_mul, reverseLinear_mul, ihx, ihy]
  | add _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]

theorem reverseLinear_involutive : Function.Involutive (reverseLinear K n) :=
  reverseLinear_reverseLinear

@[simp] lemma counit_reverseLinear (a : FominKirillovAlgebra K n) :
    counit K n (reverseLinear K n a) = counit K n a := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp
  | gen _ => simp
  | mul _ _ ihx ihy => rw [reverseLinear_mul, map_mul, map_mul, ihx, ihy, mul_comm]
  | add _ _ ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

end CounitAndReversal

/-! ### 4. Comodule Helpers, `ℕ`-Grading, and `Perm (Fin n)` Yetter–Drinfeld Algebra -/

section ComoduleHelpers

variable {K M : Type*} [CommRing K] [Monoid M] {n : ℕ}

/-- Coassociativity for any algebra coaction `E_n →ₐ[K] E_n ⊗[K] K[M]` sending generators to
group-like pure tensors. -/
theorem coassoc_of_algHom
    (ρ : FominKirillovAlgebra K n →ₐ[K] FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K M)
    (hgen : ∀ {i j : Fin n}, i ≠ j →
      ∃ m : M, ρ (gen i j) = gen i j ⊗ₜ[K] MonoidAlgebra.single m (1 : K)) :
    (TensorProduct.assoc K (FominKirillovAlgebra K n) (MonoidAlgebra K M)
        (MonoidAlgebra K M)).toLinearMap ∘ₗ
      (ρ.toLinearMap.rTensor (MonoidAlgebra K M) ∘ₗ ρ.toLinearMap) =
    (Coalgebra.comul (R := K)).lTensor (FominKirillovAlgebra K n) ∘ₗ ρ.toLinearMap := by
  let lhs := (Algebra.TensorProduct.assoc K K K (FominKirillovAlgebra K n)
      (MonoidAlgebra K M) (MonoidAlgebra K M)).toAlgHom.comp
    ((Algebra.TensorProduct.map ρ (AlgHom.id K (MonoidAlgebra K M))).comp ρ)
  let rhs := (Algebra.TensorProduct.map (AlgHom.id K (FominKirillovAlgebra K n))
      (Bialgebra.comulAlgHom K (MonoidAlgebra K M))).comp ρ
  have heq : lhs = rhs := algHom_ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · obtain ⟨m, hm⟩ := hgen hij; simp [lhs, rhs, hm]
  refine LinearMap.ext fun a ↦ Eq.trans (AlgHom.congr_fun heq a) ?_
  change Algebra.TensorProduct.map (AlgHom.id K _)
      (Bialgebra.comulAlgHom K (MonoidAlgebra K M)) (ρ a) =
    (Coalgebra.comul (R := K)).lTensor (FominKirillovAlgebra K n) (ρ a)
  induction ρ a using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h1 h2 => simp only [map_add, h1, h2]

/-- Counitality for any algebra coaction `E_n →ₐ[K] E_n ⊗[K] K[M]` sending generators to
group-like pure tensors. -/
theorem counit_of_algHom
    (ρ : FominKirillovAlgebra K n →ₐ[K] FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K M)
    (hgen : ∀ {i j : Fin n}, i ≠ j →
      ∃ m : M, ρ (gen i j) = gen i j ⊗ₜ[K] MonoidAlgebra.single m (1 : K)) :
    (Coalgebra.counit (R := K)).lTensor (FominKirillovAlgebra K n) ∘ₗ ρ.toLinearMap =
      (TensorProduct.mk K (FominKirillovAlgebra K n) K).flip 1 := by
  let lhs := (Algebra.TensorProduct.map (AlgHom.id K (FominKirillovAlgebra K n))
      (Bialgebra.counitAlgHom K (MonoidAlgebra K M))).comp ρ
  let rhs : FominKirillovAlgebra K n →ₐ[K] FominKirillovAlgebra K n ⊗[K] K :=
    Algebra.TensorProduct.includeLeft
  have heq : lhs = rhs := algHom_ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · obtain ⟨m, hm⟩ := hgen hij; simp [lhs, rhs, hm]
  refine LinearMap.ext fun a ↦ Eq.trans ?_ (AlgHom.congr_fun heq a)
  change (Coalgebra.counit (R := K)).lTensor (FominKirillovAlgebra K n) (ρ a) =
    Algebra.TensorProduct.map (AlgHom.id K _)
      (Bialgebra.counitAlgHom K (MonoidAlgebra K M)) (ρ a)
  induction ρ a using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h1 h2 => simp only [map_add, h1, h2]

private lemma counit_eq_zero_of_coact_eq_of_ne_one
    (ρ : FominKirillovAlgebra K n →ₐ[K] FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K M)
    (hgen : ∀ {i j : Fin n}, i ≠ j →
      ∃ m : M, ρ (gen i j) = gen i j ⊗ₜ[K] MonoidAlgebra.single m (1 : K))
    {m : M} (hm : m ≠ 1) {a : FominKirillovAlgebra K n}
    (ha : ρ a = a ⊗ₜ[K] MonoidAlgebra.single m (1 : K)) : counit K n a = 0 := by
  classical
  let lhs := (Algebra.TensorProduct.lid K (MonoidAlgebra K M)).toAlgHom.comp
    ((Algebra.TensorProduct.map (counit K n) (AlgHom.id K (MonoidAlgebra K M))).comp ρ)
  let rhs := (Algebra.ofId K (MonoidAlgebra K M)).comp (counit K n)
  have heq : lhs = rhs := algHom_ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · obtain ⟨g, hg⟩ := hgen hij; simp [lhs, rhs, hg]
  have hval := congrArg (fun x : MonoidAlgebra K M ↦ x.coeff m) (AlgHom.congr_fun heq a)
  have hl : (lhs a).coeff m = counit K n a := by
    simp [lhs, ha, Algebra.TensorProduct.map_tmul]
  have hr : (rhs a).coeff m = 0 := by
    simp only [rhs, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne hm
  exact hl.symm.trans (hval.trans hr)

private lemma coact_reverse_eq_map
    (ρ : FominKirillovAlgebra K n →ₐ[K] FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K M)
    (ψ : MonoidAlgebra K M →ₗ[K] MonoidAlgebra K M)
    (h1 : ψ 1 = 1) (hmul : ∀ c₁ c₂, ψ (c₁ * c₂) = ψ c₂ * ψ c₁)
    (hgen : ∀ {i j : Fin n}, i < j →
      ρ (gen i j) = TensorProduct.map (reverseLinear K n) ψ (ρ (gen i j)))
    (a : FominKirillovAlgebra K n) :
    ρ (reverseLinear K n a) = TensorProduct.map (reverseLinear K n) ψ (ρ a) := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ =>
    rw [reverseLinear_algebraMap, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
      TensorProduct.map_tmul, reverseLinear_algebraMap, h1]
  | gen h => rw [reverseLinear_gen]; exact hgen h
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y ihx ihy =>
    rw [reverseLinear_mul, map_mul, ihx, ihy, map_mul]
    induction ρ x using TensorProduct.inductionOn with
    | tmul _ _ =>
      induction ρ y using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          reverseLinear_mul, hmul]
      | add _ _ h1 h2 => simp only [map_add, add_mul, mul_add, h1, h2]
    | add _ _ h1 h2 => simp only [map_add, mul_add, add_mul, h1, h2]

end ComoduleHelpers

section NatGrading

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
/-- Degree coaction `E_n →ₐ[K] E_n ⊗[K] K[Multiplicative ℤ]` placing generators in degree `1`. -/
@[expose] noncomputable def degCoact :
    FominKirillovAlgebra K n →ₐ[K]
      FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K (Multiplicative ℤ) :=
  lift (fun i j ↦ gen (K := K) i j ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)
    (fun i ↦ by simp) (fun i j ↦ by rw [gen_swap, TensorProduct.neg_tmul])
    (fun _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
    (fun _ _ hik hil hjk hjl ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul]; rw [gen_comm_of_disjoint hik hil hjk hjl])
    (fun {i j k} _ _ _ ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.add_tmul]
      rw [gen_three_term, TensorProduct.zero_tmul])

@[simp] lemma degCoact_gen (i j : Fin n) :
    degCoact K n (gen i j) =
      gen (K := K) i j ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 :=
  lift_gen _ _ _ _ _ _ i j

variable (K n) in
/-- `Multiplicative ℤ`-comodule encoding the canonical `ℕ`-grading on `FominKirillovAlgebra K n`. -/
@[expose, instance_reducible] noncomputable def degComodule :
    TauCeti.Comodule K (MonoidAlgebra K (Multiplicative ℤ)) (FominKirillovAlgebra K n) where
  coact := (degCoact K n).toLinearMap
  coassoc := coassoc_of_algHom (degCoact K n)
    (fun _ ↦ ⟨Multiplicative.ofAdd (1 : ℤ), degCoact_gen _ _⟩)
  lTensor_counit_comp_coact := counit_of_algHom (degCoact K n)
    (fun _ ↦ ⟨Multiplicative.ofAdd (1 : ℤ), degCoact_gen _ _⟩)

variable (K n) in
/-- Homogeneous degree-`d` submodule of `FominKirillovAlgebra K n`. -/
noncomputable def degSpace (d : ℕ) : Submodule K (FominKirillovAlgebra K n) :=
  let _ := degComodule K n
  weightSpace K (Multiplicative ℤ) (FominKirillovAlgebra K n) (Multiplicative.ofAdd (d : ℤ))

variable (K n) in
/-- Homogeneous degree-`d` projection on `FominKirillovAlgebra K n`. -/
@[expose] noncomputable def degProj (d : ℕ) :
    FominKirillovAlgebra K n →ₗ[K] FominKirillovAlgebra K n :=
  let _ := degComodule K n
  weightProj K (Multiplicative ℤ) (FominKirillovAlgebra K n) (Multiplicative.ofAdd (d : ℤ))

lemma mem_degSpace_iff {d : ℕ} {a : FominKirillovAlgebra K n} :
    a ∈ degSpace K n d ↔
      degCoact K n a = a ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (d : ℤ)) (1 : K) := by
  let _ := degComodule K n; exact mem_weightSpace (R := K) (G := Multiplicative ℤ)

theorem one_mem_degSpace : (1 : FominKirillovAlgebra K n) ∈ degSpace K n 0 := by
  rw [mem_degSpace_iff, map_one]; rfl

theorem algebraMap_mem_degSpace_zero (r : K) :
    algebraMap K (FominKirillovAlgebra K n) r ∈ degSpace K n 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem_degSpace

theorem gen_mem_degSpace (i j : Fin n) : gen (K := K) i j ∈ degSpace K n 1 := by
  rw [mem_degSpace_iff, degCoact_gen]; simp

theorem ι_mem_degSpace (v : GenSpace K n) : ι K n v ∈ degSpace K n 1 := by
  have heq : (degCoact K n).toLinearMap.comp (ι K n) =
      ((TensorProduct.mk K (FominKirillovAlgebra K n)
          (MonoidAlgebra K (Multiplicative ℤ))).flip
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : K))).comp (ι K n) :=
    GenSpace.linearMap_ext fun i j ↦ by
      change degCoact K n (gen i j) =
        gen i j ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1
      exact degCoact_gen i j
  rw [mem_degSpace_iff]; simpa using LinearMap.congr_fun heq v

theorem mul_mem_degSpace {d₁ d₂ : ℕ} {a b : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d₁) (hb : b ∈ degSpace K n d₂) :
    a * b ∈ degSpace K n (d₁ + d₂) := by
  rw [mem_degSpace_iff] at ha hb ⊢
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
    one_mul, ← ofAdd_add, Nat.cast_add]

theorem degProj_mem_degSpace (d : ℕ) (a : FominKirillovAlgebra K n) :
    degProj K n d a ∈ degSpace K n d := by
  let _ := degComodule K n
  exact TauCeti.Comodule.weightProj_mem_weightSpace (R := K) (G := Multiplicative ℤ) _ a

@[simp] theorem degProj_of_mem {d : ℕ} {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d) : degProj K n d a = a := by
  let _ := degComodule K n; exact TauCeti.Comodule.weightProj_of_mem ha

theorem degProj_of_mem_of_ne {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d₂) : degProj K n d₁ a = 0 := by
  let _ := degComodule K n
  exact TauCeti.Comodule.weightProj_of_mem_of_ne
    (fun h ↦ hne (by simpa using congrArg Multiplicative.toAdd h)) ha

private lemma sum_degProj_eq_self_of_mem {k N : ℕ} (hk : k ≤ N) {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n k) : ∑ d ∈ Finset.range (N + 1), degProj K n d a = a := by
  rw [Finset.sum_eq_single k (fun _ _ hdk ↦ degProj_of_mem_of_ne hdk ha)
    (fun hk' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'), degProj_of_mem ha]

private lemma sum_degProj_mono {M N : ℕ} (hMN : M ≤ N) {a : FominKirillovAlgebra K n}
    (ha : a = ∑ d ∈ Finset.range (M + 1), degProj K n d a) :
    a = ∑ d ∈ Finset.range (N + 1), degProj K n d a := by
  conv_lhs => rw [ha]
  rw [Finset.sum_congr rfl fun k hk ↦ (sum_degProj_eq_self_of_mem
      (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hMN)
      (degProj_mem_degSpace k a)).symm, Finset.sum_comm]
  simp_rw [← map_sum, ← ha]

/-- Every element of `FominKirillovAlgebra K n` is a finite sum of its homogeneous degree
projections `degProj K n d a` over `Finset.range (N + 1)`. -/
theorem exists_finset_sum_degProj (a : FominKirillovAlgebra K n) :
    ∃ N : ℕ, a = ∑ d ∈ Finset.range (N + 1), degProj K n d a := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap r =>
    exact ⟨0, (sum_degProj_eq_self_of_mem le_rfl (algebraMap_mem_degSpace_zero r)).symm⟩
  | gen _ => exact ⟨1, (sum_degProj_eq_self_of_mem le_rfl (gen_mem_degSpace _ _)).symm⟩
  | add _ _ ihx ihy =>
    obtain ⟨N₁, hx⟩ := ihx; obtain ⟨N₂, hy⟩ := ihy
    refine ⟨max N₁ N₂, ?_⟩
    simp_rw [map_add, Finset.sum_add_distrib]
    rw [← sum_degProj_mono (le_max_left _ _) hx, ← sum_degProj_mono (le_max_right _ _) hy]
  | mul x y ihx ihy =>
    obtain ⟨N₁, hx⟩ := ihx; obtain ⟨N₂, hy⟩ := ihy
    refine ⟨N₁ + N₂, ?_⟩
    calc
      x * y = ∑ d₁ ∈ Finset.range (N₁ + 1), ∑ d₂ ∈ Finset.range (N₂ + 1),
            degProj K n d₁ x * degProj K n d₂ y := by
          conv_lhs => rw [hx, hy]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ d₁ ∈ Finset.range (N₁ + 1), ∑ d₂ ∈ Finset.range (N₂ + 1),
            ∑ d ∈ Finset.range (N₁ + N₂ + 1),
              degProj K n d (degProj K n d₁ x * degProj K n d₂ y) :=
          Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦
            (sum_degProj_eq_self_of_mem
              (Nat.add_le_add (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁))
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂)))
              (mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace d₂ y))).symm
      _ = ∑ d ∈ Finset.range (N₁ + N₂ + 1), degProj K n d (x * y) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          simp_rw [← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← hx, ← hy]

/-- Homogeneous elements of strictly positive degree lie in the kernel of `counit`. -/
theorem counit_eq_zero_of_mem_degSpace {d : ℕ} (hd : d ≠ 0) {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d) : counit K n a = 0 :=
  counit_eq_zero_of_coact_eq_of_ne_one (degCoact K n)
    (fun _ ↦ ⟨Multiplicative.ofAdd (1 : ℤ), degCoact_gen _ _⟩)
    (fun h ↦ hd (by simpa using congrArg Multiplicative.toAdd h)) (mem_degSpace_iff.mp ha)

/-- Degree-`0` projection equals the scalar embedding of `counit`. -/
theorem degProj_zero_eq_counit (a : FominKirillovAlgebra K n) :
    degProj K n 0 a = algebraMap K (FominKirillovAlgebra K n) (counit K n a) := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap r => rw [degProj_of_mem (algebraMap_mem_degSpace_zero r), counit_algebraMap]
  | gen _ => rw [degProj_of_mem_of_ne (by decide) (gen_mem_degSpace _ _), counit_gen, map_zero]
  | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
  | mul x y ihx ihy =>
    obtain ⟨M₁, hx⟩ := exists_finset_sum_degProj x; obtain ⟨M₂, hy⟩ := exists_finset_sum_degProj y
    have hsum : degProj K n 0 (x * y) =
        ∑ d₁ ∈ Finset.range (M₁ + 1), ∑ d₂ ∈ Finset.range (M₂ + 1),
          degProj K n 0 (degProj K n d₁ x * degProj K n d₂ y) := by
      conv_lhs => rw [hx, hy]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    rw [hsum, Finset.sum_eq_single 0
      (fun d₁ _ hd₁ ↦ Finset.sum_eq_zero fun d₂ _ ↦ degProj_of_mem_of_ne (by omega)
        (mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace d₂ y)))
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0),
      Finset.sum_eq_single 0
      (fun d₂ _ hd₂ ↦ degProj_of_mem_of_ne (by omega)
        (mul_mem_degSpace (degProj_mem_degSpace 0 x) (degProj_mem_degSpace d₂ y)))
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0),
      ihx, ihy, ← map_mul, degProj_of_mem (algebraMap_mem_degSpace_zero _), map_mul (counit K n)]

/-- Word reversal preserves each homogeneous degree subspace `degSpace K n d`. -/
theorem reverseLinear_mem_degSpace {d : ℕ} {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d) : reverseLinear K n a ∈ degSpace K n d := by
  rw [mem_degSpace_iff] at ha ⊢
  rw [coact_reverse_eq_map (degCoact K n) LinearMap.id rfl (fun _ _ ↦ mul_comm _ _)
    (fun _ ↦ by simp [TensorProduct.map_tmul]) a, ha, TensorProduct.map_tmul, LinearMap.id_apply]

end NatGrading

section SymYetterDrinfeld

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
/-- Permutation `K`-algebra endomorphism sending `gen i j ↦ gen (σ i) (σ j)`. -/
noncomputable def permAlgHom (σ : Equiv.Perm (Fin n)) :
    FominKirillovAlgebra K n →ₐ[K] FominKirillovAlgebra K n :=
  lift (fun i j ↦ gen (K := K) (σ i) (σ j))
    (fun i ↦ gen_self (σ i)) (fun i j ↦ gen_swap (σ i) (σ j)) (fun _ ↦ gen_mul_self _ _)
    (fun _ _ hik hil hjk hjl ↦
      gen_comm_of_disjoint (σ.injective.ne hik) (σ.injective.ne hil)
        (σ.injective.ne hjk) (σ.injective.ne hjl))
    (fun _ _ _ ↦ gen_three_term _ _ _)

@[simp] lemma permAlgHom_gen (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permAlgHom K n σ (gen i j) = gen (σ i) (σ j) := lift_gen _ _ _ _ _ _ i j

private lemma permAlgHom_one :
    permAlgHom K n (1 : Equiv.Perm (Fin n)) = AlgHom.id K (FominKirillovAlgebra K n) :=
  algHom_ext fun i j ↦ by simp

private lemma permAlgHom_mul (σ τ : Equiv.Perm (Fin n)) :
    permAlgHom K n (σ * τ) = (permAlgHom K n σ).comp (permAlgHom K n τ) :=
  algHom_ext fun i j ↦ by simp

variable (K n) in
/-- Action of `σ ∈ Perm (Fin n)` on `FominKirillovAlgebra K n` by `K`-algebra automorphisms. -/
noncomputable def permEquiv (σ : Equiv.Perm (Fin n)) :
    FominKirillovAlgebra K n ≃ₐ[K] FominKirillovAlgebra K n :=
  AlgEquiv.ofAlgHom (permAlgHom K n σ) (permAlgHom K n σ⁻¹)
    (by rw [← permAlgHom_mul, mul_inv_cancel, permAlgHom_one])
    (by rw [← permAlgHom_mul, inv_mul_cancel, permAlgHom_one])

@[simp, grind =] lemma permEquiv_gen (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permEquiv K n σ (gen i j) = gen (σ i) (σ j) := permAlgHom_gen σ i j

@[simp] lemma permEquiv_one : permEquiv K n (1 : Equiv.Perm (Fin n)) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective permAlgHom_one

lemma permEquiv_mul (σ τ : Equiv.Perm (Fin n)) (a : FominKirillovAlgebra K n) :
    permEquiv K n (σ * τ) a = permEquiv K n σ (permEquiv K n τ a) :=
  AlgHom.congr_fun (permAlgHom_mul σ τ) a

variable (K n) in
/-- Algebra representation `K[Perm (Fin n)] →ₐ[K] End_K(E_n)`. -/
noncomputable def repAlgHom :
    MonoidAlgebra K (Equiv.Perm (Fin n)) →ₐ[K] Module.End K (FominKirillovAlgebra K n) :=
  MonoidAlgebra.lift K (Module.End K (FominKirillovAlgebra K n)) (Equiv.Perm (Fin n))
    { toFun := fun σ ↦ (permEquiv K n σ).toLinearMap
      map_one' := by ext a; exact AlgHom.congr_fun permAlgHom_one a
      map_mul' := fun σ τ ↦ by ext a; exact permEquiv_mul σ τ a }

/-- Canonical `K[Perm (Fin n)]`-module structure on `FominKirillovAlgebra K n`. -/
noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra K (Equiv.Perm (Fin n))) (FominKirillovAlgebra K n) :=
  Module.compHom (FominKirillovAlgebra K n) (repAlgHom K n).toRingHom

/-- Scalar-tower compatibility between `K` and `K[Perm (Fin n)]` on `FominKirillovAlgebra K n`. -/
instance instIsScalarTowerMonoidAlgebra :
    IsScalarTower K (MonoidAlgebra K (Equiv.Perm (Fin n))) (FominKirillovAlgebra K n) where
  smul_assoc r a b := by change repAlgHom K n (r • a) b = r • repAlgHom K n a b; rw [map_smul]; rfl

@[simp] lemma single_one_smul_apply (σ : Equiv.Perm (Fin n)) (a : FominKirillovAlgebra K n) :
    MonoidAlgebra.single σ (1 : K) • a = permEquiv K n σ a := by
  change repAlgHom K n (MonoidAlgebra.single σ (1 : K)) a = _; simp [repAlgHom]

lemma single_one_smul_gen (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    MonoidAlgebra.single σ (1 : K) • gen (K := K) i j = gen (σ i) (σ j) := by
  rw [single_one_smul_apply, permEquiv_gen]

lemma single_one_smul_ι (σ : Equiv.Perm (Fin n)) (v : GenSpace K n) :
    MonoidAlgebra.single σ (1 : K) • ι K n v = ι K n (MonoidAlgebra.single σ (1 : K) • v) := by
  have heq : (permEquiv K n σ).toLinearMap.comp (ι K n) =
      (ι K n).comp (GenSpace.permEquiv (K := K) σ).toLinearMap :=
    GenSpace.linearMap_ext fun i j ↦ by
      change permEquiv K n σ (gen i j) = ι K n (GenSpace.permEquiv (K := K) σ (GenSpace.gen i j))
      rw [permEquiv_gen, GenSpace.permEquiv_gen]; rfl
  simpa using LinearMap.congr_fun heq v

private lemma swap_comm_of_disjoint {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Equiv.swap i j * Equiv.swap k l = Equiv.swap k l * Equiv.swap i j := by
  ext x
  by_cases h1 : x = i <;> by_cases h2 : x = j <;> by_cases h3 : x = k <;> by_cases h4 : x = l <;>
    simp [Equiv.swap_apply_def, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm,
      h1, h2, h3, h4]

private lemma swap_mul_threeTerm_eq {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Equiv.swap i j * Equiv.swap j k = Equiv.swap j k * Equiv.swap k i ∧
      Equiv.swap i j * Equiv.swap j k = Equiv.swap k i * Equiv.swap i j := by
  constructor <;>
  · ext x
    by_cases h1 : x = i <;> by_cases h2 : x = j <;> by_cases h3 : x = k <;>
      simp [Equiv.swap_apply_def, hij, hij.symm, hjk, hjk.symm, hki, hki.symm, h1, h2, h3]

variable (K n) in
/-- Group coaction `E_n →ₐ[K] E_n ⊗[K] K[Perm (Fin n)]` assigning transposition weight
`Equiv.swap i j` to `gen i j`. -/
noncomputable def ydCoact :
    FominKirillovAlgebra K n →ₐ[K]
      FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K (Equiv.Perm (Fin n)) :=
  lift (fun i j ↦ gen (K := K) i j ⊗ₜ[K] MonoidAlgebra.single (Equiv.swap i j) (1 : K))
    (fun i ↦ by simp) (fun i j ↦ by rw [gen_swap, Equiv.swap_comm, TensorProduct.neg_tmul])
    (fun _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
    (fun _ _ hik hil hjk hjl ↦ by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul]
      rw [gen_comm_of_disjoint hik hil hjk hjl, swap_comm_of_disjoint hik hil hjk hjl])
    (fun {i j k} hij hjk hki ↦ by
      obtain ⟨h12, h13⟩ := swap_mul_threeTerm_eq hij hjk hki
      simp only [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul,
        ← h12, ← h13, ← TensorProduct.add_tmul]
      rw [gen_three_term, TensorProduct.zero_tmul])

@[simp] lemma ydCoact_gen (i j : Fin n) :
    ydCoact K n (gen i j) =
      gen (K := K) i j ⊗ₜ[K] MonoidAlgebra.single (Equiv.swap i j) (1 : K) :=
  lift_gen _ _ _ _ _ _ i j

/-- Canonical `K[Perm (Fin n)]`-comodule structure on `FominKirillovAlgebra K n`. -/
noncomputable instance instComodule :
    TauCeti.Comodule K (MonoidAlgebra K (Equiv.Perm (Fin n))) (FominKirillovAlgebra K n) where
  coact := (ydCoact K n).toLinearMap
  coassoc := coassoc_of_algHom (ydCoact K n) (fun _ ↦ ⟨Equiv.swap _ _, ydCoact_gen _ _⟩)
  lTensor_counit_comp_coact :=
    counit_of_algHom (ydCoact K n) (fun _ ↦ ⟨Equiv.swap _ _, ydCoact_gen _ _⟩)

/-- The canonical embedding `ι K n` preserves `Perm (Fin n)`-weight spaces. -/
theorem ι_mem_weightSpace {g : Equiv.Perm (Fin n)} {v : GenSpace K n}
    (hv : v ∈ weightSpace K (Equiv.Perm (Fin n)) (GenSpace K n) g) :
    ι K n v ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g := by
  have heq : (ydCoact K n).toLinearMap.comp (ι K n) =
      ((ι K n).rTensor (MonoidAlgebra K (Equiv.Perm (Fin n)))).comp
        (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K (Equiv.Perm (Fin n)))) :=
    GenSpace.linearMap_ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · change ydCoact K n (gen i j) =
          ((ι K n).rTensor _) (TauCeti.Comodule.coact (GenSpace.gen (K := K) i j))
        rw [ydCoact_gen, mem_weightSpace.mp (GenSpace.gen_mem_weightSpace hij),
          LinearMap.rTensor_tmul]; rfl
  rw [mem_weightSpace] at hv ⊢
  change ydCoact K n (ι K n v) = _
  simpa [hv] using LinearMap.congr_fun heq v

/-- Every off-diagonal generator `gen i j` lies in the `Equiv.swap i j`-weight space of
`FominKirillovAlgebra K n`. -/
theorem gen_mem_weightSpace {i j : Fin n} (hij : i ≠ j) :
    gen (K := K) i j ∈
      weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) (Equiv.swap i j) :=
  ι_mem_weightSpace (GenSpace.gen_mem_weightSpace hij)

/-- `FominKirillovAlgebra K n` is a group Yetter–Drinfeld module over `K[Perm (Fin n)]`. -/
instance instYetterDrinfeldModule :
    NicholsAlgebra.YetterDrinfeldModule K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) where
  smul_mem_weightSpace σ h a ha := by
    have heq : (ydCoact K n).comp (permAlgHom K n σ) =
        (Algebra.TensorProduct.map (permAlgHom K n σ) (conjAlg K σ)).comp (ydCoact K n) :=
      algHom_ext fun i j ↦ by
        simp only [AlgHom.comp_apply, permAlgHom_gen, ydCoact_gen, Algebra.TensorProduct.map_tmul]
        congr 1; simp [conjAlg, MonoidAlgebra.mapDomainAlgHom_apply, conjAct_swap]
    rw [mem_weightSpace] at ha ⊢; rw [single_one_smul_apply]
    change ydCoact K n (permAlgHom K n σ a) = _; change ydCoact K n a = _ at ha
    rw [show ydCoact K n (permAlgHom K n σ a) = _ from AlgHom.congr_fun heq a,
      AlgHom.comp_apply, ha, Algebra.TensorProduct.map_tmul]
    congr 1; simp [conjAlg, MonoidAlgebra.mapDomainAlgHom_apply]

/-- `FominKirillovAlgebra K n` is a `Perm (Fin n)`-Yetter–Drinfeld algebra. -/
instance instIsYDAlgebra :
    NicholsAlgebra.IsYDAlgebra K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) where
  one_mem_weightSpace := by
    rw [mem_weightSpace]; change ydCoact K n 1 = 1 ⊗ₜ[K] MonoidAlgebra.single 1 (1 : K)
    rw [map_one]; rfl
  mul_mem_weightSpace hx hy := by
    rw [mem_weightSpace] at hx hy ⊢; change ydCoact K n _ = _ at hx hy ⊢
    rw [map_mul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
      one_mul]
  smul_one σ := by rw [single_one_smul_apply, map_one]
  smul_mul σ x y := by simp only [single_one_smul_apply, map_mul]

/-- The `Perm (Fin n)`-action preserves each homogeneous degree subspace `degSpace K n d`. -/
theorem single_one_smul_mem_degSpace {d : ℕ} (σ : Equiv.Perm (Fin n))
    {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) :
    MonoidAlgebra.single σ (1 : K) • a ∈ degSpace K n d := by
  have heq : (degCoact K n).comp (permAlgHom K n σ) =
      (Algebra.TensorProduct.map (permAlgHom K n σ)
        (AlgHom.id K (MonoidAlgebra K (Multiplicative ℤ)))).comp (degCoact K n) :=
    algHom_ext fun i j ↦ by
      simp only [AlgHom.comp_apply, permAlgHom_gen, degCoact_gen, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
  rw [mem_degSpace_iff] at ha ⊢; rw [single_one_smul_apply]
  change degCoact K n (permAlgHom K n σ a) = _
  rw [show degCoact K n (permAlgHom K n σ a) = _ from AlgHom.congr_fun heq a,
    AlgHom.comp_apply, ha, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl

/-- Weight projections for the `Perm (Fin n)`-comodule preserve each homogeneous degree subspace
`degSpace K n d`. -/
theorem weightProj_mem_degSpace {d : ℕ} (g : Equiv.Perm (Fin n))
    {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) :
    weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g a ∈ degSpace K n d := by
  let lhs := (Algebra.TensorProduct.map (degCoact K n)
    (AlgHom.id K (MonoidAlgebra K (Equiv.Perm (Fin n))))).comp (ydCoact K n)
  let swapRight := (Algebra.TensorProduct.assoc K K K (FominKirillovAlgebra K n)
      (MonoidAlgebra K (Multiplicative ℤ))
      (MonoidAlgebra K (Equiv.Perm (Fin n)))).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K (FominKirillovAlgebra K n))
        (Algebra.TensorProduct.comm K (MonoidAlgebra K (Equiv.Perm (Fin n)))
          (MonoidAlgebra K (Multiplicative ℤ))).toAlgHom).comp
      (Algebra.TensorProduct.assoc K K K (FominKirillovAlgebra K n)
        (MonoidAlgebra K (Equiv.Perm (Fin n))) (MonoidAlgebra K (Multiplicative ℤ))).toAlgHom)
  let rhs := swapRight.comp ((Algebra.TensorProduct.map (ydCoact K n)
    (AlgHom.id K (MonoidAlgebra K (Multiplicative ℤ)))).comp (degCoact K n))
  have heq : lhs = rhs :=
    algHom_ext fun i j ↦ by simp [lhs, rhs, swapRight, Algebra.TensorProduct.map_tmul]
  let φ := TauCeti.Comodule.monoidCoeff K (Equiv.Perm (Fin n)) g
  have hcomp := congrArg (LinearMap.tensorComponent (R := K) φ) (AlgHom.congr_fun heq a)
  have hlhs : ∀ ξ : FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K (Equiv.Perm (Fin n)),
      LinearMap.tensorComponent (R := K) φ
        (Algebra.TensorProduct.map (degCoact K n) (AlgHom.id K _) ξ) =
      degCoact K n (LinearMap.tensorComponent (R := K) φ ξ) := fun ξ ↦ by
    induction ξ using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.TensorProduct.map_tmul]
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  have hrhs : ∀ (ξ : FominKirillovAlgebra K n ⊗[K] MonoidAlgebra K (Equiv.Perm (Fin n)))
      (z : MonoidAlgebra K (Multiplicative ℤ)),
      LinearMap.tensorComponent (R := K) φ (swapRight (ξ ⊗ₜ[K] z)) =
      LinearMap.tensorComponent (R := K) φ ξ ⊗ₜ[K] z := fun ξ z ↦ by
    induction ξ using TensorProduct.inductionOn with
    | tmul _ _ => simp [swapRight, Algebra.TensorProduct.map_tmul, TensorProduct.smul_tmul']
    | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
  rw [mem_degSpace_iff] at ha ⊢
  rw [TauCeti.Comodule.weightProj_apply]
  change degCoact K n (LinearMap.tensorComponent (R := K) φ (ydCoact K n a)) =
    LinearMap.tensorComponent (R := K) φ (ydCoact K n a) ⊗ₜ[K] _
  rw [← hlhs (ydCoact K n a)]
  refine Eq.trans hcomp ?_
  simp only [rhs, AlgHom.comp_apply, ha, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact hrhs (ydCoact K n a) _

/-- The augmentation counit is invariant under the `Perm (Fin n)`-action. -/
theorem counit_single_one_smul (σ : Equiv.Perm (Fin n)) (a : FominKirillovAlgebra K n) :
    counit K n (MonoidAlgebra.single σ (1 : K) • a) = counit K n a := by
  rw [single_one_smul_apply]
  exact AlgHom.congr_fun
    (algHom_ext (f := (counit K n).comp (permEquiv K n σ).toAlgHom) (g := counit K n)
      fun i j ↦ by simp) a

/-- Elements of nontrivial `Perm (Fin n)`-weight lie in the kernel of `counit`. -/
theorem counit_eq_zero_of_mem_weightSpace {g : Equiv.Perm (Fin n)} (hg : g ≠ 1)
    {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g) :
    counit K n a = 0 :=
  counit_eq_zero_of_coact_eq_of_ne_one (ydCoact K n)
    (fun _ ↦ ⟨Equiv.swap _ _, ydCoact_gen _ _⟩) hg (mem_weightSpace.mp ha)

/-- Word reversal commutes with the `Perm (Fin n)`-action. -/
theorem reverseLinear_single_one_smul (σ : Equiv.Perm (Fin n)) (a : FominKirillovAlgebra K n) :
    reverseLinear K n (MonoidAlgebra.single σ (1 : K) • a) =
      MonoidAlgebra.single σ (1 : K) • reverseLinear K n a := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap _ => simp [single_one_smul_apply]
  | gen _ => simp
  | mul _ _ ihx ihy =>
    simp only [single_one_smul_apply, map_mul, reverseLinear_mul] at ihx ihy ⊢; rw [ihx, ihy]
  | add _ _ ihx ihy => simp only [smul_add, map_add, ihx, ihy]

/-- Word reversal inverts `Perm (Fin n)`-weights: it maps `weightSpace g` into `weightSpace g⁻¹`. -/
theorem reverseLinear_mem_weightSpace {g : Equiv.Perm (Fin n)} {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g) :
    reverseLinear K n a ∈
      weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g⁻¹ := by
  let invAlg := MonoidAlgebra.lift K (MonoidAlgebra K (Equiv.Perm (Fin n)))ᵐᵒᵖ (Equiv.Perm (Fin n))
    { toFun := fun σ ↦ MulOpposite.op (MonoidAlgebra.single σ⁻¹ (1 : K))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun σ τ ↦ by
        rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, one_mul, mul_inv_rev] }
  let invLin := (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp invAlg.toLinearMap
  have hinv_single : ∀ σ : Equiv.Perm (Fin n),
      invLin (MonoidAlgebra.single σ (1 : K)) = MonoidAlgebra.single σ⁻¹ (1 : K) := fun σ ↦ by
    simp [invLin, invAlg]
  rw [mem_weightSpace] at ha ⊢
  change ydCoact K n (reverseLinear K n a) = _; change ydCoact K n a = _ at ha
  rw [coact_reverse_eq_map (ydCoact K n) invLin
    (by rw [MonoidAlgebra.one_def, hinv_single, inv_one])
    (fun _ _ ↦ by simp [invLin])
    (fun _ ↦ by simp [TensorProduct.map_tmul, hinv_single]) a, ha, TensorProduct.map_tmul,
    hinv_single]

end SymYetterDrinfeld

end FominKirillov

end PaperLib
