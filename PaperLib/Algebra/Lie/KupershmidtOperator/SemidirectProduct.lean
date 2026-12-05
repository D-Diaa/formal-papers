module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.SemiDirect
public import PaperLib.Algebra.Lie.YangBaxter

/-!
# Kupershmidt $\mathcal{O}$-Operators and Representation Semidirect-Product Lie Algebras

This module develops Kupershmidt $\mathcal{O}$-operators (relative Rota–Baxter operators of weight
zero) and representation semidirect-product Lie algebras $L \ltimes V$:

1. **Kupershmidt curvature and $\mathcal{O}$-operators**:
   - `PaperLib.LieModule.oOperatorCurvature` and `PaperLib.LieModule.IsKupershmidtOOperator`: the
     curvature tensor $K_T(u, v) = [T(u), T(v)] - T(T(u) \cdot v - T(v) \cdot u)$ and its
     vanishing predicate for an $R$-linear map $T : V \to L$.
   - `PaperLib.LieModule.isKupershmidtOOperator_adjoint_iff_isCYBE` and
     `PaperLib.LieModule.isKupershmidtOOperator_coadjoint_iff_cybeSchouten_eq_zero`: bridges to the
     adjoint operator CYBE `LinearMap.IsCYBE` and coadjoint Schouten curvature
     `LieAlgebra.cybeSchouten`.
2. **Representation semidirect-product Lie algebra $L \ltimes V$**:
   - `PaperLib.LieAlgebra.LieModuleSemidirect`: Lie algebra structure on $L \oplus V$ for any Lie
     module $V$ over $L$, with split exact maps `inlLieHom`, `fstLieHom`, `inrLinearMap`,
     `sndLinearMap`, abelian ideal `modAbelianIdeal`, and explicit isomorphism `equivSemiDirectSum`
     to `LieAlgebra.SemiDirectSum`.

## Main definitions

- `PaperLib.LieModule.oOperatorCurvature`, `PaperLib.LieModule.IsKupershmidtOOperator`
- `PaperLib.LieAlgebra.LieModuleSemidirect`, `PaperLib.LieAlgebra.LieModuleSemidirect.equivProd`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.inlLieHom`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.fstLieHom`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.inrLinearMap`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.sndLinearMap`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.modAbelianIdeal`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.abelianModuleDerivationHom`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.equivSemiDirectSum`

## Main results

- `PaperLib.LieModule.isKupershmidtOOperator_iff_oOperatorCurvature_eq_zero`
- `PaperLib.LieModule.isKupershmidtOOperator_adjoint_iff_isCYBE`,
  `PaperLib.LieModule.isKupershmidtOOperator_coadjoint_iff_cybeSchouten_eq_zero`
- `PaperLib.LieAlgebra.LieModuleSemidirect.lie_inl_inl`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.lie_inl_inr`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.lie_inr_inr`,
  `PaperLib.LieAlgebra.LieModuleSemidirect.modAbelianIdeal_lie_eq_zero`

## References

- C. Bai, *A unified algebraic approach to the classical Yang–Baxter equation*, J. Phys. A 40
  (2007), no. 36, 11073–11082. `doi:10.1088/1751-8113/40/36/007`
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
  `doi:10.1007/978-1-4612-6398-2`
- B. A. Kupershmidt, *What a classical $r$-matrix really is*, J. Nonlinear Math. Phys. 6 (1999),
  no. 4, 448–488. `doi:10.2991/jnmp.1999.6.4.5`
- J. E. Marsden, T. Ratiu, and A. Weinstein, *Reduction and Hamiltonian structures on duals of
  semidirect product Lie algebras*, Contemp. Math. 28 (1984), 55–100.
  `doi:10.1090/conm/028/751975`
-/

public section

namespace PaperLib

/-! ### 1. Kupershmidt $\mathcal{O}$-Operators and Bridges to Operator CYBE -/

namespace LieModule

section OOperator

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- The skew-symmetric bilinear $\mathcal{O}$-operator curvature
$(u, v) \mapsto [T(u), T(v)] - T(\rho(T(u))v - \rho(T(v))u)$ of a linear map $T : V \to L$. -/
def oOperatorCurvature (T : V →ₗ[R] L) : V →ₗ[R] V →ₗ[R] L :=
  LinearMap.mk₂ R
    (fun u v ↦ ⁅T u, T v⁆ - T (⁅T u, v⁆ - ⁅T v, u⁆))
    (fun _ _ _ ↦ by simp only [map_add, map_sub, add_lie, lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, map_sub, smul_lie, lie_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, map_sub, add_lie, lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, map_sub, smul_lie, lie_smul, smul_sub])

/-- Definitional unfolding of `PaperLib.LieModule.oOperatorCurvature`. -/
theorem oOperatorCurvature_def (T : V →ₗ[R] L) (u v : V) :
    oOperatorCurvature T u v = ⁅T u, T v⁆ - T (⁅T u, v⁆ - ⁅T v, u⁆) := by rfl

/-- Pointwise evaluation of `PaperLib.LieModule.oOperatorCurvature`. -/
@[simp, grind =]
theorem oOperatorCurvature_apply (T : V →ₗ[R] L) (u v : V) :
    oOperatorCurvature T u v = ⁅T u, T v⁆ - T (⁅T u, v⁆ - ⁅T v, u⁆) := by rfl

/-- `PaperLib.LieModule.oOperatorCurvature T` vanishes on the diagonal. -/
@[grind =]
theorem oOperatorCurvature_self (T : V →ₗ[R] L) (u : V) :
    oOperatorCurvature T u u = 0 := by simp

/-- Skew-symmetry of `PaperLib.LieModule.oOperatorCurvature T`. -/
theorem oOperatorCurvature_swap (T : V →ₗ[R] L) (u v : V) :
    oOperatorCurvature T u v = -oOperatorCurvature T v u := by
  simp only [oOperatorCurvature_apply, map_sub]
  rw [← lie_skew (T u) (T v)]
  abel

end OOperator

section OOperatorPredicate

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A linear map $T : V \to L$ from an $L$-module $V$ to $L$ is a *Kupershmidt
$\mathcal{O}$-operator* (relative Rota–Baxter operator of weight $0$) if
$[T(u), T(v)] = T(\rho(T(u))v - \rho(T(v))u)$ for all $u, v \in V$. -/
def IsKupershmidtOOperator (T : V →ₗ[R] L) : Prop :=
  ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)

/-- Definitional unfolding of `PaperLib.LieModule.IsKupershmidtOOperator`. -/
theorem isKupershmidtOOperator_def (T : V →ₗ[R] L) :
    IsKupershmidtOOperator T = ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) := by rfl

/-- Pointwise characterization of `PaperLib.LieModule.IsKupershmidtOOperator`. -/
@[grind =]
theorem isKupershmidtOOperator_iff {T : V →ₗ[R] L} :
    IsKupershmidtOOperator T ↔ ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) := by rfl

/-- The zero linear map $0 : V \to L$ is a Kupershmidt $\mathcal{O}$-operator. -/
theorem isKupershmidtOOperator_zero : IsKupershmidtOOperator (0 : V →ₗ[R] L) := by
  intro u v; simp

/-- Negation preserves Kupershmidt $\mathcal{O}$-operators. -/
theorem IsKupershmidtOOperator.neg {T : V →ₗ[R] L} (hT : IsKupershmidtOOperator T) :
    IsKupershmidtOOperator (-T) := by
  intro u v
  have h := hT u v
  rw [map_sub] at h
  simp only [LinearMap.neg_apply, neg_lie, lie_neg, neg_neg, map_sub, map_neg]
  exact h

end OOperatorPredicate

section OOperatorBridges

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- `T` is a Kupershmidt $\mathcal{O}$-operator if and only if `oOperatorCurvature T = 0`. -/
theorem isKupershmidtOOperator_iff_oOperatorCurvature_eq_zero (T : V →ₗ[R] L) :
    IsKupershmidtOOperator T ↔ oOperatorCurvature T = 0 := by
  rw [isKupershmidtOOperator_iff, LinearMap.ext_iff₂]
  refine forall₂_congr fun u v ↦ ?_
  rw [oOperatorCurvature_apply, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero]

/-- Any scalar multiple of a Kupershmidt $\mathcal{O}$-operator is again one. -/
theorem IsKupershmidtOOperator.smul (c : R) {T : V →ₗ[R] L} (hT : IsKupershmidtOOperator T) :
    IsKupershmidtOOperator (c • T) := by
  intro u v
  simp only [LinearMap.smul_apply, smul_lie, lie_smul, ← smul_sub, map_smul, smul_smul, hT u v]

/-- **Adjoint bridge**: for $(L, \mathrm{ad})$, `IsKupershmidtOOperator A` is equivalent to
Semenov-Tian-Shansky's operator CYBE $A([A(x), y] + [x, A(y)]) = [A(x), A(y)]$. -/
theorem isKupershmidtOOperator_adjoint_iff_isCYBE (A : Module.End R L) :
    IsKupershmidtOOperator A ↔ LinearMap.IsCYBE (_root_.LieAlgebra.lieBracket R L) A := by
  rw [isKupershmidtOOperator_iff, LinearMap.isCYBE_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp only [_root_.LieAlgebra.lieBracket_apply]
  rw [← lie_skew (A y) x, sub_neg_eq_add, map_add, eq_comm]

/-- **Coadjoint bridge**: for $(L^*, \mathrm{ad}^*)$, `IsKupershmidtOOperator rSharp` is equivalent
to vanishing of Kupershmidt's curvature `LieAlgebra.cybeSchouten rSharp = 0`. -/
theorem isKupershmidtOOperator_coadjoint_iff_cybeSchouten_eq_zero
    (rSharp : Module.Dual R L →ₗ[R] L) :
    IsKupershmidtOOperator rSharp ↔ _root_.LieAlgebra.cybeSchouten rSharp = 0 := by
  have hact : ∀ α β : Module.Dual R L,
      ⁅rSharp α, β⁆ - ⁅rSharp β, α⁆ =
        LinearMap.commBracket (_root_.LieAlgebra.cybeDualMul rSharp) α β := by
    intro α β; ext x
    simp only [LinearMap.sub_apply, Module.Dual.lie_apply,
      _root_.LieAlgebra.commBracket_cybeDualMul_apply]
    abel
  rw [isKupershmidtOOperator_iff, LinearMap.ext_iff₂]
  refine forall₂_congr fun α β ↦ ?_
  rw [hact α β, _root_.LieAlgebra.cybeSchouten_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    sub_eq_zero, eq_comm]

end OOperatorBridges

end LieModule

/-! ### 2. Representation Semidirect-Product Lie Algebra $L \ltimes_\rho V$ -/

namespace LieAlgebra

/-- External semidirect-product carrier $L \ltimes_\rho V$ of a Lie algebra $L$ acting on $V$, with
bracket $[(x_1, v_1), (x_2, v_2)] = ([x_1, x_2], \rho(x_1)v_2 - \rho(x_2)v_1)$. -/
@[ext]
structure LieModuleSemidirect (L V : Type*) where
  /-- The Lie-algebra component in $L$. -/
  liePart : L
  /-- The representation-space component in $V$. -/
  modPart : V

namespace LieModuleSemidirect

section ModuleStructure

variable {R L V : Type*}

instance [Zero L] [Zero V] : Zero (LieModuleSemidirect L V) := ⟨⟨0, 0⟩⟩

instance [Zero L] [Zero V] : Inhabited (LieModuleSemidirect L V) := ⟨0⟩

instance [Add L] [Add V] : Add (LieModuleSemidirect L V) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.liePart + z₂.liePart, z₁.modPart + z₂.modPart⟩⟩

instance [Neg L] [Neg V] : Neg (LieModuleSemidirect L V) :=
  ⟨fun z ↦ ⟨-z.liePart, -z.modPart⟩⟩

instance [Sub L] [Sub V] : Sub (LieModuleSemidirect L V) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.liePart - z₂.liePart, z₁.modPart - z₂.modPart⟩⟩

instance [SMul R L] [SMul R V] : SMul R (LieModuleSemidirect L V) :=
  ⟨fun c z ↦ ⟨c • z.liePart, c • z.modPart⟩⟩

/-- First component of zero in `LieModuleSemidirect`. -/
@[simp, grind =] theorem liePart_zero [Zero L] [Zero V] :
    (0 : LieModuleSemidirect L V).liePart = 0 := rfl

/-- Second component of zero in `LieModuleSemidirect`. -/
@[simp, grind =] theorem modPart_zero [Zero L] [Zero V] :
    (0 : LieModuleSemidirect L V).modPart = 0 := rfl

/-- First component of a sum in `LieModuleSemidirect`. -/
@[simp, grind =] theorem liePart_add [Add L] [Add V] (z₁ z₂ : LieModuleSemidirect L V) :
    (z₁ + z₂).liePart = z₁.liePart + z₂.liePart := rfl

/-- Second component of a sum in `LieModuleSemidirect`. -/
@[simp, grind =] theorem modPart_add [Add L] [Add V] (z₁ z₂ : LieModuleSemidirect L V) :
    (z₁ + z₂).modPart = z₁.modPart + z₂.modPart := rfl

/-- First component of a negation in `LieModuleSemidirect`. -/
@[simp, grind =] theorem liePart_neg [Neg L] [Neg V] (z : LieModuleSemidirect L V) :
    (-z).liePart = -z.liePart := rfl

/-- Second component of a negation in `LieModuleSemidirect`. -/
@[simp, grind =] theorem modPart_neg [Neg L] [Neg V] (z : LieModuleSemidirect L V) :
    (-z).modPart = -z.modPart := rfl

/-- First component of a difference in `LieModuleSemidirect`. -/
@[simp, grind =] theorem liePart_sub [Sub L] [Sub V] (z₁ z₂ : LieModuleSemidirect L V) :
    (z₁ - z₂).liePart = z₁.liePart - z₂.liePart := rfl

/-- Second component of a difference in `LieModuleSemidirect`. -/
@[simp, grind =] theorem modPart_sub [Sub L] [Sub V] (z₁ z₂ : LieModuleSemidirect L V) :
    (z₁ - z₂).modPart = z₁.modPart - z₂.modPart := rfl

/-- First component of scalar multiplication in `LieModuleSemidirect`. -/
@[simp, grind =] theorem liePart_smul [SMul R L] [SMul R V] (c : R) (z : LieModuleSemidirect L V) :
    (c • z).liePart = c • z.liePart := rfl

/-- Second component of scalar multiplication in `LieModuleSemidirect`. -/
@[simp, grind =] theorem modPart_smul [SMul R L] [SMul R V] (c : R) (z : LieModuleSemidirect L V) :
    (c • z).modPart = c • z.modPart := rfl

instance [AddCommGroup L] [AddCommGroup V] : AddCommGroup (LieModuleSemidirect L V) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance [Semiring R] [AddCommGroup L] [AddCommGroup V] [Module R L] [Module R V] :
    Module R (LieModuleSemidirect L V) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Underlying $R$-linear equivalence `LieModuleSemidirect L V ≃ₗ[R] L × V`. -/
def equivProd (R L V : Type*) [Semiring R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] :
    LieModuleSemidirect L V ≃ₗ[R] L × V where
  toFun z := (z.liePart, z.modPart)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `LieModuleSemidirect.equivProd`. -/
theorem equivProd_def {R L V : Type*} [Semiring R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] (z : LieModuleSemidirect L V) :
    equivProd R L V z = (z.liePart, z.modPart) := by rfl

/-- Forward evaluation of `LieModuleSemidirect.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply {R L V : Type*} [Semiring R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] (z : LieModuleSemidirect L V) :
    equivProd R L V z = (z.liePart, z.modPart) := by rfl

/-- Inverse evaluation of `LieModuleSemidirect.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply {R L V : Type*} [Semiring R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] (p : L × V) :
    (equivProd R L V).symm p = ⟨p.1, p.2⟩ := by rfl

instance [CommRing R] [AddCommGroup L] [AddCommGroup V] [Module R L] [Module R V]
    [Module.Finite R L] [Module.Finite R V] :
    Module.Finite R (LieModuleSemidirect L V) :=
  Module.Finite.equiv (equivProd R L V).symm

instance [CommRing R] [AddCommGroup L] [AddCommGroup V] [Module R L] [Module R V]
    [Module.Free R L] [Module.Free R V] :
    Module.Free R (LieModuleSemidirect L V) :=
  Module.Free.of_equiv (equivProd R L V).symm

instance [Zero V] [Nontrivial L] : Nontrivial (LieModuleSemidirect L V) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  exact ⟨⟨x, 0⟩, ⟨y, 0⟩, fun h ↦ hxy (congrArg LieModuleSemidirect.liePart h)⟩

/-- Canonical $R$-linear inclusion $v \mapsto (0, v)$ of $V$ into $L \ltimes_\rho V$. -/
@[expose] def inrLinearMap (R L V : Type*) [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] : V →ₗ[R] LieModuleSemidirect L V where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Canonical $R$-linear projection $(x, v) \mapsto v$ from $L \ltimes_\rho V$ onto $V$. -/
@[expose] def sndLinearMap (R L V : Type*) [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] : LieModuleSemidirect L V →ₗ[R] V where
  toFun z := z.modPart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First component of `inrLinearMap R L V v`. -/
@[simp, grind =]
theorem liePart_inrLinearMap [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] (v : V) : (inrLinearMap R L V v).liePart = 0 := rfl

/-- Second component of `inrLinearMap R L V v`. -/
@[simp, grind =]
theorem modPart_inrLinearMap [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] (v : V) : (inrLinearMap R L V v).modPart = v := rfl

/-- Evaluation of `sndLinearMap R L V`. -/
@[simp, grind =]
theorem sndLinearMap_apply [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] (z : LieModuleSemidirect L V) :
    sndLinearMap R L V z = z.modPart := rfl

/-- Composition `sndLinearMap ∘ inrLinearMap` is the identity on $V$. -/
@[simp, grind =]
theorem sndLinearMap_comp_inrLinearMap [CommRing R] [AddCommGroup L] [AddCommGroup V]
    [Module R L] [Module R V] :
    (sndLinearMap R L V).comp (inrLinearMap R L V) = LinearMap.id := rfl

end ModuleStructure

section LieStructure

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

instance : Bracket (LieModuleSemidirect L V) (LieModuleSemidirect L V) where
  bracket z₁ z₂ :=
    ⟨⁅z₁.liePart, z₂.liePart⁆, ⁅z₁.liePart, z₂.modPart⁆ - ⁅z₂.liePart, z₁.modPart⁆⟩

/-- First component of the semidirect-product Lie bracket. -/
@[simp, grind =]
theorem liePart_lie (z₁ z₂ : LieModuleSemidirect L V) :
    ⁅z₁, z₂⁆.liePart = ⁅z₁.liePart, z₂.liePart⁆ := rfl

/-- Second component of the semidirect-product Lie bracket. -/
@[simp, grind =]
theorem modPart_lie (z₁ z₂ : LieModuleSemidirect L V) :
    ⁅z₁, z₂⁆.modPart = ⁅z₁.liePart, z₂.modPart⁆ - ⁅z₂.liePart, z₁.modPart⁆ := rfl

instance : LieRing (LieModuleSemidirect L V) where
  add_lie _ _ _ := by ext <;> simp [add_lie, lie_add]; abel
  lie_add _ _ _ := by ext <;> simp [add_lie, lie_add]; abel
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := by ext <;> simp [lie_sub, lie_lie]; abel

instance : LieAlgebra R (LieModuleSemidirect L V) where
  lie_smul _ _ _ := by ext <;> simp [lie_smul, smul_lie, smul_sub]

variable (R L V)

/-- Canonical Lie algebra inclusion $x \mapsto (x, 0)$ of $L$ into $L \ltimes_\rho V$. -/
@[expose] def inlLieHom : L →ₗ⁅R⁆ LieModuleSemidirect L V where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' := by intro _ _; ext <;> simp

/-- Canonical Lie algebra projection $(x, v) \mapsto x$ from $L \ltimes_\rho V$ onto $L$. -/
@[expose] def fstLieHom : LieModuleSemidirect L V →ₗ⁅R⁆ L where
  toFun z := z.liePart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- The abelian Lie ideal $0 \oplus V \trianglelefteq L \ltimes_\rho V$. -/
def modAbelianIdeal : LieIdeal R (LieModuleSemidirect L V) :=
  (fstLieHom R L V).ker

variable {R L V}

/-- First component of `inlLieHom R L V x`. -/
@[simp, grind =] theorem liePart_inlLieHom (x : L) : (inlLieHom R L V x).liePart = x := rfl

/-- Second component of `inlLieHom R L V x`. -/
@[simp, grind =] theorem modPart_inlLieHom (x : L) : (inlLieHom R L V x).modPart = 0 := rfl

/-- Evaluation of `fstLieHom R L V`. -/
@[simp, grind =] theorem fstLieHom_apply (z : LieModuleSemidirect L V) :
    fstLieHom R L V z = z.liePart := rfl

/-- Composition `fstLieHom ∘ inlLieHom` is the identity on $L$. -/
@[simp, grind =]
theorem fstLieHom_comp_inlLieHom :
    (fstLieHom R L V).toLinearMap.comp (inlLieHom R L V).toLinearMap = LinearMap.id := rfl

/-- Cross-composition `fstLieHom ∘ inrLinearMap` vanishes. -/
@[simp, grind =]
theorem fstLieHom_comp_inrLinearMap :
    (fstLieHom R L V).toLinearMap.comp (inrLinearMap R L V) = 0 := rfl

/-- Cross-composition `sndLinearMap ∘ inlLieHom` vanishes. -/
@[simp, grind =]
theorem sndLinearMap_comp_inlLieHom :
    (sndLinearMap R L V).comp (inlLieHom R L V).toLinearMap = 0 := rfl

/-- Every element of `LieModuleSemidirect L V` decomposes as `inl x + inr v`. -/
theorem eq_inl_add_inr (z : LieModuleSemidirect L V) :
    z = inlLieHom R L V z.liePart + inrLinearMap R L V z.modPart := by
  ext <;> simp

/-- Bracket of two `L`-elements in $L \ltimes_\rho V$. -/
theorem lie_inl_inl (x y : L) :
    ⁅inlLieHom R L V x, inlLieHom R L V y⁆ = inlLieHom R L V ⁅x, y⁆ := by
  ext <;> simp

/-- Bracket $[(x, 0), (0, v)] = (0, \rho(x)v)$ in $L \ltimes_\rho V$. -/
@[simp, grind =]
theorem lie_inl_inr (x : L) (v : V) :
    ⁅inlLieHom R L V x, inrLinearMap R L V v⁆ = inrLinearMap R L V ⁅x, v⁆ := by
  ext <;> simp

/-- Bracket $[(0, v), (x, 0)] = -(0, \rho(x)v)$ in $L \ltimes_\rho V$. -/
@[simp, grind =]
theorem lie_inr_inl (v : V) (x : L) :
    ⁅inrLinearMap R L V v, inlLieHom R L V x⁆ = -inrLinearMap R L V ⁅x, v⁆ := by
  ext <;> simp

omit [LieModule R L V] in
/-- Abelian-ideal relation $[(0, u), (0, v)] = 0$ in $L \ltimes_\rho V$. -/
@[simp, grind =]
theorem lie_inr_inr (u v : V) :
    ⁅inrLinearMap R L V u, inrLinearMap R L V v⁆ = 0 := by
  ext <;> simp

/-- Membership in `modAbelianIdeal R L V` means vanishing of `liePart`. -/
@[simp, grind =]
theorem mem_modAbelianIdeal_iff {z : LieModuleSemidirect L V} :
    z ∈ modAbelianIdeal R L V ↔ z.liePart = 0 := by
  exact LieHom.mem_ker

/-- `modAbelianIdeal R L V` is an abelian Lie subalgebra. -/
theorem modAbelianIdeal_lie_eq_zero {z₁ z₂ : LieModuleSemidirect L V}
    (hz₁ : z₁ ∈ modAbelianIdeal R L V) (hz₂ : z₂ ∈ modAbelianIdeal R L V) :
    ⁅z₁, z₂⁆ = 0 := by
  rw [mem_modAbelianIdeal_iff] at hz₁ hz₂
  ext <;> simp [hz₁, hz₂]

end LieStructure

section SemiDirectBridge

/-- Twisting derivation homomorphism $L \to \mathrm{Der}_R(W)$ when an $L$-module $W$ carries an
abelian Lie algebra structure. -/
def abelianModuleDerivationHom (R L W : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing W] [LieAlgebra R W] [IsLieAbelian W] [LieRingModule L W] [LieModule R L W] :
    L →ₗ⁅R⁆ LieDerivation R W W where
  toFun x :=
    { toFun := fun w ↦ ⁅x, w⁆
      map_add' := lie_add x
      map_smul' := fun c w ↦ lie_smul c x w
      leibniz' := fun _ _ ↦ by simp [_root_.LieModule.IsTrivial.trivial] }
  map_add' x y := by ext w; simp [add_lie]
  map_smul' c x := by ext w; simp [smul_lie]
  map_lie' := fun {x y} ↦ by ext w; simp [lie_lie]

variable {R L W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing W] [LieAlgebra R W] [IsLieAbelian W] [LieRingModule L W] [LieModule R L W]

/-- Explicit Lie algebra isomorphism between `LieModuleSemidirect L W` and Mathlib's
`W ⋊⁅abelianModuleDerivationHom R L W⁆ L` when $W$ is viewed as an abelian Lie algebra. -/
def equivSemiDirectSum :
    LieModuleSemidirect L W ≃ₗ⁅R⁆ (W ⋊⁅abelianModuleDerivationHom R L W⁆ L) where
  toFun z := ⟨z.modPart, z.liePart⟩
  invFun p := ⟨p.right, p.left⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by
    intro z₁ z₂; ext
    · change ⁅z₁.liePart, z₂.modPart⁆ - ⁅z₂.liePart, z₁.modPart⁆ =
        ⁅z₁.modPart, z₂.modPart⁆ + ⁅z₁.liePart, z₂.modPart⁆ - ⁅z₂.liePart, z₁.modPart⁆
      rw [trivial_lie_zero W W z₁.modPart z₂.modPart, zero_add]
    · rfl

/-- Definitional unfolding of `LieModuleSemidirect.abelianModuleDerivationHom` on elements. -/
theorem abelianModuleDerivationHom_def (x : L) (w : W) :
    abelianModuleDerivationHom R L W x w = ⁅x, w⁆ := by rfl

/-- Pointwise evaluation of `LieModuleSemidirect.abelianModuleDerivationHom`. -/
@[simp, grind =]
theorem abelianModuleDerivationHom_apply_apply (x : L) (w : W) :
    abelianModuleDerivationHom R L W x w = ⁅x, w⁆ := by rfl

/-- Definitional unfolding of `LieModuleSemidirect.equivSemiDirectSum`. -/
theorem equivSemiDirectSum_def (z : LieModuleSemidirect L W) :
    equivSemiDirectSum (R := R) z = ⟨z.modPart, z.liePart⟩ := by rfl

/-- Forward evaluation of `LieModuleSemidirect.equivSemiDirectSum`. -/
@[simp, grind =]
theorem equivSemiDirectSum_apply (z : LieModuleSemidirect L W) :
    equivSemiDirectSum (R := R) z = ⟨z.modPart, z.liePart⟩ := by rfl

/-- Inverse evaluation of `LieModuleSemidirect.equivSemiDirectSum`. -/
@[simp, grind =]
theorem equivSemiDirectSum_symm_apply (p : W ⋊⁅abelianModuleDerivationHom R L W⁆ L) :
    (equivSemiDirectSum (R := R)).symm p = ⟨p.right, p.left⟩ := by rfl

end SemiDirectBridge

end LieModuleSemidirect

end LieAlgebra

end PaperLib
