module

public import PaperLib.Analysis.OperatorAlgebraClassification.ConeSuspension
public import PaperLib.Analysis.CStarAlgebra.ProjectionHomotopy
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Matrix Stability and Intrinsic Polar Unitary Approximation

Establishes two core building blocks for inductive limits and compact stabilization in nonunital
$C^*$-algebra $K$-theory (`NK0`, `NK1`):
1. **Matrix stability** (`nk0_nonUnitalMatrixTopLeft_bijective`,
   `nk1_nonUnitalMatrixTopLeft_bijective`): for every $N \ge 1$ and nonunital $C^*$-algebra $A$,
   the top-left embedding $e_{00} : A \to \mathrm{M}_N^{\mathrm{nu}}(A)$ induces isomorphisms on
   $NK_0$ and $NK_1$.
2. **Intrinsic polar unitary approximation** (`polarUnitary`, `norm_polarUnitary_sub_le`): any
   element $b$ of a unital $C^*$-algebra with $\|b^* b - 1\| < 1$ and $\|b b^* - 1\| < 1$ has a
   natural polar unitary $b (b^* b)^{-1/2}$, within distance $5 \|b - u\|$ of any unitary $u$
   satisfying $\|b - u\| < 1/4$.

## Main declarations

- `CStarAlgebra.NonUnitalMatrix`, `CStarAlgebra.nonUnitalMatrixSubalgebra`: the nonunital
  $N \times N$ matrix $C^*$-algebra $\mathrm{M}_N^{\mathrm{nu}}(A)$ as a closed $*$-subalgebra of
  $\mathrm{M}_N(A^+)$.
- `CStarAlgebra.cstarMatrixTopLeft`, `CStarAlgebra.nonUnitalMatrixTopLeft`: top-left corner
  embeddings $a \mapsto e_{00} \otimes a$ in the unital and nonunital settings.
- `CStarAlgebra.flattenCStarMatrixEquiv`, `CStarAlgebra.flattenProjMonoid`,
  `CStarAlgebra.flattenEquivOf`: block-flattening equivalences and projection-monoid maps.
- `CStarAlgebra.orderedK0_cstarMatrixTopLeft_bijective`,
  `CStarAlgebra.nk0_cstarMatrixTopLeft_bijective`,
  `CStarAlgebra.nk0_nonUnitalMatrixTopLeft_bijective`,
  `CStarAlgebra.nk1_cstarMatrixTopLeft_bijective`,
  `CStarAlgebra.nk1_nonUnitalMatrixTopLeft_bijective`: matrix stability on `OrderedK0`, `NK0`, and
  `NK1`.
- `CStarAlgebra.polarUnitary`, `CStarAlgebra.norm_polarUnitary_sub_le`: intrinsic polar unitary
  retraction and quantitative distance bound.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology

namespace CStarAlgebra

/-! ### Section 1: Nonunital Matrix Algebras and Matrix Stability -/

section MatrixStability

/-- The closed nonunital $*$-subalgebra of $N \times N$ matrices over `Unitization ℂ A` whose
scalar parts vanish entrywise. -/
def nonUnitalMatrixSubalgebra (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A)) where
  carrier := {X | ∀ i j, unitizationFstHom A (X i j) = 0}
  mul_mem' {a b} ha hb i j := by
    rw [CStarMatrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_mul, ha i k, hb k j, mul_zero]
  add_mem' {a b} ha hb i j := by
    rw [CStarMatrix.add_apply, map_add, ha i j, hb i j, add_zero]
  zero_mem' _ _ := by rw [CStarMatrix.zero_apply, map_zero]
  smul_mem' c {a} ha i j := by
    rw [CStarMatrix.smul_apply, map_smul, ha i j, smul_zero]
  star_mem' {a} ha i j := by
    rw [CStarMatrix.star_apply, map_star, ha j i, star_zero]

/-- The scalar-free matrix subalgebra `nonUnitalMatrixSubalgebra N A` is closed. -/
instance isClosed_nonUnitalMatrixSubalgebra (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    IsClosed (nonUnitalMatrixSubalgebra N A :
      Set (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))) := by
  have hcar : (nonUnitalMatrixSubalgebra N A :
      Set (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))) =
      ⋂ i : Fin N, ⋂ j : Fin N, {X | unitizationFstHom A (X i j) = 0} := by
    ext X
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [hcar]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hev : Continuous (fun X : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) ↦ X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact isClosed_eq ((map_continuous (unitizationFstHom A)).comp hev) continuous_const

/-- The nonunital matrix $C^*$-algebra $\mathrm{M}_N^{\mathrm{nu}}(A)$. -/
def NonUnitalMatrix (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  nonUnitalMatrixSubalgebra N A

/-- Nonunital $C^*$-algebra structure on `NonUnitalMatrix N A`. -/
noncomputable instance instNonUnitalCStarAlgebraNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] : NonUnitalCStarAlgebra (NonUnitalMatrix N A) :=
  inferInstanceAs <| NonUnitalCStarAlgebra (nonUnitalMatrixSubalgebra N A)

/-- Spectral partial order on `NonUnitalMatrix N A`. -/
noncomputable instance instPartialOrderNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] : PartialOrder (NonUnitalMatrix N A) :=
  CStarAlgebra.spectralOrder _

/-- Spectral `StarOrderedRing` structure on `NonUnitalMatrix N A`. -/
noncomputable instance instStarOrderedRingNonUnitalMatrix (N : ℕ) (A : Type*)
    [NonUnitalCStarAlgebra A] : StarOrderedRing (NonUnitalMatrix N A) :=
  CStarAlgebra.spectralOrderedRing _

/-- Subtype inclusion $\mathrm{M}_N^{\mathrm{nu}}(A) \hookrightarrow \mathrm{M}_N(A^+)$. -/
def nonUnitalMatrixVal (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    NonUnitalMatrix N A →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
  NonUnitalStarSubalgebraClass.subtype (nonUnitalMatrixSubalgebra N A)

/-- The subtype inclusion `nonUnitalMatrixVal N A` is injective. -/
lemma nonUnitalMatrixVal_injective (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Function.Injective (nonUnitalMatrixVal N A) :=
  Subtype.val_injective

/-- Entrywise scalar-part projection $\mathrm{M}_N(A^+) \to \mathrm{M}_N(\mathbb{C})$. -/
noncomputable def cstarMatrixFst (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) →⋆ₙₐ[ℂ]
      CStarMatrix (Fin N) (Fin N) ℂ :=
  (matrixMapStarAlgHom N (unitizationFstHom A)).toNonUnitalStarAlgHom

/-- Entrywise scalar inclusion $\mathrm{M}_N(\mathbb{C}) \to \mathrm{M}_N(A^+)$. -/
noncomputable def cstarMatrixInl (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    CStarMatrix (Fin N) (Fin N) ℂ →⋆ₙₐ[ℂ]
      CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) :=
  (matrixMapStarAlgHom N (unitizationInlHom A)).toNonUnitalStarAlgHom

/-- The scalar-part projection `cstarMatrixFst N A` is a left inverse to `cstarMatrixInl N A`. -/
lemma cstarMatrixFst_comp_inl (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    ∀ X, cstarMatrixFst N A (cstarMatrixInl N A X) = X := fun X ↦ by
  ext i j
  change unitizationFstHom A (unitizationInlHom A (X i j)) = X i j
  simp

/-- The range of `nonUnitalMatrixVal N A` is the kernel of the entrywise scalar projection
`cstarMatrixFst N A`. -/
lemma nonUnitalMatrix_exact (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A] :
    Set.range (nonUnitalMatrixVal N A) = {X | cstarMatrixFst N A X = 0} := by
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    ext i j
    change unitizationFstHom A (Y.1 i j) = 0
    exact Y.2 i j
  · intro hX
    refine ⟨⟨X, fun i j ↦ ?_⟩, rfl⟩
    exact congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hX) i) j

/-- Top-left corner embedding $r \mapsto e_{00} \otimes r$ into $\mathrm{M}_N(R)$ for unital $R$. -/
@[nolint unusedArguments]
noncomputable def cstarMatrixTopLeft (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    R →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) R where
  toFun r := CStarMatrix.ofMatrix (fun i j ↦ if i = 0 ∧ j = 0 then r else 0)
  map_zero' := by ext i j; change (if i = 0 ∧ j = 0 then (0 : R) else 0) = 0; simp
  map_add' x y := by
    ext i j
    change (if i = 0 ∧ j = 0 then x + y else 0) =
      (if i = 0 ∧ j = 0 then x else 0) + (if i = 0 ∧ j = 0 then y else 0)
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  map_smul' c x := by
    ext i j
    change (if i = 0 ∧ j = 0 then c • x else 0) = c • (if i = 0 ∧ j = 0 then x else 0)
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  map_mul' x y := by
    ext i j
    change (if i = 0 ∧ j = 0 then x * y else 0) =
      ∑ k : Fin N, (if i = 0 ∧ k = 0 then x else 0) * (if k = 0 ∧ j = 0 then y else 0)
    rw [Finset.sum_eq_single (0 : Fin N)]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  map_star' x := by
    ext i j
    change (if i = 0 ∧ j = 0 then star x else 0) = star (if j = 0 ∧ i = 0 then x else 0)
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- Top-left corner embedding $a \mapsto e_{00} \otimes a$ into $\mathrm{M}_N^{\mathrm{nu}}(A)$. -/
noncomputable def nonUnitalMatrixTopLeft (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] : A →⋆ₙₐ[ℂ] NonUnitalMatrix N A where
  toFun a :=
    ⟨cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A a),
      fun i j ↦ by
        change unitizationFstHom A
          (if i = 0 ∧ j = 0 then (Unitization.inr a : Unitization ℂ A) else 0) = 0
        by_cases h : i = 0 ∧ j = 0 <;> simp [h]⟩
  map_zero' := Subtype.ext (by
    change cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A 0) = 0
    rw [map_zero, map_zero])
  map_add' x y := Subtype.ext (by
    change cstarMatrixTopLeft N (Unitization ℂ A)
        (Unitization.inrNonUnitalStarAlgHom ℂ A (x + y)) =
      cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A x) +
        cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A y)
    rw [map_add, map_add])
  map_smul' c x := Subtype.ext (by
    change cstarMatrixTopLeft N (Unitization ℂ A)
        (Unitization.inrNonUnitalStarAlgHom ℂ A (c • x)) =
      c • cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A x)
    rw [map_smul, map_smul])
  map_mul' x y := Subtype.ext (by
    change cstarMatrixTopLeft N (Unitization ℂ A)
        (Unitization.inrNonUnitalStarAlgHom ℂ A (x * y)) =
      cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A x) *
        cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A y)
    rw [map_mul, map_mul])
  map_star' x := Subtype.ext (by
    change cstarMatrixTopLeft N (Unitization ℂ A)
        (Unitization.inrNonUnitalStarAlgHom ℂ A (star x)) =
      star (cstarMatrixTopLeft N (Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A x))
    rw [map_star, map_star])

private lemma orderedK0_map_comp_apply {R S T : Type*}
    [NonUnitalSemiring R] [StarRing R] [Module ℂ R]
    [NonUnitalSemiring S] [StarRing S] [Module ℂ S]
    [NonUnitalSemiring T] [StarRing T] [Module ℂ T]
    (g : S →⋆ₙₐ[ℂ] T) (f : R →⋆ₙₐ[ℂ] S) (x : StarProjection.OrderedK0 R) :
    StarProjection.OrderedK0.map g (StarProjection.OrderedK0.map f x) =
      StarProjection.OrderedK0.map (g.comp f) x := by
  have h := StarProjection.OrderedK0.map_comp
    (NonUnitalStarRingHom.ofClass g) (NonUnitalStarRingHom.ofClass f)
  exact (DFunLike.congr_fun h x).symm

/-- Naturality of `NK0.unitalEquiv` holds for ALL nonunital $*$-homomorphisms between unital
$C^*$-algebras. -/
theorem NK0.unitalEquiv_map_nonUnital {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₙₐ[ℂ] S) (g : NK0 R) :
    NK0.unitalEquiv S (NK0.map φ g) = StarProjection.OrderedK0.map φ (NK0.unitalEquiv R g) := by
  obtain ⟨x, rfl⟩ := (NK0.unitalEquiv R).symm.surjective g
  rw [(NK0.unitalEquiv R).apply_symm_apply]
  apply (NK0.unitalEquiv S).symm.injective
  rw [(NK0.unitalEquiv S).symm_apply_apply]
  apply Subtype.ext
  rw [NK0.coe_map, NK0.coe_unitalEquiv_symm, NK0.coe_unitalEquiv_symm]
  let f1 : Unitization ℂ R →⋆ₙₐ[ℂ] Unitization ℂ S :=
    (Unitization.starMap φ).toNonUnitalStarAlgHom
  change StarProjection.OrderedK0.map f1
      (StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ R) x) =
    StarProjection.OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ S)
      (StarProjection.OrderedK0.map φ x)
  rw [orderedK0_map_comp_apply, orderedK0_map_comp_apply]
  exact DFunLike.congr_fun (StarProjection.OrderedK0.map_congr fun r ↦ by
    change Unitization.starMap φ (Unitization.inr r) = Unitization.inr (φ r)
    simp) x

/-- Block flattening equivalence $\mathrm{M}_n(\mathrm{M}_N(R)) \simeq_\star \mathrm{M}_{n N}(R)$
for any $*$-algebra $R$ over $\mathbb{C}$. -/
def flattenCStarMatrixEquiv (n N : ℕ) (R : Type*) [Ring R] [StarRing R] [Algebra ℂ R] :
    CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin N) (Fin N) R) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n * N)) (Fin (n * N)) R :=
  CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ R finProdFinEquiv)

/-- Entrywise evaluation formula for `flattenCStarMatrixEquiv`. -/
@[simp] lemma flattenCStarMatrixEquiv_apply {n N : ℕ} {R : Type*}
    [Ring R] [StarRing R] [Algebra ℂ R]
    (X : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin N) (Fin N) R))
    (a b : Fin (n * N)) :
    flattenCStarMatrixEquiv n N R X a b =
      X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := rfl

private lemma finProdFinEquiv_symm_val {m N : ℕ} (a : Fin (m * N)) :
    a.1 = (finProdFinEquiv.symm a).1.1 * N + (finProdFinEquiv.symm a).2.1 := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)
  change (finProdFinEquiv.symm a).2.1 + N * (finProdFinEquiv.symm a).1.1 = a.1 at h
  linarith [Nat.mul_comm (finProdFinEquiv.symm a).1.1 N]

private lemma flattenRect_finBlockDiag {m n N : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (X : Matrix (Fin m) (Fin m) (CStarMatrix (Fin N) (Fin N) R))
    (Y : Matrix (Fin n) (Fin n) (CStarMatrix (Fin N) (Fin N) R)) :
    CStarMatrix.flattenRect (Matrix.finBlockDiag X Y) =
      (Matrix.finBlockDiag (CStarMatrix.flattenRect X) (CStarMatrix.flattenRect Y)).submatrix
        (finCongr (Nat.add_mul m n N)) (finCongr (Nat.add_mul m n N)) := by
  ext a b
  simp only [CStarMatrix.flattenRect_apply, Matrix.submatrix_apply, finCongr_apply]
  have ha_eq := finProdFinEquiv_symm_val a
  have hb_eq := finProdFinEquiv_symm_val b
  have hmul : (m + n) * N = m * N + n * N := Nat.add_mul m n N
  have ha_bd : a.1 < m * N + n * N := hmul ▸ a.2
  have hb_bd : b.1 < m * N + n * N := hmul ▸ b.2
  generalize hpa1 : (finProdFinEquiv.symm a).1 = xa
  generalize hpb1 : (finProdFinEquiv.symm b).1 = xb
  rw [hpa1] at ha_eq
  rw [hpb1] at hb_eq
  revert ha_eq hb_eq
  refine Fin.addCases (fun ia ↦ ?_) (fun ia ↦ ?_) xa <;>
    refine Fin.addCases (fun jb ↦ ?_) (fun jb ↦ ?_) xb <;>
    intro ha_eq hb_eq
  · have ha_lt : a.1 < m * N := by
      have hia : (Fin.castAdd n ia).1 < m := ia.2
      nlinarith [(finProdFinEquiv.symm a).2.2]
    have hb_lt : b.1 < m * N := by
      have hjb : (Fin.castAdd n jb).1 < m := jb.2
      nlinarith [(finProdFinEquiv.symm b).2.2]
    have ha_cast : a.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨a.1, ha_lt⟩ := Fin.ext rfl
    have hb_cast : b.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨b.1, hb_lt⟩ := Fin.ext rfl
    rw [Matrix.finBlockDiag_castAdd_castAdd, ha_cast, hb_cast,
      Matrix.finBlockDiag_castAdd_castAdd, CStarMatrix.flattenRect_apply]
    have hpa' : finProdFinEquiv.symm (⟨a.1, ha_lt⟩ : Fin (m * N)) =
        (ia, (finProdFinEquiv.symm a).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change a.1 = (finProdFinEquiv.symm a).2.1 + N * ia.1
      have hia : (Fin.castAdd n ia).1 = ia.1 := rfl
      have hcm : (Fin.castAdd n ia).1 * N = N * ia.1 := by rw [hia, Nat.mul_comm]
      omega
    have hpb' : finProdFinEquiv.symm (⟨b.1, hb_lt⟩ : Fin (m * N)) =
        (jb, (finProdFinEquiv.symm b).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change b.1 = (finProdFinEquiv.symm b).2.1 + N * jb.1
      have hjb : (Fin.castAdd n jb).1 = jb.1 := rfl
      have hcm : (Fin.castAdd n jb).1 * N = N * jb.1 := by rw [hjb, Nat.mul_comm]
      omega
    rw [hpa', hpb']
  · have ha_lt : a.1 < m * N := by
      have hia : (Fin.castAdd n ia).1 < m := ia.2
      nlinarith [(finProdFinEquiv.symm a).2.2]
    have hb_ge : m * N ≤ b.1 := by
      have hjb : m ≤ (Fin.natAdd m jb).1 := Nat.le_add_right m jb.1
      nlinarith [(finProdFinEquiv.symm b).2.2]
    have ha_cast : a.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨a.1, ha_lt⟩ := Fin.ext rfl
    have hb_nat : b.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨b.1 - m * N, by omega⟩ := Fin.ext (by simp; omega)
    rw [Matrix.finBlockDiag_castAdd_natAdd, ha_cast, hb_nat, Matrix.finBlockDiag_castAdd_natAdd]
    rfl
  · have ha_ge : m * N ≤ a.1 := by
      have hia : m ≤ (Fin.natAdd m ia).1 := Nat.le_add_right m ia.1
      nlinarith [(finProdFinEquiv.symm a).2.2]
    have hb_lt : b.1 < m * N := by
      have hjb : (Fin.castAdd n jb).1 < m := jb.2
      nlinarith [(finProdFinEquiv.symm b).2.2]
    have ha_nat : a.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨a.1 - m * N, by omega⟩ := Fin.ext (by simp; omega)
    have hb_cast : b.cast (Nat.add_mul m n N) = Fin.castAdd (n * N) ⟨b.1, hb_lt⟩ := Fin.ext rfl
    rw [Matrix.finBlockDiag_natAdd_castAdd, ha_nat, hb_cast, Matrix.finBlockDiag_natAdd_castAdd]
    rfl
  · have ha_ge : m * N ≤ a.1 := by
      have hia : m ≤ (Fin.natAdd m ia).1 := Nat.le_add_right m ia.1
      nlinarith [(finProdFinEquiv.symm a).2.2]
    have hb_ge : m * N ≤ b.1 := by
      have hjb : m ≤ (Fin.natAdd m jb).1 := Nat.le_add_right m jb.1
      nlinarith [(finProdFinEquiv.symm b).2.2]
    have ha_nat : a.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨a.1 - m * N, by omega⟩ := Fin.ext (by simp; omega)
    have hb_nat : b.cast (Nat.add_mul m n N) =
        Fin.natAdd (m * N) ⟨b.1 - m * N, by omega⟩ := Fin.ext (by simp; omega)
    rw [Matrix.finBlockDiag_natAdd_natAdd, ha_nat, hb_nat,
      Matrix.finBlockDiag_natAdd_natAdd, CStarMatrix.flattenRect_apply]
    have hpa' : finProdFinEquiv.symm (⟨a.1 - m * N, by omega⟩ : Fin (n * N)) =
        (ia, (finProdFinEquiv.symm a).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change a.1 - m * N = (finProdFinEquiv.symm a).2.1 + N * ia.1
      have h1 : (Fin.natAdd m ia).1 = m + ia.1 := rfl
      have h2 : a.1 = m * N + N * ia.1 + (finProdFinEquiv.symm a).2.1 := by
        nlinarith [Nat.mul_comm ia.1 N]
      omega
    have hpb' : finProdFinEquiv.symm (⟨b.1 - m * N, by omega⟩ : Fin (n * N)) =
        (jb, (finProdFinEquiv.symm b).2) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      rw [finProdFinEquiv.apply_symm_apply]
      change b.1 - m * N = (finProdFinEquiv.symm b).2.1 + N * jb.1
      have h1 : (Fin.natAdd m jb).1 = m + jb.1 := rfl
      have h2 : b.1 = m * N + N * jb.1 + (finProdFinEquiv.symm b).2.1 := by
        nlinarith [Nat.mul_comm jb.1 N]
      omega
    rw [hpa', hpb']

/-- Block-flattening additive monoid homomorphism
$\mathcal{V}(\mathrm{M}_N(R)) \to \mathcal{V}(R)$. -/
def flattenProjMonoid (N : ℕ) (R : Type*) [NonUnitalSemiring R] [StarRing R] :
    StarProjection.ProjectionMonoid (CStarMatrix (Fin N) (Fin N) R) →+
      StarProjection.ProjectionMonoid R where
  toFun := Quotient.lift
    (fun P ↦ StarProjection.ProjectionMonoid.mk (CStarMatrix.flattenMatrixProjection N P))
    fun _ _ h ↦ StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr
      (CStarMatrix.stablyEquiv_flattenMatrixProjection_iff.mpr h)
  map_zero' := by
    have hz : (CStarMatrix.flattenMatrixProjection N
        (StarProjection.MatrixProjection.zero :
          StarProjection.MatrixProjection (CStarMatrix (Fin N) (Fin N) R))).proj = 0 :=
      Matrix.ext fun i _ ↦ (finCongr (Nat.zero_mul N) i).elim0
    exact StarProjection.ProjectionMonoid.mk_eq_zero_iff.mpr hz
  map_add' x y := Quotient.inductionOn₂ x y fun P Q ↦ by
    change StarProjection.ProjectionMonoid.mk
        (CStarMatrix.flattenMatrixProjection N (P.blockSum Q)) =
      StarProjection.ProjectionMonoid.mk (CStarMatrix.flattenMatrixProjection N P) +
        StarProjection.ProjectionMonoid.mk (CStarMatrix.flattenMatrixProjection N Q)
    refine StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr ?_
    let e : Fin ((P.size + Q.size) * N) ≃ Fin (P.size * N + Q.size * N) :=
      finCongr (Nat.add_mul P.size Q.size N)
    let B := Matrix.finBlockDiag (CStarMatrix.flattenRect P.proj) (CStarMatrix.flattenRect Q.proj)
    have hB : IsStarProjection B :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (CStarMatrix.isStarProjection_flattenRect P.isStarProjection)
        (CStarMatrix.isStarProjection_flattenRect Q.isStarProjection)
    have hBstar : ∀ r s, star (B s r) = B r s := fun r s ↦ by
      have h := congrFun (congrFun hB.2.star_eq r) s
      change B.conjTranspose r s = B r s at h
      rwa [Matrix.conjTranspose_apply] at h
    let V : Matrix (Fin (P.size * N + Q.size * N)) (Fin ((P.size + Q.size) * N)) R :=
      Matrix.of fun i j ↦ B i (e j)
    refine ⟨V, ?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      change (∑ k, star (B k (e i)) * B k (e j)) =
        CStarMatrix.flattenRect (Matrix.finBlockDiag P.proj Q.proj) i j
      rw [flattenRect_finBlockDiag]
      change (∑ k, star (B k (e i)) * B k (e j)) = B (e i) (e j)
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hBstar (e i) k]]
      exact congrFun (congrFun hB.1.eq (e i)) (e j)
    · refine Matrix.ext fun i j ↦ ?_
      change (∑ k, B i (e k) * star (B j (e k))) = B i j
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hBstar (e k) j]]
      rw [Fintype.sum_equiv e (fun k ↦ B i (e k) * B (e k) j) (fun k ↦ B i k * B k j)
        fun _ ↦ rfl]
      exact congrFun (congrFun hB.1.eq i) j

/-- Block flattening on projection monoids `flattenProjMonoid N R` is injective. -/
lemma flattenProjMonoid_injective (N : ℕ) (R : Type*) [NonUnitalSemiring R] [StarRing R] :
    Function.Injective (flattenProjMonoid N R) := fun x y hxy ↦
  StarProjection.ProjectionMonoid.ind (fun _ ↦ StarProjection.ProjectionMonoid.ind (fun _ hPQ ↦
    StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr
      (CStarMatrix.stablyEquiv_flattenMatrixProjection_iff.mp
        (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mp hPQ))) y) x hxy

private def topLeftRingHom (N : ℕ) [NeZero N] (R : Type*) [NonUnitalSemiring R] [StarRing R] :
    R →⋆ₙ+* CStarMatrix (Fin N) (Fin N) R where
  toFun r := CStarMatrix.ofMatrix (fun i j ↦ if i = 0 ∧ j = 0 then r else 0)
  map_zero' := by ext i j; change (if i = 0 ∧ j = 0 then (0 : R) else 0) = 0; simp
  map_add' x y := by
    ext i j
    change (if i = 0 ∧ j = 0 then x + y else 0) =
      (if i = 0 ∧ j = 0 then x else 0) + (if i = 0 ∧ j = 0 then y else 0)
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  map_mul' x y := by
    ext i j
    change (if i = 0 ∧ j = 0 then x * y else 0) =
      ∑ k : Fin N, (if i = 0 ∧ k = 0 then x else 0) * (if k = 0 ∧ j = 0 then y else 0)
    rw [Finset.sum_eq_single (0 : Fin N)]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  map_star' x := by
    ext i j
    change (if i = 0 ∧ j = 0 then star x else 0) = star (if j = 0 ∧ i = 0 then x else 0)
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

private lemma flattenProjMonoid_comp_topLeft (N : ℕ) [NeZero N] (R : Type*)
    [NonUnitalSemiring R] [StarRing R] (x : StarProjection.ProjectionMonoid R) :
    flattenProjMonoid N R (StarProjection.ProjectionMonoid.map (topLeftRingHom N R) x) = x := by
  refine StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) x
  refine StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr ?_
  let V : Matrix (Fin P.size) (Fin (P.size * N)) R := Matrix.of fun i b ↦
    if (finProdFinEquiv.symm b).2 = 0 then P.proj i (finProdFinEquiv.symm b).1 else 0
  have hPstar : ∀ i j, star (P.proj j i) = P.proj i j := fun i j ↦ by
    have h := congrFun (congrFun P.isStarProjection.2.star_eq i) j
    change P.proj.conjTranspose i j = P.proj i j at h
    rwa [Matrix.conjTranspose_apply] at h
  refine ⟨V, ?_, ?_⟩
  · refine Matrix.ext fun a b ↦ ?_
    let qa : Fin P.size × Fin N := finProdFinEquiv.symm (a : Fin (P.size * N))
    let qb : Fin P.size × Fin N := finProdFinEquiv.symm (b : Fin (P.size * N))
    change (∑ k : Fin P.size,
        star (if qa.2 = 0 then P.proj k qa.1 else 0) *
          (if qb.2 = 0 then P.proj k qb.1 else 0)) =
      if qa.2 = 0 ∧ qb.2 = 0 then P.proj qa.1 qb.1 else 0
    by_cases ha : qa.2 = 0
    · by_cases hb : qb.2 = 0
      · simp only [ha, hb, ↓reduceIte, and_self, hPstar]
        exact congrFun (congrFun P.isStarProjection.1.eq qa.1) qb.1
      · simp [hb]
    · simp [ha]
  · refine Matrix.ext fun i j ↦ ?_
    change (∑ b : Fin (P.size * N), V i b * star (V j b)) = P.proj i j
    rw [Fintype.sum_equiv finProdFinEquiv.symm
      (fun b ↦ V i b * star (V j b))
      (fun p : Fin P.size × Fin N ↦
        (if p.2 = 0 then P.proj i p.1 else 0) * star (if p.2 = 0 then P.proj j p.1 else 0))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hinner : ∀ k : Fin P.size,
        (∑ r : Fin N, (if r = 0 then P.proj i k else 0) *
          star (if r = 0 then P.proj j k else 0)) = P.proj i k * P.proj k j := fun k ↦ by
      rw [Finset.sum_eq_single (0 : Fin N)]
      · simp [hPstar]
      · intro r _ hr; simp [hr]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner]
    exact congrFun (congrFun P.isStarProjection.1.eq i) j

private lemma orderedK0_topLeftRingHom_bijective (N : ℕ) [NeZero N] (R : Type*)
    [NonUnitalSemiring R] [StarRing R] :
    Function.Bijective (StarProjection.OrderedK0.map (topLeftRingHom N R)) := by
  have hbijV : Function.Bijective (flattenProjMonoid N R) :=
    ⟨flattenProjMonoid_injective N R,
      fun x ↦ ⟨_, flattenProjMonoid_comp_topLeft N R x⟩⟩
  let eV : StarProjection.ProjectionMonoid (CStarMatrix (Fin N) (Fin N) R) ≃+
      StarProjection.ProjectionMonoid R := AddEquiv.ofBijective (flattenProjMonoid N R) hbijV
  have hinv : StarProjection.ProjectionMonoid.map (topLeftRingHom N R) =
      eV.symm.toAddMonoidHom :=
    AddMonoidHom.ext fun x ↦ eV.injective <| by
      change eV (StarProjection.ProjectionMonoid.map (topLeftRingHom N R) x) = eV (eV.symm x)
      rw [eV.apply_symm_apply]
      exact flattenProjMonoid_comp_topLeft N R x
  have hbijMapV : Function.Bijective
      (StarProjection.ProjectionMonoid.map (topLeftRingHom N R)) := by
    rw [hinv]; exact eV.symm.bijective
  let eMapV : StarProjection.ProjectionMonoid R ≃+
      StarProjection.ProjectionMonoid (CStarMatrix (Fin N) (Fin N) R) :=
    AddEquiv.ofBijective _ hbijMapV
  let invK0 : StarProjection.OrderedK0 (CStarMatrix (Fin N) (Fin N) R) →+
      StarProjection.OrderedK0 R :=
    StarProjection.OrderedK0.lift (StarProjection.toOrderedK0.comp eMapV.symm.toAddMonoidHom)
  refine Function.bijective_iff_has_inverse.mpr ⟨invK0, ?_, ?_⟩
  · intro g
    obtain ⟨a, b, rfl⟩ := StarProjection.exists_toOrderedK0_sub g
    simp only [map_sub, StarProjection.OrderedK0.map_toOrderedK0, invK0,
      StarProjection.OrderedK0.lift_toOrderedK0, AddMonoidHom.comp_apply]
    change StarProjection.toOrderedK0 (eMapV.symm (eMapV a)) -
        StarProjection.toOrderedK0 (eMapV.symm (eMapV b)) = _
    rw [eMapV.symm_apply_apply, eMapV.symm_apply_apply]
  · intro g
    obtain ⟨a, b, rfl⟩ := StarProjection.exists_toOrderedK0_sub g
    simp only [map_sub, invK0, StarProjection.OrderedK0.lift_toOrderedK0,
      AddMonoidHom.comp_apply]
    change StarProjection.OrderedK0.map (topLeftRingHom N R)
        (StarProjection.toOrderedK0 (eMapV.symm a)) -
      StarProjection.OrderedK0.map (topLeftRingHom N R)
        (StarProjection.toOrderedK0 (eMapV.symm b)) = _
    rw [StarProjection.OrderedK0.map_toOrderedK0, StarProjection.OrderedK0.map_toOrderedK0]
    change StarProjection.toOrderedK0 (eMapV (eMapV.symm a)) -
        StarProjection.toOrderedK0 (eMapV (eMapV.symm b)) = _
    rw [eMapV.apply_symm_apply, eMapV.apply_symm_apply]

/-- Unital matrix stability on `OrderedK0`: top-left corner embedding induces a bijection
$K_0(R) \xrightarrow{\sim} K_0(\mathrm{M}_N(R))$ for every $N \ge 1$. -/
theorem orderedK0_cstarMatrixTopLeft_bijective (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Function.Bijective (StarProjection.OrderedK0.map (cstarMatrixTopLeft N R)) := by
  have heq : StarProjection.OrderedK0.map (cstarMatrixTopLeft N R) =
      StarProjection.OrderedK0.map (topLeftRingHom N R) :=
    StarProjection.OrderedK0.map_congr fun _ ↦ rfl
  rw [heq]
  exact orderedK0_topLeftRingHom_bijective N R

/-- Unital matrix stability on `NK0`. -/
theorem nk0_cstarMatrixTopLeft_bijective (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Function.Bijective (NK0.map (cstarMatrixTopLeft N R)) := by
  have hfac : (NK0.map (cstarMatrixTopLeft N R) : NK0 R → NK0 (CStarMatrix (Fin N) (Fin N) R)) =
      (NK0.unitalEquiv (CStarMatrix (Fin N) (Fin N) R)).symm ∘
        StarProjection.OrderedK0.map (cstarMatrixTopLeft N R) ∘ NK0.unitalEquiv R := by
    funext g
    simp only [Function.comp_apply]
    apply (NK0.unitalEquiv (CStarMatrix (Fin N) (Fin N) R)).injective
    rw [AddEquiv.apply_symm_apply, NK0.unitalEquiv_map_nonUnital]
  rw [hfac]
  exact ((NK0.unitalEquiv _).symm.bijective).comp
    ((orderedK0_cstarMatrixTopLeft_bijective N R).comp (NK0.unitalEquiv R).bijective)

/-- Nonunital matrix stability on `NK0`: for every $N \ge 1$, the top-left embedding
$A \to \mathrm{M}_N^{\mathrm{nu}}(A)$ induces a bijection on $NK_0$. -/
theorem nk0_nonUnitalMatrixTopLeft_bijective (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] :
    Function.Bijective (NK0.map (nonUnitalMatrixTopLeft N A)) := by
  have htop := nk0_split_exact (j := Unitization.inrNonUnitalStarAlgHom ℂ A)
    (π := (unitizationFstHom A).toNonUnitalStarAlgHom)
    (s := (unitizationInlHom A).toNonUnitalStarAlgHom) Unitization.inr_injective
    (fun x ↦ ⟨fun hx ↦ ⟨x.snd, Unitization.ext (by simpa using hx.symm) rfl⟩,
      fun ⟨a, ha⟩ ↦ by subst ha; simp⟩)
    (NonUnitalStarAlgHom.ext fun c ↦ by simp)
  have hbot := nk0_split_exact (j := nonUnitalMatrixVal N A) (π := cstarMatrixFst N A)
    (s := cstarMatrixInl N A) (nonUnitalMatrixVal_injective N A)
    (fun X ↦ by
      have h := Set.ext_iff.mp (nonUnitalMatrix_exact N A) X
      exact h.symm)
    (NonUnitalStarAlgHom.ext fun X ↦ cstarMatrixFst_comp_inl N A X)
  have hsq1 : (nonUnitalMatrixVal N A).comp (nonUnitalMatrixTopLeft N A) =
      (cstarMatrixTopLeft N (Unitization ℂ A)).comp (Unitization.inrNonUnitalStarAlgHom ℂ A) :=
    NonUnitalStarAlgHom.ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  have hsq2 : (cstarMatrixFst N A).comp (cstarMatrixTopLeft N (Unitization ℂ A)) =
      (cstarMatrixTopLeft N ℂ).comp (unitizationFstHom A).toNonUnitalStarAlgHom := by
    ext x i j
    change unitizationFstHom A (if i = 0 ∧ j = 0 then x else 0) =
      if i = 0 ∧ j = 0 then unitizationFstHom A x else 0
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  have hmid := nk0_cstarMatrixTopLeft_bijective N (Unitization ℂ A)
  have hright := nk0_cstarMatrixTopLeft_bijective N ℂ
  have hcomm1 : ∀ x : NK0 A,
      NK0.map (nonUnitalMatrixVal N A) (NK0.map (nonUnitalMatrixTopLeft N A) x) =
        NK0.map (cstarMatrixTopLeft N (Unitization ℂ A))
          (NK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) x) := fun x ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, hsq1, NK0.map_comp, AddMonoidHom.comp_apply]
  have hcomm2 : ∀ z : NK0 (Unitization ℂ A),
      NK0.map (cstarMatrixFst N A) (NK0.map (cstarMatrixTopLeft N (Unitization ℂ A)) z) =
        NK0.map (cstarMatrixTopLeft N ℂ)
          (NK0.map (unitizationFstHom A).toNonUnitalStarAlgHom z) := fun z ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, hsq2, NK0.map_comp, AddMonoidHom.comp_apply]
  constructor
  · intro x y hxy
    have h1 : NK0.map (cstarMatrixTopLeft N (Unitization ℂ A))
          (NK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) x) =
        NK0.map (cstarMatrixTopLeft N (Unitization ℂ A))
          (NK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) y) := by
      rw [← hcomm1, ← hcomm1, hxy]
    exact htop.1 (hmid.1 h1)
  · intro y
    obtain ⟨z, hz⟩ := hmid.2 (NK0.map (nonUnitalMatrixVal N A) y)
    have hker : NK0.map (unitizationFstHom A).toNonUnitalStarAlgHom z = 0 := by
      apply hright.1
      rw [map_zero, ← hcomm2, hz]
      exact (hbot.2.2 _).mpr ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (htop.2.2 z).mp hker
    refine ⟨x, hbot.1 ?_⟩
    rw [hcomm1, hx, hz]

/-- Block flattening equivalence $\mathrm{M}_n(B) \simeq_\star \mathrm{M}_{n N}(R)$ induced by an
identification $e_B : B \simeq_\star \mathrm{M}_N(R)$, avoiding nested `CStarMatrix` typeclass
unfolding. -/
def flattenEquivOf {N : ℕ} {B R : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring R] [StarRing R] [Algebra ℂ R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) B ≃⋆ₐ[ℂ] CStarMatrix (Fin (n * N)) (Fin (n * N)) R where
  toFun X := CStarMatrix.ofMatrix fun a b ↦
    eB (X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
  invFun Y := CStarMatrix.ofMatrix fun i j ↦
    eB.symm (CStarMatrix.ofMatrix fun p q ↦
      Y (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q)))
  left_inv X := CStarMatrix.ext fun i j ↦ by
    change eB.symm (CStarMatrix.ofMatrix fun p q ↦
      eB (X (finProdFinEquiv.symm (finProdFinEquiv (i, p))).1
        (finProdFinEquiv.symm (finProdFinEquiv (j, q))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, p))).2
        (finProdFinEquiv.symm (finProdFinEquiv (j, q))).2) = X i j
    simp only [Equiv.symm_apply_apply]
    have hmat : (CStarMatrix.ofMatrix fun p q ↦ eB (X i j) p q) = eB (X i j) :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rw [hmat, eB.symm_apply_apply]
  right_inv Y := CStarMatrix.ext fun a b ↦ by
    change eB (eB.symm (CStarMatrix.ofMatrix fun p q ↦
      Y (finProdFinEquiv ((finProdFinEquiv.symm a).1, p))
        (finProdFinEquiv ((finProdFinEquiv.symm b).1, q))))
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = Y a b
    rw [eB.apply_symm_apply]
    change Y (finProdFinEquiv (finProdFinEquiv.symm a))
      (finProdFinEquiv (finProdFinEquiv.symm b)) = Y a b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_mul' X Y := CStarMatrix.ext fun a b ↦ by
    change eB ((X * Y) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 =
      ((CStarMatrix.ofMatrix fun a' b' ↦
          eB (X (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
            (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2) *
        (CStarMatrix.ofMatrix fun a' b' ↦
          eB (Y (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
            (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2)) a b
    have hlhs : eB ((X * Y) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
          (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 =
        ∑ k : Fin n, ∑ r : Fin N,
          eB (X (finProdFinEquiv.symm a).1 k) (finProdFinEquiv.symm a).2 r *
            eB (Y k (finProdFinEquiv.symm b).1) r (finProdFinEquiv.symm b).2 := by
      rw [CStarMatrix.mul_apply, map_sum, CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, CStarMatrix.mul_apply]
    let g : Fin n × Fin N → R := fun p ↦
      eB (X (finProdFinEquiv.symm a).1 p.1) (finProdFinEquiv.symm a).2 p.2 *
        eB (Y p.1 (finProdFinEquiv.symm b).1) p.2 (finProdFinEquiv.symm b).2
    rw [hlhs, CStarMatrix.mul_apply]
    exact (Fintype.sum_prod_type g).symm.trans
      (Fintype.sum_equiv finProdFinEquiv.symm
        (fun c : Fin (n * N) ↦
          (CStarMatrix.ofMatrix fun a' b' ↦
            eB (X (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
              (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2) a c *
          (CStarMatrix.ofMatrix fun a' b' ↦
            eB (Y (finProdFinEquiv.symm a').1 (finProdFinEquiv.symm b').1)
              (finProdFinEquiv.symm a').2 (finProdFinEquiv.symm b').2) c b)
        g (fun _ ↦ rfl)).symm
  map_add' X Y := CStarMatrix.ext fun a b ↦ by
    change eB (X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 +
        Y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [map_add]; rfl
  map_smul' c X := CStarMatrix.ext fun a b ↦ by
    change eB (c • X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [map_smul]; rfl
  map_star' X := CStarMatrix.ext fun a b ↦ by
    change eB (star (X (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).1))
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [map_star]; rfl

private noncomputable def flattenMatrixUnitaryOf {n N : ℕ} {B R : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R)
    (u : unitary (CStarMatrix (Fin n) (Fin n) B)) :
    unitary (CStarMatrix (Fin (n * N)) (Fin (n * N)) R) :=
  Unitary.mapStarAlgHom (flattenEquivOf eB n).toStarAlgHom u

private lemma coe_flattenMatrixUnitaryOf_apply {n N : ℕ} {B R : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R)
    (u : unitary (CStarMatrix (Fin n) (Fin n) B)) (a b : Fin (n * N)) :
    (flattenMatrixUnitaryOf eB u : CStarMatrix (Fin (n * N)) (Fin (n * N)) R) a b =
      eB ((u : CStarMatrix (Fin n) (Fin n) B)
        (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := rfl

private lemma flattenMatrixUnitaryOf_padOne {m M N : ℕ} {B R : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R) (h : m ≤ M)
    (u : unitary (CStarMatrix (Fin m) (Fin m) B)) :
    flattenMatrixUnitaryOf eB (padOne h u) =
      padOne (Nat.mul_le_mul_right N h) (flattenMatrixUnitaryOf eB u) := by
  refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
  rw [coe_flattenMatrixUnitaryOf_apply, coe_padOne_apply, coe_padOne_apply]
  set pa := finProdFinEquiv.symm a
  set pb := finProdFinEquiv.symm b
  have ha_eq : a.1 = pa.1.1 * N + pa.2.1 := finProdFinEquiv_symm_val a
  have hb_eq : b.1 = pb.1.1 * N + pb.2.1 := finProdFinEquiv_symm_val b
  have ha_iff : pa.1.1 < m ↔ a.1 < m * N := by
    constructor
    · intro hlt; nlinarith [pa.2.2]
    · intro hlt; by_contra hge; have hle := Nat.le_of_not_lt hge; nlinarith [pa.2.2]
  have hb_iff : pb.1.1 < m ↔ b.1 < m * N := by
    constructor
    · intro hlt; nlinarith [pb.2.2]
    · intro hlt; by_contra hge; have hle := Nat.le_of_not_lt hge; nlinarith [pb.2.2]
  by_cases ha : pa.1.1 < m
  · have ha' : a.1 < m * N := ha_iff.mp ha
    simp only [ha, ha', ↓reduceDIte]
    by_cases hb : pb.1.1 < m
    · have hb' : b.1 < m * N := hb_iff.mp hb
      simp only [hb, hb', ↓reduceDIte]
      rw [coe_flattenMatrixUnitaryOf_apply]
      have hpa' :
          finProdFinEquiv.symm (⟨a.1, ha'⟩ : Fin (m * N)) = (⟨pa.1.1, ha⟩, pa.2) := by
        apply finProdFinEquiv.injective; apply Fin.ext
        rw [finProdFinEquiv.apply_symm_apply]
        change a.1 = pa.2.1 + N * pa.1.1
        linarith [Nat.mul_comm pa.1.1 N]
      have hpb' :
          finProdFinEquiv.symm (⟨b.1, hb'⟩ : Fin (m * N)) = (⟨pb.1.1, hb⟩, pb.2) := by
        apply finProdFinEquiv.injective; apply Fin.ext
        rw [finProdFinEquiv.apply_symm_apply]
        change b.1 = pb.2.1 + N * pb.1.1
        linarith [Nat.mul_comm pb.1.1 N]
      rw [hpa', hpb']
    · have hb' : ¬ b.1 < m * N := fun hc ↦ hb (hb_iff.mpr hc)
      simp only [hb, hb', ↓reduceDIte, map_zero]; rfl
  · have ha' : ¬ a.1 < m * N := fun hc ↦ ha (ha_iff.mpr hc)
    simp only [ha, ha', ↓reduceDIte]
    have heq_iff : (pa.1 = pb.1 ∧ pa.2 = pb.2) ↔ a = b := by
      constructor
      · rintro ⟨h1, h2⟩
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases h1 : pa.1 = pb.1
    · simp only [h1, ↓reduceIte, map_one, CStarMatrix.one_apply]
      by_cases h2 : pa.2 = pb.2
      · have hab : a = b := heq_iff.mp ⟨h1, h2⟩
        simp [h2, hab]
      · have hab : a ≠ b := fun hc ↦ h2 (heq_iff.mpr hc).2
        simp [h2, hab]
    · have hab : a ≠ b := fun hc ↦ h1 (heq_iff.mpr hc).1
      simp [h1, hab]

private noncomputable def flattenK1Of {N : ℕ} {B R : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R) :
    K1Group B →+ K1Group R where
  toFun := Quotient.lift
    (fun U : MatrixUnitary B ↦ k1OfUnitary (flattenMatrixUnitaryOf eB U.val))
    fun U V ⟨M, hMU, hMV, hmem⟩ ↦ Quotient.sound <| by
      refine ⟨M * N, Nat.mul_le_mul_right N hMU, Nat.mul_le_mul_right N hMV, ?_⟩
      change padOne (Nat.mul_le_mul_right N hMU) (flattenMatrixUnitaryOf eB U.val) *
          (padOne (Nat.mul_le_mul_right N hMV) (flattenMatrixUnitaryOf eB V.val))⁻¹ ∈ _
      rw [← flattenMatrixUnitaryOf_padOne eB hMU, ← flattenMatrixUnitaryOf_padOne eB hMV,
        flattenMatrixUnitaryOf, flattenMatrixUnitaryOf, ← map_inv, ← map_mul]
      exact Unitary.mapStarAlgHom_mem_pathComponentOne
        (flattenEquivOf eB M).toStarAlgHom hmem
  map_zero' := by
    change k1OfUnitary (flattenMatrixUnitaryOf eB (1 : unitary (CStarMatrix (Fin 0) (Fin 0) B))) = 0
    rw [flattenMatrixUnitaryOf, map_one, k1OfUnitary_one]
  map_add' x y := Quotient.inductionOn₂ x y fun U V ↦ by
    change k1OfUnitary (flattenMatrixUnitaryOf eB (padOne (le_max_left U.size V.size) U.val *
        padOne (le_max_right U.size V.size) V.val)) =
      k1OfUnitary (flattenMatrixUnitaryOf eB U.val) + k1OfUnitary (flattenMatrixUnitaryOf eB V.val)
    rw [flattenMatrixUnitaryOf, map_mul, k1OfUnitary_mul]
    change k1OfUnitary (flattenMatrixUnitaryOf eB (padOne (le_max_left U.size V.size) U.val)) +
        k1OfUnitary (flattenMatrixUnitaryOf eB (padOne (le_max_right U.size V.size) V.val)) = _
    rw [flattenMatrixUnitaryOf_padOne, flattenMatrixUnitaryOf_padOne,
      k1OfUnitary_padOne, k1OfUnitary_padOne]

private lemma flattenK1Of_injective {N : ℕ} [NeZero N] {B R : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R) :
    Function.Injective (flattenK1Of eB) := by
  rw [injective_iff_map_eq_zero]
  refine K1Group.ind fun {n} u hu ↦ ?_
  change k1OfUnitary (flattenMatrixUnitaryOf eB u) =
    k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) R)) at hu
  have hst := (k1OfUnitary_eq_k1OfUnitary_iff _ _).mp hu
  rcases hst with ⟨M, hM, _, hmem⟩
  dsimp only at hM hmem
  rw [padOne_one, inv_one, mul_one] at hmem
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hle : M ≤ M * N := Nat.le_mul_of_pos_right M hNpos
  have hnM : n ≤ M := by
    by_contra hgt
    have hlt : M < n := Nat.lt_of_not_ge hgt
    have : M * N < n * N := Nat.mul_lt_mul_of_pos_right hlt hNpos
    omega
  have hmem2 : padOne (Nat.mul_le_mul_right N hnM) (flattenMatrixUnitaryOf eB u) ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin (M * N)) (Fin (M * N)) R)) := by
    have hpad := padOne_mem_pathComponentOne hle hmem
    rwa [padOne_trans] at hpad
  rw [← flattenMatrixUnitaryOf_padOne eB hnM] at hmem2
  have hback := Unitary.mapStarAlgHom_mem_pathComponentOne
    (flattenEquivOf eB M).symm.toStarAlgHom hmem2
  have hid : Unitary.mapStarAlgHom (flattenEquivOf eB M).symm.toStarAlgHom
      (flattenMatrixUnitaryOf eB (padOne hnM u)) = padOne hnM u :=
    Subtype.ext ((flattenEquivOf eB M).symm_apply_apply _)
  rw [hid] at hback
  rw [← k1OfUnitary_padOne hnM u]
  exact k1OfUnitary_eq_zero_of_mem_pathComponentOne hback

@[nolint unusedArguments]
private def prodUnitUnitary {n : ℕ} {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    unitary (CStarMatrix (Fin n) (Fin n) (R × ℂ)) :=
  ⟨CStarMatrix.ofMatrix (fun i j ↦ (u.1 i j, (1 : CStarMatrix (Fin n) (Fin n) ℂ) i j)), by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ext fun i j ↦ Prod.ext ?_ ?_,
      CStarMatrix.ext fun i j ↦ Prod.ext ?_ ?_⟩
    · rw [CStarMatrix.mul_apply, Prod.fst_sum]
      have h := congrFun (congrFun u.2.1 i) j
      rw [CStarMatrix.mul_apply] at h
      refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_)
      rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl
    · rw [CStarMatrix.mul_apply, Prod.snd_sum]
      have h1 := congrFun (congrFun (1 : unitary (CStarMatrix (Fin n) (Fin n) ℂ)).2.1 i) j
      rw [CStarMatrix.mul_apply] at h1
      refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h1.trans ?_)
      rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl
    · rw [CStarMatrix.mul_apply, Prod.fst_sum]
      have h := congrFun (congrFun u.2.2 i) j
      rw [CStarMatrix.mul_apply] at h
      refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h.trans ?_)
      rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl
    · rw [CStarMatrix.mul_apply, Prod.snd_sum]
      have h1 := congrFun (congrFun (1 : unitary (CStarMatrix (Fin n) (Fin n) ℂ)).2.2 i) j
      rw [CStarMatrix.mul_apply] at h1
      refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (h1.trans ?_)
      rw [CStarMatrix.one_apply, CStarMatrix.one_apply]; split_ifs <;> rfl⟩

private lemma nk1_topLeft_bijective_of {N : ℕ} [NeZero N] {B R : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (eB : B ≃⋆ₐ[ℂ] CStarMatrix (Fin N) (Fin N) R) :
    Function.Bijective
      (NK1.map (eB.symm.toStarAlgHom.toNonUnitalStarAlgHom.comp (cstarMatrixTopLeft N R))) := by
  let ι : R →⋆ₙₐ[ℂ] B :=
    eB.symm.toStarAlgHom.toNonUnitalStarAlgHom.comp (cstarMatrixTopLeft N R)
  let ψ : K1Group R →+ K1Group B :=
    (NK1.unitalEquiv B).toAddMonoidHom.comp
      ((NK1.map ι).comp (NK1.unitalEquiv R).symm.toAddMonoidHom)
  have hcomp : ∀ x : K1Group R, flattenK1Of eB (ψ x) = x := K1Group.ind fun {n} u ↦ by
    let f : (R × ℂ) →⋆ₐ[ℂ] B :=
      ((StarAlgHom.fst ℂ B ℂ).comp (unitizationUnitalEquiv B).toStarAlgHom).comp
        ((Unitization.starMap ι).comp (unitizationUnitalEquiv R).symm.toStarAlgHom)
    have hf_apply : ∀ (r : R) (c : ℂ) (i j : Fin N),
        eB (f (r, c)) i j =
          if i = 0 ∧ j = 0 then r else if i = j then algebraMap ℂ R c else 0 := by
      intro r c i j
      have hf_eq : f (r, c) = ι (r - algebraMap ℂ R c) + algebraMap ℂ B c := by
        change (unitizationUnitalEquiv B
          (Unitization.starMap ι ((unitizationUnitalEquiv R).symm (r, c)))).1 = _
        rw [unitizationUnitalEquiv_symm_apply, map_add, Unitization.starMap_inl,
          Unitization.starMap_inr, unitizationUnitalEquiv_apply, Unitization.algebraMap_eq_inl]
        simp
      have heB_alg :
          eB (algebraMap ℂ B c) = algebraMap ℂ (CStarMatrix (Fin N) (Fin N) R) c := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
      have h2 : (algebraMap ℂ (CStarMatrix (Fin N) (Fin N) R) c) i j =
          if i = j then algebraMap ℂ R c else 0 := by
        rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply, CStarMatrix.one_apply]
        by_cases hij : i = j
        · simp [hij, Algebra.smul_def]
        · simp [hij]
      rw [hf_eq, map_add, show eB (ι (r - algebraMap ℂ R c)) =
          cstarMatrixTopLeft N R (r - algebraMap ℂ R c) from eB.apply_symm_apply _, heB_alg,
        CStarMatrix.add_apply, h2]
      change (if i = 0 ∧ j = 0 then r - algebraMap ℂ R c else 0) +
        (if i = j then algebraMap ℂ R c else 0) = _
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; simp
      · simp [hi, hj, Ne.symm hj]
      · simp [hi, hj]
      · by_cases hij : i = j <;> simp [hi, hj, hij]
    let u1 := prodUnitUnitary u
    have hu1_eq : (K1Group.prodAddEquiv (A := R) (B := ℂ)).symm (k1OfUnitary u, 0) =
        k1OfUnitary u1 := by
      apply (K1Group.prodAddEquiv (A := R) (B := ℂ)).injective
      rw [AddEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · change k1OfUnitary u = k1OfUnitary (mapMatrixUnitary n (StarAlgHom.fst ℂ R ℂ) u1)
        rfl
      · exact @Subsingleton.elim _ K1Group.subsingleton_complex _ _
    have hψu : ψ (k1OfUnitary u) = k1OfUnitary (mapMatrixUnitary n f u1) := by
      dsimp only [ψ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
        AddEquiv.coe_toAddMonoidHom]
      change K1Group.map (StarAlgHom.fst ℂ B ℂ)
          (K1Group.map (unitizationUnitalEquiv B).toStarAlgHom
            (K1Group.map (Unitization.starMap ι)
              (K1Group.map (unitizationUnitalEquiv R).symm.toStarAlgHom
                ((K1Group.prodAddEquiv (A := R) (B := ℂ)).symm (k1OfUnitary u, 0))))) = _
      rw [hu1_eq]; rfl
    rw [hψu]
    change k1OfUnitary (flattenMatrixUnitaryOf eB (mapMatrixUnitary n f u1)) = k1OfUnitary u
    let swapEquiv : Fin (n * N) ≃ Fin (n * N) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin n) (Fin N)).trans
        ((finProdFinEquiv (m := N) (n := n)).trans (finCongr (Nat.mul_comm N n))))
    have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hflat_eq :
        reindexUnitary swapEquiv (flattenMatrixUnitaryOf eB (mapMatrixUnitary n f u1)) =
          padOne (Nat.le_mul_of_pos_right n hNpos) u := by
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      rw [coe_reindexUnitary_apply, coe_flattenMatrixUnitaryOf_apply,
        coe_mapMatrixUnitary_apply, coe_padOne_apply]
      set qa := finProdFinEquiv.symm (swapEquiv.symm a)
      set qb := finProdFinEquiv.symm (swapEquiv.symm b)
      change eB (f (u1.1 qa.1 qb.1)) qa.2 qb.2 = _
      rw [hf_apply]
      have ha_val : a.1 = qa.2.1 * n + qa.1.1 := by
        have h1 : swapEquiv (finProdFinEquiv qa) = a := by
          dsimp only [qa]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only [swapEquiv] at h1
        rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.prodComm_apply,
          Prod.swap_prod_mk, Equiv.trans_apply] at h1
        have h2 := congrArg Fin.val h1
        change qa.1.1 + n * qa.2.1 = a.1 at h2
        linarith [Nat.mul_comm qa.2.1 n]
      have hb_val : b.1 = qb.2.1 * n + qb.1.1 := by
        have h1 : swapEquiv (finProdFinEquiv qb) = b := by
          dsimp only [qb]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        dsimp only [swapEquiv] at h1
        rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.prodComm_apply,
          Prod.swap_prod_mk, Equiv.trans_apply] at h1
        have h2 := congrArg Fin.val h1
        change qb.1.1 + n * qb.2.1 = b.1 at h2
        linarith [Nat.mul_comm qb.2.1 n]
      have ha_zero : qa.2 = 0 ↔ a.1 < n := by
        constructor
        · intro h0; rw [ha_val, h0]; simp
        · intro hlt
          apply Fin.ext; by_contra hne
          have h1 : 1 ≤ qa.2.1 := Nat.pos_of_ne_zero hne
          nlinarith
      have hb_zero : qb.2 = 0 ↔ b.1 < n := by
        constructor
        · intro h0; rw [hb_val, h0]; simp
        · intro hlt
          apply Fin.ext; by_contra hne
          have h1 : 1 ≤ qb.2.1 := Nat.pos_of_ne_zero hne
          nlinarith
      have heq_iff : (qa.1 = qb.1 ∧ qa.2 = qb.2) ↔ a = b := by
        constructor
        · rintro ⟨h1, h2⟩
          exact swapEquiv.symm.injective (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        · rintro rfl; exact ⟨rfl, rfl⟩
      by_cases ha : qa.2 = 0
      · have ha' : a.1 < n := ha_zero.mp ha
        simp only [ha, ha', true_and, ↓reduceDIte]
        by_cases hb : qb.2 = 0
        · have hb' : b.1 < n := hb_zero.mp hb
          simp only [hb, hb', ↓reduceIte, ↓reduceDIte]
          have hqa1 : qa.1 = ⟨a.1, ha'⟩ := Fin.ext (by rw [ha_val, ha]; simp)
          have hqb1 : qb.1 = ⟨b.1, hb'⟩ := Fin.ext (by rw [hb_val, hb]; simp)
          change u.1 qa.1 qb.1 = u.1 ⟨a.1, ha'⟩ ⟨b.1, hb'⟩
          rw [hqa1, hqb1]
        · have hb' : ¬ b.1 < n := fun hc ↦ hb (hb_zero.mpr hc)
          have hne : (0 : Fin N) ≠ qb.2 := fun h ↦ hb h.symm
          simp [hb, hb', hne]
      · have ha' : ¬ a.1 < n := fun hc ↦ ha (ha_zero.mpr hc)
        simp only [ha, ha', false_and, ↓reduceIte, ↓reduceDIte]
        by_cases h2 : qa.2 = qb.2
        · simp only [h2, ↓reduceIte]
          change algebraMap ℂ R ((1 : CStarMatrix (Fin n) (Fin n) ℂ) qa.1 qb.1) = _
          rw [CStarMatrix.one_apply]
          by_cases h1 : qa.1 = qb.1
          · have hab : a = b := heq_iff.mp ⟨h1, h2⟩
            simp [h1, hab]
          · have hab : a ≠ b := fun hc ↦ h1 (heq_iff.mpr hc).1
            simp [h1, hab]
        · have hab : a ≠ b := fun hc ↦ h2 (heq_iff.mpr hc).2
          simp [h2, hab]
    rw [← k1OfUnitary_reindex swapEquiv, hflat_eq, k1OfUnitary_padOne]
  have hbijψ : Function.Bijective ψ := by
    have hbijF : Function.Bijective (flattenK1Of eB) :=
      ⟨flattenK1Of_injective eB, fun x ↦ ⟨ψ x, hcomp x⟩⟩
    exact Function.bijective_iff_has_inverse.mpr
      ⟨flattenK1Of eB, hcomp, fun y ↦ hbijF.1 (hcomp (flattenK1Of eB y))⟩
  have hfac : (NK1.map ι : NK1 R → NK1 B) =
      (NK1.unitalEquiv B).symm ∘ ψ ∘ NK1.unitalEquiv R := by
    funext x
    change NK1.map ι x =
      (NK1.unitalEquiv B).symm ((NK1.unitalEquiv B) (NK1.map ι
        ((NK1.unitalEquiv R).symm ((NK1.unitalEquiv R) x))))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rw [hfac]
  exact ((NK1.unitalEquiv B).symm.bijective).comp (hbijψ.comp (NK1.unitalEquiv R).bijective)

/-- Unital matrix stability on `NK1`: for every $N \ge 1$ and unital $C^*$-algebra $R$, the
top-left corner embedding $R \to \mathrm{M}_N(R)$ induces a bijection on `NK1`. -/
theorem nk1_cstarMatrixTopLeft_bijective (N : ℕ) [NeZero N] (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] :
    Function.Bijective (NK1.map (cstarMatrixTopLeft N R)) := by
  let e := StarAlgEquiv.refl (R := ℂ) (A := CStarMatrix (Fin N) (Fin N) R)
  have heq : cstarMatrixTopLeft N R =
      e.symm.toStarAlgHom.toNonUnitalStarAlgHom.comp (cstarMatrixTopLeft N R) :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  rw [heq]
  exact nk1_topLeft_bijective_of (N := N) (R := R) e

/-- Nonunital matrix stability on `NK1`: for every $N \ge 1$, the top-left embedding
$A \to \mathrm{M}_N^{\mathrm{nu}}(A)$ induces a bijection on $NK_1$. -/
theorem nk1_nonUnitalMatrixTopLeft_bijective (N : ℕ) [NeZero N] (A : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Function.Bijective (NK1.map (nonUnitalMatrixTopLeft N A)) := by
  have htop := nk1_split_exact (j := Unitization.inrNonUnitalStarAlgHom ℂ A)
    (π := (unitizationFstHom A).toNonUnitalStarAlgHom)
    (s := (unitizationInlHom A).toNonUnitalStarAlgHom) Unitization.inr_injective
    (fun x ↦ ⟨fun hx ↦ ⟨x.snd, Unitization.ext (by simpa using hx.symm) rfl⟩,
      fun ⟨a, ha⟩ ↦ by subst ha; simp⟩)
    (NonUnitalStarAlgHom.ext fun c ↦ by simp)
  have hbot := nk1_split_exact (j := nonUnitalMatrixVal N A) (π := cstarMatrixFst N A)
    (s := cstarMatrixInl N A) (nonUnitalMatrixVal_injective N A)
    (fun X ↦ by
      have h := Set.ext_iff.mp (nonUnitalMatrix_exact N A) X
      exact h.symm)
    (NonUnitalStarAlgHom.ext fun X ↦ cstarMatrixFst_comp_inl N A X)
  have hsq1 : (nonUnitalMatrixVal N A).comp (nonUnitalMatrixTopLeft N A) =
      (cstarMatrixTopLeft N (Unitization ℂ A)).comp (Unitization.inrNonUnitalStarAlgHom ℂ A) :=
    NonUnitalStarAlgHom.ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  have hsq2 : (cstarMatrixFst N A).comp (cstarMatrixTopLeft N (Unitization ℂ A)) =
      (cstarMatrixTopLeft N ℂ).comp (unitizationFstHom A).toNonUnitalStarAlgHom := by
    refine NonUnitalStarAlgHom.ext fun x ↦ CStarMatrix.ext fun i j ↦ ?_
    change unitizationFstHom A (if i = 0 ∧ j = 0 then x else 0) =
      if i = 0 ∧ j = 0 then unitizationFstHom A x else 0
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  have hmid := nk1_cstarMatrixTopLeft_bijective N (Unitization ℂ A)
  have hright := nk1_cstarMatrixTopLeft_bijective N ℂ
  have hcomm1 : ∀ x : NK1 A,
      NK1.map (nonUnitalMatrixVal N A) (NK1.map (nonUnitalMatrixTopLeft N A) x) =
        NK1.map (cstarMatrixTopLeft N (Unitization ℂ A))
          (NK1.map (Unitization.inrNonUnitalStarAlgHom ℂ A) x) := fun x ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, hsq1, NK1.map_comp, AddMonoidHom.comp_apply]
  have hcomm2 : ∀ z : NK1 (Unitization ℂ A),
      NK1.map (cstarMatrixFst N A) (NK1.map (cstarMatrixTopLeft N (Unitization ℂ A)) z) =
        NK1.map (cstarMatrixTopLeft N ℂ)
          (NK1.map (unitizationFstHom A).toNonUnitalStarAlgHom z) := fun z ↦ by
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, hsq2, NK1.map_comp, AddMonoidHom.comp_apply]
  constructor
  · intro x y hxy
    have h1 : NK1.map (cstarMatrixTopLeft N (Unitization ℂ A))
          (NK1.map (Unitization.inrNonUnitalStarAlgHom ℂ A) x) =
        NK1.map (cstarMatrixTopLeft N (Unitization ℂ A))
          (NK1.map (Unitization.inrNonUnitalStarAlgHom ℂ A) y) := by
      rw [← hcomm1, ← hcomm1, hxy]
    exact htop.1 (hmid.1 h1)
  · intro y
    obtain ⟨z, hz⟩ := hmid.2 (NK1.map (nonUnitalMatrixVal N A) y)
    have hker : NK1.map (unitizationFstHom A).toNonUnitalStarAlgHom z = 0 := by
      apply hright.1
      rw [map_zero, ← hcomm2, hz]
      exact (hbot.2.2 _).mpr ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (htop.2.2 z).mp hker
    refine ⟨x, hbot.1 ?_⟩
    rw [hcomm1, hx, hz]

end MatrixStability

/-! ### Section 2: Intrinsic Polar Unitary Approximation -/

section PolarUnitary

variable {R : Type*} [CStarAlgebra R]

/-- Every real spectral value of a self-adjoint element $s$ with $\|s - 1\| < 1$ is positive. -/
lemma spectrum_pos_of_norm_sub_one_lt_one {s : R} (hs : IsSelfAdjoint s)
    (h1 : ‖s - 1‖ < 1) {t : ℝ} (ht : t ∈ spectrum ℝ s) : 0 < t := by
  have hsub : s - 1 = cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s := by
    rw [cfc_sub (fun x : ℝ ↦ x) (1 : ℝ → ℝ) s continuousOn_id continuousOn_const,
      cfc_id' ℝ s hs, cfc_one ℝ s]
  have hle : |t - 1| ≤ ‖s - 1‖ := by
    rw [← Real.norm_eq_abs, hsub]
    exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s ht
      (continuousOn_id.sub continuousOn_const) hs
  linarith [(abs_le.mp hle).1]

/-- The map $t \mapsto t^{-1/2}$ is continuous on the real spectrum of a self-adjoint element $s$
with $\|s - 1\| < 1$. -/
lemma inv_sqrt_continuousOn_spectrum {s : R} (hs : IsSelfAdjoint s) (h1 : ‖s - 1‖ < 1) :
    ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ s) :=
  ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun _ ht ↦
    ne_of_gt (Real.sqrt_pos.mpr (spectrum_pos_of_norm_sub_one_lt_one hs h1 ht))

/-- Any element $a$ of a unital $C^*$-algebra with $\|a - 1\| < 1$ is a unit. -/
lemma isUnit_of_norm_sub_one_lt_one {a : R} (ha : ‖a - 1‖ < 1) : IsUnit a := by
  have h : ‖(1 : R) - a‖ < 1 := by rwa [norm_sub_rev]
  have hu : IsUnit (1 - (1 - a)) := isUnit_one_sub_of_norm_lt_one h
  rwa [sub_sub_cancel] at hu

/-- Intrinsic polar unitary $b (b^* b)^{-1/2} \in \mathcal{U}(R)$ for any element $b$ with
$\|b^* b - 1\| < 1$ and $\|b b^* - 1\| < 1$. -/
noncomputable def polarUnitary (b : R)
    (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1) : unitary R :=
  ⟨b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b), by
    set s : R := star b * b
    have hs : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self b
    set h : R := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s
    have hcont := inv_sqrt_continuousOn_spectrum hs h1
    have hh_sa : IsSelfAdjoint h :=
      IsSelfAdjoint.cfc (f := fun t : ℝ ↦ (Real.sqrt t)⁻¹) (a := s)
    have hcomm : Commute h s := Commute.cfc_real (Commute.refl s) _
    have hhs : h * s * h = 1 := by
      rw [mul_assoc, hcomm.symm.eq, ← mul_assoc]
      have hsq : h * h * s =
          cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t) s := by
        have hhh : h * h = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) s :=
          (cfc_mul (fun t : ℝ ↦ (Real.sqrt t)⁻¹)
            (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s hcont hcont).symm
        calc h * h * s
            = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) s *
                cfc (fun t : ℝ ↦ t) s := by rw [hhh, cfc_id' ℝ s hs]
          _ = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t) s :=
                (cfc_mul (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹)
                  (fun t : ℝ ↦ t) s (hcont.mul hcont) continuousOn_id).symm
      rw [hsq]
      have heq : Set.EqOn
          (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t) (1 : ℝ → ℝ)
          (spectrum ℝ s) := fun t ht ↦ by
        have ht0 : 0 < t := spectrum_pos_of_norm_sub_one_lt_one hs h1 ht
        have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
        have hne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
        change (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1
        field_simp [hne]; rw [sq, hsqt]
      rw [cfc_congr heq, cfc_one ℝ s]
    have hisom : star (b * h) * (b * h) = 1 := by
      rw [star_mul, hh_sa.star_eq, mul_assoc, ← mul_assoc (star b), ← mul_assoc h]
      exact hhs
    have hb_unit : IsUnit b := by
      obtain ⟨u1, hu1⟩ := isUnit_of_norm_sub_one_lt_one h1
      obtain ⟨u2, hu2⟩ := isUnit_of_norm_sub_one_lt_one h2
      refine ⟨⟨b, star b * (↑u2⁻¹ : R), ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, ← hu2]; exact u2.mul_inv
      · have hl : ((↑u1⁻¹ : R) * star b) * b = 1 := by
          rw [mul_assoc]; change (↑u1⁻¹ : R) * s = 1; rw [← hu1]; exact u1.inv_mul
        calc star b * (↑u2⁻¹ : R) * b = 1 * (star b * (↑u2⁻¹ : R) * b) := (one_mul _).symm
          _ = ((↑u1⁻¹ : R) * star b * b) * (star b * (↑u2⁻¹ : R) * b) := by rw [hl]
          _ = (↑u1⁻¹ : R) * star b * (b * (star b * (↑u2⁻¹ : R))) * b := by
                simp [mul_assoc]
          _ = (↑u1⁻¹ : R) * star b * 1 * b := by
              rw [← mul_assoc b, ← hu2, Units.mul_inv]
          _ = 1 := by rw [mul_one, hl]
    have hh_unit : IsUnit h := by
      refine ⟨⟨h, h * s, ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, mul_assoc h h s, hcomm.eq, ← mul_assoc, hhs]
      · exact hhs
    have hbh_unit : IsUnit (b * h) := hb_unit.mul hh_unit
    rw [Unitary.mem_iff]
    refine ⟨hisom, ?_⟩
    obtain ⟨w, hw⟩ := hbh_unit
    have hstar_eq : star (b * h) = (↑w⁻¹ : R) := by
      calc star (b * h) = star (b * h) * (b * h * (↑w⁻¹ : R)) := by
            rw [← hw, Units.mul_inv, mul_one]
        _ = (star (b * h) * (b * h)) * (↑w⁻¹ : R) := (mul_assoc _ _ _).symm
        _ = (↑w⁻¹ : R) := by rw [hisom, one_mul]
    rw [hstar_eq, ← hw]; exact w.mul_inv⟩

/-- Underlying element formula for `polarUnitary`. -/
lemma coe_polarUnitary (b : R) (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1) :
    (polarUnitary b h1 h2 : R) = b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b) := rfl

/-- Unital $*$-homomorphisms commute with `polarUnitary`. -/
lemma map_polarUnitary {S : Type*} [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) (b : R)
    (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1)
    (h1' : ‖star (φ b) * φ b - 1‖ < 1) (h2' : ‖φ b * star (φ b) - 1‖ < 1) :
    Unitary.mapStarAlgHom φ (polarUnitary b h1 h2) = polarUnitary (φ b) h1' h2' := by
  apply Subtype.ext
  change φ (b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b)) =
    φ b * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star (φ b) * φ b)
  rw [map_mul, StarAlgHom.map_cfc φ (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (star b * b)
    (hf := inv_sqrt_continuousOn_spectrum (IsSelfAdjoint.star_mul_self b) h1)
    (hφa := by rw [map_mul, map_star]; exact IsSelfAdjoint.star_mul_self (φ b)),
    map_mul, map_star]

/-- If $\|b - u\| < 1/4$ for a unitary $u$, then both $\|b^* b - 1\|$ and $\|b b^* - 1\|$ are
strictly less than $9/16$. -/
lemma norm_star_mul_sub_one_lt_of_close_unitary (b : R) (u : unitary R)
    (hbu : ‖b - (u : R)‖ < 1 / 4) :
    ‖star b * b - 1‖ < 9 / 16 ∧ ‖b * star b - 1‖ < 9 / 16 := by
  have hu_le : ‖(u : R)‖ ≤ 1 := by
    by_cases hnt : Nontrivial R
    · exact le_of_eq (CStarRing.norm_coe_unitary u)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (u : R) 0, norm_zero]; norm_num
  have hb_le : ‖b‖ ≤ 5 / 4 := by
    calc ‖b‖ = ‖(u : R) + (b - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(u : R)‖ + ‖b - (u : R)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 4 := by linarith
      _ = 5 / 4 := by norm_num
  constructor
  · have heq : star b * b - 1 = star (b - (u : R)) * b + star (u : R) * (b - (u : R)) := by
      rw [star_sub, sub_mul, mul_sub, sub_add_sub_cancel, u.2.1]
    rw [heq]
    calc ‖star (b - (u : R)) * b + star (u : R) * (b - (u : R))‖
        ≤ ‖star (b - (u : R)) * b‖ + ‖star (u : R) * (b - (u : R))‖ := norm_add_le _ _
      _ ≤ ‖star (b - (u : R))‖ * ‖b‖ + ‖star (u : R)‖ * ‖b - (u : R)‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ = ‖b - (u : R)‖ * ‖b‖ + ‖(u : R)‖ * ‖b - (u : R)‖ := by
            rw [norm_star, norm_star]
      _ < (1 / 4) * (5 / 4) + 1 * (1 / 4) := by
            nlinarith [norm_nonneg (b - (u : R)), norm_nonneg b]
      _ = 9 / 16 := by norm_num
  · have heq : b * star b - 1 = (b - (u : R)) * star b + (u : R) * star (b - (u : R)) := by
      rw [star_sub, sub_mul, mul_sub, sub_add_sub_cancel, u.2.2]
    rw [heq]
    calc ‖(b - (u : R)) * star b + (u : R) * star (b - (u : R))‖
        ≤ ‖(b - (u : R)) * star b‖ + ‖(u : R) * star (b - (u : R))‖ := norm_add_le _ _
      _ ≤ ‖b - (u : R)‖ * ‖star b‖ + ‖(u : R)‖ * ‖star (b - (u : R))‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ = ‖b - (u : R)‖ * ‖b‖ + ‖(u : R)‖ * ‖b - (u : R)‖ := by
            rw [norm_star, norm_star]
      _ < (1 / 4) * (5 / 4) + 1 * (1 / 4) := by
            nlinarith [norm_nonneg (b - (u : R)), norm_nonneg b]
      _ = 9 / 16 := by norm_num

/-- Quantitative distance estimate for `polarUnitary`: if `‖b - u‖ < 1 / 4`, then
`‖polarUnitary b - u‖ ≤ 5 * ‖b - u‖`. -/
theorem norm_polarUnitary_sub_le (b : R) (u : unitary R) (hbu : ‖b - (u : R)‖ < 1 / 4)
    (h1 : ‖star b * b - 1‖ < 1) (h2 : ‖b * star b - 1‖ < 1) :
    ‖(polarUnitary b h1 h2 : R) - (u : R)‖ ≤ 5 * ‖b - (u : R)‖ := by
  set r := ‖b - (u : R)‖
  have hu_le : ‖(u : R)‖ ≤ 1 := by
    by_cases hnt : Nontrivial R
    · exact le_of_eq (CStarRing.norm_coe_unitary u)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim (u : R) 0, norm_zero]; norm_num
  have hb_le : ‖b‖ ≤ 5 / 4 := by
    calc ‖b‖ = ‖(u : R) + (b - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(u : R)‖ + r := norm_add_le _ _
      _ ≤ 5 / 4 := by linarith
  set s : R := star b * b
  have hs : IsSelfAdjoint s := IsSelfAdjoint.star_mul_self b
  have hs_le : ‖s - 1‖ ≤ (9 / 4) * r := by
    have heq : s - 1 = star (b - (u : R)) * b + star (u : R) * (b - (u : R)) := by
      rw [star_sub, sub_mul, mul_sub, sub_add_sub_cancel, u.2.1]
    rw [heq]
    calc ‖star (b - (u : R)) * b + star (u : R) * (b - (u : R))‖
        ≤ ‖star (b - (u : R))‖ * ‖b‖ + ‖star (u : R)‖ * r :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = r * ‖b‖ + ‖(u : R)‖ * r := by rw [norm_star, norm_star]
      _ ≤ r * (5 / 4) + 1 * r := by nlinarith [norm_nonneg (b - (u : R))]
      _ = (9 / 4) * r := by ring
  have hs_lt : ‖s - 1‖ < 9 / 16 := by linarith
  set h : R := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s
  have hcont := inv_sqrt_continuousOn_spectrum hs h1
  have hh_sub : ‖h - 1‖ ≤ 3 * r := by
    rw [show h - 1 = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹ - (1 : ℝ → ℝ) t) s by
      rw [cfc_sub _ (1 : ℝ → ℝ) s hcont continuousOn_const, cfc_one ℝ s]]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht_bound : |t - 1| ≤ ‖s - 1‖ := by
      have hsub : s - 1 = cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s := by
        rw [cfc_sub (fun x : ℝ ↦ x) (1 : ℝ → ℝ) s continuousOn_id continuousOn_const,
          cfc_id' ℝ s hs, cfc_one ℝ s]
      rw [← Real.norm_eq_abs, hsub]
      exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x - (1 : ℝ → ℝ) x) s ht
        (continuousOn_id.sub continuousOn_const) hs
    have ht_gt : (1 / 4 : ℝ) < t := by linarith [(abs_le.mp ht_bound).1]
    have hsq_gt : (1 / 2 : ℝ) < Real.sqrt t := by
      have h14 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h14]
      exact Real.sqrt_lt_sqrt (by norm_num) ht_gt
    have hsq_pos : 0 < Real.sqrt t := by linarith
    have hdenom_gt : (3 / 4 : ℝ) < Real.sqrt t * (1 + Real.sqrt t) := by nlinarith
    have hident : ((Real.sqrt t)⁻¹ - 1) * (Real.sqrt t * (1 + Real.sqrt t)) = 1 - t := by
      have hne : Real.sqrt t ≠ 0 := hsq_pos.ne'
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
      field_simp [hne]; nlinarith
    have habs : |(Real.sqrt t)⁻¹ - 1| * (Real.sqrt t * (1 + Real.sqrt t)) = |t - 1| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt t * (1 + Real.sqrt t)),
        ← abs_mul, hident, abs_sub_comm]
    rw [Real.norm_eq_abs]
    change |(Real.sqrt t)⁻¹ - 1| ≤ 3 * r
    nlinarith [abs_nonneg ((Real.sqrt t)⁻¹ - 1)]
  rw [coe_polarUnitary]
  calc ‖b * h - (u : R)‖ = ‖b * (h - 1) + (b - (u : R))‖ := by
        rw [mul_sub, mul_one, sub_add_sub_cancel]
    _ ≤ ‖b * (h - 1)‖ + r := norm_add_le _ _
    _ ≤ ‖b‖ * ‖h - 1‖ + r := by gcongr; exact norm_mul_le _ _
    _ ≤ (5 / 4) * (3 * r) + r := by nlinarith [norm_nonneg (h - 1)]
    _ ≤ 5 * r := by linarith [norm_nonneg (b - (u : R))]

end PolarUnitary

end CStarAlgebra
