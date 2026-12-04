module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.KacTraciality
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import Mathlib.RingTheory.Bialgebra.Convolution

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Central Subalgebra and Haar-State Conditional Expectation on Kac Quantum Groups

For a complex Hopf $*$-algebra $A$ (an algebraic compact quantum group in the sense of
Woronowicz and Van Daele), the cocommutative elements form a unital $*$-subalgebra
$Z_{\mathrm{co}}(A) = \{a \in A : \Delta(a) = \sigma(\Delta(a))\}$ closed under the antipode and
containing the characters $\sum_i U_{ii}$ of finite-dimensional corepresentations as well as
their powers.

When $A$ carries a Haar state $h$ and is of Kac type ($S^2 = \mathrm{id}_A$), the adjoint coaction
$\mathrm{Ad}(x) = \sum x_{(2)} \otimes x_{(1)} S(x_{(3)})$ induces a unital, counit-preserving,
$*$-preserving, idempotent $Z_{\mathrm{co}}(A)$-bimodule conditional expectation
$E_h(x) = (\mathrm{id}_A \otimes h)\mathrm{Ad}(x) = \sum x_{(2)} h(x_{(1)} S(x_{(3)}))$ onto
$Z_{\mathrm{co}}(A)$. On the convolution dual, $\varphi \mapsto \varphi \circ E_h$ projects onto
central functionals, so a central linear functional vanishing on $Z_{\mathrm{co}}(A)$ vanishes
identically, and positivity on $\ker \varepsilon$ is preserved on elements of the form $x^* x$ with
$\varepsilon(x) = 0$.

## Main declarations

* `HopfAlgebra.centralSubalgebra`, `HopfAlgebra.centralSubalgebra_def`,
  `HopfAlgebra.mem_centralSubalgebra_iff`, `HopfAlgebra.antipode_mem_centralSubalgebra`,
  `HopfAlgebra.sum_diag_mem_centralSubalgebra`, `HopfAlgebra.sum_listProd_diag_eq_pow`,
  `HopfAlgebra.listProd_diag_sum_mem_centralSubalgebra`.
* `HopfAlgebra.adjointCoaction`, `HopfAlgebra.adjointCoaction_def`,
  `HopfAlgebra.adjointCoaction_tmul_expand`, `HopfAlgebra.counit_rTensor_adjointCoaction`,
  `HopfAlgebra.centralizeExpectation`, `HopfAlgebra.centralizeExpectation_def`.
* `HopfAlgebra.centralizeExpectation_one`, `HopfAlgebra.counit_comp_centralizeExpectation`,
  `HopfAlgebra.centralizeExpectation_star`,
  `HopfAlgebra.centralizeExpectation_mem_centralSubalgebra`,
  `HopfAlgebra.centralizeExpectation_eq_self_of_mem`, `HopfAlgebra.centralizeExpectation_idem`,
  `HopfAlgebra.centralizeExpectation_mul_left`, `HopfAlgebra.centralizeExpectation_mul_right`,
  `HopfAlgebra.convMul_comp_centralizeExpectation_comm`,
  `HopfAlgebra.comp_centralizeExpectation_eq_of_forall_convMul`,
  `HopfAlgebra.eq_zero_of_forall_convMul_of_eq_zero_on_centralSubalgebra`,
  `HopfAlgebra.apply_one_comp_centralizeExpectation`,
  `HopfAlgebra.apply_star_comp_centralizeExpectation`,
  `HopfAlgebra.nonneg_comp_centralizeExpectation_of_counit_eq_zero`.
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct
open Coalgebra HopfAlgebra WithConv

namespace HopfAlgebra

section CentralSubalgebra

private lemma tensorComm_star {A : Type*} [AddCommMonoid A] [StarAddMonoid A] [Module ℂ A]
    [StarModule ℂ A] (t : A ⊗[ℂ] A) :
    TensorProduct.comm ℂ A A (star t) = star (TensorProduct.comm ℂ A A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma tensorComm_mul {A : Type*} [Semiring A] [Algebra ℂ A] (t₁ t₂ : A ⊗[ℂ] A) :
    TensorProduct.comm ℂ A A (t₁ * t₂) =
      TensorProduct.comm ℂ A A t₁ * TensorProduct.comm ℂ A A t₂ :=
  map_mul (Algebra.TensorProduct.comm ℂ A A) t₁ t₂

/-- The central (cocommutative) unital `⋆`-subalgebra of a complex `⋆`-bialgebra `A`, consisting
of all elements `a : A` whose coproduct is invariant under the tensor flip. -/
def centralSubalgebra (A : Type*) [Ring A] [StarRing A] [Bialgebra ℂ A] [StarModule ℂ A]
    [TauCeti.StarCoalgebra ℂ A] : StarSubalgebra ℂ A where
  carrier := {a : A |
    Coalgebra.comul (R := ℂ) a = TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a)}
  mul_mem' {a b} ha hb := by
    have ha' : Coalgebra.comul (R := ℂ) a =
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a) := ha
    have hb' : Coalgebra.comul (R := ℂ) b =
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) b) := hb
    change Coalgebra.comul (R := ℂ) (a * b) =
      TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (a * b))
    conv_lhs => rw [Bialgebra.comul_mul, ha', hb', ← tensorComm_mul, ← Bialgebra.comul_mul]
  one_mem' := by
    change Coalgebra.comul (R := ℂ) (1 : A) =
      TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (1 : A))
    simp [Algebra.TensorProduct.one_def, Bialgebra.comul_one]
  add_mem' {a b} ha hb := by
    have ha' : Coalgebra.comul (R := ℂ) a =
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a) := ha
    have hb' : Coalgebra.comul (R := ℂ) b =
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) b) := hb
    change Coalgebra.comul (R := ℂ) (a + b) =
      TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (a + b))
    conv_lhs => rw [map_add, ha', hb', ← LinearEquiv.map_add, ← map_add]
  zero_mem' := by
    change Coalgebra.comul (R := ℂ) (0 : A) =
      TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (0 : A))
    rw [map_zero, map_zero]
  algebraMap_mem' r := by
    change Coalgebra.comul (R := ℂ) (algebraMap ℂ A r) =
      TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (algebraMap ℂ A r))
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, Bialgebra.comul_one]
  star_mem' {a} ha := by
    have ha' : Coalgebra.comul (R := ℂ) a =
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a) := ha
    change Coalgebra.comul (R := ℂ) (star a) =
      TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (star a))
    conv_lhs =>
      rw [TauCeti.StarCoalgebra.comul_star, ha', ← tensorComm_star,
        ← TauCeti.StarCoalgebra.comul_star]

/-- Definitional carrier characterization of `HopfAlgebra.centralSubalgebra`. -/
theorem centralSubalgebra_def (A : Type*) [Ring A] [StarRing A] [Bialgebra ℂ A] [StarModule ℂ A]
    [TauCeti.StarCoalgebra ℂ A] :
    (centralSubalgebra A : Set A) =
      {a : A | Coalgebra.comul (R := ℂ) a =
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a)} := by
  ext
  exact Iff.rfl

/-- Membership characterization for `HopfAlgebra.centralSubalgebra`. -/
@[simp, grind =]
theorem mem_centralSubalgebra_iff {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] {a : A} :
    a ∈ centralSubalgebra A ↔
      Coalgebra.comul (R := ℂ) a = TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a) :=
  Iff.rfl

private lemma tensorComm_map_tensorComm {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (f : A →ₗ[ℂ] A) (t : A ⊗[ℂ] A) :
    TensorProduct.comm ℂ A A (TensorProduct.map f f (TensorProduct.comm ℂ A A t)) =
      TensorProduct.map f f t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- The central subalgebra of a complex Hopf `⋆`-algebra is closed under the antipode. -/
theorem antipode_mem_centralSubalgebra {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] {a : A} (ha : a ∈ centralSubalgebra A) :
    antipode ℂ a ∈ centralSubalgebra A := by
  rw [mem_centralSubalgebra_iff] at ha ⊢
  rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
    tensorComm_map_tensorComm, ← ha]

/-- The diagonal sum `∑ i : Fin N, U i i` of any multiplicative matrix coalgebra family lies in
`centralSubalgebra A`. -/
theorem sum_diag_mem_centralSubalgebra {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] {N : ℕ} {U : Fin N → Fin N → A}
    (hU : ∀ i j : Fin N, Coalgebra.comul (R := ℂ) (U i j) = ∑ k : Fin N, U i k ⊗ₜ[ℂ] U k j) :
    (∑ i : Fin N, U i i) ∈ centralSubalgebra A := by
  rw [mem_centralSubalgebra_iff, map_sum, map_sum]
  simp_rw [hU, map_sum, TensorProduct.comm_tmul]
  rw [Finset.sum_comm]

/-- The `p`-th power of the diagonal sum `∑ i : Fin N, U i i` expands as the sum over all tuples
`f : Fin p → Fin N` of the diagonal list products `(List.ofFn fun k ↦ U (f k) (f k)).prod`. -/
theorem sum_listProd_diag_eq_pow {A : Type*} [Semiring A] {N : ℕ} (U : Fin N → Fin N → A) :
    ∀ p : ℕ, (∑ f : Fin p → Fin N, (List.ofFn fun k ↦ U (f k) (f k)).prod) =
      (∑ i : Fin N, U i i) ^ p
  | 0 => by simp
  | p + 1 => by
      rw [pow_succ', ← sum_listProd_diag_eq_pow U p,
        ← (Fin.consEquiv fun _ : Fin (p + 1) ↦ Fin N).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
        Fin.cons_succ, List.prod_cons, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Every power `(∑ i : Fin N, U i i) ^ p`, written as a sum of diagonal products over tuples
`f : Fin p → Fin N`, lies in `centralSubalgebra A`. -/
theorem listProd_diag_sum_mem_centralSubalgebra {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] {N : ℕ} {U : Fin N → Fin N → A}
    (hU : ∀ i j : Fin N, Coalgebra.comul (R := ℂ) (U i j) = ∑ k : Fin N, U i k ⊗ₜ[ℂ] U k j)
    (p : ℕ) :
    (∑ f : Fin p → Fin N, (List.ofFn fun k ↦ U (f k) (f k)).prod) ∈ centralSubalgebra A := by
  rw [sum_listProd_diag_eq_pow]
  exact pow_mem (sum_diag_mem_centralSubalgebra hU) p

end CentralSubalgebra

section AdjointCoaction

/-- The right-to-left adjoint coaction `Ad : A →ₗ[ℂ] A ⊗[ℂ] A` on a complex Hopf algebra, sending
`x ↦ ∑ x_{(2)} ⊗ (x_{(1)} * antipode ℂ x_{(3)})`. -/
def adjointCoaction (A : Type*) [Ring A] [HopfAlgebra ℂ A] : A →ₗ[ℂ] A ⊗[ℂ] A :=
  (LinearMap.mul' ℂ A ∘ₗ (HopfAlgebra.antipode ℂ).lTensor A).lTensor A ∘ₗ
    (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ
    (TensorProduct.comm ℂ A A).toLinearMap.rTensor A ∘ₗ
    (Coalgebra.comul (R := ℂ)).rTensor A ∘ₗ
    Coalgebra.comul (R := ℂ)

/-- Definitional unfolding of `HopfAlgebra.adjointCoaction`. -/
theorem adjointCoaction_def (A : Type*) [Ring A] [HopfAlgebra ℂ A] :
    adjointCoaction A =
      (LinearMap.mul' ℂ A ∘ₗ (HopfAlgebra.antipode ℂ).lTensor A).lTensor A ∘ₗ
        (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ
        (TensorProduct.comm ℂ A A).toLinearMap.rTensor A ∘ₗ
        (Coalgebra.comul (R := ℂ)).rTensor A ∘ₗ
        Coalgebra.comul (R := ℂ) := by
  rw [adjointCoaction]

/-- Left-iterated Sweedler expansion of `HopfAlgebra.adjointCoaction`. -/
theorem adjointCoaction_tmul_expand {A : Type*} [Ring A] [HopfAlgebra ℂ A]
    {x : A} {ι κ : Type*} (r : Coalgebra.Repr ℂ x ι) (rl : ∀ i, Coalgebra.Repr ℂ (r.left i) κ) :
    adjointCoaction A x =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index,
        (rl i).right j ⊗ₜ[ℂ] ((rl i).left j * antipode ℂ (r.right i)) := by
  rw [adjointCoaction_def]
  simp only [LinearMap.comp_apply]
  rw [← r.eq]
  simp only [map_sum, LinearMap.rTensor_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (rl i).eq]
  simp only [map_sum, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.sum_tmul,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    LinearMap.comp_apply, LinearMap.mul'_apply]

private lemma adjointCoaction_tmul_expand_right {A : Type*} [Ring A] [HopfAlgebra ℂ A]
    {x : A} {ι κ : Type*} (r : Coalgebra.Repr ℂ x ι)
    (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) κ) :
    adjointCoaction A x =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index,
        (rr i).left j ⊗ₜ[ℂ] (r.left i * antipode ℂ ((rr i).right j)) := by
  let Φ : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
    (LinearMap.mul' ℂ A ∘ₗ (HopfAlgebra.antipode ℂ).lTensor A).lTensor A ∘ₗ
      (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ
      (TensorProduct.comm ℂ A A).toLinearMap.rTensor A
  have hco := congrArg Φ (Coalgebra.coassoc_symm_apply (R := ℂ) x)
  have hlhs : Φ ((TensorProduct.assoc ℂ A A A).symm
      ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) x))) =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index,
        (rr i).left j ⊗ₜ[ℂ] (r.left i * antipode ℂ ((rr i).right j)) := by
    rw [← r.eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (rr i).eq, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Φ, TensorProduct.assoc_symm_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply]
  have hrhs : Φ ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) x)) =
      adjointCoaction A x := by
    rw [adjointCoaction_def]
    rfl
  exact (hrhs.symm.trans hco.symm).trans hlhs

/-- Applying `counit` to the first tensor leg of `adjointCoaction A` recovers
`algebraMap ℂ A ∘ counit`. -/
theorem counit_rTensor_adjointCoaction (A : Type*) [Ring A] [HopfAlgebra ℂ A] :
    (TensorProduct.lid ℂ A).toLinearMap ∘ₗ (Coalgebra.counit (R := ℂ)).rTensor A ∘ₗ
      adjointCoaction A = (Algebra.linearMap ℂ A) ∘ₗ Coalgebra.counit (R := ℂ) := by
  ext x
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  simp only [LinearMap.comp_apply, adjointCoaction_tmul_expand r rl, map_sum,
    LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← smul_mul_assoc,
    ← Finset.sum_mul, Coalgebra.sum_smul_counit,
    HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit, Algebra.linearMap_apply]

/-- The Haar-state centralization operator `E_h : A →ₗ[ℂ] A`, defined by contracting the second
tensor leg of `adjointCoaction A` against a positive linear functional `h`. -/
def centralizeExpectation {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    (h : TauCeti.StarPositiveFunctional A) : A →ₗ[ℂ] A :=
  ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ h.toLinearMap.lTensor A) ∘ₗ adjointCoaction A

/-- Definitional unfolding of `HopfAlgebra.centralizeExpectation`. -/
theorem centralizeExpectation_def {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    (h : TauCeti.StarPositiveFunctional A) :
    centralizeExpectation h =
      ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ h.toLinearMap.lTensor A) ∘ₗ adjointCoaction A := by
  rw [centralizeExpectation]

private lemma centralizeExpectation_apply_expand {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    (h : TauCeti.StarPositiveFunctional A) {x : A} {ι κ : Type*} (r : Coalgebra.Repr ℂ x ι)
    (rl : ∀ i, Coalgebra.Repr ℂ (r.left i) κ) :
    centralizeExpectation h x =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index,
        h ((rl i).left j * antipode ℂ (r.right i)) • (rl i).right j := by
  rw [centralizeExpectation_def, LinearMap.comp_apply, adjointCoaction_tmul_expand r rl, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

private lemma centralizeExpectation_apply_expand_right {A : Type*} [Ring A] [StarRing A]
    [HopfAlgebra ℂ A] (h : TauCeti.StarPositiveFunctional A) {x : A} {ι κ : Type*}
    (r : Coalgebra.Repr ℂ x ι) (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) κ) :
    centralizeExpectation h x =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index,
        h (r.left i * antipode ℂ ((rr i).right j)) • (rr i).left j := by
  rw [centralizeExpectation_def, LinearMap.comp_apply, adjointCoaction_tmul_expand_right r rr,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

end AdjointCoaction

section ConditionalExpectation

private def mkBilinear {A B M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B]
    [Module ℂ B] [AddCommMonoid M] [Module ℂ M] (f : A → B → M)
    (hadd1 : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (hsmul1 : ∀ (r : ℂ) a b, f (r • a) b = r • f a b)
    (hadd2 : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂)
    (hsmul2 : ∀ (r : ℂ) a b, f a (r • b) = r • f a b) :
    A →ₗ[ℂ] B →ₗ[ℂ] M where
  toFun a :=
    { toFun := f a
      map_add' := hadd2 a
      map_smul' := fun r b ↦ hsmul2 r a b }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ hadd1 a₁ a₂ b
  map_smul' r a := LinearMap.ext fun b ↦ hsmul1 r a b

private lemma mkBilinear_apply {A B M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B]
    [Module ℂ B] [AddCommMonoid M] [Module ℂ M] (f : A → B → M)
    (hadd1 : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (hsmul1 : ∀ (r : ℂ) a b, f (r • a) b = r • f a b)
    (hadd2 : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂)
    (hsmul2 : ∀ (r : ℂ) a b, f a (r • b) = r • f a b) (a : A) (b : B) :
    mkBilinear f hadd1 hsmul1 hadd2 hsmul2 a b = f a b := rfl

private def mkTrilinear {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A → A → A → M)
    (hadd1 : ∀ a₁ a₂ b c, f (a₁ + a₂) b c = f a₁ b c + f a₂ b c)
    (hsmul1 : ∀ (r : ℂ) a b c, f (r • a) b c = r • f a b c)
    (hadd2 : ∀ a b₁ b₂ c, f a (b₁ + b₂) c = f a b₁ c + f a b₂ c)
    (hsmul2 : ∀ (r : ℂ) a b c, f a (r • b) c = r • f a b c)
    (hadd3 : ∀ a b c₁ c₂, f a b (c₁ + c₂) = f a b c₁ + f a b c₂)
    (hsmul3 : ∀ (r : ℂ) a b c, f a b (r • c) = r • f a b c) :
    A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M where
  toFun a :=
    mkBilinear (f a) (hadd2 a) (fun r b c ↦ hsmul2 r a b c) (hadd3 a) (fun r b c ↦ hsmul3 r a b c)
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ hadd1 a₁ a₂ b c
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ hsmul1 r a b c

private lemma mkTrilinear_apply {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A → A → A → M)
    (hadd1 : ∀ a₁ a₂ b c, f (a₁ + a₂) b c = f a₁ b c + f a₂ b c)
    (hsmul1 : ∀ (r : ℂ) a b c, f (r • a) b c = r • f a b c)
    (hadd2 : ∀ a b₁ b₂ c, f a (b₁ + b₂) c = f a b₁ c + f a b₂ c)
    (hsmul2 : ∀ (r : ℂ) a b c, f a (r • b) c = r • f a b c)
    (hadd3 : ∀ a b c₁ c₂, f a b (c₁ + c₂) = f a b c₁ + f a b c₂)
    (hsmul3 : ∀ (r : ℂ) a b c, f a b (r • c) = r • f a b c) (a b c : A) :
    mkTrilinear f hadd1 hsmul1 hadd2 hsmul2 hadd3 hsmul3 a b c = f a b c := rfl

private def lift3Left {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) : (A ⊗[ℂ] A) ⊗[ℂ] A →ₗ[ℂ] M :=
  TensorProduct.lift (TensorProduct.lift f)

private def lift3Right {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] M :=
  lift3Left f ∘ₗ (TensorProduct.assoc ℂ A A A).symm.toLinearMap

private lemma lift3Left_tmul {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) (u v w : A) :
    lift3Left f ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) = f u v w := rfl

private lemma lift3Right_tmul {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) (u v w : A) :
    lift3Right f (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) = f u v w := rfl

private lemma lift3Right_coassoc_repr {A M : Type*} [AddCommMonoid A] [Module ℂ A]
    [Coalgebra ℂ A] [AddCommMonoid M] [Module ℂ M]
    (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) {x : A} {ι κ : Type*} (r : Coalgebra.Repr ℂ x ι)
    (rl : ∀ i, Coalgebra.Repr ℂ (r.left i) κ) (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) κ) :
    (∑ i ∈ r.index, ∑ j ∈ (rl i).index, f ((rl i).left j) ((rl i).right j) (r.right i)) =
      ∑ i ∈ r.index, ∑ k ∈ (rr i).index, f (r.left i) ((rr i).left k) ((rr i).right k) := by
  have hca := congrArg (lift3Right f) (Coalgebra.coassoc_apply (R := ℂ) x)
  have hl : lift3Right f (TensorProduct.assoc ℂ A A A
      ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) x))) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, f ((rl i).left j) ((rl i).right j) (r.right i) := by
    rw [← r.eq]
    simp only [map_sum, LinearMap.rTensor_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (rl i).eq, TensorProduct.sum_tmul]
    simp only [map_sum, TensorProduct.assoc_tmul, lift3Right_tmul]
  have hr : lift3Right f
      ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) x)) =
      ∑ i ∈ r.index, ∑ k ∈ (rr i).index, f (r.left i) ((rr i).left k) ((rr i).right k) := by
    rw [← r.eq]
    simp only [map_sum, LinearMap.lTensor_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (rr i).eq, TensorProduct.tmul_sum, map_sum (lift3Right f)]
    refine Finset.sum_congr rfl fun k _ ↦ lift3Right_tmul f _ _ _
  exact hl.symm.trans (hca.trans hr)

private lemma lift3Left_coassoc_symm_comm {A M : Type*} [AddCommMonoid A] [Module ℂ A]
    [Coalgebra ℂ A] [AddCommMonoid M] [Module ℂ M]
    (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) {a : A}
    (ha : Coalgebra.comul (R := ℂ) a = TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) a))
    {ι κ : Type*} (r : Coalgebra.Repr ℂ a ι) (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) κ) :
    (∑ i ∈ r.index, ∑ j ∈ (rr i).index, f ((rr i).left j) ((rr i).right j) (r.left i)) =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index, f (r.left i) ((rr i).left j) ((rr i).right j) := by
  have hcomul_comm : (Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul (R := ℂ) a) =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index,
        ((rr i).left j ⊗ₜ[ℂ] (rr i).right j) ⊗ₜ[ℂ] r.left i := by
    rw [ha, ← r.eq]
    simp only [map_sum, TensorProduct.comm_tmul, LinearMap.rTensor_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (rr i).eq, TensorProduct.sum_tmul]
  have hca := congrArg (lift3Left f)
    (hcomul_comm.symm.trans (Coalgebra.coassoc_symm_apply (R := ℂ) a).symm)
  have hlhs : lift3Left f (∑ i ∈ r.index, ∑ j ∈ (rr i).index,
      ((rr i).left j ⊗ₜ[ℂ] (rr i).right j) ⊗ₜ[ℂ] r.left i) =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index, f ((rr i).left j) ((rr i).right j) (r.left i) := by
    simp_rw [map_sum (lift3Left f), lift3Left_tmul]
  have hrhs : lift3Left f ((TensorProduct.assoc ℂ A A A).symm
      ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) a))) =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index, f (r.left i) ((rr i).left j) ((rr i).right j) := by
    rw [← r.eq]
    simp only [map_sum, LinearMap.lTensor_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (rr i).eq, TensorProduct.tmul_sum]
    simp only [map_sum, TensorProduct.assoc_symm_tmul, lift3Left_tmul]
  exact hlhs.symm.trans (hca.trans hrhs)

private def mkQuadrilinear {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A → A → A → A → M)
    (hadd1 : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (hsmul1 : ∀ (r : ℂ) a b c d, f (r • a) b c d = r • f a b c d)
    (hadd2 : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (hsmul2 : ∀ (r : ℂ) a b c d, f a (r • b) c d = r • f a b c d)
    (hadd3 : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (hsmul3 : ∀ (r : ℂ) a b c d, f a b (r • c) d = r • f a b c d)
    (hadd4 : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (hsmul4 : ∀ (r : ℂ) a b c d, f a b c (r • d) = r • f a b c d) :
    A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M where
  toFun a := mkTrilinear (f a) (hadd2 a) (fun r b c d ↦ hsmul2 r a b c d)
    (hadd3 a) (fun r b c d ↦ hsmul3 r a b c d) (hadd4 a) (fun r b c d ↦ hsmul4 r a b c d)
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦
    hadd1 a₁ a₂ b c d
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦
    hsmul1 r a b c d

private lemma mkQuadrilinear_apply {A M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid M]
    [Module ℂ M] (f : A → A → A → A → M)
    (hadd1 : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (hsmul1 : ∀ (r : ℂ) a b c d, f (r • a) b c d = r • f a b c d)
    (hadd2 : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (hsmul2 : ∀ (r : ℂ) a b c d, f a (r • b) c d = r • f a b c d)
    (hadd3 : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (hsmul3 : ∀ (r : ℂ) a b c d, f a b (r • c) d = r • f a b c d)
    (hadd4 : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (hsmul4 : ∀ (r : ℂ) a b c d, f a b c (r • d) = r • f a b c d)
    (a b c d : A) :
    mkQuadrilinear f hadd1 hsmul1 hadd2 hsmul2 hadd3 hsmul3 hadd4 hsmul4 a b c d =
      f a b c d := rfl

private lemma lift_add_apply {A B M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B]
    [Module ℂ B] [AddCommMonoid M] [Module ℂ M] (f₁ f₂ : A →ₗ[ℂ] B →ₗ[ℂ] M) (t : A ⊗[ℂ] B) :
    TensorProduct.lift (f₁ + f₂) t = TensorProduct.lift f₁ t + TensorProduct.lift f₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel

private lemma lift_smul_apply {A B M : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B]
    [Module ℂ B] [AddCommMonoid M] [Module ℂ M] (c : ℂ) (f : A →ₗ[ℂ] B →ₗ[ℂ] M) (t : A ⊗[ℂ] B) :
    TensorProduct.lift (c • f) t = c • TensorProduct.lift f t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, smul_add]

private lemma coassoc_sum_four_left {A M : Type*} [AddCommMonoid A] [Module ℂ A] [Coalgebra ℂ A]
    [AddCommMonoid M] [Module ℂ M]
    (F : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M) {x : A} {ι κ μ : Type*}
    (r : Coalgebra.Repr ℂ x ι)
    (rl : ∀ i, Coalgebra.Repr ℂ (r.left i) κ)
    (rll : ∀ i j, Coalgebra.Repr ℂ ((rl i).left j) μ)
    (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) κ) :
    (∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ m ∈ (rll i j).index,
        F ((rll i j).left m) ((rll i j).right m) ((rl i).right j) (r.right i)) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
        F ((rl i).left j) ((rl i).right j) ((rr i).left q) ((rr i).right q) := by
  let gLeft : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] M := mkTrilinear
    (fun a b c : A ↦ TensorProduct.lift
      (mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b c)
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]))
      (Coalgebra.comul (R := ℂ) a))
    (fun a₁ a₂ b c ↦ by rw [map_add, map_add])
    (fun s a b c ↦ by rw [map_smul, map_smul])
    (fun a b₁ b₂ c ↦ by
      have h : mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ (b₁ + b₂) c)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) =
          mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b₁ c)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) +
          mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b₂ c)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) := by
        ext a₁ a₂; simp only [LinearMap.add_apply, mkBilinear_apply, map_add]
      rw [h, lift_add_apply])
    (fun s a b c ↦ by
      have h : mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ (s • b) c)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [smul_comm s s'])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [smul_comm s s']) =
          s • mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b c)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) := by
        ext a₁ a₂; simp only [LinearMap.smul_apply, mkBilinear_apply, map_smul]
      rw [h, lift_smul_apply])
    (fun a b c₁ c₂ ↦ by
      have h : mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b (c₁ + c₂))
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) =
          mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b c₁)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) +
          mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b c₂)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) := by
        ext a₁ a₂; simp only [LinearMap.add_apply, mkBilinear_apply, map_add]
      rw [h, lift_add_apply])
    (fun s a b c ↦ by
      have h : mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b (s • c))
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [smul_comm s s'])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]; rw [smul_comm s s']) =
          s • mkBilinear (fun a₁ a₂ : A ↦ F a₁ a₂ b c)
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
            (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
            (fun s' _ _ ↦ by simp only [map_smul, LinearMap.smul_apply]) := by
        ext a₁ a₂; simp only [LinearMap.smul_apply, mkBilinear_apply, map_smul]
      rw [h, lift_smul_apply])
  have h1 := lift3Right_coassoc_repr gLeft r rl rr
  have hL : (∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ m ∈ (rll i j).index,
        F ((rll i j).left m) ((rll i j).right m) ((rl i).right j) (r.right i)) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, gLeft ((rl i).left j) ((rl i).right j) (r.right i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = TensorProduct.lift _ (Coalgebra.comul (R := ℂ) ((rl i).left j))
    rw [← (rll i j).eq, map_sum]
    rfl
  have hR : (∑ i ∈ r.index, ∑ q ∈ (rr i).index,
        gLeft (r.left i) ((rr i).left q) ((rr i).right q)) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
        F ((rl i).left j) ((rl i).right j) ((rr i).left q) ((rr i).right q) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc (∑ q ∈ (rr i).index, gLeft (r.left i) ((rr i).left q) ((rr i).right q))
        = ∑ q ∈ (rr i).index, ∑ j ∈ (rl i).index,
            F ((rl i).left j) ((rl i).right j) ((rr i).left q) ((rr i).right q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change TensorProduct.lift _ (Coalgebra.comul (R := ℂ) (r.left i)) = _
          rw [← (rl i).eq, map_sum]
          rfl
      _ = ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
            F ((rl i).left j) ((rl i).right j) ((rr i).left q) ((rr i).right q) :=
          Finset.sum_comm
  exact hL.trans (h1.trans hR)

private def lift2x2 {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) :
    (A ⊗[ℂ] A) ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] ℂ :=
  let L : A ⊗[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ := TensorProduct.lift F
  TensorProduct.lift
    { toFun := fun uv ↦ TensorProduct.lift (L uv)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  where F := f

private lemma lift2x2_tmul {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (f : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) (u v w z : A) :
    lift2x2 f ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] z)) = f u v w z := rfl

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A]

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
/-- The Haar conditional expectation preserves the unit: `E_h(1) = 1`. -/
theorem centralizeExpectation_one {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState) :
    centralizeExpectation h 1 = 1 := by
  simp only [centralizeExpectation_def, adjointCoaction_def, LinearMap.comp_apply,
    Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    HopfAlgebra.antipode_one, mul_one, TauCeti.StarPositiveFunctional.toLinearMap_apply, hh.map_one,
    TensorProduct.rid_tmul, one_smul]

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
/-- The Haar conditional expectation preserves the counit: `ε(E_h(x)) = ε(x)`. -/
theorem counit_comp_centralizeExpectation {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (x : A) :
    Coalgebra.counit (R := ℂ) (centralizeExpectation h x) = Coalgebra.counit (R := ℂ) x := by
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  rw [centralizeExpectation_apply_expand h r rl, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  have hinner : ∀ i : A × A,
      (∑ j ∈ (rl i).index,
        h ((rl i).left j * antipode ℂ (r.right i)) *
          Coalgebra.counit (R := ℂ) ((rl i).right j)) =
      h (r.left i * antipode ℂ (r.right i)) := fun i ↦ by
    calc ∑ j ∈ (rl i).index,
          h ((rl i).left j * antipode ℂ (r.right i)) *
            Coalgebra.counit (R := ℂ) ((rl i).right j)
        = ∑ j ∈ (rl i).index,
            h ((Coalgebra.counit (R := ℂ) ((rl i).right j) • (rl i).left j) *
              antipode ℂ (r.right i)) := Finset.sum_congr rfl fun j _ ↦ by
                rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_mul_assoc]
      _ = h (∑ j ∈ (rl i).index,
            (Coalgebra.counit (R := ℂ) ((rl i).right j) • (rl i).left j) *
              antipode ℂ (r.right i)) := by rw [← map_sum]
      _ = h ((∑ j ∈ (rl i).index,
            Coalgebra.counit (R := ℂ) ((rl i).right j) • (rl i).left j) *
          antipode ℂ (r.right i)) := by rw [← Finset.sum_mul]
      _ = h (r.left i * antipode ℂ (r.right i)) := by rw [Coalgebra.sum_smul_counit]
  simp_rw [hinner]
  rw [← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul r, map_smul, hh.map_one, smul_eq_mul,
    mul_one]

/-- On a Kac-type complex Hopf `⋆`-algebra, `E_h` commutes with the involution:
`E_h(x^*) = E_h(x)^*`. -/
theorem centralizeExpectation_star {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState)
    (hK : IsKacAntipode ℂ A) (x : A) :
    centralizeExpectation h (star x) = star (centralizeExpectation h x) := by
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  have hSstar := isKacAntipode_iff_antipode_star.mp hK
  have hstar_x : ∑ i ∈ r.index, star (r.left i) ⊗ₜ[ℂ] star (r.right i) =
      Coalgebra.comul (R := ℂ) (star x) := by
    rw [TauCeti.StarCoalgebra.comul_star, ← r.eq, star_sum]
    simp only [TensorProduct.star_tmul]
  have hstar_l (i : A × A) :
      ∑ j ∈ (rl i).index, star ((rl i).left j) ⊗ₜ[ℂ] star ((rl i).right j) =
        Coalgebra.comul (R := ℂ) (star (r.left i)) := by
    rw [TauCeti.StarCoalgebra.comul_star, ← (rl i).eq, star_sum]
    simp only [TensorProduct.star_tmul]
  let rs : Coalgebra.Repr ℂ (star x) (A × A) :=
    ⟨r.index, fun i ↦ star (r.left i), fun i ↦ star (r.right i), hstar_x⟩
  let rls (i : A × A) : Coalgebra.Repr ℂ (rs.left i) (A × A) :=
    ⟨(rl i).index, fun j ↦ star ((rl i).left j), fun j ↦ star ((rl i).right j), hstar_l i⟩
  rw [centralizeExpectation_apply_expand h rs rls, centralizeExpectation_apply_expand h r rl,
    star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [rs, rls]
  rw [hSstar, ← star_mul, h.map_star, hh.map_mul_comm_of_isKacAntipode hK, ← star_smul]

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
private lemma haar_strong_invariance_right_antipode {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A) {u z : A} {ι κ : Type*}
    (ru : Coalgebra.Repr ℂ u ι) (rz : Coalgebra.Repr ℂ z κ) :
    ∑ i ∈ ru.index, h (ru.left i * antipode ℂ z) • ru.right i =
      ∑ j ∈ rz.index, h (u * antipode ℂ (rz.right j)) • rz.left j := by
  let rSz : Coalgebra.Repr ℂ (antipode ℂ z) κ :=
    ⟨rz.index, fun j ↦ antipode ℂ (rz.right j), fun j ↦ antipode ℂ (rz.left j), by
      rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← rz.eq, map_sum]; simp⟩
  have hinv := hh.isRightInvariantIntegral.strong_invariance ru rSz
  simp only [rSz, TauCeti.StarPositiveFunctional.toLinearMap_apply, hK _] at hinv
  exact hinv

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
private lemma haar_strong_invariance_dual_antipode {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A) {u z : A} {ι κ : Type*}
    (ru : Coalgebra.Repr ℂ u ι) (rz : Coalgebra.Repr ℂ z κ) :
    ∑ j ∈ rz.index, h (u * antipode ℂ (rz.left j)) • rz.right j =
      ∑ i ∈ ru.index, h (ru.right i * antipode ℂ z) • ru.left i := by
  let rSz : Coalgebra.Repr ℂ (antipode ℂ z) κ :=
    ⟨rz.index, fun j ↦ antipode ℂ (rz.right j), fun j ↦ antipode ℂ (rz.left j), by
      rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← rz.eq, map_sum]; simp⟩
  have hinv := congrArg (HopfAlgebra.antipode ℂ)
    (hh.isLeftInvariantIntegral.strong_invariance rSz ru)
  simp only [rSz, TauCeti.StarPositiveFunctional.toLinearMap_apply, map_sum, map_smul,
    hK _] at hinv
  exact hinv

/-- The image of `E_h` lies in the central subalgebra `centralSubalgebra A`. -/
theorem centralizeExpectation_mem_centralSubalgebra {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A) (x : A) :
    centralizeExpectation h x ∈ centralSubalgebra A := by
  rw [mem_centralSubalgebra_iff]
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  let rll i j := ℛ ℂ ((rl i).right j)
  let rl2 i j := ℛ ℂ ((rl i).left j)
  let rr i := ℛ ℂ (r.right i)
  have hcomul : Coalgebra.comul (R := ℂ) (centralizeExpectation h x) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ k ∈ (rll i j).index,
        h ((rl i).left j * antipode ℂ (r.right i)) •
          ((rll i j).left k ⊗ₜ[ℂ] (rll i j).right k) := by
    rw [centralizeExpectation_apply_expand h r rl, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← (rll i j).eq, Finset.smul_sum]
  have hstep1 : Coalgebra.comul (R := ℂ) (centralizeExpectation h x) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ m ∈ (rl2 i j).index,
        h ((rl2 i j).left m * antipode ℂ (r.right i)) •
          ((rl2 i j).right m ⊗ₜ[ℂ] (rl i).right j) := by
    rw [hcomul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let f := mkTrilinear (fun a b c : A ↦ h (a * antipode ℂ (r.right i)) • (b ⊗ₜ[ℂ] c))
      (fun _ _ _ _ ↦ by simp only [add_mul, map_add, add_smul])
      (fun s a b c ↦ by rw [smul_mul_assoc, map_smul, smul_assoc])
      (fun _ _ _ _ ↦ by simp only [TensorProduct.add_tmul, smul_add])
      (fun s _ _ _ ↦ by simp only [TensorProduct.smul_tmul', smul_comm s])
      (fun _ _ _ _ ↦ by simp only [TensorProduct.tmul_add, smul_add])
      (fun s _ _ _ ↦ by simp only [TensorProduct.tmul_smul, smul_comm s])
    exact (lift3Right_coassoc_repr f (rl i) (rl2 i) (rll i)).symm
  have hstep2 : Coalgebra.comul (R := ℂ) (centralizeExpectation h x) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
        h ((rl i).left j * antipode ℂ ((rr i).right q)) •
          ((rr i).left q ⊗ₜ[ℂ] (rl i).right j) := by
    rw [hstep1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsi := congrArg (fun v : A ↦ v ⊗ₜ[ℂ] (rl i).right j)
      (haar_strong_invariance_right_antipode hh hK (rl2 i j) (rr i))
    simpa only [TensorProduct.sum_tmul, TensorProduct.smul_tmul'] using hsi
  have hcomm_eq : TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (centralizeExpectation h x)) =
      Coalgebra.comul (R := ℂ) (centralizeExpectation h x) := by
    have hcomm_lhs :
        TensorProduct.comm ℂ A A (Coalgebra.comul (R := ℂ) (centralizeExpectation h x)) =
          ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ m ∈ (rl2 i j).index,
            h ((rl2 i j).left m * antipode ℂ (r.right i)) •
              ((rl i).right j ⊗ₜ[ℂ] (rl2 i j).right m) := by
      rw [hstep1]
      simp only [map_sum, map_smul, TensorProduct.comm_tmul]
    let F := mkQuadrilinear (fun x₁ x₂ x₃ x₄ : A ↦ h (x₁ * antipode ℂ x₄) • (x₃ ⊗ₜ[ℂ] x₂))
      (fun _ _ _ _ _ ↦ by simp only [add_mul, map_add, add_smul])
      (fun s _ _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_assoc])
      (fun _ _ _ _ _ ↦ by simp only [TensorProduct.tmul_add, smul_add])
      (fun s _ _ _ _ ↦ by simp only [TensorProduct.tmul_smul, smul_comm s])
      (fun _ _ _ _ _ ↦ by simp only [TensorProduct.add_tmul, smul_add])
      (fun s _ _ _ _ ↦ by simp only [TensorProduct.smul_tmul', smul_comm s])
      (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add, add_smul])
      (fun s _ _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_assoc])
    have hco := coassoc_sum_four_left F r rl rl2 rr
    change (∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ m ∈ (rl2 i j).index,
        h ((rl2 i j).left m * antipode ℂ (r.right i)) •
          ((rl i).right j ⊗ₜ[ℂ] (rl2 i j).right m)) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
        h ((rl i).left j * antipode ℂ ((rr i).right q)) •
          ((rr i).left q ⊗ₜ[ℂ] (rl i).right j) at hco
    exact hcomm_lhs.trans (hco.trans hstep2.symm)
  exact hcomm_eq.symm

/-- `E_h` acts as the identity on `centralSubalgebra A`. -/
theorem centralizeExpectation_eq_self_of_mem {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A) {a : A} (ha : a ∈ centralSubalgebra A) :
    centralizeExpectation h a = a := by
  rw [mem_centralSubalgebra_iff] at ha
  let r := ℛ ℂ a
  let rr i := ℛ ℂ (r.right i)
  rw [centralizeExpectation_apply_expand_right h r rr]
  let f := mkTrilinear (fun u v w : A ↦ h (w * antipode ℂ v) • u)
    (fun _ _ _ _ ↦ by simp only [smul_add])
    (fun s _ _ _ ↦ by simp only [smul_comm s])
    (fun _ _ _ _ ↦ by simp only [mul_add, map_add, add_smul])
    (fun s u v w ↦ by rw [map_smul, mul_smul_comm, map_smul, smul_assoc])
    (fun _ _ _ _ ↦ by simp only [add_mul, map_add, add_smul])
    (fun s u v w ↦ by rw [smul_mul_assoc, map_smul, smul_assoc])
  have hco := lift3Left_coassoc_symm_comm f ha r rr
  simp only [f, mkTrilinear_apply] at hco
  rw [hco]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Coalgebra.sum_smul_counit r)
  simp_rw [hh.map_mul_comm_of_isKacAntipode hK _ (antipode ℂ _)]
  rw [← Finset.sum_smul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul (rr i), map_smul,
    hh.map_one, smul_eq_mul, mul_one]

/-- `E_h` is idempotent: `E_h(E_h(x)) = E_h(x)`. -/
theorem centralizeExpectation_idem {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState)
    (hK : IsKacAntipode ℂ A) (x : A) :
    centralizeExpectation h (centralizeExpectation h x) = centralizeExpectation h x :=
  centralizeExpectation_eq_self_of_mem hh hK (centralizeExpectation_mem_centralSubalgebra hh hK x)

private lemma central_sum_antipode_mul {a : A} (ha : a ∈ centralSubalgebra A) {ι κ : Type*}
    (r : Coalgebra.Repr ℂ a ι) (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) κ) :
    ∑ i ∈ r.index, ∑ j ∈ (rr i).index,
      (rr i).left j ⊗ₜ[ℂ] (antipode ℂ ((rr i).right j) * r.left i) = a ⊗ₜ[ℂ] 1 := by
  rw [mem_centralSubalgebra_iff] at ha
  let f := mkTrilinear (fun u v w : A ↦ u ⊗ₜ[ℂ] (antipode ℂ v * w))
    (fun _ _ _ _ ↦ by simp only [TensorProduct.add_tmul])
    (fun _ _ _ _ ↦ by simp only [TensorProduct.smul_tmul'])
    (fun _ _ _ _ ↦ by simp only [map_add, add_mul, TensorProduct.tmul_add])
    (fun _ _ _ _ ↦ by simp only [map_smul, smul_mul_assoc, TensorProduct.tmul_smul])
    (fun _ _ _ _ ↦ by simp only [mul_add, TensorProduct.tmul_add])
    (fun _ _ _ _ ↦ by simp only [mul_smul_comm, TensorProduct.tmul_smul])
  have hco := lift3Left_coassoc_symm_comm f ha r rr
  change (∑ i ∈ r.index, ∑ j ∈ (rr i).index,
      (rr i).left j ⊗ₜ[ℂ] (antipode ℂ ((rr i).right j) * r.left i)) =
    ∑ i ∈ r.index, ∑ j ∈ (rr i).index,
      r.left i ⊗ₜ[ℂ] (antipode ℂ ((rr i).left j) * (rr i).right j) at hco
  rw [hco]
  simp_rw [← TensorProduct.tmul_sum, HopfAlgebra.sum_antipode_mul_eq_smul (rr _),
    ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Coalgebra.sum_smul_counit r]

/-- Left `centralSubalgebra A`-module property of `E_h`: `E_h(a * x) = a * E_h(x)` for
`a ∈ centralSubalgebra A`. -/
theorem centralizeExpectation_mul_left {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState)
    (hK : IsKacAntipode ℂ A) {a : A} (ha : a ∈ centralSubalgebra A) (x : A) :
    centralizeExpectation h (a * x) = a * centralizeExpectation h x := by
  let ra := ℛ ℂ a
  let rla i := ℛ ℂ (ra.left i)
  let rra i := ℛ ℂ (ra.right i)
  let rx := ℛ ℂ x
  let rlx p := ℛ ℂ (rx.left p)
  have hmul_l (u : (A × A) × (A × A)) :
      Coalgebra.comul (R := ℂ) ((ra.mul rx).left u) =
        ∑ q ∈ (rla u.1).index ×ˢ (rlx u.2).index,
          ((rla u.1).left q.1 * (rlx u.2).left q.2) ⊗ₜ[ℂ]
            ((rla u.1).right q.1 * (rlx u.2).right q.2) := by
    rw [Coalgebra.Repr.mul_left, Bialgebra.comul_mul, ← (rla u.1).eq, ← (rlx u.2).eq,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    rw [Finset.sum_product]
  let rml (u : (A × A) × (A × A)) :
      Coalgebra.Repr ℂ ((ra.mul rx).left u) ((A × A) × (A × A)) :=
    ⟨(rla u.1).index ×ˢ (rlx u.2).index,
      fun q ↦ (rla u.1).left q.1 * (rlx u.2).left q.2,
      fun q ↦ (rla u.1).right q.1 * (rlx u.2).right q.2, (hmul_l u).symm⟩
  rw [centralizeExpectation_apply_expand h (ra.mul rx) rml,
    centralizeExpectation_apply_expand h rx rlx]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_right, Finset.sum_product, rml]
  have hterm : ∀ (i : A × A) (p : A × A) (j : A × A) (q : A × A),
      h (((rla i).left j * (rlx p).left q) * antipode ℂ (ra.right i * rx.right p)) •
        ((rla i).right j * (rlx p).right q) =
      h ((antipode ℂ (ra.right i) * (rla i).left j) *
          ((rlx p).left q * antipode ℂ (rx.right p))) •
        ((rla i).right j * (rlx p).right q) := fun i p j q ↦ by
    congr 1
    rw [HopfAlgebra.antipode_mul_antidistrib,
      ← mul_assoc ((rla i).left j * (rlx p).left q) (antipode ℂ (rx.right p))
        (antipode ℂ (ra.right i)),
      hh.map_mul_comm_of_isKacAntipode hK
        (((rla i).left j * (rlx p).left q) * antipode ℂ (rx.right p))
        (antipode ℂ (ra.right i)),
      mul_assoc ((rla i).left j) ((rlx p).left q) (antipode ℂ (rx.right p)),
      ← mul_assoc (antipode ℂ (ra.right i)) ((rla i).left j)
        ((rlx p).left q * antipode ℂ (rx.right p))]
  simp_rw [hterm]
  rw [Finset.sum_comm (s := ra.index) (t := rx.index)]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  simp_rw [Finset.sum_comm (s := (rla _).index) (t := (rlx p).index)]
  rw [Finset.sum_comm (s := ra.index) (t := (rlx p).index)]
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  have hswap_a :
      (∑ i ∈ ra.index, ∑ j ∈ (rla i).index,
        h ((antipode ℂ (ra.right i) * (rla i).left j) *
            ((rlx p).left q * antipode ℂ (rx.right p))) •
          ((rla i).right j * (rlx p).right q)) =
      ∑ i ∈ ra.index, ∑ k ∈ (rra i).index,
        h ((antipode ℂ ((rra i).right k) * ra.left i) *
            ((rlx p).left q * antipode ℂ (rx.right p))) •
          ((rra i).left k * (rlx p).right q) := by
    let fa := mkTrilinear (fun u v w : A ↦
        h ((antipode ℂ w * u) * ((rlx p).left q * antipode ℂ (rx.right p))) •
          (v * (rlx p).right q))
      (fun _ _ _ _ ↦ by simp only [mul_add, add_mul, map_add, add_smul])
      (fun s _ _ _ ↦ by simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_assoc])
      (fun _ _ _ _ ↦ by simp only [add_mul, smul_add])
      (fun s _ _ _ ↦ by simp only [smul_mul_assoc, smul_comm s])
      (fun _ _ _ _ ↦ by simp only [map_add, add_mul, add_smul])
      (fun s _ _ _ ↦ by simp only [map_smul, smul_mul_assoc, smul_assoc])
    have hco := lift3Right_coassoc_repr fa ra rla rra
    simp only [fa, mkTrilinear_apply] at hco
    exact hco
  rw [hswap_a]
  let Φ : A ⊗[ℂ] A →ₗ[ℂ] A := TensorProduct.lift <| mkBilinear
    (fun u v : A ↦ h (v * ((rlx p).left q * antipode ℂ (rx.right p))) • (u * (rlx p).right q))
    (fun _ _ _ ↦ by simp only [add_mul, smul_add])
    (fun s _ _ ↦ by simp only [smul_mul_assoc, smul_comm s])
    (fun _ _ _ ↦ by simp only [add_mul, map_add, add_smul])
    (fun s u v ↦ by rw [smul_mul_assoc, map_smul, smul_assoc])
  have hsub := congrArg Φ (central_sum_antipode_mul ha ra rra)
  simp only [map_sum, Φ, TensorProduct.lift.tmul, mkBilinear_apply, one_mul] at hsub
  exact hsub.trans (mul_smul_comm _ a _).symm

/-- Right `centralSubalgebra A`-module property of `E_h` on a Kac quantum group:
`E_h(x * b) = E_h(x) * b` for `b ∈ centralSubalgebra A`. -/
theorem centralizeExpectation_mul_right {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState)
    (hK : IsKacAntipode ℂ A) (x : A) {b : A} (hb : b ∈ centralSubalgebra A) :
    centralizeExpectation h (x * b) = centralizeExpectation h x * b := by
  have hst : centralizeExpectation h (star (star b * star x)) =
      star (star b * centralizeExpectation h (star x)) := by
    rw [centralizeExpectation_star hh hK,
      centralizeExpectation_mul_left hh hK (star_mem hb) (star x)]
  simpa only [star_mul, star_star, centralizeExpectation_star hh hK x] using hst

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
private lemma convMul_centralizeExpectation_reassoc_left
    (h : TauCeti.StarPositiveFunctional A) (φ ψ : A →ₗ[ℂ] ℂ) (x : A) :
    (WithConv.toConv (φ ∘ₗ centralizeExpectation h) * WithConv.toConv ψ).ofConv x =
      ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ ((ℛ ℂ x).left i)).index,
        ∑ q ∈ (ℛ ℂ ((ℛ ℂ x).right i)).index,
          h ((ℛ ℂ ((ℛ ℂ x).left i)).left j * antipode ℂ ((ℛ ℂ ((ℛ ℂ x).right i)).left q)) *
            φ ((ℛ ℂ ((ℛ ℂ x).left i)).right j) * ψ ((ℛ ℂ ((ℛ ℂ x).right i)).right q) := by
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  let rll i j := ℛ ℂ ((rl i).left j)
  let rr i := ℛ ℂ (r.right i)
  have hlhs : (WithConv.toConv (φ ∘ₗ centralizeExpectation h) * WithConv.toConv ψ).ofConv x =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ m ∈ (rll i j).index,
        h ((rll i j).left m * antipode ℂ ((rl i).right j)) *
          φ ((rll i j).right m) * ψ (r.right i) := by
    rw [r.convMul_apply (WithConv.toConv (φ ∘ₗ centralizeExpectation h)) (WithConv.toConv ψ)]
    simp only [LinearMap.comp_apply, centralizeExpectation_apply_expand h (rl _) (rll _),
      map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  let F := mkQuadrilinear (fun x₁ x₂ x₃ x₄ : A ↦ h (x₁ * antipode ℂ x₃) * φ x₂ * ψ x₄)
    (fun _ _ _ _ _ ↦ by simp only [add_mul, map_add])
    (fun s _ _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun s _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun s _ _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add])
    (fun s _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
  have hco := coassoc_sum_four_left F r rl rll rr
  simp only [F, mkQuadrilinear_apply] at hco
  exact hlhs.trans hco

private lemma coassoc_sum_four_right {A : Type*} [AddCommMonoid A] [Module ℂ A] [Coalgebra ℂ A]
    (F : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) {x : A} (r : Coalgebra.Repr ℂ x (A × A))
    (rl : ∀ i, Coalgebra.Repr ℂ (r.left i) (A × A))
    (rr : ∀ i, Coalgebra.Repr ℂ (r.right i) (A × A))
    (rrl : ∀ i j, Coalgebra.Repr ℂ ((rr i).left j) (A × A)) :
    (∑ i ∈ r.index, ∑ j ∈ (rr i).index, ∑ m ∈ (rrl i j).index,
        F (r.left i) ((rrl i j).left m) ((rrl i j).right m) ((rr i).right j)) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
        F ((rl i).left j) ((rl i).right j) ((rr i).left q) ((rr i).right q) := by
  let g1 : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ := mkTrilinear
    (fun a b c : A ↦ TensorProduct.lift (F a b) (Coalgebra.comul (R := ℂ) c))
    (fun a₁ a₂ b c ↦ by
      have h : F (a₁ + a₂) b = F a₁ b + F a₂ b := by
        rw [map_add (F : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) a₁ a₂, LinearMap.add_apply]
      rw [h, lift_add_apply])
    (fun s a b c ↦ by
      have h : F (s • a) b = s • F a b := by
        rw [map_smul (F : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) s a, LinearMap.smul_apply]
      rw [h, lift_smul_apply, smul_eq_mul])
    (fun a b₁ b₂ c ↦ by
      have h : F a (b₁ + b₂) = F a b₁ + F a b₂ :=
        map_add (F a : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) b₁ b₂
      rw [h, lift_add_apply])
    (fun s a b c ↦ by
      have h : F a (s • b) = s • F a b :=
        map_smul (F a : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ) s b
      rw [h, lift_smul_apply, smul_eq_mul])
    (fun a b c₁ c₂ ↦ by rw [map_add, map_add])
    (fun s a b c ↦ by rw [map_smul, map_smul, smul_eq_mul])
  have hg1_repr (a b c : A) (rc : Coalgebra.Repr ℂ c (A × A)) :
      g1 a b c = ∑ q ∈ rc.index, F a b (rc.left q) (rc.right q) := by
    change TensorProduct.lift (F a b) (Coalgebra.comul (R := ℂ) c) = _
    rw [← rc.eq, map_sum (TensorProduct.lift (F a b))]
    rfl
  have h1 := lift3Right_coassoc_repr g1 r rl rr
  have h1L : (∑ i ∈ r.index, ∑ j ∈ (rl i).index, g1 ((rl i).left j) ((rl i).right j) (r.right i)) =
      ∑ i ∈ r.index, ∑ j ∈ (rl i).index, ∑ q ∈ (rr i).index,
        F ((rl i).left j) ((rl i).right j) ((rr i).left q) ((rr i).right q) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hg1_repr _ _ _ (rr i)
  have h1R : (∑ i ∈ r.index, ∑ k ∈ (rr i).index, g1 (r.left i) ((rr i).left k) ((rr i).right k)) =
      ∑ i ∈ r.index, ∑ k ∈ (rr i).index, ∑ q ∈ (ℛ ℂ ((rr i).right k)).index,
        F (r.left i) ((rr i).left k) ((ℛ ℂ ((rr i).right k)).left q)
          ((ℛ ℂ ((rr i).right k)).right q) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      hg1_repr _ _ _ (ℛ ℂ ((rr i).right k))
  rw [← h1L, h1, h1R]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f0 : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ := mkTrilinear
    (fun u v w : A ↦ F (r.left i) u v w)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun s _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun s _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ _ ↦ by simp only [map_add])
    (fun s _ _ _ ↦ by simp only [map_smul, smul_eq_mul])
  have hco := lift3Right_coassoc_repr f0 (rr i) (rrl i) (fun j ↦ ℛ ℂ ((rr i).right j))
  simp only [f0, mkTrilinear_apply] at hco
  exact hco

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
private lemma convMul_centralizeExpectation_reassoc_right
    {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A)
    (φ ψ : A →ₗ[ℂ] ℂ) (x : A) :
    (WithConv.toConv ψ * WithConv.toConv (φ ∘ₗ centralizeExpectation h)).ofConv x =
      ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ ((ℛ ℂ x).left i)).index,
        ∑ q ∈ (ℛ ℂ ((ℛ ℂ x).right i)).index,
          h ((ℛ ℂ ((ℛ ℂ x).left i)).left j * antipode ℂ ((ℛ ℂ ((ℛ ℂ x).right i)).left q)) *
            ψ ((ℛ ℂ ((ℛ ℂ x).right i)).right q) * φ ((ℛ ℂ ((ℛ ℂ x).left i)).right j) := by
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  let rll i j := ℛ ℂ ((rl i).left j)
  let rr i := ℛ ℂ (r.right i)
  let rrl i j := ℛ ℂ ((rr i).left j)
  have hrhs : (WithConv.toConv ψ * WithConv.toConv (φ ∘ₗ centralizeExpectation h)).ofConv x =
      ∑ i ∈ r.index, ∑ j ∈ (rr i).index, ∑ m ∈ (rrl i j).index,
        ψ (r.left i) * (h ((rrl i j).left m * antipode ℂ ((rr i).right j)) *
          φ ((rrl i j).right m)) := by
    rw [r.convMul_apply (WithConv.toConv ψ) (WithConv.toConv (φ ∘ₗ centralizeExpectation h))]
    simp only [LinearMap.comp_apply, centralizeExpectation_apply_expand h (rr _) (rrl _),
      map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  let F := mkQuadrilinear (fun x₁ x₂ x₃ x₄ : A ↦ ψ x₁ * (h (x₂ * antipode ℂ x₄) * φ x₃))
    (fun _ _ _ _ _ ↦ by simp only [map_add, add_mul])
    (fun s _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [add_mul, map_add, mul_add])
    (fun s _ _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add])
    (fun s _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun s _ _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_eq_mul]; ring)
  have hR := coassoc_sum_four_right F r rl rr rrl
  have hL := coassoc_sum_four_left F r rl rll rr
  simp only [F, mkQuadrilinear_apply] at hR hL
  rw [hrhs, hR, ← hL]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsi := congrArg ψ (haar_strong_invariance_dual_antipode hh hK (rll i j) (rr i))
  simp only [map_sum, map_smul, smul_eq_mul] at hsi
  calc ∑ m ∈ (rll i j).index,
        ψ ((rll i j).left m) * (h ((rll i j).right m * antipode ℂ (r.right i)) *
          φ ((rl i).right j))
      = (∑ m ∈ (rll i j).index,
          h ((rll i j).right m * antipode ℂ (r.right i)) * ψ ((rll i j).left m)) *
        φ ((rl i).right j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ q ∈ (rr i).index,
          h ((rl i).left j * antipode ℂ ((rr i).left q)) * ψ ((rr i).right q)) *
        φ ((rl i).right j) := by rw [hsi]
    _ = ∑ q ∈ (rr i).index,
          h ((rl i).left j * antipode ℂ ((rr i).left q)) *
            ψ ((rr i).right q) * φ ((rl i).right j) := Finset.sum_mul _ _ _

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
/-- Precomposing any linear functional `φ` with `E_h` produces a central element of the
convolution algebra `(A →ₗ[ℂ] ℂ)`. -/
theorem convMul_comp_centralizeExpectation_comm {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A) (φ ψ : A →ₗ[ℂ] ℂ) :
    WithConv.toConv (φ ∘ₗ centralizeExpectation h) * WithConv.toConv ψ =
      WithConv.toConv ψ * WithConv.toConv (φ ∘ₗ centralizeExpectation h) := by
  apply WithConv.ofConv_injective
  ext x
  rw [convMul_centralizeExpectation_reassoc_left h φ ψ x,
    convMul_centralizeExpectation_reassoc_right hh hK φ ψ x]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  ring

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
/-- Any central linear functional `φ` in the convolution algebra `(A →ₗ[ℂ] ℂ)` satisfies
`φ ∘ E_h = φ`. -/
theorem comp_centralizeExpectation_eq_of_forall_convMul {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) {φ : A →ₗ[ℂ] ℂ}
    (hcent : ∀ ψ : A →ₗ[ℂ] ℂ,
      WithConv.toConv φ * WithConv.toConv ψ = WithConv.toConv ψ * WithConv.toConv φ) :
    φ ∘ₗ centralizeExpectation h = φ := by
  ext x
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  let rr i := ℛ ℂ (r.right i)
  rw [LinearMap.comp_apply, centralizeExpectation_apply_expand_right h r rr]
  simp only [map_sum, map_smul, smul_eq_mul]
  have hinner : ∀ i : A × A,
      (∑ j ∈ (rr i).index,
        h (r.left i * antipode ℂ ((rr i).right j)) * φ ((rr i).left j)) =
      ∑ j ∈ (rr i).index,
        h (r.left i * antipode ℂ ((rr i).left j)) * φ ((rr i).right j) := fun i ↦ by
    let ψ : A →ₗ[ℂ] ℂ := h.toLinearMap.comp (LinearMap.mulLeft ℂ (r.left i))
    have hc := congrArg (fun u : WithConv (A →ₗ[ℂ] ℂ) ↦ u.ofConv (r.right i))
      (hcent (ψ.comp (HopfAlgebra.antipode ℂ)))
    rw [(rr i).convMul_apply (WithConv.toConv φ)
        (WithConv.toConv (ψ.comp (HopfAlgebra.antipode ℂ))),
      (rr i).convMul_apply (WithConv.toConv (ψ.comp (HopfAlgebra.antipode ℂ)))
        (WithConv.toConv φ)] at hc
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
      TauCeti.StarPositiveFunctional.toLinearMap_apply, ψ] at hc ⊢
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hinner]
  let f := mkTrilinear (fun a b c : A ↦ h (a * antipode ℂ b) * φ c)
    (fun _ _ _ _ ↦ by simp only [add_mul, map_add])
    (fun _ _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun _ _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_eq_mul]; ring)
    (fun _ _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
  have hco := lift3Right_coassoc_repr f r rl rr
  simp only [f, mkTrilinear_apply] at hco
  rw [← hco]
  calc (∑ i ∈ r.index, ∑ j ∈ (rl i).index,
          h ((rl i).left j * antipode ℂ ((rl i).right j)) * φ (r.right i))
      = ∑ i ∈ r.index, φ (Coalgebra.counit (R := ℂ) (r.left i) • r.right i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul (rl i), map_smul,
            hh.map_one, smul_eq_mul, mul_one, ← smul_eq_mul, ← map_smul]
    _ = φ (∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.left i) • r.right i) := (map_sum _ _ _).symm
    _ = φ x := congrArg φ (Coalgebra.sum_counit_smul r)

/-- **Central separation theorem**: a central linear functional on `A` that vanishes on
`centralSubalgebra A` is identically zero. -/
theorem eq_zero_of_forall_convMul_of_eq_zero_on_centralSubalgebra
    {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A)
    {φ : A →ₗ[ℂ] ℂ}
    (hcent : ∀ ψ : A →ₗ[ℂ] ℂ,
      WithConv.toConv φ * WithConv.toConv ψ = WithConv.toConv ψ * WithConv.toConv φ)
    (h0 : ∀ a ∈ centralSubalgebra A, φ a = 0) (x : A) : φ x = 0 := by
  calc φ x = (φ ∘ₗ centralizeExpectation h) x :=
        (LinearMap.congr_fun (comp_centralizeExpectation_eq_of_forall_convMul hh hcent) x).symm
    _ = φ (centralizeExpectation h x) := rfl
    _ = 0 := h0 _ (centralizeExpectation_mem_centralSubalgebra hh hK x)

omit [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] in
/-- Precomposing a linear functional vanishing at `1` with `E_h` preserves vanishing at `1`. -/
theorem apply_one_comp_centralizeExpectation {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) {φ : A →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 0) :
    (φ ∘ₗ centralizeExpectation h) 1 = 0 := by
  rw [LinearMap.comp_apply, centralizeExpectation_one hh, hφ1]

/-- Precomposing a `⋆`-preserving linear functional with `E_h` on a Kac quantum group yields a
`⋆`-preserving linear functional. -/
theorem apply_star_comp_centralizeExpectation {h : TauCeti.StarPositiveFunctional A}
    (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A) {φ : A →ₗ[ℂ] ℂ}
    (hφstar : ∀ a : A, φ (star a) = star (φ a)) :
    ∀ x : A, (φ ∘ₗ centralizeExpectation h) (star x) =
      star ((φ ∘ₗ centralizeExpectation h) x) := fun x ↦ by
  rw [LinearMap.comp_apply, centralizeExpectation_star hh hK x, hφstar, LinearMap.comp_apply]

private lemma tensor_exists_fin_sum {M N : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] (z : M ⊗[ℂ] N) :
    ∃ (n : ℕ) (a : Fin n → M) (b : Fin n → N), z = ∑ i : Fin n, a i ⊗ₜ[ℂ] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul m n => exact ⟨1, fun _ ↦ m, fun _ ↦ n, by simp⟩
  | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨n₁, a₁, b₁, rfl⟩ := ih₁
      obtain ⟨n₂, a₂, b₂, rfl⟩ := ih₂
      refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]

omit [TauCeti.StarCoalgebra ℂ A] in
private noncomputable def gnsTensorRow (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (u : A) (η : h.GNS) : A ⊗[ℂ] h.GNS →ₗ[ℂ] ℂ := TensorProduct.lift <| mkBilinear
  (fun (w : A) (ζ : h.GNS) ↦ φ (star u * w) * ⟪η, ζ⟫_ℂ)
  (fun _ _ _ ↦ by simp only [mul_add, map_add, add_mul])
  (fun c w ζ ↦ by simp only [mul_smul_comm, map_smul, smul_eq_mul]; ring)
  (fun _ _ _ ↦ by simp only [inner_add_right, mul_add])
  (fun c w ζ ↦ by simp only [inner_smul_right, smul_eq_mul]; ring)

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorRow_tmul (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (u w : A) (η ζ : h.GNS) :
    gnsTensorRow h φ u η (w ⊗ₜ[ℂ] ζ) = φ (star u * w) * ⟪η, ζ⟫_ℂ := rfl

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorRow_add1 (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (u₁ u₂ : A) (η : h.GNS) (t : A ⊗[ℂ] h.GNS) :
    gnsTensorRow h φ (u₁ + u₂) η t = gnsTensorRow h φ u₁ η t + gnsTensorRow h φ u₂ η t := by
  induction t using TensorProduct.inductionOn with
  | tmul w ζ => simp only [gnsTensorRow_tmul, star_add, add_mul, map_add]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorRow_smul1 (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (c : ℂ) (u : A) (η : h.GNS) (t : A ⊗[ℂ] h.GNS) :
    gnsTensorRow h φ (c • u) η t = star c * gnsTensorRow h φ u η t := by
  induction t using TensorProduct.inductionOn with
  | tmul w ζ => simp only [gnsTensorRow_tmul, star_smul, smul_mul_assoc, map_smul,
    smul_eq_mul]; ring
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorRow_add2 (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (u : A) (η₁ η₂ : h.GNS) (t : A ⊗[ℂ] h.GNS) :
    gnsTensorRow h φ u (η₁ + η₂) t = gnsTensorRow h φ u η₁ t + gnsTensorRow h φ u η₂ t := by
  induction t using TensorProduct.inductionOn with
  | tmul w ζ => simp only [gnsTensorRow_tmul, inner_add_left, mul_add]
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorRow_smul2 (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (c : ℂ) (u : A) (η : h.GNS) (t : A ⊗[ℂ] h.GNS) :
    gnsTensorRow h φ u (c • η) t = star c * gnsTensorRow h φ u η t := by
  induction t using TensorProduct.inductionOn with
  | tmul w ζ => simp only [gnsTensorRow_tmul, inner_smul_left, Complex.star_def]; ring
  | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]

omit [TauCeti.StarCoalgebra ℂ A] in
private noncomputable def gnsTensorCol (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (z₂ : A ⊗[ℂ] h.GNS) : A ⊗[ℂ] h.GNS →ₗ[ℂ] ℂ := TensorProduct.lift <| mkBilinear
  (fun (u : A) (η : h.GNS) ↦ star (gnsTensorRow h φ u η z₂))
  (fun u₁ u₂ η ↦ by rw [gnsTensorRow_add1, star_add])
  (fun c u η ↦ by
    rw [gnsTensorRow_smul1, star_mul']
    simp only [Complex.star_def, Complex.conj_conj, smul_eq_mul])
  (fun u η₁ η₂ ↦ by rw [gnsTensorRow_add2, star_add])
  (fun c u η ↦ by
    rw [gnsTensorRow_smul2, star_mul']
    simp only [Complex.star_def, Complex.conj_conj, smul_eq_mul])

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorCol_tmul (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (z₂ : A ⊗[ℂ] h.GNS) (u : A) (η : h.GNS) :
    gnsTensorCol h φ z₂ (u ⊗ₜ[ℂ] η) = star (gnsTensorRow h φ u η z₂) := rfl

omit [TauCeti.StarCoalgebra ℂ A] in
private noncomputable def gnsTensorForm (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ) :
    A ⊗[ℂ] h.GNS →+ (A ⊗[ℂ] h.GNS →ₗ[ℂ] ℂ) where
  toFun := gnsTensorCol h φ
  map_zero' := LinearMap.ext fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul u η => rw [gnsTensorCol_tmul, map_zero, star_zero, LinearMap.zero_apply]
    | add t₁ t₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  map_add' z₁ z₂ := LinearMap.ext fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul u η => rw [gnsTensorCol_tmul, map_add, star_add, LinearMap.add_apply,
        gnsTensorCol_tmul, gnsTensorCol_tmul]
    | add t₁ t₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

omit [TauCeti.StarCoalgebra ℂ A] in
private lemma gnsTensorForm_tmul (h : TauCeti.StarPositiveFunctional A) (φ : A →ₗ[ℂ] ℂ)
    (u w : A) (η ζ : h.GNS) :
    star (gnsTensorForm h φ (w ⊗ₜ[ℂ] ζ) (u ⊗ₜ[ℂ] η)) = φ (star u * w) * ⟪η, ζ⟫_ℂ := by
  change star (gnsTensorCol h φ (w ⊗ₜ[ℂ] ζ) (u ⊗ₜ[ℂ] η)) = _
  rw [gnsTensorCol_tmul, gnsTensorRow_tmul, star_star]

/-- Positivity of `φ ∘ E_h` on elements `star x * x` with `ε(x) = 0`, whenever `φ` is positive on
`star b * b` for all `b ∈ ker ε`. -/
theorem nonneg_comp_centralizeExpectation_of_counit_eq_zero
    {h : TauCeti.StarPositiveFunctional A} (hh : h.IsHaarState) (hK : IsKacAntipode ℂ A)
    {φ : A →ₗ[ℂ] ℂ}
    (hpos : ∀ b : A, Coalgebra.counit (R := ℂ) b = 0 → 0 ≤ φ (star b * b))
    {x : A} (hx : Coalgebra.counit (R := ℂ) x = 0) :
    0 ≤ (φ ∘ₗ centralizeExpectation h) (star x * x) := by
  classical
  let z : A ⊗[ℂ] h.GNS := h.classMap.lTensor A (adjointCoaction A x)
  obtain ⟨n, a, ξ, hz_sum⟩ := tensor_exists_fin_sum z
  let V : Submodule ℂ h.GNS := Submodule.span ℂ (Set.range ξ)
  have _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range ξ)
  let d := Module.finrank ℂ V
  let b := stdOrthonormalBasis ℂ V
  let v (i : Fin n) : V := ⟨ξ i, Submodule.subset_span (Set.mem_range_self i)⟩
  let y (k : Fin d) : A := ∑ i : Fin n, b.repr (v i) k • a i
  have hz_basis : z = ∑ k : Fin d, y k ⊗ₜ[ℂ] (b k : h.GNS) := by
    rw [hz_sum]
    have hξ (i : Fin n) : ξ i = ∑ k : Fin d, b.repr (v i) k • (b k : h.GNS) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, v] using
        congrArg V.subtype (b.sum_repr (v i)).symm
    calc ∑ i : Fin n, a i ⊗ₜ[ℂ] ξ i
        = ∑ i : Fin n, a i ⊗ₜ[ℂ] (∑ k : Fin d, b.repr (v i) k • (b k : h.GNS)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hξ i]
      _ = ∑ i : Fin n, ∑ k : Fin d, (b.repr (v i) k • a i) ⊗ₜ[ℂ] (b k : h.GNS) :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ k : Fin d, y k ⊗ₜ[ℂ] (b k : h.GNS) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [y, TensorProduct.sum_tmul]
  have hcounit_z :
      (TensorProduct.lid ℂ h.GNS) ((Coalgebra.counit (R := ℂ)).rTensor h.GNS z) = 0 := by
    have hcomm_lid (t : A ⊗[ℂ] A) :
        (TensorProduct.lid ℂ h.GNS)
            ((Coalgebra.counit (R := ℂ)).rTensor h.GNS (h.classMap.lTensor A t)) =
          h.classMap ((TensorProduct.lid ℂ A) ((Coalgebra.counit (R := ℂ)).rTensor A t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul u w => simp
      | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
    have hadj_counit :
        (TensorProduct.lid ℂ A)
          ((Coalgebra.counit (R := ℂ)).rTensor A (adjointCoaction A x)) = 0 := by
      have hc := LinearMap.congr_fun (counit_rTensor_adjointCoaction A) x
      simp only [LinearMap.comp_apply, hx, map_zero] at hc
      exact hc
    dsimp only [z]
    rw [hcomm_lid, hadj_counit, map_zero]
  have hcounit_y (k₀ : Fin d) : Coalgebra.counit (R := ℂ) (y k₀) = 0 := by
    have h1 := congrArg (fun w : h.GNS ↦ ⟪(b k₀ : h.GNS), w⟫_ℂ)
      (hcounit_z.symm.trans (congrArg
        (fun w : A ⊗[ℂ] h.GNS ↦
          (TensorProduct.lid ℂ h.GNS) ((Coalgebra.counit (R := ℂ)).rTensor h.GNS w))
        hz_basis))
    simp only [inner_zero_right, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      inner_sum, inner_smul_right] at h1
    have h1' : (0 : ℂ) =
        ∑ x_1 : Fin d, Coalgebra.counit (R := ℂ) (y x_1) * if k₀ = x_1 then 1 else 0 := by
      refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      congr 1
      change ⟪b k₀, b k⟫_ℂ = if k₀ = k then 1 else 0
      exact b.inner_eq_ite k₀ k
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
      h1'.symm
  let sesqLin := gnsTensorForm h φ
  let sesq (z₁ z₂ : A ⊗[ℂ] h.GNS) : ℂ := star (sesqLin z₂ z₁)
  have hsesq_tmul (u w : A) (η ζ : h.GNS) :
      sesq (u ⊗ₜ[ℂ] η) (w ⊗ₜ[ℂ] ζ) = φ (star u * w) * ⟪η, ζ⟫_ℂ :=
    gnsTensorForm_tmul h φ u w η ζ
  have hsesq_basis : sesq z z = ∑ k : Fin d, φ (star (y k) * y k) := by
    rw [hz_basis]
    dsimp only [sesq]
    rw [map_sum sesqLin (fun k : Fin d ↦ y k ⊗ₜ[ℂ] (b k : h.GNS)) Finset.univ]
    simp only [LinearMap.sum_apply, map_sum, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      have hterm : star (sesqLin (y j ⊗ₜ[ℂ] (b j : h.GNS)) (y k ⊗ₜ[ℂ] (b k : h.GNS))) =
          φ (star (y k) * y j) * ⟪(b k : h.GNS), (b j : h.GNS)⟫_ℂ :=
        hsesq_tmul (y k) (y j) (b k) (b j)
      have hkj : ⟪(b k : h.GNS), (b j : h.GNS)⟫_ℂ = 0 := by
        change ⟪b k, b j⟫_ℂ = 0
        rw [b.inner_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]
      rw [hterm, hkj, mul_zero]) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    have hterm : star (sesqLin (y k ⊗ₜ[ℂ] (b k : h.GNS)) (y k ⊗ₜ[ℂ] (b k : h.GNS))) =
        φ (star (y k) * y k) * ⟪(b k : h.GNS), (b k : h.GNS)⟫_ℂ :=
      hsesq_tmul (y k) (y k) (b k) (b k)
    have hkk : ⟪(b k : h.GNS), (b k : h.GNS)⟫_ℂ = 1 := by
      change ⟪b k, b k⟫_ℂ = 1
      rw [b.inner_eq_ite, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [hterm, hkk, mul_one]
  let r := ℛ ℂ x
  let rl i := ℛ ℂ (r.left i)
  have hSstar := isKacAntipode_iff_antipode_star.mp hK
  have hsesq_expand :
      sesq z z = (φ ∘ₗ centralizeExpectation h) (star x * x) := by
    have hz_adj : z = ∑ i ∈ r.index, ∑ j ∈ (rl i).index,
        (rl i).right j ⊗ₜ[ℂ] h.classMap ((rl i).left j * antipode ℂ (r.right i)) := by
      simp only [z, adjointCoaction_tmul_expand r rl, map_sum, LinearMap.lTensor_tmul]
    rw [hz_adj]
    dsimp only [sesq]
    rw [map_sum sesqLin _ r.index]
    simp only [LinearMap.sum_apply, map_sum, star_sum]
    have hterm_eq : ∀ i₁ ∈ r.index, ∀ j₁ ∈ (rl i₁).index, ∀ i₂ ∈ r.index, ∀ j₂ ∈ (rl i₂).index,
        star (sesqLin
          ((rl i₂).right j₂ ⊗ₜ[ℂ] h.classMap ((rl i₂).left j₂ * antipode ℂ (r.right i₂)))
          ((rl i₁).right j₁ ⊗ₜ[ℂ] h.classMap ((rl i₁).left j₁ * antipode ℂ (r.right i₁)))) =
        φ (star ((rl i₁).right j₁) * (rl i₂).right j₂) *
          h (star ((rl i₁).left j₁ * antipode ℂ (r.right i₁)) *
            ((rl i₂).left j₂ * antipode ℂ (r.right i₂))) := fun i₁ _ j₁ _ i₂ _ j₂ _ ↦ by
      exact (hsesq_tmul ((rl i₁).right j₁) ((rl i₂).right j₂)
        (h.classMap ((rl i₁).left j₁ * antipode ℂ (r.right i₁)))
        (h.classMap ((rl i₂).left j₂ * antipode ℂ (r.right i₂)))).trans
        (congrArg (φ (star ((rl i₁).right j₁) * (rl i₂).right j₂) * ·)
          (h.inner_classMap _ _))
    have hlhs_sum :
        (∑ i₁ ∈ r.index, ∑ j₁ ∈ (rl i₁).index, ∑ i₂ ∈ r.index, ∑ j₂ ∈ (rl i₂).index,
          star (sesqLin
            ((rl i₂).right j₂ ⊗ₜ[ℂ] h.classMap ((rl i₂).left j₂ * antipode ℂ (r.right i₂)))
            ((rl i₁).right j₁ ⊗ₜ[ℂ] h.classMap ((rl i₁).left j₁ * antipode ℂ (r.right i₁))))) =
        ∑ i₁ ∈ r.index, ∑ i₂ ∈ r.index, ∑ j₁ ∈ (rl i₁).index, ∑ j₂ ∈ (rl i₂).index,
          φ (star ((rl i₁).right j₁) * (rl i₂).right j₂) *
            h (star ((rl i₁).left j₁ * antipode ℂ (r.right i₁)) *
              ((rl i₂).left j₂ * antipode ℂ (r.right i₂))) :=
      Finset.sum_congr rfl fun i₁ hi₁ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun i₂ hi₂ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦
          Finset.sum_congr rfl fun j₂ hj₂ ↦ hterm_eq i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂)
    let rl' (p : (A × A) × (A × A)) :
        Coalgebra.Repr ℂ ((r.star.mul r).left p) ((A × A) × (A × A)) :=
      { index := (rl p.1).index ×ˢ (rl p.2).index
        left := fun q ↦ star ((rl p.1).left q.1) * (rl p.2).left q.2
        right := fun q ↦ star ((rl p.1).right q.1) * (rl p.2).right q.2
        eq := by
          rw [Coalgebra.Repr.mul_left, Coalgebra.Repr.star_left, Bialgebra.comul_mul,
            TauCeti.StarCoalgebra.comul_star, ← (rl p.1).eq, ← (rl p.2).eq, star_sum]
          simp_rw [TensorProduct.star_tmul, Finset.sum_mul, Finset.mul_sum,
            Algebra.TensorProduct.tmul_mul_tmul]
          exact Finset.sum_product (rl p.1).index (rl p.2).index _ }
    rw [hlhs_sum, LinearMap.comp_apply, centralizeExpectation_apply_expand h (r.star.mul r) rl',
      map_sum]
    simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_right, Coalgebra.Repr.star_index,
      Coalgebra.Repr.star_right, Finset.sum_product, map_sum, map_smul, smul_eq_mul, rl']
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hinner :
        h (star ((rl i₁).left j₁ * antipode ℂ (r.right i₁)) *
            ((rl i₂).left j₂ * antipode ℂ (r.right i₂))) =
          h ((star ((rl i₁).left j₁) * (rl i₂).left j₂) *
            antipode ℂ (star (r.right i₁) * r.right i₂)) := by
      rw [star_mul, ← hSstar, mul_assoc (antipode ℂ (star (r.right i₁))),
        hh.map_mul_comm_of_isKacAntipode hK (antipode ℂ (star (r.right i₁))),
        ← mul_assoc (star ((rl i₁).left j₁)) ((rl i₂).left j₂) (antipode ℂ (r.right i₂)),
        mul_assoc (star ((rl i₁).left j₁) * (rl i₂).left j₂),
        ← HopfAlgebra.antipode_mul_antidistrib]
    rw [hinner, mul_comm]
  rw [← hsesq_expand, hsesq_basis]
  exact Finset.sum_nonneg fun k _ ↦ hpos (y k) (hcounit_y k)

end ConditionalExpectation

end HopfAlgebra

end
