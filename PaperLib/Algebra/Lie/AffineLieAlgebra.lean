module

public import PaperLib.Geometry.Lie.ComplexProduct
public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Whitehead

/-!
# The Affine Lie Algebra, Coadjoint Action, Whitehead Vanishing, and Krylov Covector Criterion

Theory of $\mathfrak{aff}(V) = V \rtimes \mathfrak{gl}(V)$ (`LieAlgebra.Affine K V`), its adjoint
and coadjoint actions under `V ≃ᵃ[K] V`, Whitehead vanishing $H^2(\mathfrak{aff}(V), K) = 0$, and
the Bordemann--Medina--Ouadefel Krylov covector criterion.
-/

@[expose] public section

namespace LieAlgebra

/-! ### 1. The Affine Lie Algebra `LieAlgebra.Affine K V` -/

/-- The affine Lie algebra $\mathfrak{aff}(V) = V \rtimes \mathfrak{gl}(V)$ of pairs
`(vec, lin) ∈ V × Module.End K V` with bracket `[(x, u), (y, v)] = (u y - v x, u ∘ v - v ∘ u)`. -/
@[ext]
structure Affine (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] where
  /-- Translation vector component in `V`. -/
  vec : V
  /-- Linear endomorphism component in `Module.End K V`. -/
  lin : Module.End K V

namespace Affine

section Basic

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Semidirect Lie bracket `[(x, u), (y, v)] = (u y - v x, u ∘ v - v ∘ u)`. -/
instance instBracket : Bracket (Affine K V) (Affine K V) :=
  ⟨fun w₁ w₂ ↦ ⟨w₁.lin w₂.vec - w₂.lin w₁.vec, w₁.lin ∘ₗ w₂.lin - w₂.lin ∘ₗ w₁.lin⟩⟩

/-- Additive commutative group structure on `LieAlgebra.Affine K V`. -/
instance instAddCommGroup : AddCommGroup (Affine K V) where
  zero := ⟨0, 0⟩; add w₁ w₂ := ⟨w₁.vec + w₂.vec, w₁.lin + w₂.lin⟩
  neg w := ⟨-w.vec, -w.lin⟩; sub w₁ w₂ := ⟨w₁.vec - w₂.vec, w₁.lin - w₂.lin⟩
  nsmul n w := ⟨n • w.vec, n • w.lin⟩; zsmul z w := ⟨z • w.vec, z • w.lin⟩
  add_assoc _ _ _ := Affine.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Affine.ext (zero_add _) (zero_add _)
  add_zero _ := Affine.ext (add_zero _) (add_zero _)
  nsmul_zero _ := Affine.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Affine.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Affine.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Affine.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Affine.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Affine.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Affine.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Affine.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Inhabited instance on `LieAlgebra.Affine K V`. -/
instance instInhabited : Inhabited (Affine K V) := ⟨0⟩

/-- `K`-module structure on `LieAlgebra.Affine K V`. -/
instance instModule : Module K (Affine K V) where
  smul r w := ⟨r • w.vec, r • w.lin⟩
  one_smul _ := Affine.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Affine.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Affine.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Affine.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Affine.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Affine.ext (zero_smul _ _) (zero_smul _ _)

@[simp, grind =] theorem zero_vec : (0 : Affine K V).vec = 0 := rfl

@[simp, grind =] theorem zero_lin : (0 : Affine K V).lin = 0 := rfl

@[simp, grind =] theorem add_vec (w₁ w₂ : Affine K V) : (w₁ + w₂).vec = w₁.vec + w₂.vec := rfl

@[simp, grind =] theorem add_lin (w₁ w₂ : Affine K V) : (w₁ + w₂).lin = w₁.lin + w₂.lin := rfl

@[simp, grind =] theorem neg_vec (w : Affine K V) : (-w).vec = -w.vec := rfl

@[simp, grind =] theorem neg_lin (w : Affine K V) : (-w).lin = -w.lin := rfl

@[simp, grind =] theorem sub_vec (w₁ w₂ : Affine K V) : (w₁ - w₂).vec = w₁.vec - w₂.vec := rfl

@[simp, grind =] theorem sub_lin (w₁ w₂ : Affine K V) : (w₁ - w₂).lin = w₁.lin - w₂.lin := rfl

@[simp, grind =] theorem smul_vec (r : K) (w : Affine K V) : (r • w).vec = r • w.vec := rfl

@[simp, grind =] theorem smul_lin (r : K) (w : Affine K V) : (r • w).lin = r • w.lin := rfl

@[simp, grind =] theorem lie_vec (w₁ w₂ : Affine K V) :
    ⁅w₁, w₂⁆.vec = w₁.lin w₂.vec - w₂.lin w₁.vec := rfl

@[simp, grind =] theorem lie_lin (w₁ w₂ : Affine K V) :
    ⁅w₁, w₂⁆.lin = w₁.lin ∘ₗ w₂.lin - w₂.lin ∘ₗ w₁.lin := rfl

/-- `LieRing` structure on `LieAlgebra.Affine K V`. -/
instance instLieRing : LieRing (Affine K V) where
  add_lie _ _ _ := Affine.ext (by simp; abel) (by ext v; simp; abel)
  lie_add _ _ _ := Affine.ext (by simp; abel) (by ext v; simp; abel)
  lie_self _ := by ext <;> simp
  leibniz_lie _ _ _ := Affine.ext (by simp; abel) (by ext v; simp; abel)

/-- `LieAlgebra K` structure on `LieAlgebra.Affine K V`. -/
instance instLieAlgebra : LieAlgebra K (Affine K V) where
  lie_smul _ _ _ := Affine.ext (by simp [smul_sub]) (by ext v; simp [smul_sub])

variable (K V)

/-- Canonical `K`-linear equivalence `LieAlgebra.Affine K V ≃ₗ[K] V × Module.End K V`. -/
def toProdEquiv : Affine K V ≃ₗ[K] V × Module.End K V where
  toFun w := (w.vec, w.lin); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toProdEquiv_apply (w : Affine K V) :
    toProdEquiv K V w = (w.vec, w.lin) := rfl

@[simp, grind =] theorem toProdEquiv_symm_apply (p : V × Module.End K V) :
    (toProdEquiv K V).symm p = ⟨p.1, p.2⟩ := rfl

/-- `LieAlgebra.Affine K V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial [Nontrivial V] : Nontrivial (Affine K V) :=
  (toProdEquiv K V).symm.injective.nontrivial

/-- `LieAlgebra.Affine K V` is free whenever `V` is finite and free. -/
instance instModuleFree [Module.Free K V] [Module.Finite K V] : Module.Free K (Affine K V) :=
  Module.Free.of_equiv (toProdEquiv K V).symm

/-- `LieAlgebra.Affine K V` is finite whenever `V` is finite and free. -/
instance instModuleFinite [Module.Free K V] [Module.Finite K V] : Module.Finite K (Affine K V) :=
  Module.Finite.equiv (toProdEquiv K V).symm

/-- Dimension formula $\dim_K \mathfrak{aff}(V) = \dim_K V + (\dim_K V)^2$. -/
theorem finrank_eq [StrongRankCondition K] [Module.Free K V] [Module.Finite K V] :
    Module.finrank K (Affine K V) = Module.finrank K V + Module.finrank K V ^ 2 := by
  rw [(toProdEquiv K V).finrank_eq, Module.finrank_prod, Module.finrank_linearMap, sq]

/-- Canonical `K`-linear embedding `x ↦ (x, 0)` of translations into `LieAlgebra.Affine K V`. -/
def translationInl : V →ₗ[K] Affine K V where
  toFun x := ⟨x, 0⟩; map_add' _ _ := Affine.ext rfl (add_zero 0).symm
  map_smul' _ _ := Affine.ext rfl (smul_zero _).symm

/-- Definitional unfolding of `LieAlgebra.Affine.translationInl`. -/
theorem translationInl_def (x : V) : translationInl K V x = ⟨x, 0⟩ := rfl

@[simp, grind =] theorem translationInl_vec (x : V) : (translationInl K V x).vec = x := rfl

@[simp, grind =] theorem translationInl_lin (x : V) : (translationInl K V x).lin = 0 := rfl

@[simp, grind =] theorem lie_translationInl (x y : V) :
    ⁅translationInl K V x, translationInl K V y⁆ = 0 := by ext <;> simp

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Canonical Lie-algebra embedding `u ↦ (0, u)` of `Module.End K V` into `Affine K V`. -/
def linearInr : Module.End K V →ₗ⁅K⁆ Affine K V where
  toFun u := ⟨0, u⟩; map_add' _ _ := Affine.ext (add_zero 0).symm rfl
  map_smul' _ _ := Affine.ext (smul_zero _).symm rfl; map_lie' {_ _} := Affine.ext (by simp) rfl

/-- Definitional unfolding of `LieAlgebra.Affine.linearInr`. -/
theorem linearInr_def (u : Module.End K V) : linearInr K V u = ⟨0, u⟩ := rfl

@[simp, grind =] theorem linearInr_vec (u : Module.End K V) : (linearInr K V u).vec = 0 := rfl

@[simp, grind =] theorem linearInr_lin (u : Module.End K V) : (linearInr K V u).lin = u := rfl

@[simp, grind =] theorem lie_linearInr_translationInl (u : Module.End K V) (x : V) :
    ⁅linearInr K V u, translationInl K V x⁆ = translationInl K V (u x) := by ext <;> simp

/-- Every element splits as `translationInl K V w.vec + linearInr K V w.lin`. -/
theorem eq_translationInl_add_linearInr (w : Affine K V) :
    w = translationInl K V w.vec + linearInr K V w.lin := by ext <;> simp

/-- The abelian ideal `V × {0}` of translations in `LieAlgebra.Affine K V`. -/
def translationIdeal : LieIdeal K (Affine K V) where
  carrier := {w | w.lin = 0}; zero_mem' := rfl
  add_mem' h₁ h₂ := by simp [Set.mem_ofPred_eq.mp h₁, Set.mem_ofPred_eq.mp h₂]
  smul_mem' _ {_} h := by simp [Set.mem_ofPred_eq.mp h]
  lie_mem h := by simp [Set.mem_ofPred_eq.mp h]

@[simp, grind =] theorem mem_translationIdeal_iff {w : Affine K V} :
    w ∈ translationIdeal K V ↔ w.lin = 0 := Iff.rfl

/-- The translation ideal `translationIdeal K V` is abelian. -/
instance instIsLieAbelianTranslationIdeal : IsLieAbelian (translationIdeal K V) where
  trivial w₁ w₂ := by
    have h₁ : w₁.1.lin = 0 := w₁.2; have h₂ : w₂.1.lin = 0 := w₂.2
    exact Subtype.ext (Affine.ext (by simp [h₁, h₂]) (by simp [h₁, h₂]))

/-- The linear Lie subalgebra `{0} × Module.End K V` inside `LieAlgebra.Affine K V`. -/
def linearSubalgebra : LieSubalgebra K (Affine K V) where
  carrier := {w | w.vec = 0}; zero_mem' := rfl
  add_mem' h₁ h₂ := by simp [Set.mem_ofPred_eq.mp h₁, Set.mem_ofPred_eq.mp h₂]
  smul_mem' _ {_} h := by simp [Set.mem_ofPred_eq.mp h]
  lie_mem' h₁ h₂ := by simp [Set.mem_ofPred_eq.mp h₁, Set.mem_ofPred_eq.mp h₂]

@[simp, grind =] theorem mem_linearSubalgebra_iff {w : Affine K V} :
    w ∈ linearSubalgebra K V ↔ w.vec = 0 := Iff.rfl

/-- Canonical associative (hence left-symmetric) `K`-bilinear multiplication
`(x, u) · (y, v) = (u y, u ∘ v)` on `LieAlgebra.Affine K V`. -/
def mulBilin : Affine K V →ₗ[K] Affine K V →ₗ[K] Affine K V where
  toFun w₁ :=
    { toFun := fun w₂ ↦ ⟨w₁.lin w₂.vec, w₁.lin ∘ₗ w₂.lin⟩
      map_add' := fun _ _ ↦ by ext <;> simp [LinearMap.comp_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [LinearMap.comp_smul] }
  map_add' _ _ := by ext _ <;> simp [LinearMap.add_comp]
  map_smul' _ _ := by ext _ <;> simp [LinearMap.smul_comp]

/-- Definitional unfolding of `LieAlgebra.Affine.mulBilin`. -/
theorem mulBilin_def (w₁ w₂ : Affine K V) :
    mulBilin K V w₁ w₂ = ⟨w₁.lin w₂.vec, w₁.lin ∘ₗ w₂.lin⟩ := rfl

@[simp, grind =] theorem mulBilin_vec (w₁ w₂ : Affine K V) :
    (mulBilin K V w₁ w₂).vec = w₁.lin w₂.vec := rfl

@[simp, grind =] theorem mulBilin_lin (w₁ w₂ : Affine K V) :
    (mulBilin K V w₁ w₂).lin = w₁.lin ∘ₗ w₂.lin := rfl

/-- `mulBilin K V` is associative. -/
theorem isAssociative_mulBilin : LinearMap.IsAssociative (mulBilin K V) := fun _ _ _ ↦ by
  ext <;> simp [LinearMap.comp_assoc]

/-- `mulBilin K V` is left-symmetric (left pre-Lie). -/
theorem isLeftSymmetric_mulBilin : LinearMap.IsLeftSymmetric (mulBilin K V) :=
  LinearMap.isLeftSymmetric_of_isAssociative (isAssociative_mulBilin K V)

/-- The commutator bracket of `mulBilin K V` coincides with `LieAlgebra.lieBracket K (Affine K V)`.
-/
theorem commBracket_mulBilin :
    LinearMap.commBracket (mulBilin K V) = LieAlgebra.lieBracket K (Affine K V) := by
  ext _ _ <;> rfl

end Basic

/-! ### 2. Adjoint and Coadjoint Actions of `GA(V) = (V ≃ᵃ[K] V)` and Trace Dual Pairing -/

section AdjointAndCoadjoint

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

private lemma affineEquiv_apply_eq (a : V ≃ᵃ[K] V) (x : V) : a x = a.linear x + a 0 := by
  simpa [vadd_eq_add] using a.map_vadd (0 : V) x

private lemma affineEquiv_symm_zero (a : V ≃ᵃ[K] V) : a.symm 0 = -a.linear.symm (a 0) :=
  a.linear.injective <| by
    rw [map_neg, LinearEquiv.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_left (by rw [← affineEquiv_apply_eq]; exact a.apply_symm_apply 0)

/-- Adjoint action of `a : V ≃ᵃ[K] V` on `LieAlgebra.Affine K V`:
`a · (x, u) = (a.linear x - a.linear (u (a.linear.symm (a 0))), a.linear ∘ₗ u ∘ₗ a.linear.symm)`.
-/
def adjointEquiv (a : V ≃ᵃ[K] V) : Affine K V ≃ₗ⁅K⁆ Affine K V where
  toFun w := ⟨a.linear w.vec - a.linear (w.lin (a.linear.symm (a 0))),
      a.linear.toLinearMap ∘ₗ w.lin ∘ₗ a.linear.symm.toLinearMap⟩
  invFun w := ⟨a.linear.symm w.vec + a.linear.symm (w.lin (a 0)),
      a.linear.symm.toLinearMap ∘ₗ w.lin ∘ₗ a.linear.toLinearMap⟩
  left_inv _ := Affine.ext (by simp [sub_add_cancel]) (by ext v; simp)
  right_inv _ := Affine.ext (by simp [add_sub_cancel_right]) (by ext v; simp)
  map_add' _ _ := Affine.ext (by simp; abel) (by ext v; simp)
  map_smul' _ _ := Affine.ext (by simp [smul_sub]) (by ext v; simp)
  map_lie' {_ _} := Affine.ext (by simp; abel) (by ext v; simp)

/-- Definitional unfolding of `LieAlgebra.Affine.adjointEquiv`. -/
theorem adjointEquiv_def (a : V ≃ᵃ[K] V) (w : Affine K V) :
    adjointEquiv a w =
      ⟨a.linear w.vec - a.linear (w.lin (a.linear.symm (a 0))),
        a.linear.toLinearMap ∘ₗ w.lin ∘ₗ a.linear.symm.toLinearMap⟩ := rfl

@[simp, grind =] theorem adjointEquiv_vec (a : V ≃ᵃ[K] V) (w : Affine K V) :
    (adjointEquiv a w).vec = a.linear w.vec - a.linear (w.lin (a.linear.symm (a 0))) := rfl

@[simp, grind =] theorem adjointEquiv_lin (a : V ≃ᵃ[K] V) (w : Affine K V) :
    (adjointEquiv a w).lin = a.linear.toLinearMap ∘ₗ w.lin ∘ₗ a.linear.symm.toLinearMap := rfl

@[simp, grind =] theorem adjointEquiv_symm_vec (a : V ≃ᵃ[K] V) (w : Affine K V) :
    ((adjointEquiv a).symm w).vec = a.linear.symm w.vec + a.linear.symm (w.lin (a 0)) := rfl

@[simp, grind =] theorem adjointEquiv_symm_lin (a : V ≃ᵃ[K] V) (w : Affine K V) :
    ((adjointEquiv a).symm w).lin =
      a.linear.symm.toLinearMap ∘ₗ w.lin ∘ₗ a.linear.toLinearMap := rfl

@[simp, grind =] theorem adjointEquiv_one :
    adjointEquiv (1 : V ≃ᵃ[K] V) = (1 : Affine K V ≃ₗ⁅K⁆ Affine K V) :=
  LieEquiv.ext fun _ ↦ by apply Affine.ext <;> simp [AffineEquiv.one_def]

@[simp, grind =] theorem adjointEquiv_mul (a b : V ≃ᵃ[K] V) :
    adjointEquiv (a * b) = adjointEquiv a * adjointEquiv b :=
  LieEquiv.ext fun w ↦ Affine.ext (by
    change (b.linear.trans a.linear) w.vec -
      (b.linear.trans a.linear) (w.lin ((b.linear.trans a.linear).symm ((a * b) 0))) = _
    rw [show (a * b) 0 = a (b 0) from rfl, affineEquiv_apply_eq a (b 0)]
    simp [map_add, map_sub]; abel)
    (by ext v
        change (b.linear.trans a.linear) (w.lin ((b.linear.trans a.linear).symm v)) = _; simp)

@[simp, grind =] theorem adjointEquiv_inv (a : V ≃ᵃ[K] V) :
    adjointEquiv a⁻¹ = (adjointEquiv a).symm :=
  LieEquiv.ext fun _ ↦ Affine.ext
    (by simp [AffineEquiv.inv_def, affineEquiv_symm_zero, sub_neg_eq_add])
    (by ext v; simp [AffineEquiv.inv_def])

variable (K V) in
/-- Adjoint representation `GA(V) →* Aut(aff(V))` from `V ≃ᵃ[K] V` to `Affine K V ≃ₗ⁅K⁆ Affine K V`.
-/
def adjointHom : (V ≃ᵃ[K] V) →* (Affine K V ≃ₗ⁅K⁆ Affine K V) where
  toFun := adjointEquiv; map_one' := adjointEquiv_one; map_mul' := adjointEquiv_mul

@[simp, grind =] theorem adjointHom_apply (a : V ≃ᵃ[K] V) :
    adjointHom K V a = adjointEquiv a := rfl

/-- Rank-one endomorphism `y ↦ h y • x` for `h : Module.Dual K V` and `x : V`. -/
def rankOneEnd (h : Module.Dual K V) (x : V) : Module.End K V := h.smulRight x

/-- Definitional unfolding of `LieAlgebra.Affine.rankOneEnd`. -/
theorem rankOneEnd_def (h : Module.Dual K V) (x : V) : rankOneEnd h x = h.smulRight x := rfl

@[simp, grind =] theorem rankOneEnd_apply (h : Module.Dual K V) (x y : V) :
    rankOneEnd h x y = h y • x := rfl

@[simp, grind =] theorem rankOneEnd_zero_left (x : V) :
    rankOneEnd (0 : Module.Dual K V) x = 0 := by ext y; simp

@[simp, grind =] theorem rankOneEnd_zero_right (h : Module.Dual K V) :
    rankOneEnd h (0 : V) = 0 := by ext y; simp

@[simp, grind =] theorem rankOneEnd_add_right (h : Module.Dual K V) (x₁ x₂ : V) :
    rankOneEnd h (x₁ + x₂) = rankOneEnd h x₁ + rankOneEnd h x₂ := by ext y; simp [smul_add]

@[simp, grind =] theorem rankOneEnd_comp (h : Module.Dual K V) (x : V) (u : Module.End K V) :
    rankOneEnd h x ∘ₗ u = rankOneEnd (h ∘ₗ u) x := by ext y; simp

@[simp, grind =] theorem comp_rankOneEnd (u : Module.End K V) (h : Module.Dual K V) (x : V) :
    u ∘ₗ rankOneEnd h x = rankOneEnd h (u x) := by ext y; simp [map_smul]

@[simp, grind =] theorem dual_comp_rankOneEnd (α h : Module.Dual K V) (x : V) :
    α ∘ₗ rankOneEnd h x = α x • h := by ext y; simp [mul_comm]

/-- Trace pairing `trace K V (rankOneEnd h x ∘ₗ u) = h (u x)`. -/
@[grind =] theorem trace_rankOneEnd_comp [Module.Free K V] [Module.Finite K V]
    (h : Module.Dual K V) (x : V) (u : Module.End K V) :
    LinearMap.trace K V (rankOneEnd h x ∘ₗ u) = h (u x) := by
  rw [rankOneEnd_comp, rankOneEnd_def, LinearMap.trace_smulRight, LinearMap.comp_apply]

/-- Trace pairing `trace K V (u ∘ₗ rankOneEnd h x) = h (u x)`. -/
@[grind =] theorem trace_comp_rankOneEnd [Module.Free K V] [Module.Finite K V]
    (u : Module.End K V) (h : Module.Dual K V) (x : V) :
    LinearMap.trace K V (u ∘ₗ rankOneEnd h x) = h (u x) := by
  rw [comp_rankOneEnd, rankOneEnd_def, LinearMap.trace_smulRight]

/-- Trace dual pairing `(x, u) ↦ g x + trace K V (M ∘ₗ u)` on `LieAlgebra.Affine K V`. -/
noncomputable def dualPairing (g : Module.Dual K V) (M : Module.End K V) :
    Module.Dual K (Affine K V) where
  toFun w := g w.vec + LinearMap.trace K V (M ∘ₗ w.lin)
  map_add' _ _ := by simp only [add_vec, add_lin, map_add, LinearMap.comp_add]; abel
  map_smul' _ _ := by simp [LinearMap.comp_smul, mul_add]

/-- Definitional unfolding of `LieAlgebra.Affine.dualPairing`. -/
theorem dualPairing_def (g : Module.Dual K V) (M : Module.End K V) (w : Affine K V) :
    dualPairing g M w = g w.vec + LinearMap.trace K V (M ∘ₗ w.lin) := rfl

@[simp, grind =] theorem dualPairing_apply (g : Module.Dual K V) (M : Module.End K V)
    (w : Affine K V) : dualPairing g M w = g w.vec + LinearMap.trace K V (M ∘ₗ w.lin) := rfl

private lemma trace_comp_eq_zero_iff [Module.Free K V] [Module.Finite K V]
    (A : Module.End K V) : (∀ u : Module.End K V, LinearMap.trace K V (A ∘ₗ u) = 0) ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h u ↦ by simp [h]⟩
  let b := Module.Free.chooseBasis K V; ext v; apply b.ext_elem; intro i
  have hi := h (rankOneEnd (b.dualBasis i) v)
  rw [trace_comp_rankOneEnd, Module.Basis.dualBasis_apply] at hi; simpa using hi

/-- The trace dual pairing as a `K`-linear map. -/
noncomputable def dualPairingLinearMap :
    (Module.Dual K V × Module.End K V) →ₗ[K] Module.Dual K (Affine K V) where
  toFun p := dualPairing p.1 p.2
  map_add' _ _ := by
    ext w; simp only [dualPairing_apply, Prod.fst_add, Prod.snd_add, LinearMap.add_apply,
      LinearMap.add_comp, map_add]; abel
  map_smul' _ _ := by ext w; simp [LinearMap.smul_comp, mul_add]

variable (K V) in
/-- On a finite free `K`-module `V`, `dualPairing` yields a `K`-linear isomorphism
`(Module.Dual K V × Module.End K V) ≃ₗ[K] Module.Dual K (Affine K V)`. -/
noncomputable def dualPairingEquiv [Module.Free K V] [Module.Finite K V] :
    (Module.Dual K V × Module.End K V) ≃ₗ[K] Module.Dual K (Affine K V) :=
  LinearEquiv.ofBijective dualPairingLinearMap <| by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun φ ↦ ?_⟩
    · have hsub : dualPairing (p₁.1 - p₂.1) (p₁.2 - p₂.2) = 0 := by
        change dualPairingLinearMap (p₁ - p₂) = 0; rw [map_sub, h, sub_self]
      exact Prod.ext
        (sub_eq_zero.mp <| by ext x; simpa using LinearMap.congr_fun hsub (translationInl K V x))
        (sub_eq_zero.mp <| (trace_comp_eq_zero_iff _).mp fun u ↦ by
          simpa using LinearMap.congr_fun hsub (linearInr K V u))
    · classical
      let b := Module.Free.chooseBasis K V
      let M : Module.End K V :=
        { toFun := fun v ↦ ∑ i, φ (linearInr K V (rankOneEnd (b.dualBasis i) v)) • b i
          map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            have hs : ∀ i, rankOneEnd (b.dualBasis i) (r • v) =
                r • rankOneEnd (b.dualBasis i) v := fun i ↦ by ext y; exact smul_comm _ _ _
            simp only [hs, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
      refine ⟨(φ ∘ₗ translationInl K V, M), ?_⟩
      ext w; rw [eq_translationInl_add_linearInr K V w]
      simp only [dualPairingLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        dualPairing_apply, translationInl_vec, translationInl_lin, linearInr_vec, linearInr_lin,
        LinearMap.comp_zero, map_zero, add_zero, zero_add, LinearMap.comp_apply]
      have hM_elem : ∀ j k, LinearMap.trace K V (M ∘ₗ rankOneEnd (b.dualBasis j) (b k)) =
          φ (linearInr K V (rankOneEnd (b.dualBasis j) (b k))) := fun j k ↦ by
        rw [trace_comp_rankOneEnd]; simp only [M, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          map_smul, smul_eq_mul, Module.Basis.dualBasis_apply_self]
        rw [Finset.sum_eq_single j (fun _ _ _ ↦ by split_ifs <;> simp_all) (by simp)]; simp
      have hu_decomp : w.lin =
          ∑ j, ∑ k, (b.dualBasis k (w.lin (b j))) • rankOneEnd (b.dualBasis j) (b k) := by
        apply b.ext; intro m
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, rankOneEnd_apply,
          Module.Basis.dualBasis_apply_self]
        rw [Finset.sum_eq_single m (fun _ _ _ ↦ by split_ifs <;> simp_all) (by simp)]
        simp
      have hcs : ∀ f : Module.Free.ChooseBasisIndex K V → Module.End K V,
          M ∘ₗ ∑ i, f i = ∑ i, (M ∘ₗ f i) := fun f ↦ by ext v; simp [LinearMap.sum_apply]
      congr 1; conv_lhs => rw [hu_decomp]
      conv_rhs => rw [hu_decomp]
      simp only [hcs, map_sum, LinearMap.comp_smul, map_smul, hM_elem]

@[simp, grind =] theorem dualPairingEquiv_apply [Module.Free K V] [Module.Finite K V]
    (p : Module.Dual K V × Module.End K V) : dualPairingEquiv K V p = dualPairing p.1 p.2 := rfl

/-- Explicit coadjoint action of `a : V ≃ᵃ[K] V` on `Module.Dual K V × Module.End K V`. -/
def coadjointPair (a : V ≃ᵃ[K] V) (p : Module.Dual K V × Module.End K V) :
    Module.Dual K V × Module.End K V :=
  (p.1 ∘ₗ a.linear.symm.toLinearMap,
    a.linear.toLinearMap ∘ₗ p.2 ∘ₗ a.linear.symm.toLinearMap +
      rankOneEnd (p.1 ∘ₗ a.linear.symm.toLinearMap) (a 0))

/-- Definitional unfolding of `LieAlgebra.Affine.coadjointPair`. -/
theorem coadjointPair_def (a : V ≃ᵃ[K] V) (p : Module.Dual K V × Module.End K V) :
    coadjointPair a p =
      (p.1 ∘ₗ a.linear.symm.toLinearMap,
        a.linear.toLinearMap ∘ₗ p.2 ∘ₗ a.linear.symm.toLinearMap +
          rankOneEnd (p.1 ∘ₗ a.linear.symm.toLinearMap) (a 0)) := rfl

@[simp, grind =] theorem coadjointPair_fst (a : V ≃ᵃ[K] V) (p : Module.Dual K V × Module.End K V) :
    (coadjointPair a p).1 = p.1 ∘ₗ a.linear.symm.toLinearMap := rfl

@[simp, grind =] theorem coadjointPair_snd (a : V ≃ᵃ[K] V) (p : Module.Dual K V × Module.End K V) :
    (coadjointPair a p).2 =
      a.linear.toLinearMap ∘ₗ p.2 ∘ₗ a.linear.symm.toLinearMap +
        rankOneEnd (p.1 ∘ₗ a.linear.symm.toLinearMap) (a 0) := rfl

/-- Coadjoint action of `U : V ≃ₗ[K] V`: `(g, M) ↦ (g ∘ₗ U.symm, U ∘ₗ M ∘ₗ U.symm)`. -/
@[simp, grind =] theorem coadjointPair_toAffineEquiv (U : V ≃ₗ[K] V) (g : Module.Dual K V)
    (M : Module.End K V) :
    coadjointPair U.toAffineEquiv (g, M) =
      (g ∘ₗ U.symm.toLinearMap, U.toLinearMap ∘ₗ M ∘ₗ U.symm.toLinearMap) := by
  have hlin : U.toAffineEquiv.linear = U := rfl; ext v <;> simp [hlin]

/-- Coadjoint action of `AffineEquiv.vaddConst K x`: `(g, M) ↦ (g, M + rankOneEnd g x)`. -/
@[simp, grind =] theorem coadjointPair_vaddConst (x : V) (g : Module.Dual K V)
    (M : Module.End K V) :
    coadjointPair (AffineEquiv.vaddConst K x) (g, M) = (g, M + rankOneEnd g x) := by ext v <;> simp

@[simp, grind =] theorem coadjointPair_one (p : Module.Dual K V × Module.End K V) :
    coadjointPair (1 : V ≃ᵃ[K] V) p = p := by ext v <;> simp [AffineEquiv.one_def]

/-- Left group-action law for `coadjointPair`. -/
theorem coadjointPair_mul (a b : V ≃ᵃ[K] V) (p : Module.Dual K V × Module.End K V) :
    coadjointPair (a * b) p = coadjointPair a (coadjointPair b p) := by
  have hlin : (a * b).linear = b.linear.trans a.linear := rfl
  ext v
  · simp [coadjointPair_fst, hlin]
  · simp only [coadjointPair_snd, coadjointPair_fst, hlin, AffineEquiv.coe_mul,
      Function.comp_apply, affineEquiv_apply_eq a (b 0), LinearMap.add_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, rankOneEnd_apply, map_add, map_smul, smul_add]; abel

/-- Exact duality between `coadjointPair` and `adjointEquiv` under `dualPairing`. -/
theorem dualPairing_coadjointPair [Module.Free K V] [Module.Finite K V] (a : V ≃ᵃ[K] V)
    (g : Module.Dual K V) (M : Module.End K V) (w : Affine K V) :
    dualPairing (coadjointPair a (g, M)).1 (coadjointPair a (g, M)).2 w =
      dualPairing g M (adjointEquiv a⁻¹ w) := by
  simp only [dualPairing_apply, coadjointPair_fst, coadjointPair_snd, adjointEquiv_inv,
    adjointEquiv_symm_vec, adjointEquiv_symm_lin, LinearMap.add_comp, map_add,
    trace_rankOneEnd_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [show LinearMap.trace K V ((a.linear.toLinearMap ∘ₗ M ∘ₗ a.linear.symm.toLinearMap) ∘ₗ w.lin) =
      LinearMap.trace K V (M ∘ₗ a.linear.symm.toLinearMap ∘ₗ w.lin ∘ₗ a.linear.toLinearMap) by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, LinearMap.comp_assoc]]; abel

end AdjointAndCoadjoint

/-! ### 3. 2-Coboundary Form and Whitehead Vanishing `H²(aff(V), K) = 0` -/

section CoboundaryAndWhitehead

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The Lie $2$-coboundary bilinear form `coboundaryForm g M w₁ w₂ = -dualPairing g M ⁅w₁, w₂⁆`. -/
noncomputable def coboundaryForm (g : Module.Dual K V) (M : Module.End K V) :
    LinearMap.BilinForm K (Affine K V) :=
  -(LieAlgebra.lieBracket K (Affine K V)).compr₂ (dualPairing g M)

/-- Definitional unfolding of `LieAlgebra.Affine.coboundaryForm`. -/
theorem coboundaryForm_def (g : Module.Dual K V) (M : Module.End K V) :
    coboundaryForm g M = -(LieAlgebra.lieBracket K (Affine K V)).compr₂ (dualPairing g M) := rfl

@[simp, grind =] theorem coboundaryForm_apply (g : Module.Dual K V) (M : Module.End K V)
    (w₁ w₂ : Affine K V) : coboundaryForm g M w₁ w₂ = -dualPairing g M ⁅w₁, w₂⁆ := rfl

/-- Expanded component formula for `coboundaryForm g M`. -/
theorem coboundaryForm_apply_expanded (g : Module.Dual K V) (M : Module.End K V)
    (w₁ w₂ : Affine K V) :
    coboundaryForm g M w₁ w₂ =
      -g (w₁.lin w₂.vec - w₂.lin w₁.vec) -
        LinearMap.trace K V (M ∘ₗ (w₁.lin ∘ₗ w₂.lin - w₂.lin ∘ₗ w₁.lin)) := by
  simp only [coboundaryForm_apply, dualPairing_apply, lie_vec, lie_lin, neg_add, sub_eq_add_neg]

/-- `coboundaryForm g M` is alternating. -/
theorem isAlt_coboundaryForm (g : Module.Dual K V) (M : Module.End K V) :
    (coboundaryForm g M).IsAlt := fun _ ↦ by simp

/-- `coboundaryForm g M` is a scalar-valued Lie $2$-cocycle. -/
theorem isLieTwoCocycle_coboundaryForm (g : Module.Dual K V) (M : Module.End K V) :
    (coboundaryForm g M).IsLieTwoCocycle := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]; intro x y z
  have hsum : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
      show -⁅z, ⁅x, y⁆⁆ + -⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅z, x⁆⁆ =
        -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) by abel, lie_jacobi, neg_zero]
  simp only [coboundaryForm_apply]
  rw [show -dualPairing g M ⁅⁅x, y⁆, z⁆ + -dualPairing g M ⁅⁅y, z⁆, x⁆ +
      -dualPairing g M ⁅⁅z, x⁆, y⁆ =
      -dualPairing g M (⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆) by simp only [map_add]; abel,
    hsum, map_zero, neg_zero]

/-- On a finite free module, `(x, u)` lies in the radical `(coboundaryForm g M).orthogonal ⊤`
if and only if `g ∘ₗ u = 0` and `M ∘ₗ u - u ∘ₗ M = rankOneEnd g x`. -/
theorem mem_ker_coboundaryForm_iff [Module.Free K V] [Module.Finite K V]
    (g : Module.Dual K V) (M : Module.End K V) (x : V) (u : Module.End K V) :
    (⟨x, u⟩ : Affine K V) ∈ (coboundaryForm g M).orthogonal ⊤ ↔
      g ∘ₗ u = 0 ∧ M ∘ₗ u - u ∘ₗ M = rankOneEnd g x := by
  have heval : ∀ (y : V) (v : Module.End K V), coboundaryForm g M ⟨x, u⟩ ⟨y, v⟩ =
      -(g ∘ₗ u) y + LinearMap.trace K V ((rankOneEnd g x - (M ∘ₗ u - u ∘ₗ M)) ∘ₗ v) := by
    intro y v; rw [coboundaryForm_apply_expanded]
    simp only [map_sub, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_apply,
      trace_rankOneEnd_comp]
    rw [show LinearMap.trace K V (M ∘ₗ v ∘ₗ u) = LinearMap.trace K V ((u ∘ₗ M) ∘ₗ v) by
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc],
      ← LinearMap.comp_assoc]; abel
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; refine ⟨fun h ↦ ?_, ?_⟩
  · have hr : ∀ w' : Affine K V, coboundaryForm g M ⟨x, u⟩ w' = 0 := fun w' ↦ by
      rw [← (isAlt_coboundaryForm g M).neg_eq w' ⟨x, u⟩, h w' trivial, neg_zero]
    exact ⟨by ext y; simpa [heval y 0] using hr ⟨y, 0⟩, (sub_eq_zero.mp
      ((trace_comp_eq_zero_iff _).mp fun v ↦ by simpa [heval 0 v] using hr ⟨0, v⟩)).symm⟩
  · rintro ⟨hgu, hcomm⟩ w' _
    rw [← neg_eq_zero, (isAlt_coboundaryForm g M).neg_eq w' ⟨x, u⟩,
      show w' = ⟨w'.vec, w'.lin⟩ from rfl, heval w'.vec w'.lin, hgu, hcomm, sub_self,
      LinearMap.zero_comp, map_zero, LinearMap.zero_apply, neg_zero, add_zero]

end CoboundaryAndWhitehead

section WhiteheadVanishing

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma exists_dual_eq_of_isLieTwoCocycle_matrix (n : ℕ)
    (η : LinearMap.BilinForm K (Matrix (Fin n) (Fin n) K)) (hηa : η.IsAlt)
    (hηc : η.IsLieTwoCocycle) :
    ∃ ψ : Module.Dual K (Matrix (Fin n) (Fin n) K), ∀ A B, η A B = -ψ ⁅A, B⁆ := by
  have hηc' := LinearMap.BilinForm.isLieTwoCocycle_iff.mp hηc
  have hunit : Nonempty (Fin n) → IsUnit (Fintype.card (Fin n) : K) := fun h ↦
    let _ := h; isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsl1 : ∀ X : LieAlgebra.SpecialLinear.sl (Fin n) K,
      η (X : Matrix (Fin n) (Fin n) K) 1 = 0 := fun X ↦ by
    have hmem : (X : Matrix (Fin n) (Fin n) K) ∈
        (LieAlgebra.derivedSeries K (Matrix (Fin n) (Fin n) K) 1 :
          LieSubalgebra K (Matrix (Fin n) (Fin n) K)).toSubmodule := by
      rw [TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl]; exact X.2
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hmem
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hmem
    rintro - ⟨A, B, rfl⟩; simpa [LieRing.of_associative_ring_bracket] using hηc' A B 1
  have h1_all : ∀ A : Matrix (Fin n) (Fin n) K, η A 1 = 0 ∧ η 1 A = 0 := fun A ↦ by
    obtain ⟨X, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq hunit A
    have hA1 : η (X.1 + r • 1) 1 = 0 := by simp [hsl1 X, hηa 1]
    exact ⟨hA1, by rw [← hηa.neg_eq (X.1 + r • 1) 1, hA1, neg_zero]⟩
  let L := LieAlgebra.SpecialLinear.sl (Fin n) K; let M := TrivialLieModule K L K
  have : FiniteDimensional K M := inferInstanceAs (FiniteDimensional K K)
  have : LieAlgebra.IsKilling K L := inferInstance
  let eM := TrivialLieModule.equiv K L K
  let c : LieModule.Cohomology.twoCochain K L M :=
    ⟨(η.compl₁₂ L.subtype L.subtype).compr₂ eM.symm.toLinearMap, fun X ↦ by
      change eM.symm (η X.1 X.1) = 0; rw [hηa X.1, map_zero]⟩
  have hc_cocycle : c ∈ LieModule.Cohomology.twoCocycle K L M := by
    rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]; intro X Y Z
    change η X.1 ⁅Y.1, Z.1⁆ = η ⁅X.1, Y.1⁆ Z.1 + η Y.1 ⁅X.1, Z.1⁆
    rw [(hηa.neg_eq ⁅Y.1, Z.1⁆ X.1).symm, show η Y.1 ⁅X.1, Z.1⁆ = η ⁅Z.1, X.1⁆ Y.1 by
      rw [← lie_skew X.1 Z.1, map_neg, hηa.neg_eq Y.1 ⁅Z.1, X.1⁆]]
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hηc' X.1 Y.1 Z.1]; abel)
  obtain ⟨f, hf⟩ := LieModule.Cohomology.exists_d₁₂_eq ⟨c, hc_cocycle⟩
  let f₀ : L →ₗ[K] K := eM.toLinearMap ∘ₗ f
  have hf_eq : ∀ X Y : L, η X.1 Y.1 = -f₀ ⁅X, Y⁆ := fun X Y ↦ by
    have hxy := congrArg (fun a : LieModule.Cohomology.twoCochain K L M ↦ eM (a X Y)) hf
    rw [LieModule.Cohomology.d₁₂_apply_apply_ofTrivial] at hxy
    change -eM (f ⁅X, Y⁆) = η X.1 Y.1 at hxy; simpa [f₀] using hxy.symm
  let proj : Matrix (Fin n) (Fin n) K →ₗ[K] L :=
    if hn : n = 0 then 0
    else (LinearMap.id - (((n : K)⁻¹ • Matrix.traceLinearMap (Fin n) K K).smulRight 1)).codRestrict
      L.toSubmodule fun A ↦ by
        rw [LieSubalgebra.mem_toSubmodule, LieAlgebra.SpecialLinear.mem_sl_iff]
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
          LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp [hnK]; ring
  have hproj_sl : ∀ X : L, proj X.1 = X := fun X ↦ by
    by_cases hn : n = 0
    · subst hn; exact Subsingleton.elim _ _
    · have htr : X.1.trace = 0 := LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2
      apply Subtype.ext
      simp only [proj, hn, ↓reduceDIte]
      change X.1 - ((n : K)⁻¹ * X.1.trace) • (1 : Matrix (Fin n) (Fin n) K) = X.1
      simp [htr]
  refine ⟨f₀ ∘ₗ proj, fun A B ↦ ?_⟩
  obtain ⟨X, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq hunit A
  obtain ⟨Y, s, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq hunit B
  have hlieAB : ⁅X.1 + r • 1, Y.1 + s • 1⁆ = (⁅X, Y⁆ : L).1 := by
    change (X.1 + r • 1) * (Y.1 + s • 1) - (Y.1 + s • 1) * (X.1 + r • 1) = X.1 * Y.1 - Y.1 * X.1
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, mul_comm r s]; abel
  rw [show η (X.1 + r • 1) (Y.1 + s • 1) = η X.1 Y.1 by simp [(h1_all _).1, (h1_all _).2],
    hf_eq X Y, hlieAB]; change -f₀ ⁅X, Y⁆ = -f₀ (proj (⁅X, Y⁆ : L).1); rw [hproj_sl]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Whitehead vanishing $H^2(\mathfrak{aff}(V), K) = 0$**: over a characteristic-zero field `K`
and a finite-dimensional `K`-vector space `V`, every alternating Lie $2$-cocycle on
`LieAlgebra.Affine K V` is a coboundary `coboundaryForm g M`. -/
theorem exists_coboundaryForm_eq_of_isLieTwoCocycle
    (ω : LinearMap.BilinForm K (Affine K V)) (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) :
    ∃ (g : Module.Dual K V) (M : Module.End K V), ω = coboundaryForm g M := by
  let e : Affine K V := linearInr K V LinearMap.id
  let g : Module.Dual K V := -(ω e ∘ₗ translationInl K V)
  let ω₁ : LinearMap.BilinForm K (Affine K V) := ω - coboundaryForm g 0
  have hω₁a : ω₁.IsAlt := fun w ↦ by simp [ω₁, hωa w, isAlt_coboundaryForm g 0 w]
  have hω₁c : ∀ x y z : Affine K V, ω₁ ⁅x, y⁆ z + ω₁ ⁅y, z⁆ x + ω₁ ⁅z, x⁆ y = 0 := fun x y z ↦ by
    have h1 := LinearMap.BilinForm.isLieTwoCocycle_iff.mp hωc x y z
    have h2 := LinearMap.BilinForm.isLieTwoCocycle_iff.mp (isLieTwoCocycle_coboundaryForm g 0) x y z
    simp only [ω₁, LinearMap.sub_apply]; linear_combination h1 - h2
  have hω₁_tt : ∀ x y : V, ω₁ (translationInl K V x) (translationInl K V y) = 0 := fun x y ↦ by
    have hc := hω₁c e (translationInl K V x) (translationInl K V y)
    rw [show ⁅e, translationInl K V x⁆ = translationInl K V x by simp [e], lie_translationInl,
      show ⁅translationInl K V y, e⁆ = -translationInl K V y by
        rw [← lie_skew, lie_linearInr_translationInl]; simp,
      map_zero, LinearMap.zero_apply, add_zero, map_neg, LinearMap.neg_apply,
      hω₁a.neg_eq (translationInl K V y) (translationInl K V x)] at hc
    exact (mul_eq_zero.mp (by rw [two_mul]; exact hc)).resolve_left two_ne_zero
  have hω₁_tl : ∀ (x : V) (u : Module.End K V),
      ω₁ (translationInl K V x) (linearInr K V u) = 0 := fun x u ↦ by
    have hc := hω₁c e (translationInl K V x) (linearInr K V u)
    rw [show ⁅e, translationInl K V x⁆ = translationInl K V x by simp [e],
      show ⁅translationInl K V x, linearInr K V u⁆ = -translationInl K V (u x) by
        rw [← lie_skew, lie_linearInr_translationInl],
      show ⁅linearInr K V u, e⁆ = 0 by apply Affine.ext <;> simp [e], map_zero,
      LinearMap.zero_apply, add_zero, map_neg, LinearMap.neg_apply,
      hω₁a.neg_eq (translationInl K V (u x)) e,
      show ω₁ e (translationInl K V (u x)) = 0 by simp [ω₁, e, g, coboundaryForm_apply],
      add_zero] at hc; exact hc
  let n := Module.finrank K V; let eqEnd := (algEquivMatrix (Module.finBasis K V)).symm
  let η : LinearMap.BilinForm K (Matrix (Fin n) (Fin n) K) :=
    ω₁.compl₁₂ ((linearInr K V).toLinearMap ∘ₗ eqEnd.toLinearMap)
      ((linearInr K V).toLinearMap ∘ₗ eqEnd.toLinearMap)
  obtain ⟨ψM, hψM⟩ := exists_dual_eq_of_isLieTwoCocycle_matrix n η
    (fun A ↦ by simpa [η] using hω₁a (linearInr K V (eqEnd A))) <| by
      rw [LinearMap.BilinForm.isLieTwoCocycle_iff]; intro A B C
      have hlie : ∀ X Y : Matrix (Fin n) (Fin n) K,
          linearInr K V (eqEnd ⁅X, Y⁆) = ⁅linearInr K V (eqEnd X), linearInr K V (eqEnd Y)⁆ :=
        fun X Y ↦ Affine.ext (by simp) (by simp [LieRing.of_associative_ring_bracket]; rfl)
      simpa [η, hlie] using hω₁c (linearInr K V (eqEnd A)) (linearInr K V (eqEnd B))
        (linearInr K V (eqEnd C))
  let ψ : Module.Dual K (Module.End K V) := ψM ∘ₗ eqEnd.symm.toLinearMap
  let φ : Module.Dual K (Affine K V) :=
    ψ ∘ₗ LinearMap.snd K V (Module.End K V) ∘ₗ (toProdEquiv K V).toLinearMap
  obtain ⟨⟨g', M⟩, hpair⟩ := (dualPairingEquiv K V).surjective φ
  have hg' : g' = 0 := by ext x; simpa [φ] using LinearMap.congr_fun hpair (translationInl K V x)
  subst hg'; refine ⟨g, M, ?_⟩; ext w₁ w₂
  have hlt : ∀ u x, ω₁ (linearInr K V u) (translationInl K V x) = 0 := fun u x ↦ by
    rw [← neg_eq_zero, hω₁a.neg_eq, hω₁_tl]
  have hω₁_eq : ω₁ w₁ w₂ = coboundaryForm 0 M w₁ w₂ := by
    conv_lhs => rw [eq_translationInl_add_linearInr K V w₁, eq_translationInl_add_linearInr K V w₂]
    simp only [map_add, LinearMap.add_apply, hω₁_tt, hω₁_tl, hlt, zero_add, add_zero]
    let A := eqEnd.symm w₁.lin; let B := eqEnd.symm w₂.lin
    have hlie_eq : eqEnd ⁅A, B⁆ = ⁅w₁, w₂⁆.lin := by
      simp [A, B, LieRing.of_associative_ring_bracket]; rfl
    have hφ_eq : dualPairing (0 : Module.Dual K V) M ⁅w₁, w₂⁆ = ψ ⁅w₁, w₂⁆.lin := by
      simpa [φ] using LinearMap.congr_fun hpair ⁅w₁, w₂⁆
    rw [show ω₁ (linearInr K V w₁.lin) (linearInr K V w₂.lin) = η A B by simp [η, A, B],
      hψM A B, coboundaryForm_apply, hφ_eq]; simp [ψ, ← hlie_eq]
  rw [show ω w₁ w₂ = coboundaryForm g 0 w₁ w₂ + ω₁ w₁ w₂ by simp [ω₁], hω₁_eq]
  simp only [coboundaryForm_apply, dualPairing_apply, LinearMap.zero_apply, LinearMap.zero_comp,
    map_zero, add_zero, zero_add]; abel

end WhiteheadVanishing

/-! ### 4. Bordemann--Medina--Ouadefel Krylov Covector Criterion -/

section KrylovCovector

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The `k`-th Krylov covector `g ∘ₗ M ^ k : Module.Dual K V`. -/
def krylovCovector (g : Module.Dual K V) (M : Module.End K V) (k : ℕ) : Module.Dual K V :=
  g ∘ₗ (M ^ k)

/-- Definitional unfolding of `LieAlgebra.Affine.krylovCovector`. -/
theorem krylovCovector_def (g : Module.Dual K V) (M : Module.End K V) (k : ℕ) :
    krylovCovector g M k = g ∘ₗ (M ^ k) := rfl

@[simp, grind =] theorem krylovCovector_apply (g : Module.Dual K V) (M : Module.End K V)
    (k : ℕ) (v : V) : krylovCovector g M k v = g ((M ^ k) v) := rfl

@[simp, grind =] theorem krylovCovector_zero (g : Module.Dual K V) (M : Module.End K V) :
    krylovCovector g M 0 = g := by ext v; simp

@[simp, grind =] theorem krylovCovector_succ (g : Module.Dual K V) (M : Module.End K V) (k : ℕ) :
    krylovCovector g M (k + 1) = krylovCovector g M k ∘ₗ M := by
  ext v; simp [krylovCovector_apply, pow_succ]

/-- Linear conjugation equivariance of Krylov covectors. -/
theorem krylovCovector_conj (U : V ≃ₗ[K] V) (g : Module.Dual K V) (M : Module.End K V) (k : ℕ) :
    krylovCovector (g ∘ₗ U.symm.toLinearMap) (U.toLinearMap ∘ₗ M ∘ₗ U.symm.toLinearMap) k =
      krylovCovector g M k ∘ₗ U.symm.toLinearMap := by
  induction k with
  | zero => simp
  | succ k ih => rw [krylovCovector_succ, ih, krylovCovector_succ]; ext v; simp

/-- Unitriangular translation-shear law:
`krylovCovector g (M + rankOneEnd g x) k - krylovCovector g M k` lies in the span of
`{krylovCovector g M j | j < k}`. -/
theorem krylovCovector_add_rankOneEnd_sub_mem_span (g : Module.Dual K V) (M : Module.End K V)
    (x : V) (k : ℕ) :
    krylovCovector g (M + rankOneEnd g x) k - krylovCovector g M k ∈
      Submodule.span K (Set.range (fun j : Fin k ↦ krylovCovector g M j.1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show krylovCovector g (M + rankOneEnd g x) (k + 1) - krylovCovector g M (k + 1) =
        (krylovCovector g (M + rankOneEnd g x) k - krylovCovector g M k) ∘ₗ M +
          krylovCovector g (M + rankOneEnd g x) k x • krylovCovector g M 0 by
      rw [krylovCovector_succ, krylovCovector_succ, LinearMap.comp_add, dual_comp_rankOneEnd,
        krylovCovector_zero, LinearMap.sub_comp]; abel]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ k⟩, rfl⟩))
    have hmap : Submodule.map (LinearMap.lcomp K K M)
          (Submodule.span K (Set.range (fun j : Fin k ↦ krylovCovector g M j.1))) ≤
        Submodule.span K (Set.range (fun j : Fin (k + 1) ↦ krylovCovector g M j.1)) := by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Submodule.subset_span
        ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, (krylovCovector_succ g M j.1).symm⟩
    exact hmap ⟨_, ih, rfl⟩

end KrylovCovector

section BMOCriterion

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma krylovCovector_comp_of_mem_ker (g : Module.Dual K V) (M : Module.End K V)
    {x : V} {u : Module.End K V} (hgu : g ∘ₗ u = 0)
    (hcomm : M ∘ₗ u - u ∘ₗ M = rankOneEnd g x) (k : ℕ) :
    krylovCovector g M k ∘ₗ u =
      ∑ j ∈ Finset.range k, krylovCovector g M j x • krylovCovector g M (k - 1 - j) := by
  have hMu : M ∘ₗ u = u ∘ₗ M + rankOneEnd g x := by rw [← hcomm]; abel
  induction k with
  | zero => simp [hgu]
  | succ k ih =>
    rw [krylovCovector_succ, LinearMap.comp_assoc, hMu, LinearMap.comp_add,
      ← LinearMap.comp_assoc, ih, dual_comp_rankOneEnd,
      show (∑ j ∈ Finset.range k, krylovCovector g M j x • krylovCovector g M (k - 1 - j)) ∘ₗ M =
          ∑ j ∈ Finset.range k, krylovCovector g M j x • krylovCovector g M (k - j) by
        ext v; simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hidx : k - 1 - j + 1 = k - j := by have := Finset.mem_range.mp hj; omega
        rw [show krylovCovector g M (k - 1 - j) (M v) = krylovCovector g M (k - j) v by
          rw [← hidx, krylovCovector_succ]; rfl],
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, krylovCovector_zero]

private lemma aeval_comp_eq {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] {f : Module.End K A} {g : Module.End K B} {φ : A →ₗ[K] B}
    (h : φ ∘ₗ f = g ∘ₗ φ) (p : Polynomial K) (a : A) :
    φ (Polynomial.aeval f p a) = Polynomial.aeval g p (φ a) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply]; rw [ih₁, ih₂]
  | monomial k c =>
    have hpow : ∀ m z, φ ((f ^ m) z) = (g ^ m) (φ z) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro z; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          show φ (f ((f ^ m) z)) = g (φ ((f ^ m) z)) from LinearMap.congr_fun h _, ihm]
    simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
      map_smul, hpow]

private lemma exists_krylovCovector_mem_span_of_not_linearIndependent
    (g : Module.Dual K V) (M : Module.End K V) {n : ℕ}
    (hdep : ¬ LinearIndependent K (fun i : Fin n ↦ krylovCovector g M i.1)) :
    ∃ k < n, krylovCovector g M k ∈
      Submodule.span K (Set.range (fun j : Fin k ↦ krylovCovector g M j.1)) := by
  by_contra h; push Not at h
  have hind : ∀ m ≤ n, LinearIndependent K (fun i : Fin m ↦ krylovCovector g M i.1) := fun m hm ↦ by
    induction m with
    | zero => exact linearIndependent_empty_type
    | succ m ih =>
      rw [linearIndependent_finSucc']; refine ⟨ih (Nat.le_of_succ_le hm), ?_⟩
      rw [show Set.range (Fin.init fun i : Fin (m + 1) ↦ krylovCovector g M i.1) =
          Set.range (fun j : Fin m ↦ krylovCovector g M j.1) by
        ext _; simp [Fin.init, Fin.val_castSucc]]
      exact h m (Nat.lt_of_succ_le hm)
  exact hdep (hind n le_rfl)

variable [FiniteDimensional K V]

private lemma exists_ne_zero_comm_range_le {M : Module.End K V} {W : Submodule K V}
    (hW_ne : W ≠ ⊥) (hW_inv : ∀ w ∈ W, M w ∈ W) :
    ∃ u : Module.End K V, u ≠ 0 ∧ (∀ v, u v ∈ W) ∧ M ∘ₗ u = u ∘ₗ M := by
  classical
  let MW : Module.End K W := M.restrict hW_inv
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  have hMW_int : IsIntegral K MW := Algebra.IsIntegral.isIntegral MW
  have hp_pos : 0 < (minpoly K MW).natDegree := minpoly.natDegree_pos hMW_int
  obtain ⟨q, hq_irr, r, hr⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega) (minpoly.ne_zero hMW_int)
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    exact hq_irr.not_isUnit (by rw [hq_eq]; exact (isUnit_iff_ne_zero.mpr fun hc ↦
      hq_irr.ne_zero (by rw [hq_eq, hc, map_zero])).map Polynomial.C)
  have hr_ne : r ≠ 0 := fun hr0 ↦ minpoly.ne_zero hMW_int (by rw [hr, hr0, mul_zero])
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : W, (Polynomial.aeval MW r) w₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd K MW (LinearMap.ext hall)) hr_ne
    have := Polynomial.natDegree_mul hq_irr.ne_zero hr_ne; rw [← hr] at this; omega
  let w₀ : W := (Polynomial.aeval MW r) w₁; let P : Module.End K V := Polynomial.aeval M q
  have hq_w₀ : (Polynomial.aeval MW q) w₀ = 0 := by
    change (Polynomial.aeval MW q * Polynomial.aeval MW r) w₁ = 0
    rw [← map_mul, ← hr, minpoly.aeval, LinearMap.zero_apply]
  have hP_w₀ : P w₀.1 = 0 := by
    change Polynomial.aeval M q (W.subtype w₀) = 0
    rw [← aeval_comp_eq (f := MW) (g := M) (φ := W.subtype) (by ext _; rfl) q w₀, hq_w₀]; rfl
  let S : Submodule K V := LinearMap.range P
  have : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ hw₁ (Subtype.ext
    ((LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop))
      (show P w₀.1 = P 0 by rw [hP_w₀, map_zero])))
  have hPM_comm : P ∘ₗ M = M ∘ₗ P := by
    change Polynomial.aeval M q * M = M * Polynomial.aeval M q
    simpa [map_mul] using congrArg (Polynomial.aeval M) (mul_comm q Polynomial.X)
  have hS_inv : S ≤ S.comap M := fun _ ⟨v, hv⟩ ↦
    ⟨M v, by rw [← hv]; simpa [LinearMap.comp_apply] using LinearMap.congr_fun hPM_comm v⟩
  let Mbar : Module.End K (V ⧸ S) := S.mapQ S M hS_inv
  have hmkQ : S.mkQ ∘ₗ M = Mbar ∘ₗ S.mkQ := by ext _; rfl
  have hMbar_q : Polynomial.aeval Mbar q = 0 := LinearMap.ext fun z ↦ by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S z
    rw [← aeval_comp_eq hmkQ q v, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]; exact ⟨v, rfl⟩
  let Wq : Submodule K V := LinearMap.ker P ⊓ W
  have hWq_inv : ∀ w ∈ Wq, M w ∈ Wq := fun w ⟨hker, hwW⟩ ↦ ⟨by
    change (P ∘ₗ M) w = 0
    rw [LinearMap.congr_fun hPM_comm w, LinearMap.comp_apply, LinearMap.mem_ker.mp hker, map_zero],
    hW_inv w hwW⟩
  let MWq : Module.End K Wq := M.restrict hWq_inv
  have hsubWq : Wq.subtype ∘ₗ MWq = M ∘ₗ Wq.subtype := by ext _; rfl
  have hMWq_q : Polynomial.aeval MWq q = 0 := by
    ext w; change Wq.subtype (Polynomial.aeval MWq q w) = 0
    rw [aeval_comp_eq hsubWq q w]; exact w.2.1
  let I : Ideal (Polynomial K) := Ideal.span {q}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
  let F := Polynomial K ⧸ I; let : Field F := Ideal.Quotient.field I
  let ρQ : F →+* Module.End K (V ⧸ S) := Ideal.Quotient.lift I (Polynomial.aeval Mbar).toRingHom
    fun _ hp ↦ by obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hMbar_q]
  let ρW : F →+* Module.End K Wq := Ideal.Quotient.lift I (Polynomial.aeval MWq).toRingHom
    fun _ hp ↦ by obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hMWq_q]
  let : Module F (V ⧸ S) := Module.compHom (V ⧸ S) ρQ; let : Module F Wq := Module.compHom Wq ρW
  have hactQ : ∀ p v, (Ideal.Quotient.mk I p : F) • S.mkQ v = S.mkQ (Polynomial.aeval M p v) :=
    fun p v ↦ by
      change (ρQ (Ideal.Quotient.mk I p)) (S.mkQ v) = _
      rw [Ideal.Quotient.lift_mk]; exact (aeval_comp_eq hmkQ p v).symm
  have hactW : ∀ p (x : Wq),
      (((Ideal.Quotient.mk I p : F) • x : Wq) : V) = Polynomial.aeval M p x.1 := fun p x ↦ by
    change Wq.subtype ((ρW (Ideal.Quotient.mk I p)) x) = _
    rw [Ideal.Quotient.lift_mk]; exact aeval_comp_eq hsubWq p x
  let bQ := Module.Basis.ofVectorSpace F (V ⧸ S)
  obtain ⟨z0, hz0_ne⟩ := exists_ne (0 : V ⧸ S)
  obtain ⟨i0, hi0⟩ : (bQ.repr z0).support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    exact hz0_ne (bQ.repr.injective (by simp [hemp]))
  let φ : (V ⧸ S) →ₗ[F] F := (Finsupp.lapply i0).comp bQ.repr.toLinearMap
  let wq0 : Wq := ⟨w₀.1, ⟨hP_w₀, w₀.2⟩⟩
  have hact_map : ∀ p v, ((φ (S.mkQ (Polynomial.aeval M p v)) • wq0 : Wq) : V) =
      Polynomial.aeval M p ((φ (S.mkQ v) • wq0 : Wq) : V) := fun p v ↦ by
    rw [← hactQ, map_smul, smul_eq_mul, mul_smul, hactW]
  let u : Module.End K V :=
    { toFun := fun v ↦ ((φ (S.mkQ v) • wq0 : Wq) : V)
      map_add' := fun _ _ ↦ by simp [map_add, add_smul]
      map_smul' := fun c v ↦ by simpa using hact_map (Polynomial.C c) v }
  refine ⟨u, ?_, fun v ↦ (φ (S.mkQ v) • wq0).2.2, by ext v; simpa [u] using (hact_map .X v).symm⟩
  intro hu0; obtain ⟨v0, hv0⟩ := Submodule.mkQ_surjective S z0
  have h0 : (φ (S.mkQ v0) • wq0 : Wq) = 0 := Subtype.ext (LinearMap.congr_fun hu0 v0)
  rw [hv0, smul_eq_zero] at h0
  exact h0.elim (Finsupp.mem_support_iff.mp hi0)
    fun h ↦ hw₁ (Subtype.ext (congrArg (Subtype.val : Wq → V) h))

/-- **Bordemann--Medina--Ouadefel Krylov covector criterion**: over any field `K` and
finite-dimensional `K`-vector space `V` of dimension `n = Module.finrank K V`, `coboundaryForm g M`
is nondegenerate if and only if the first `n` Krylov covectors `g, g ∘ M, ..., g ∘ M ^ (n - 1)` are
linearly independent in `Module.Dual K V`. -/
theorem nondegenerate_coboundaryForm_iff_linearIndependent_krylovCovector
    (g : Module.Dual K V) (M : Module.End K V) :
    (coboundaryForm g M).Nondegenerate ↔
      LinearIndependent K (fun i : Fin (Module.finrank K V) ↦ krylovCovector g M i.1) := by
  classical
  set n := Module.finrank K V; constructor
  · intro hnd; by_contra hdep
    obtain ⟨k, hkn, hkmem⟩ := exists_krylovCovector_mem_span_of_not_linearIndependent g M hdep
    let Φ : V →ₗ[K] (Fin k → K) := LinearMap.pi fun j : Fin k ↦ krylovCovector g M j.1
    let W : Submodule K V := LinearMap.ker Φ
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by
      have := LinearMap.finrank_range_add_finrank_ker Φ
      have := Submodule.finrank_le (LinearMap.range Φ)
      have := Module.finrank_fin_fun (R := K) (n := k)
      have : Module.finrank K (LinearMap.ker Φ) = 0 := by
        simp [show LinearMap.ker Φ = W from rfl, hbot]
      omega
    have hW_span : ∀ w ∈ W, ∀ α ∈ Submodule.span K
        (Set.range (fun j : Fin k ↦ krylovCovector g M j.1)), α w = 0 := fun w hw α hα ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
        (fun _ _ _ ha ↦ by simp [ha]) hα
      rintro _ ⟨j, rfl⟩; exact congrFun (LinearMap.mem_ker.mp hw) j
    have hW_inv : ∀ w ∈ W, M w ∈ W := fun w hw ↦ by
      rw [LinearMap.mem_ker]; ext j; change krylovCovector g M j.1 (M w) = 0
      rw [← LinearMap.comp_apply, ← krylovCovector_succ]
      by_cases hjk : j.1 + 1 < k
      · exact congrFun (LinearMap.mem_ker.mp hw) ⟨j.1 + 1, hjk⟩
      · rw [show j.1 + 1 = k by omega]; exact hW_span w hw _ hkmem
    have hW_ker_g : ∀ w ∈ W, g w = 0 := fun w hw ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp [show g = 0 by simpa using hkmem]
      · exact congrFun (LinearMap.mem_ker.mp hw) ⟨0, Nat.pos_of_ne_zero hk0⟩
    obtain ⟨u, hu_ne, huW, hcomm⟩ := exists_ne_zero_comm_range_le hW_ne hW_inv
    have hmem : (⟨0, u⟩ : Affine K V) ∈ (coboundaryForm g M).orthogonal ⊤ := by
      rw [mem_ker_coboundaryForm_iff]
      exact ⟨by ext v; exact hW_ker_g (u v) (huW v), by rw [hcomm, sub_self, rankOneEnd_zero_right]⟩
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hnd, Submodule.mem_bot] at hmem
    exact hu_ne (congrArg Affine.lin hmem)
  · intro hind
    let B : Module.Basis (Fin n) K (Module.Dual K V) :=
      basisOfLinearIndependentOfCardEqFinrank' _ hind
        (by rw [Fintype.card_fin, Subspace.dual_finrank_eq])
    have hB : ∀ i : Fin n, B i = krylovCovector g M i.1 := fun i ↦ by simp [B]
    have hker_bot : ∀ w : Affine K V, w ∈ (coboundaryForm g M).orthogonal ⊤ → w = 0 := by
      rintro ⟨x, u⟩ hw; obtain ⟨hgu, hcomm⟩ := (mem_ker_coboundaryForm_iff g M x u).mp hw
      have hcomp := krylovCovector_comp_of_mem_ker g M hgu hcomm
      have hbn_u : krylovCovector g M n ∘ₗ u =
          ∑ i : Fin n, B.repr (krylovCovector g M n) i • (krylovCovector g M i.1 ∘ₗ u) := by
        conv_lhs => rw [← B.sum_repr (krylovCovector g M n)]
        ext v; simp [hB]
      have hgx : ∀ m, m < n → krylovCovector g M m x = 0 := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hmn; let r : Fin n := ⟨n - 1 - m, by omega⟩
          let evalR : Module.Dual K V →ₗ[K] K := (Finsupp.lapply r).comp B.repr.toLinearMap
          have hcoord := congrArg evalR hbn_u; rw [hcomp n] at hcoord
          simp only [map_sum, map_smul, smul_eq_mul] at hcoord
          change ∑ j ∈ Finset.range n,
              krylovCovector g M j x * B.repr (krylovCovector g M (n - 1 - j)) r =
            ∑ i : Fin n, B.repr (krylovCovector g M n) i *
              B.repr (krylovCovector g M i.1 ∘ₗ u) r at hcoord
          have hlhs : ∑ j ∈ Finset.range n,
                krylovCovector g M j x * B.repr (krylovCovector g M (n - 1 - j)) r =
              krylovCovector g M m x := by
            rw [Finset.sum_eq_single m (fun j hj hjm ↦ by
              have hjn : j < n := Finset.mem_range.mp hj; let rj : Fin n := ⟨n - 1 - j, by omega⟩
              have hne : rj ≠ r := fun heq ↦ hjm (by
                have := congrArg Fin.val heq; dsimp only [rj, r] at this; omega)
              rw [(hB rj).symm, B.repr_self, Finsupp.single_eq_of_ne' hne, mul_zero])
              (fun hm ↦ (hm (Finset.mem_range.mpr hmn)).elim),
              (hB r).symm, B.repr_self, Finsupp.single_eq_same, mul_one]
          have hrhs : ∑ i : Fin n, B.repr (krylovCovector g M n) i *
                B.repr (krylovCovector g M i.1 ∘ₗ u) r = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              change B.repr (krylovCovector g M n) i * evalR (krylovCovector g M i.1 ∘ₗ u) = 0
              rw [hcomp i.1]; simp only [map_sum, map_smul, smul_eq_mul]
              refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
              have hji : j < i.1 := Finset.mem_range.mp hj
              let rij : Fin n := ⟨i.1 - 1 - j, by omega⟩
              change krylovCovector g M j x * B.repr (krylovCovector g M (i.1 - 1 - j)) r = 0
              rw [(hB rij).symm, B.repr_self]
              by_cases heq : rij = r
              · have hjm : j < m := by
                  have := congrArg Fin.val heq; dsimp only [rij, r] at this; omega
                rw [ih j hjm (by omega), zero_mul]
              · rw [Finsupp.single_eq_of_ne' heq, mul_zero]
          rw [hlhs, hrhs] at hcoord; exact hcoord
      have hdual_zero : ∀ v : V, (∀ i : Fin n, B i v = 0) → v = 0 := fun v hv ↦ by
        apply (Module.evalEquiv K V).injective; ext α; rw [← B.sum_repr α]
        simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, map_sum, map_smul, smul_eq_mul,
          map_zero, LinearMap.zero_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
      refine Affine.ext (hdual_zero x fun i ↦ by rw [hB i]; exact hgx i.1 i.2)
        (LinearMap.ext fun v ↦ hdual_zero (u v) fun i ↦ by
          rw [hB i, ← LinearMap.comp_apply, hcomp i.1]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [hgx j (lt_trans (Finset.mem_range.mp hj) i.2), zero_mul])
    refine ⟨fun w₁ hw₁ ↦ hker_bot w₁ (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w₂ _ ↦ by
        rw [← neg_eq_zero, (isAlt_coboundaryForm g M).neg_eq w₂ w₁]; exact hw₁ w₂),
      fun w₂ hw₂ ↦ hker_bot w₂ (LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w₁ _ ↦ hw₂ w₁)⟩

/-- **Bordemann--Medina--Ouadefel symplectic characterization**: `(LieAlgebra.Affine K V,
coboundaryForm g M)` is a symplectic Lie algebra if and only if the first `Module.finrank K V`
Krylov covectors `krylovCovector g M i` are linearly independent in `Module.Dual K V`. -/
theorem isSymplecticLieAlgebra_coboundaryForm_iff_linearIndependent_krylovCovector
    (g : Module.Dual K V) (M : Module.End K V) :
    LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket K (Affine K V)) (coboundaryForm g M) ↔
      LinearIndependent K (fun i : Fin (Module.finrank K V) ↦ krylovCovector g M i.1) := by
  rw [LinearMap.isSymplecticLieAlgebra_lieBracket_iff,
    nondegenerate_coboundaryForm_iff_linearIndependent_krylovCovector]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨isAlt_coboundaryForm g M, h, isLieTwoCocycle_coboundaryForm g M⟩⟩

end BMOCriterion

/-! ### 5. Nontrivial Positive and Negative Witnesses on `Fin 2 → K` -/

section Witnesses

variable (K : Type*) [CommRing K]

/-- Standard coordinate covector `v ↦ v 0` on `Fin 2 → K`. -/
def stdCyclicCovector : Module.Dual K (Fin 2 → K) := LinearMap.proj (0 : Fin 2)

/-- Definitional unfolding of `LieAlgebra.Affine.stdCyclicCovector`. -/
theorem stdCyclicCovector_def : stdCyclicCovector K = LinearMap.proj (0 : Fin 2) := rfl

@[simp, grind =] theorem stdCyclicCovector_apply (v : Fin 2 → K) :
    stdCyclicCovector K v = v 0 := rfl

/-- Standard cyclic nilpotent Jordan shift `![v 0, v 1] ↦ ![v 1, 0]` on `Fin 2 → K`. -/
def stdShiftEnd : Module.End K (Fin 2 → K) where
  toFun v := ![v 1, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `LieAlgebra.Affine.stdShiftEnd`. -/
theorem stdShiftEnd_def (v : Fin 2 → K) : stdShiftEnd K v = ![v 1, 0] := rfl

@[simp, grind =] theorem stdShiftEnd_apply_zero (v : Fin 2 → K) : (stdShiftEnd K v) 0 = v 1 := rfl

@[simp, grind =] theorem stdShiftEnd_apply_one (v : Fin 2 → K) : (stdShiftEnd K v) 1 = 0 := rfl

/-- The first two Krylov covectors of `(stdCyclicCovector K, stdShiftEnd K)` on `Fin 2 → K` are
linearly independent over any commutative ring `K`. -/
theorem linearIndependent_krylovCovector_stdCyclicCovector_stdShiftEnd :
    LinearIndependent K
      (fun i : Fin 2 ↦ krylovCovector (stdCyclicCovector K) (stdShiftEnd K) i.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc0 : c 0 = 0 := by
    simpa [Fin.sum_univ_two, krylovCovector_apply] using LinearMap.congr_fun hc ![1, 0]
  have hc1 : c 1 = 0 := by
    simpa [Fin.sum_univ_two, krylovCovector_apply] using LinearMap.congr_fun hc ![0, 1]
  fin_cases i <;> assumption

end Witnesses

section FieldWitnesses

/-- Positive witness: over any field `K`, `coboundaryForm (stdCyclicCovector K) (stdShiftEnd K)`
defines a symplectic Lie algebra structure on `LieAlgebra.Affine K (Fin 2 → K)`. -/
theorem isSymplecticLieAlgebra_stdCyclicCovector_stdShiftEnd (K : Type*) [Field K] :
    LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket K (Affine K (Fin 2 → K)))
      (coboundaryForm (stdCyclicCovector K) (stdShiftEnd K)) := by
  rw [isSymplecticLieAlgebra_coboundaryForm_iff_linearIndependent_krylovCovector]
  let e : Fin (Module.finrank K (Fin 2 → K)) ≃ Fin 2 := finCongr (Module.finrank_fin_fun K)
  exact (linearIndependent_krylovCovector_stdCyclicCovector_stdShiftEnd K).comp e e.injective

/-- Negative witness: over any field `K`, `coboundaryForm (stdCyclicCovector K) 0` on
`LieAlgebra.Affine K (Fin 2 → K)` is degenerate. -/
theorem not_nondegenerate_coboundaryForm_zero_end (K : Type*) [Field K] :
    ¬ (coboundaryForm (stdCyclicCovector K) (0 : Module.End K (Fin 2 → K))).Nondegenerate := by
  rw [nondegenerate_coboundaryForm_iff_linearIndependent_krylovCovector]; intro hind
  have hfin : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  apply hind.ne_zero ⟨1, by omega⟩; ext v; simp

end FieldWitnesses

end Affine
end LieAlgebra
