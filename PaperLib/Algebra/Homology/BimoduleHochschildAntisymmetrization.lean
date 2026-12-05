module
public import PaperLib.RingTheory.RotaBaxter.Basic
public import PaperLib.RingTheory.RotaBaxter.BimoduleHochschild
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Tuple.Basic
/-!
# Commutator Lie Structures and Chevalley–Eilenberg Antisymmetrization

Commutator Lie algebra `NonUnitalRing.CommutatorLie A` and commutator Lie module
`RotaBaxter.Bimodule.CommutatorLieMod`, together with the total antisymmetrization cochain morphism
from the non-unital bimodule Hochschild cochain complex
(`PaperLib.RingTheory.RotaBaxter.BimoduleHochschild`) to the Chevalley–Eilenberg cochain
complex of `CommutatorLie A` with coefficients in `B.CommutatorLieMod`.

## Main declarations
- `NonUnitalRing.CommutatorLie`, `NonUnitalAlgHom.toCommutatorLieHom`,
  `RotaBaxter.Bimodule.CommutatorLieMod`: commutator Lie algebra/module constructions for a
  non-unital associative algebra $A$ and an associative bimodule `B : RotaBaxter.Bimodule R A M`.
- `RotaBaxter.Bimodule.hochschildToCE`, `RotaBaxter.Bimodule.d_hochschildToCE`,
  `RotaBaxter.Bimodule.hochschildToCEComplex`, `RotaBaxter.Bimodule.hochschildCocyclesToCE`,
  `RotaBaxter.Bimodule.hochschildToCECohomology`: total antisymmetrization as a cochain complex
  morphism and induced map $H^n(A, M) \to_R H^n_{\mathrm{CE}}(A_{\mathrm{Lie}}, M_{\mathrm{Lie}})$.
- `RotaBaxter.Bimodule.mulCochain`, `RotaBaxter.Bimodule.mulCochain_mem_hochschildCocycles`,
  `RotaBaxter.Bimodule.hochschildToCE_mulCochain_matrix_ne_zero`: multiplication $2$-cocycle and
  nonzero $2 \times 2$ matrix witnesses.

## References
- G. Hochschild, *On the cohomology groups of an associative algebra*, Ann. of Math. 46 (1945).
- H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. IX, XIII.
- J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §§1.1, 1.5, 10.1.
-/
public section
open CategoryTheory
universe u v w
namespace RotaBaxter.Bimodule
private theorem mem_hochschildCoboundaries_zero_iff'
    {R : Type u} {A : Type v} {M : Type w} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
    {B : Bimodule R A M} {ψ : (Fin 0 → A) →ₘₗ[R] M} :
    ψ ∈ B.hochschildCoboundaries 0 ↔ ψ = 0 := by
  rw [hochschildCoboundaries_zero]; exact Submodule.mem_bot R
end RotaBaxter.Bimodule
namespace NonUnitalRing
/-- Type wrapper endowing a non-unital associative ring $A$ with $[x, y] = x y - y x$. -/
structure CommutatorLie (A : Type v) where
  /-- Wrap an element of $A$ in `NonUnitalRing.CommutatorLie A`. -/
  ofAssoc ::
  /-- Underlying element of the associative ring $A$. -/
  toAssoc : A
namespace CommutatorLie
/-- Extensionality for `CommutatorLie A` via the underlying element of `A`. -/
@[ext] theorem ext {A : Type v} {x y : CommutatorLie A} (h : x.toAssoc = y.toAssoc) : x = y := by
  cases x; cases y; congr

@[simp] lemma toAssoc_ofAssoc {A : Type v} (a : A) : (ofAssoc a).toAssoc = a := rfl

@[simp] lemma ofAssoc_toAssoc {A : Type v} (x : CommutatorLie A) : ofAssoc x.toAssoc = x := rfl
variable {R : Type u} {A : Type v} [NonUnitalRing A] (x y : CommutatorLie A)
/-- Componentwise additive commutative group structure on `CommutatorLie A` inherited from `A`.
-/
instance instAddCommGroup : AddCommGroup (CommutatorLie A) where
  zero := ⟨0⟩; add x y := ⟨x.toAssoc + y.toAssoc⟩; neg x := ⟨-x.toAssoc⟩
  sub x y := ⟨x.toAssoc - y.toAssoc⟩; nsmul n x := ⟨n • x.toAssoc⟩; zsmul n x := ⟨n • x.toAssoc⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); neg_add_cancel _ := ext (neg_add_cancel _)
  nsmul_zero _ := ext (zero_smul ℕ _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

@[simp, grind =] lemma toAssoc_zero : (0 : CommutatorLie A).toAssoc = 0 := rfl

@[simp, grind =] lemma toAssoc_add : (x + y).toAssoc = x.toAssoc + y.toAssoc := rfl

@[simp, grind =] lemma toAssoc_neg : (-x).toAssoc = -x.toAssoc := rfl

@[simp, grind =] lemma toAssoc_sub : (x - y).toAssoc = x.toAssoc - y.toAssoc := rfl

@[simp, grind =] lemma toAssoc_zsmul (n : ℤ) : (n • x).toAssoc = n • x.toAssoc := rfl

/-- Scalar `R`-module structure on `CommutatorLie A` inherited from `A`. -/
instance instModule [Semiring R] [Module R A] : Module R (CommutatorLie A) where
  smul c x := ⟨c • x.toAssoc⟩; one_smul _ := ext (one_smul _ _); smul_zero _ := ext (smul_zero _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); zero_smul _ := ext (zero_smul _ _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)

@[simp, grind =] lemma toAssoc_smul [Semiring R] [Module R A] (c : R) :
    (c • x).toAssoc = c • x.toAssoc := rfl

/-- Commutator `LieRing` structure `[x, y] = x * y - y * x` on `CommutatorLie A`. -/
instance instLieRing : LieRing (CommutatorLie A) where
  bracket x y := ⟨x.toAssoc * y.toAssoc - y.toAssoc * x.toAssoc⟩
  add_lie _ _ _ := ext <| by simp only [toAssoc_add, add_mul, mul_add]; abel
  lie_add _ _ _ := ext <| by simp only [toAssoc_add, add_mul, mul_add]; abel
  lie_self _ := ext <| sub_self _
  leibniz_lie _ _ _ := ext <| by simp only [toAssoc_add, mul_sub, sub_mul, mul_assoc]; abel

@[simp, grind =] lemma toAssoc_bracket :
    ⁅x, y⁆.toAssoc = x.toAssoc * y.toAssoc - y.toAssoc * x.toAssoc := rfl

/-- Commutator `LieAlgebra R` structure on `CommutatorLie A`. -/
instance instLieAlgebra [CommRing R] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    LieAlgebra R (CommutatorLie A) where
  lie_smul _ _ _ := ext <| by simp [mul_smul_comm, smul_mul_assoc, smul_sub]
end CommutatorLie
end NonUnitalRing
namespace NonUnitalAlgHom
open NonUnitalRing
variable {R : Type u} {A A' A'' : Type*} [CommRing R]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalRing A'] [Module R A'] [IsScalarTower R A' A'] [SMulCommClass R A' A']
  [NonUnitalRing A''] [Module R A''] [IsScalarTower R A'' A''] [SMulCommClass R A'' A'']
/-- Induced Lie algebra homomorphism on commutator Lie algebras. -/
def toCommutatorLieHom (f : A →ₙₐ[R] A') : CommutatorLie A →ₗ⁅R⁆ CommutatorLie A' where
  toFun x := .ofAssoc (f x.toAssoc); map_add' _ _ := CommutatorLie.ext (by simp)
  map_smul' _ _ := CommutatorLie.ext (by simp)
  map_lie' := CommutatorLie.ext (by simp [map_sub, map_mul])

lemma toCommutatorLieHom_def (f : A →ₙₐ[R] A') (x : CommutatorLie A) :
    f.toCommutatorLieHom x = .ofAssoc (f x.toAssoc) := by rfl

@[simp, grind =] lemma toAssoc_toCommutatorLieHom_apply (f : A →ₙₐ[R] A') (x : CommutatorLie A) :
    (f.toCommutatorLieHom x).toAssoc = f x.toAssoc := by rfl

@[simp, grind =] lemma toCommutatorLieHom_ofAssoc (f : A →ₙₐ[R] A') (a : A) :
    f.toCommutatorLieHom (.ofAssoc a) = .ofAssoc (f a) := by rfl

/-- Functorial identity law for `toCommutatorLieHom`. -/
@[simp, grind =] theorem toCommutatorLieHom_id :
    (NonUnitalAlgHom.id R A).toCommutatorLieHom = LieHom.id := by ext x; simp

/-- Functorial composition law for `toCommutatorLieHom`. -/
@[simp, grind =] theorem toCommutatorLieHom_comp (g : A' →ₙₐ[R] A'') (f : A →ₙₐ[R] A') :
    (g.comp f).toCommutatorLieHom = g.toCommutatorLieHom.comp f.toCommutatorLieHom := by
  ext x; simp
end NonUnitalAlgHom
namespace RotaBaxter.Bimodule
open NonUnitalRing
section CommutatorLieMod
variable {R : Type u} {A : Type v} {M : Type w} [CommRing R] [NonUnitalRing A] [Module R A]
  [AddCommGroup M] [Module R M]
/-- Type wrapper endowing an $A$-bimodule $B$ with $[a, m] = a \cdot_M m - m \cdot_M a$. -/
structure CommutatorLieMod (_B : Bimodule R A M) where
  /-- Wrap an element of $M$ in `B.CommutatorLieMod`. -/
  ofMod ::
  /-- Underlying element of $M$. -/
  toMod : M
namespace CommutatorLieMod
variable {B : Bimodule R A M} (x y : B.CommutatorLieMod)
/-- Extensionality for `B.CommutatorLieMod` via the underlying element of `M`. -/
@[ext] theorem ext {x y : B.CommutatorLieMod} (h : x.toMod = y.toMod) : x = y := by
  cases x; cases y; congr

@[simp] lemma toMod_ofMod (m : M) : (ofMod (_B := B) m).toMod = m := rfl

@[simp] lemma ofMod_toMod : ofMod x.toMod = x := rfl

/-- Componentwise additive commutative group structure on `B.CommutatorLieMod`. -/
instance instAddCommGroup (B : Bimodule R A M) : AddCommGroup B.CommutatorLieMod where
  zero := ⟨0⟩; add x y := ⟨x.toMod + y.toMod⟩; neg x := ⟨-x.toMod⟩
  sub x y := ⟨x.toMod - y.toMod⟩; nsmul n x := ⟨n • x.toMod⟩; zsmul n x := ⟨n • x.toMod⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); neg_add_cancel _ := ext (neg_add_cancel _)
  nsmul_zero _ := ext (zero_smul ℕ _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

@[simp, grind =] lemma toMod_zero : (0 : B.CommutatorLieMod).toMod = 0 := rfl

@[simp, grind =] lemma toMod_add : (x + y).toMod = x.toMod + y.toMod := rfl

@[simp, grind =] lemma toMod_neg : (-x).toMod = -x.toMod := rfl

@[simp, grind =] lemma toMod_sub : (x - y).toMod = x.toMod - y.toMod := rfl

@[simp, grind =] lemma toMod_zsmul (n : ℤ) : (n • x).toMod = n • x.toMod := rfl

/-- Scalar `R`-module structure on `B.CommutatorLieMod` inherited from `M`. -/
instance instModule (B : Bimodule R A M) : Module R B.CommutatorLieMod where
  smul c x := ⟨c • x.toMod⟩; one_smul _ := ext (one_smul R _); zero_smul _ := ext (zero_smul R _)
  mul_smul _ _ _ := ext (mul_smul _ _ _); smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)

@[simp, grind =] lemma toMod_smul (c : R) : (c • x).toMod = c • x.toMod := rfl

/-- Commutator `LieRingModule` action `[a, m] = a ⬝ m - m ⬝ a` over `CommutatorLie A`. -/
instance instLieRingModule (B : Bimodule R A M) :
    LieRingModule (CommutatorLie A) B.CommutatorLieMod where
  bracket a m := ⟨B.lsmul a.toAssoc m.toMod - B.rsmul m.toMod a.toAssoc⟩
  add_lie _ _ _ := ext <| by
    simp only [toMod_add, CommutatorLie.toAssoc_add, map_add, LinearMap.add_apply]; abel
  lie_add _ _ _ := ext <| by simp only [toMod_add, map_add, LinearMap.add_apply]; abel
  leibniz_lie _ _ _ := ext <| by
    simp only [toMod_add, CommutatorLie.toAssoc_bracket, map_sub, LinearMap.sub_apply,
      B.lsmul_mul, B.rsmul_mul, B.rsmul_lsmul]; abel

@[simp, grind =] lemma toMod_bracket (a : CommutatorLie A) :
    ⁅a, x⁆.toMod = B.lsmul a.toAssoc x.toMod - B.rsmul x.toMod a.toAssoc := rfl

/-- Commutator `LieModule R` structure on `B.CommutatorLieMod` over `CommutatorLie A`. -/
instance instLieModule [IsScalarTower R A A] [SMulCommClass R A A] (B : Bimodule R A M) :
    LieModule R (CommutatorLie A) B.CommutatorLieMod where
  smul_lie _ _ _ := ext <| by simp [smul_sub]
  lie_smul _ _ _ := ext <| by simp [smul_sub]
end CommutatorLieMod
private def toAssocLM : CommutatorLie A →ₗ[R] A :=
  { toFun := CommutatorLie.toAssoc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def ofModLM (B : Bimodule R A M) : M →ₗ[R] B.CommutatorLieMod :=
  { toFun := .ofMod, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma CommutatorLieMod.toMod_sum {B : Bimodule R A M} {ι : Type*} (s : Finset ι)
    (g : ι → B.CommutatorLieMod) : (∑ i ∈ s, g i).toMod = ∑ i ∈ s, (g i).toMod :=
  map_sum ({ toFun := CommutatorLieMod.toMod, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    B.CommutatorLieMod →+ M) g s

/-- Total antisymmetrization of Hochschild $n$-cochains into alternating $n$-cochains. -/
def hochschildToCE (B : Bimodule R A M) (n : ℕ) :
    ((Fin n → A) →ₘₗ[R] M) →ₗ[R] (CommutatorLie A [⋀^Fin n]→ₗ[R] B.CommutatorLieMod) where
  toFun f := (ofModLM B).compAlternatingMap
    (MultilinearMap.alternatization (f.compLinearMap fun _ ↦ toAssocLM))
  map_add' _ _ := by ext v; simp [ofModLM, toAssocLM, MultilinearMap.alternatization_apply]
  map_smul' _ _ := by
    ext v; simp only [ofModLM, toAssocLM, LinearMap.compAlternatingMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.compLinearMap_apply, smul_apply, CommutatorLieMod.toMod_ofMod,
      CommutatorLieMod.toMod_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

@[simp, grind =] theorem hochschildToCE_apply (B : Bimodule R A M) (n : ℕ)
    (f : (Fin n → A) →ₘₗ[R] M) (v : Fin n → CommutatorLie A) : B.hochschildToCE n f v =
      .ofMod (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • f (fun i ↦ (v (σ i)).toAssoc)) := by
  ext; simp [hochschildToCE, ofModLM, toAssocLM, MultilinearMap.alternatization_apply,
    Units.smul_def]

@[grind =] theorem toMod_hochschildToCE_apply (B : Bimodule R A M) (n : ℕ)
    (f : (Fin n → A) →ₘₗ[R] M) (v : Fin n → CommutatorLie A) : (B.hochschildToCE n f v).toMod =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • f (fun i ↦ (v (σ i)).toAssoc) := by simp
end CommutatorLieMod
section AntisymmetrizationDifferential
open Equiv TauCeti.LieModule
variable {R : Type u} {A : Type v} {M : Type w} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
private def insPerm {N : ℕ} (q : Fin (N + 1)) (τ : Perm (Fin N)) : Perm (Fin (N + 1)) :=
  (q.cycleRange)⁻¹ * Perm.decomposeFin.symm (0, τ)

private lemma insPerm_zero {N : ℕ} (q : Fin (N + 1)) (τ : Perm (Fin N)) : insPerm q τ 0 = q := by
  simp [insPerm, Perm.inv_def, Fin.cycleRange_symm_zero]

private lemma insPerm_succ {N : ℕ} (q : Fin (N + 1)) (τ : Perm (Fin N)) (j : Fin N) :
    insPerm q τ j.succ = q.succAbove (τ j) := by
  simp [insPerm, Perm.inv_def, Fin.cycleRange_symm_succ]

private lemma sign_insPerm {N : ℕ} (q : Fin (N + 1)) (τ : Perm (Fin N)) :
    Perm.sign (insPerm q τ) = (-1) ^ (q : ℕ) * Perm.sign τ := by
  simp [insPerm, Fin.sign_cycleRange]

private def insPermEquiv {N : ℕ} : Fin (N + 1) × Perm (Fin N) ≃ Perm (Fin (N + 1)) where
  toFun p := insPerm p.1 p.2; invFun σ := (σ 0, (Perm.decomposeFin ((σ 0).cycleRange * σ)).2)
  left_inv := fun ⟨q, τ⟩ ↦ by
    have h0 := insPerm_zero q τ; ext1; · exact h0
    · dsimp only; rw [h0, show q.cycleRange * insPerm q τ = Perm.decomposeFin.symm (0, τ) by
        simp [insPerm, ← mul_assoc], apply_symm_apply]
  right_inv σ := by
    set ρ := (σ 0).cycleRange * σ; have hfst : (Perm.decomposeFin ρ).1 = 0 := by
      have h := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin ρ).1 (Perm.decomposeFin ρ).2
      rw [Prod.mk.eta, symm_apply_apply] at h; simpa [ρ, Fin.cycleRange_self] using h.symm
    simp [insPerm, show Perm.decomposeFin.symm (0, (Perm.decomposeFin ρ).2) = ρ by
      rw [← hfst, Prod.mk.eta, symm_apply_apply], ρ, ← mul_assoc]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma outer_sum_aux (B : Bimodule R A M) (g : A →ₗ[R] M →ₗ[R] M) {m : ℕ}
    (f : (Fin (m + 1) → A) →ₘₗ[R] M) (v : Fin (m + 2) → CommutatorLie A) :
    (∑ σ : Perm (Fin (m + 2)),
      Perm.sign σ • g (v (σ 0)).toAssoc (f (Fin.tail fun i ↦ (v (σ i)).toAssoc))) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        g (v i).toAssoc (B.hochschildToCE (m + 1) f (i.removeNth v)).toMod := by
  rw [← Fintype.sum_equiv insPermEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [toMod_hochschildToCE_apply, map_sum, Finset.smul_sum, Units.smul_def, map_zsmul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_; dsimp only [insPermEquiv, coe_fn_mk]
  rw [insPerm_zero, sign_insPerm, show (Fin.tail fun r ↦ (v (insPerm i τ r)).toAssoc) =
    fun j ↦ ((i.removeNth v) (τ j)).toAssoc by ext j; simp [Fin.tail, insPerm_succ,
      Fin.removeNth_apply], Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    mul_smul]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma outer_right_sum_eq (B : Bimodule R A M) {m : ℕ}
    (f : (Fin (m + 1) → A) →ₘₗ[R] M) (v : Fin (m + 2) → CommutatorLie A) :
    (-1 : ℤ) ^ (m + 2) • (∑ σ : Perm (Fin (m + 2)), Perm.sign σ •
      B.rsmul (f (Fin.init fun i ↦ (v (σ i)).toAssoc)) (v (σ (Fin.last (m + 1)))).toAssoc) =
      -∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        B.rsmul (B.hochschildToCE (m + 1) f (i.removeNth v)).toMod (v i).toAssoc := by
  let u (i : Fin (m + 2)) : A := (v i).toAssoc
  have hrot : (∑ σ : Perm (Fin (m + 2)), Perm.sign σ •
      B.rsmul (f (Fin.init (u ∘ σ))) (u (σ (Fin.last (m + 1))))) = (-1 : ℤ) ^ (m + 1) •
      ∑ σ : Perm (Fin (m + 2)), Perm.sign σ • B.rsmul.flip (u (σ 0)) (f (Fin.tail (u ∘ σ))) := by
    rw [← Fintype.sum_equiv (Equiv.mulRight (finRotate (m + 2))) _ _ (fun _ ↦ rfl),
      Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [Equiv.coe_mulRight, LinearMap.flip_apply]
    have hi : Fin.init (u ∘ (σ * finRotate (m + 2))) = Fin.tail (u ∘ σ) := by
      ext j; have hj : finRotate (m + 2) j.castSucc = j.succ := by
        ext; rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]; rfl
      simp [Fin.init, Fin.tail, hj]
    rw [show (σ * finRotate (m + 2)) (Fin.last (m + 1)) = σ 0 by simp, hi, Units.smul_def,
      map_mul, _root_.sign_finRotate, show m + 2 - 1 = m + 1 by omega, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_comm, mul_smul,
      ← Units.smul_def]
  change (-1 : ℤ) ^ (m + 2) • (∑ σ, Perm.sign σ • B.rsmul (f (Fin.init (u ∘ σ)))
    (u (σ (Fin.last (m + 1))))) = _
  rw [hrot, smul_smul, show (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (m + 1) = -1 by
    rw [← pow_add, show m + 2 + (m + 1) = 2 * m + 3 by omega, pow_add, pow_mul]; norm_num,
    neg_one_smul]; exact congrArg (-·) (B.outer_sum_aux B.rsmul.flip f v)

private def shiftPairPerm {m : ℕ} (k : Fin (m + 1)) : Perm (Fin (m + 2)) :=
  (insPerm k.castSucc (insPerm k 1))⁻¹

private lemma sign_shiftPairPerm {m : ℕ} (k : Fin (m + 1)) : Perm.sign (shiftPairPerm k) = 1 := by
  ext; simp only [shiftPairPerm, Perm.sign_inv, sign_insPerm, Perm.sign_one, mul_one,
    Fin.val_castSucc, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma contractNth_comp_shiftPairPerm {m : ℕ} (k : Fin (m + 1)) (b : Fin (m + 2) → A) :
    Fin.contractNth k.castSucc (· * ·) (b ∘ shiftPairPerm k) =
      (Fin.contractNth 0 (· * ·) b) ∘ k.cycleRange := by
  set ρ := insPerm k.castSucc (insPerm k 1)
  suffices ∀ r : Fin (m + 1), Fin.contractNth k.castSucc (· * ·) (b ∘ ρ.symm)
      (k.cycleRange.symm r) = Fin.contractNth 0 (· * ·) b r by
    ext j; simpa [show ⇑(shiftPairPerm k) = ⇑ρ.symm from rfl] using this (k.cycleRange j)
  intro r; cases r using Fin.cases with
  | zero =>
    have h0 : ρ.symm k.castSucc = 0 := ρ.symm_apply_eq.2 (insPerm_zero _ _).symm
    have h1 : ρ.symm k.succ = 1 := ρ.symm_apply_eq.2 <| by
      rw [← Fin.succ_zero_eq_one]; exact ((insPerm_succ k.castSucc (insPerm k 1) 0).trans <| by
        rw [insPerm_zero, Fin.succAbove_of_le_castSucc _ _ le_rfl]).symm
    rw [Fin.cycleRange_symm_zero, Fin.contractNth_apply_of_eq _ _ _ _ rfl,
      Fin.contractNth_apply_of_eq _ _ _ _ rfl]; simp [h0, h1]
  | succ l =>
    rw [Fin.cycleRange_symm_succ, Fin.contractNth_apply_of_gt 0 _ _ _ (Fin.succ_pos l),
      Fin.contractNth_apply_of_ne _ _ _ _ (Fin.val_ne_of_ne (Fin.succAbove_ne k l).symm),
      Function.comp_apply]; congr 1; rw [ρ.symm_apply_eq]; simp [ρ, insPerm_succ]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma map_cons_comp_cycleRange_sub {m : ℕ} (f : (Fin (m + 1) → A) →ₘₗ[R] M)
    (k : Fin (m + 1)) (x y : A) (t : Fin m → A) :
    f (Fin.cons x t ∘ k.cycleRange) - f (Fin.cons y t ∘ k.cycleRange) =
      f (Fin.cons (x - y) t ∘ k.cycleRange) := by
  have hupd (z : A) : Fin.cons z t ∘ k.cycleRange =
      Function.update (Fin.cons 0 t ∘ k.cycleRange) k z := by
    ext j; obtain rfl | hjk := eq_or_ne j k
    · rw [Function.comp_apply, Fin.cycleRange_self, Fin.cons_zero, Function.update_self]
    · obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero fun h ↦
        hjk (k.cycleRange.injective (h.trans (Fin.cycleRange_self k).symm))
      rw [Function.update_of_ne hjk, Function.comp_apply, Function.comp_apply, hr]; rfl
  rw [hupd x, hupd y, hupd (x - y), ← f.map_update_sub]

private lemma sum_perm_lt_swap {m : ℕ} {G : Type*} [AddCommGroup G] (H : Perm (Fin (m + 2)) → G) :
    ∑ σ : Perm (Fin (m + 2)), H σ = ∑ σ ∈ Finset.univ.filter
      (fun σ : Perm (Fin (m + 2)) ↦ σ 0 < σ 1), (H σ + H (σ * swap 0 1)) := by
  set S := Finset.univ.filter (fun σ : Perm (Fin (m + 2)) ↦ σ 0 < σ 1)
  rw [← Finset.sum_add_sum_compl S, Finset.sum_add_distrib]; congr 1
  refine (Finset.sum_bij (fun σ _ ↦ σ * swap 0 1) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h)
    ?_ (fun _ _ ↦ rfl)).symm
  · intro σ hσ; simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Perm.mul_apply, swap_apply_left, swap_apply_right, not_lt] at hσ ⊢; exact hσ.le
  · intro σ' hσ'; simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_lt] at hσ'; refine ⟨σ' * swap 0 1, ?_, by simp [mul_assoc]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply, swap_apply_left,
      swap_apply_right]; exact lt_of_le_of_ne hσ' (σ'.injective.ne (by simp)).symm

private lemma sum_filter_lt_eq_sum_Ici {m : ℕ} {G : Type*} [AddCommGroup G]
    (F : Perm (Fin (m + 2)) → G) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (m + 2)) ↦ σ 0 < σ 1), F σ =
      ∑ i : Fin (m + 1), ∑ j ≥ i, ∑ τ : Perm (Fin m), F (insPerm i.castSucc (insPerm j τ)) := by
  let P (p : Fin (m + 2)) (q : Fin (m + 1)) (τ : Perm (Fin m)) := F (insPerm p (insPerm q τ))
  let e := ((Equiv.refl (Fin (m + 2))).prodCongr insPermEquiv).trans insPermEquiv
  rw [Finset.sum_filter, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, show ∀ (p : Fin (m + 2)) (q : Fin (m + 1)) (τ : Perm (Fin m)),
      e (p, (q, τ)) = insPerm p (insPerm q τ) from fun _ _ _ ↦ rfl,
    show ∀ (p : Fin (m + 2)) (q : Fin (m + 1)) (τ : Perm (Fin m)),
      (insPerm p (insPerm q τ) 0 < insPerm p (insPerm q τ) 1) ↔ p < p.succAbove q from
        fun _ _ _ ↦ by rw [insPerm_zero, ← Fin.succ_zero_eq_one, insPerm_succ, insPerm_zero]]
  change (∑ p : Fin (m + 2), ∑ q : Fin (m + 1), ∑ τ : Perm (Fin m),
    if p < p.succAbove q then P p q τ else 0) = _
  rw [Fin.sum_univ_castSucc, show (∑ q : Fin (m + 1), ∑ τ : Perm (Fin m),
      if Fin.last (m + 1) < (Fin.last (m + 1)).succAbove q then P (Fin.last (m + 1)) q τ else 0) =
      0 from Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [not_lt_of_ge (Fin.le_last _)], add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc (q : Fin (m + 1)) : i.castSucc < i.castSucc.succAbove q ↔ i ≤ q := by
    rcases lt_or_ge q i with hqi | hiq
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hqi)]
      exact ⟨fun h ↦ absurd (Fin.castSucc_lt_castSucc_iff.1 h) hqi.asymm,
        fun h ↦ absurd h hqi.not_ge⟩
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hiq)]
      exact ⟨fun _ ↦ hiq,
        fun _ ↦ (Fin.castSucc_le_castSucc_iff.2 hiq).trans_lt q.castSucc_lt_succ⟩
  simp_rw [show ∀ q : Fin (m + 1), (∑ τ : Perm (Fin m),
      if i.castSucc < i.castSucc.succAbove q then P i.castSucc q τ else 0) =
      if q ≥ i then ∑ τ : Perm (Fin m), P i.castSucc q τ else 0 from
        fun q ↦ by by_cases h : i ≤ q <;> simp [ge_iff_le, h, hc],
    ← Finset.sum_filter, show Finset.univ.filter (fun q : Fin (m + 1) ↦ q ≥ i) = Finset.Ici i by
      ext x; simp]; rfl

private def cycleInsEquiv (m : ℕ) : Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) :=
  ((Equiv.refl _).prodCongr (Equiv.inv _)).trans insPermEquiv |>.trans (Equiv.inv _)

private lemma cycleInsEquiv_apply {m : ℕ} (k : Fin (m + 1)) (τ : Perm (Fin m)) :
    cycleInsEquiv m (k, τ) = insPerm 0 τ * k.cycleRange := by
  have h : insPerm 0 τ * k.cycleRange * insPerm k τ⁻¹ = 1 := by
    ext r; cases r using Fin.cases with
    | zero => simp [insPerm_zero, Fin.cycleRange_self]
    | succ l => simp [insPerm_succ, Fin.cycleRange_succAbove]
  exact (eq_inv_of_mul_eq_one_left h).symm

private lemma sign_cycleInsEquiv {m : ℕ} (k : Fin (m + 1)) (τ : Perm (Fin m)) :
    Perm.sign (cycleInsEquiv m (k, τ)) = (-1) ^ (k : ℕ) * Perm.sign τ := by
  rw [cycleInsEquiv_apply, map_mul, sign_insPerm, Fin.val_zero, pow_zero, one_mul,
    Fin.sign_cycleRange, mul_comm]

private lemma contractNth_zero_eq {m : ℕ} (g : Fin (m + 2) → A) :
    Fin.contractNth 0 (· * ·) g = Fin.cons (g 0 * g 1) (fun l ↦ g l.succ.succ) := by
  ext r; cases r using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.cons_zero, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
  | succ l => rw [Fin.contractNth_apply_of_gt _ _ _ _ (Fin.succ_pos l), Fin.cons_succ]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private lemma inner_sum_eq (B : Bimodule R A M) {m : ℕ}
    (f : (Fin (m + 1) → A) →ₘₗ[R] M) (v : Fin (m + 2) → CommutatorLie A) :
    (∑ k : Fin (m + 1), (-1 : ℤ) ^ ((k : ℕ) + 1) • ∑ σ : Perm (Fin (m + 2)), Perm.sign σ •
      f (Fin.contractNth k.castSucc (· * ·) (fun r ↦ (v (σ r)).toAssoc))) =
      ∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
        (B.hochschildToCE (m + 1) f (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆
          (j.removeNth (i.castSucc.removeNth v)))).toMod := by
  set u : Fin (m + 2) → A := fun r ↦ (v r).toAssoc
  let rem (i j : Fin (m + 1)) (τ : Perm (Fin m)) : Fin m → A :=
    fun l ↦ u (i.castSucc.succAbove (j.succAbove (τ l)))
  have hshift (k : Fin (m + 1)) : (∑ σ : Perm (Fin (m + 2)), Perm.sign σ •
      f (Fin.contractNth k.castSucc (· * ·) (fun r ↦ u (σ r)))) =
      ∑ i : Fin (m + 1), ∑ j ≥ i, ∑ τ : Perm (Fin m), ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) *
        Perm.sign τ) • f ((Fin.cons (u i.castSucc * u j.succ - u j.succ * u i.castSucc)
          (rem i j τ)) ∘ k.cycleRange) := by
    rw [← Fintype.sum_equiv (Equiv.mulRight (shiftPairPerm k)) _ _ (fun _ ↦ rfl)]
    simp_rw [show ∀ σ : Perm (Fin (m + 2)), Perm.sign (Equiv.mulRight (shiftPairPerm k) σ) •
        f (Fin.contractNth k.castSucc (· * ·)
          (fun r ↦ u (Equiv.mulRight (shiftPairPerm k) σ r))) =
        Perm.sign σ • f ((Fin.contractNth 0 (· * ·) (u ∘ σ)) ∘ k.cycleRange) from fun σ ↦ by
      dsimp only [Equiv.coe_mulRight]; rw [map_mul, sign_shiftPairPerm, mul_one,
        show (fun r ↦ u ((σ * shiftPairPerm k) r)) = (u ∘ σ) ∘ shiftPairPerm k from rfl,
        contractNth_comp_shiftPairPerm]]
    rw [sum_perm_lt_swap, sum_filter_lt_eq_sum_Ici]; refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    set σ := insPerm i.castSucc (insPerm j τ); set σ' : Perm (Fin (m + 2)) := σ * swap 0 1
    have hσ0 : σ 0 = i.castSucc := insPerm_zero _ _
    have hσ1 : σ 1 = j.succ := by rw [← Fin.succ_zero_eq_one, insPerm_succ, insPerm_zero,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Finset.mem_Ici.1 hj))]
    have hσ2 (l : Fin m) : u (σ l.succ.succ) = rem i j τ l := by simp [σ, rem, insPerm_succ]
    have hσ'2 (l : Fin m) : u (σ' l.succ.succ) = rem i j τ l := by
      have hne1 : l.succ.succ ≠ (1 : Fin (m + 2)) := by
        rw [← Fin.succ_zero_eq_one]; exact Fin.succ_ne_zero _ ∘ Fin.succ_inj.1
      simp [σ', swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1, hσ2]
    change Perm.sign σ • f (Fin.contractNth 0 (· * ·) (u ∘ σ) ∘ k.cycleRange) +
      Perm.sign σ' • f (Fin.contractNth 0 (· * ·) (u ∘ σ') ∘ k.cycleRange) = _
    have hs : Perm.sign σ' = -Perm.sign σ := by
      simp [σ', Perm.sign_swap (by simp : (0 : Fin (m + 2)) ≠ 1)]
    rw [contractNth_zero_eq (u ∘ σ), contractNth_zero_eq (u ∘ σ'), Units.smul_def, Units.smul_def,
      hs, Units.val_neg, neg_smul, ← sub_eq_add_neg]
    simp only [Function.comp_apply, hσ0, hσ1, hσ2, hσ'2, show σ' 0 = j.succ by simp [σ', hσ1],
      show σ' 1 = i.castSucc by simp [σ', hσ0], ← smul_sub]
    rw [show (fun l ↦ rem i j τ l) = rem i j τ from rfl, map_cons_comp_cycleRange_sub,
      show (Perm.sign σ : ℤ) = (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * Perm.sign τ by
        simp [σ, sign_insPerm, pow_add, mul_assoc]]
  change (∑ k : Fin (m + 1), (-1 : ℤ) ^ ((k : ℕ) + 1) • ∑ σ : Perm (Fin (m + 2)), Perm.sign σ •
    f (Fin.contractNth k.castSucc (· * ·) (fun r ↦ u (σ r)))) = _
  simp_rw [hshift, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set W := Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))
  rw [toMod_hochschildToCE_apply, Finset.smul_sum,
    ← Fintype.sum_equiv (cycleInsEquiv m) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hw : (Fin.cons (u i.castSucc * u j.succ - u j.succ * u i.castSucc) (rem i j τ)) ∘
      k.cycleRange = fun r ↦ (W (cycleInsEquiv m (k, τ) r)).toAssoc := by
    ext r; rw [cycleInsEquiv_apply, Perm.mul_apply, Function.comp_apply]
    cases k.cycleRange r using Fin.cases with
    | zero => simp [W, u, insPerm_zero]
    | succ l => simp [W, u, rem, insPerm_succ, Fin.removeNth_apply]
  rw [hw, Units.smul_def, smul_smul, show (-1 : ℤ) ^ ((k : ℕ) + 1) *
      ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * Perm.sign τ) =
      (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) * Perm.sign (cycleInsEquiv m (k, τ)) by
    rw [sign_cycleInsEquiv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      pow_succ (-1 : ℤ) (k : ℕ), pow_succ (-1 : ℤ) ((i : ℕ) + (j : ℕ))]; ring, mul_smul]

/-- Total antisymmetrization commutes with the Hochschild coboundary and Chevalley–Eilenberg
differential: $d_{\mathrm{CE}}^n(\varepsilon_n(f)) = \varepsilon_{n+1}(\delta^n f)$. -/
theorem d_hochschildToCE (B : Bimodule R A M) (n : ℕ) (f : (Fin n → A) →ₘₗ[R] M) :
    Cohomology.d R (CommutatorLie A) B.CommutatorLieMod n (B.hochschildToCE n f) =
      B.hochschildToCE (n + 1) (B.hochschildCoboundary n f) := by
  ext v; cases n with
  | zero =>
    rw [Cohomology.d_zero_apply, CommutatorLieMod.toMod_bracket, toMod_hochschildToCE_apply,
      toMod_hochschildToCE_apply, show (Finset.univ : Finset (Perm (Fin 0))) = {1} by decide,
      Finset.sum_singleton, show (Finset.univ : Finset (Perm (Fin 1))) = {1} by decide,
      Finset.sum_singleton, Perm.sign_one, Perm.sign_one, one_smul, one_smul,
      show (fun i : Fin 1 ↦ (v ((1 : Perm (Fin 1)) i)).toAssoc) = fun i ↦ (v i).toAssoc from rfl,
      Subsingleton.elim (fun i : Fin 0 ↦
        ((![] : Fin 0 → CommutatorLie A) ((1 : Perm (Fin 0)) i)).toAssoc) 0,
      hochschildCoboundary_zero_apply]
  | succ m =>
    have hsm (c : ℤ) (g : Perm (Fin (m + 2)) → M) :
        ∑ σ, Perm.sign σ • c • g σ = c • ∑ σ, Perm.sign σ • g σ := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    rw [Cohomology.d_succ_apply, CommutatorLieMod.toMod_add, toMod_hochschildToCE_apply]
    simp only [hochschildCoboundary_apply_eq_add_sum_add, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]; arg 2; ext j; rw [hsm]
    conv_rhs => arg 2; rw [hsm]
    rw [B.outer_sum_aux B.lsmul f v, B.outer_right_sum_eq f v, B.inner_sum_eq f v]
    simp only [CommutatorLieMod.toMod_sum, CommutatorLieMod.toMod_zsmul,
      CommutatorLieMod.toMod_bracket, smul_sub, Finset.sum_sub_distrib]; abel

/-- Total antisymmetrization bundled as a morphism of cochain complexes. -/
noncomputable def hochschildToCEComplex (B : Bimodule R A M) :
    B.hochschildCochainComplex ⟶
      Cohomology.cochainComplex R (CommutatorLie A) B.CommutatorLieMod where
  f n := (B.hochschildCochainComplexXIso n).hom ≫ ModuleCat.ofHom (B.hochschildToCE n)
  comm' := by
    rintro n _ rfl
    apply ModuleCat.hom_ext
    ext x
    have hL : (Cohomology.cochainComplex R (CommutatorLie A) B.CommutatorLieMod).d n (n + 1)
        (B.hochschildToCE n ((B.hochschildCochainComplexXIso n).hom x)) =
        Cohomology.d R (CommutatorLie A) B.CommutatorLieMod n
          (B.hochschildToCE n ((B.hochschildCochainComplexXIso n).hom x)) := by
      rw [Cohomology.cochainComplex_d_succ]; rfl
    have hR : (B.hochschildCochainComplexXIso (n + 1)).hom
        (B.hochschildCochainComplex.d n (n + 1) x) =
        B.hochschildCoboundary n ((B.hochschildCochainComplexXIso n).hom x) :=
      B.hochschildCochainComplex_d_apply n x
    exact (hL.trans (B.d_hochschildToCE n _)).trans
      (congrArg (B.hochschildToCE (n + 1)) hR.symm)

@[simp, grind =] theorem hochschildToCEComplex_f (B : Bimodule R A M) (n : ℕ) :
    B.hochschildToCEComplex.f n =
      (B.hochschildCochainComplexXIso n).hom ≫ ModuleCat.ofHom (B.hochschildToCE n) := by rfl

/-- Map sending each Hochschild $n$-cocycle to its Chevalley–Eilenberg cohomology class. -/
noncomputable def hochschildCocyclesToCE (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCocycles n →ₗ[R] Cohomology.cohomology R (CommutatorLie A) B.CommutatorLieMod n :=
  (Cohomology.cochainComplex R (CommutatorLie A) B.CommutatorLieMod).moduleCatHomologyClass
    (CochainComplex.next ℕ n) (B.hochschildToCE n ∘ₗ (B.hochschildCocycles n).subtype) fun z ↦ by
      rw [Cohomology.cochainComplex_d_succ]; exact (B.d_hochschildToCE n z.1).trans
        (by rw [(B.mem_hochschildCocycles_iff).1 z.2]; exact map_zero _)

theorem hochschildCocyclesToCE_eq (B : Bimodule R A M) (n : ℕ) (z : B.hochschildCocycles n)
    (hj : ∀ w : B.hochschildCocycles n,
      (Cohomology.cochainComplex R (CommutatorLie A) B.CommutatorLieMod).d n (n + 1)
        ((B.hochschildToCE n ∘ₗ (B.hochschildCocycles n).subtype) w) = 0) :
    B.hochschildCocyclesToCE n z =
      (Cohomology.cochainComplex R (CommutatorLie A) B.CommutatorLieMod).moduleCatHomologyClass
        (CochainComplex.next ℕ n)
        (B.hochschildToCE n ∘ₗ (B.hochschildCocycles n).subtype) hj z := by rfl

/-- Explicit $R$-linear map induced by antisymmetrization on module-level cohomology. -/
noncomputable def hochschildToCECohomology (B : Bimodule R A M) (n : ℕ) :
    B.hochschildCohomology n →ₗ[R]
      Cohomology.cohomology R (CommutatorLie A) B.CommutatorLieMod n :=
  B.hochschildCohomologyDesc n (B.hochschildCocyclesToCE n) fun ψ hψ ↦ by
    cases n with
    | zero =>
      have h0 : ψ = 0 := Subtype.ext ((mem_hochschildCoboundaries_zero_iff' (B := B)).1 hψ)
      rw [h0, map_zero]
    | succ n =>
      obtain ⟨φ, hφ⟩ := (B.mem_hochschildCoboundaries_succ_iff).1 hψ
      exact ((Cohomology.cochainComplex R (CommutatorLie A)
        B.CommutatorLieMod).moduleCatHomologyClass_eq_zero_iff _ _ _
          (CochainComplex.prev_nat_succ n) ψ).2 ⟨B.hochschildToCE n φ, by
            rw [Cohomology.cochainComplex_d_succ]
            exact (B.d_hochschildToCE n φ).trans (congrArg _ hφ)⟩

@[simp, grind =] theorem hochschildToCECohomology_mk (B : Bimodule R A M) (n : ℕ)
    (ψ : B.hochschildCocycles n) :
    B.hochschildToCECohomology n (B.hochschildCohomologyMk n ψ) =
      B.hochschildCocyclesToCE n ψ :=
  B.hochschildCohomologyDesc_hochschildCohomologyMk n _ _ ψ

/-- Compatibility of `hochschildToCECohomology` with `HomologicalComplex.homologyMap`. -/
theorem homologyMap_hochschildToCEComplex (B : Bimodule R A M) (n : ℕ) :
    (HomologicalComplex.homologyMap B.hochschildToCEComplex n).hom =
      B.hochschildToCECohomology n := by
  refine B.hochschildCohomology_linearMap_ext (LinearMap.ext fun ψ ↦ ?_)
  simp only [LinearMap.comp_apply, hochschildToCECohomology_mk, hochschildCocyclesToCE]
  let z := B.hochschildCochainComplex.moduleCatCyclesMk
    ((B.hochschildCochainComplexXIso n).inv ψ.1) (n + 1) (CochainComplex.next ℕ n)
    (by
      rw [B.hochschildCochainComplex.moduleCat_d_inv_eq_zero_iff B.hochschildCoboundary
        B.hochschildCochainComplex_d]
      exact (B.mem_hochschildCocycles_iff).1 ψ.2)
  have hinv_apply :
      (B.hochschildCochainComplexXIso n).hom ((B.hochschildCochainComplexXIso n).inv ψ.1) = ψ.1 :=
    ConcreteCategory.congr_hom (B.hochschildCochainComplexXIso n).inv_hom_id ψ.1
  have hz : (B.hochschildCochainComplexXIso n).hom (B.hochschildCochainComplex.iCycles n z) =
      ψ.1 := by
    rw [B.hochschildCochainComplex.iCycles_moduleCatCyclesMk]
    exact hinv_apply
  rw [B.hochschildCohomologyMk_eq_homologyπ ψ z hz]
  change (HomologicalComplex.homologyMap B.hochschildToCEComplex n).hom
      (B.hochschildCochainComplex.homologyπ n z) = _
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  rw [HomologicalComplex.moduleCatHomologyClass_apply]
  congr 1; apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hochschildToCEComplex_f,
    HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  change (B.hochschildToCE n)
      ((B.hochschildCochainComplexXIso n).hom ((B.hochschildCochainComplexXIso n).inv ψ.1)) =
    (B.hochschildToCE n) ψ.1
  rw [hinv_apply]
end AntisymmetrizationDifferential
/-- The associative multiplication bilinear $2$-cochain $\mu(a_0, a_1) = a_0 a_1$ on $A$. -/
def mulCochain (R : Type u) (A : Type v) [CommSemiring R]
    [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : (Fin 2 → A) →ₘₗ[R] A :=
  MultilinearMap.mk' (fun a ↦ a 0 * a 1)
    (fun _ i _ _ ↦ by fin_cases i <;> simp [add_mul, mul_add])
    (fun _ i _ _ ↦ by fin_cases i <;> simp [smul_mul_assoc, mul_smul_comm])

@[simp, grind =] lemma mulCochain_apply {R : Type u} {A : Type v} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (a : Fin 2 → A) : mulCochain R A a = a 0 * a 1 := by rfl

/-- The multiplication $2$-cochain `mulCochain R A` is a Hochschild $2$-cocycle of
`Bimodule.adjoint R A`. -/
theorem mulCochain_mem_hochschildCocycles (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    mulCochain R A ∈ (Bimodule.adjoint R A).hochschildCocycles 2 := by
  rw [mem_hochschildCocycles_iff]; ext a; rw [hochschildCoboundary_two_apply]
  simp only [adjoint_lsmul_apply, adjoint_rsmul_apply, mulCochain_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_assoc, zero_apply]; abel

/-- Total antisymmetrization of `mulCochain R A` evaluates to the commutator bracket
$x y - y x$. -/
theorem hochschildToCE_mulCochain_apply {R : Type u} {A : Type v} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x y : CommutatorLie A) :
    ((Bimodule.adjoint R A).hochschildToCE 2 (mulCochain R A) ![x, y]).toMod =
      x.toAssoc * y.toAssoc - y.toAssoc * x.toAssoc := by
  rw [toMod_hochschildToCE_apply, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} by decide, Finset.sum_pair (by decide), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide)]; simp [sub_eq_add_neg]

/-- Over any nontrivial commutative ring `R`, the identity matrix defines a nonzero $0$-th
Hochschild cohomology class on $M_2(R)$. -/
theorem hochschildCohomologyMk_zero_id_matrix_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    (Bimodule.adjoint R (Matrix (Fin 2) (Fin 2) R)).hochschildCohomologyMk 0
      ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) _ (1 : Matrix (Fin 2) (Fin 2) R), by
        rw [mem_hochschildCocycles_zero_iff]; intro x; simp⟩ ≠ 0 := by
  rw [ne_eq, hochschildCohomologyMk_eq_zero_iff, mem_hochschildCoboundaries_zero_iff']; intro h
  have h1 := congrArg (fun φ ↦ φ ![] (0 : Fin 2) (0 : Fin 2)) h; simp at h1

/-- Over any nontrivial commutative ring `R`, antisymmetrization of `mulCochain` on $M_2(R)$
is a nonzero Chevalley–Eilenberg $2$-cochain. -/
theorem hochschildToCE_mulCochain_matrix_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    (Bimodule.adjoint R (Matrix (Fin 2) (Fin 2) R)).hochschildToCE 2
      (mulCochain R (Matrix (Fin 2) (Fin 2) R)) ≠ 0 := by
  intro h; have hval := congrArg
    (fun ω ↦ (ω ![.ofAssoc (Matrix.single 0 1 1), .ofAssoc (Matrix.single 1 0 1)]).toMod 0 0) h
  rw [hochschildToCE_mulCochain_apply] at hval; simp at hval
end RotaBaxter.Bimodule
