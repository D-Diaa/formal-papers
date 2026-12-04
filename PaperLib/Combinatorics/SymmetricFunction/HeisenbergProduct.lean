module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# The Heisenberg Product on Symmetric Functions and Plethystic Coproduct Duality

Over any commutative ring `R`, the graded Hopf algebra `TauCeti.SymmetricFunction R` ($\Lambda_R$)
carries both the homogeneous internal Kronecker product $*_{\mathrm{K}}$ encoding pointwise tensor
products of $\mathfrak{S}_n$-modules and the inhomogeneous **Heisenberg product** (smash product)
$f \# g$ encoding induction–restriction across symmetric groups (Littlewood 1958; Macdonald 1995;
Aguiar–Ferrer Santos–Moreira 2017; Ying 2022). This module develops:
1. The stable internal Kronecker product `SymmetricFunction.stableKroneckerMul` and its graded
   extension `SymmetricFunction.kroneckerMul`, with commutativity, associativity, $h_n$ units,
   power-sum diagonalization, and Hall inner-product self-adjointness.
2. The bi-Hall inner product `SymmetricFunction.biHallInner` on `TauCeti.SymmetricFunction.BiSym R`
   and product-alphabet substitution `SymmetricFunction.mulXY` ($f \mapsto f[X Y]$), with
   specialization compatibility, Cauchy/dual-Cauchy expansions, power-sum multiplicativity, and
   Kronecker coproduct duality on Schur functions.
3. Diagram-indexed Littlewood–Richardson coefficients `SymmetricFunction.lrCoeff`, threefold
   coefficients `SymmetricFunction.lrCoeff3`, and `SymmetricFunction.addMulXY`
   ($f \mapsto f[X + Y + X Y]$).
4. The Heisenberg product `SymmetricFunction.heisenbergMul` ($f \# g$), Hall inner-product
   adjointness with `SymmetricFunction.addMulXY`, commutative unital associative laws, dual
   coassociativity `SymmetricFunction.addMulXY_coassoc`, the five-diagram expansion of
   `SymmetricFunction.heisenbergCoeff`, degree interpolation, and
   $s_{(1)} \# s_{(1)} = s_{(2)} + s_{(1,1)} + s_{(1)}$ under standard Lean axioms.

## Main declarations

- `SymmetricFunction.stableKroneckerMul`, `SymmetricFunction.kroneckerMul`,
  `SymmetricFunction.schurSym`, `SymmetricFunction.biHallInner`, `SymmetricFunction.mulXY`
- `SymmetricFunction.lrCoeff`, `SymmetricFunction.lrCoeff3`, `SymmetricFunction.addMulXY`
- `SymmetricFunction.heisenbergMul`, `SymmetricFunction.hallInner_heisenbergMul`,
  `SymmetricFunction.heisenbergMul_comm`, `SymmetricFunction.heisenbergMul_assoc`,
  `SymmetricFunction.addMulXY_coassoc`, `SymmetricFunction.heisenbergCoeff`,
  `SymmetricFunction.heisenbergCoeff_eq_sum`, `SymmetricFunction.heisenbergMul_schurSym`
-/

public section

namespace SymmetricFunction

open DirectSum Finset MvPolynomial TensorProduct
open YoungDiagram (ofPartition card_ofPartition)
open TauCeti (stableSymmetricSubmodule stableSymmetricProj stableSchur stableSchurBasis
  stableHsymm stableEsymm stablePsum stablePsumPartBases stableHallInner stableSkewSchur
  shapePartition spechtKroneckerCoeff diagramKroneckerCoeff internalKroneckerMul schurPoly zPart
  spechtCharValue)
open TauCeti.SymmetricFunction (BiSym addXY inlX inrY plethysmAdd biSchur biSchurBasis
  biSchurCoeff schurBasis hallInner hsymmAlgEquiv specialization splitSpecialization)

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun α β ↦ decidable_of_iff (α.cells = β.cells) YoungDiagram.ext_iff.symm

/-! ### 1. Stable and graded internal Kronecker products -/

section StableKronecker
/-- **Stable internal Kronecker product** on `stableSymmetricSubmodule R n`, sending
$(s_\lambda, s_\mu) \mapsto \sum_{\nu \vdash n} g_{\lambda, \mu, \nu}\, s_\nu$. -/
noncomputable def stableKroneckerMul (R : Type*) [CommRing R] (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R]
      stableSymmetricSubmodule R n →ₗ[R] stableSymmetricSubmodule R n :=
  (stableSchurBasis R n).constr R fun lam ↦ (stableSchurBasis R n).constr R fun mu ↦
    ∑ nu : n.Partition, (spechtKroneckerCoeff lam mu nu : R) • stableSchur R nu
theorem stableKroneckerMul_def (R : Type*) [CommRing R] (n : ℕ) : stableKroneckerMul R n =
      (stableSchurBasis R n).constr R fun lam ↦ (stableSchurBasis R n).constr R fun mu ↦
        ∑ nu : n.Partition, (spechtKroneckerCoeff lam mu nu : R) • stableSchur R nu := (rfl)
@[simp, grind =] theorem stableKroneckerMul_stableSchur {R : Type*} [CommRing R] {n : ℕ}
    (lam mu : n.Partition) :
    stableKroneckerMul R n (stableSchur R lam) (stableSchur R mu) =
      ∑ nu : n.Partition, (spechtKroneckerCoeff lam mu nu : R) • stableSchur R nu := by
  rw [stableKroneckerMul_def, ← TauCeti.stableSchurBasis_apply (R := R) lam,
    ← TauCeti.stableSchurBasis_apply (R := R) mu, Module.Basis.constr_basis,
    Module.Basis.constr_basis]
@[simp, grind =] theorem stableSymmetricProj_stableKroneckerMul {R : Type*} [CommRing R]
    {n d : ℕ} (hd : n ≤ d) (f g : stableSymmetricSubmodule R n) :
    stableSymmetricProj R n d (stableKroneckerMul R n f g) =
      internalKroneckerMul (Fin d) R n (by simpa using hd)
        (stableSymmetricProj R n d f) (stableSymmetricProj R n d g) := by
  let proj := stableSymmetricProj R n d
  have heq : (stableKroneckerMul R n).compr₂ proj =
      (internalKroneckerMul (Fin d) R n (by simpa using hd)).compl₁₂ proj proj :=
    (stableSchurBasis R n).ext fun lam ↦ (stableSchurBasis R n).ext fun mu ↦ by
      have hS (κ : n.Partition) : proj (stableSchur R κ) =
          ⟨schurPoly (Fin d) R κ, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule κ⟩ :=
        Subtype.ext (TauCeti.coe_stableSymmetricProj_stableSchur d κ)
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, TauCeti.stableSchurBasis_apply,
        stableKroneckerMul_stableSchur, map_sum, map_smul, hS,
        TauCeti.internalKroneckerMul_schurPoly]
  exact congr($heq f g)
theorem stableKroneckerMul_comm {R : Type*} [CommRing R] {n : ℕ}
    (f g : stableSymmetricSubmodule R n) :
    stableKroneckerMul R n f g = stableKroneckerMul R n g f :=
  TauCeti.stableSymmetricProj_injective (le_rfl : n ≤ n) <| by
    rw [stableSymmetricProj_stableKroneckerMul le_rfl,
      stableSymmetricProj_stableKroneckerMul le_rfl, TauCeti.internalKroneckerMul_comm]
theorem stableKroneckerMul_assoc {R : Type*} [CommRing R] {n : ℕ}
    (f g h : stableSymmetricSubmodule R n) :
    stableKroneckerMul R n (stableKroneckerMul R n f g) h =
      stableKroneckerMul R n f (stableKroneckerMul R n g h) :=
  TauCeti.stableSymmetricProj_injective (le_rfl : n ≤ n) <| by
    simp only [stableSymmetricProj_stableKroneckerMul le_rfl, TauCeti.internalKroneckerMul_assoc]
private lemma stableSchur_indiscrete_eq_stableHsymm (R : Type*) [CommRing R] (n : ℕ) :
    stableSchur R (_root_.Nat.Partition.indiscrete n) = stableHsymm R n :=
  TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.coe_stableSymmetricProj_stableHsymm, TauCeti.schurPoly_indiscrete]
private lemma stableSchur_ones_eq_stableEsymm (R : Type*) [CommRing R] (n : ℕ) :
    stableSchur R (TauCeti.Nat.Partition.ones n) = stableEsymm R n :=
  TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.coe_stableSymmetricProj_stableEsymm, TauCeti.schurPoly_ones]
private lemma stableKroneckerMul_indiscrete_left {R : Type*} [CommRing R] {n : ℕ}
    (f : stableSymmetricSubmodule R n) :
    stableKroneckerMul R n (stableSchur R (_root_.Nat.Partition.indiscrete n)) f = f :=
  TauCeti.stableSymmetricProj_injective (le_rfl : n ≤ n) <| by
    have hS : stableSymmetricProj R n n (stableSchur R (_root_.Nat.Partition.indiscrete n)) =
        ⟨schurPoly (Fin n) R (_root_.Nat.Partition.indiscrete n),
          TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule _⟩ :=
      Subtype.ext (TauCeti.coe_stableSymmetricProj_stableSchur n _)
    rw [stableSymmetricProj_stableKroneckerMul le_rfl, hS,
      TauCeti.internalKroneckerMul_indiscrete_left]
@[simp, grind =] theorem stableKroneckerMul_stableHsymm_left {R : Type*} [CommRing R] {n : ℕ}
    (f : stableSymmetricSubmodule R n) : stableKroneckerMul R n (stableHsymm R n) f = f := by
  rw [← stableSchur_indiscrete_eq_stableHsymm, stableKroneckerMul_indiscrete_left]
@[simp, grind =] theorem stableKroneckerMul_stableHsymm_right {R : Type*} [CommRing R] {n : ℕ}
    (f : stableSymmetricSubmodule R n) : stableKroneckerMul R n f (stableHsymm R n) = f := by
  rw [stableKroneckerMul_comm, stableKroneckerMul_stableHsymm_left]
@[simp, grind =] theorem stableKroneckerMul_stablePsumPart {R : Type*} [CommRing R] {n : ℕ}
    (ρ τ : n.Partition) :
    stableKroneckerMul R n (stablePsumPartBases R ρ) (stablePsumPartBases R τ) =
      if ρ = τ then (zPart ρ : R) • stablePsumPartBases R ρ else 0 :=
  TauCeti.stableSymmetricProj_injective (le_rfl : n ≤ n) <| by
    have hP (κ : n.Partition) : stableSymmetricProj R n n (stablePsumPartBases R κ) =
        ⟨psumPart (Fin n) R κ, TauCeti.psumPart_mem_symmetricHomogeneousSubmodule R κ⟩ :=
      Subtype.ext (TauCeti.coe_stableSymmetricProj_stablePsumPart_bases n κ)
    rw [stableSymmetricProj_stableKroneckerMul le_rfl, hP ρ, hP τ,
      TauCeti.internalKroneckerMul_psumPart]; split_ifs <;> simp [hP]
@[grind =] theorem stableHallInner_stableKroneckerMul_stableSchur {R : Type*} [CommRing R]
    {n : ℕ} (lam mu nu : n.Partition) :
    stableHallInner R n (stableKroneckerMul R n (stableSchur R lam) (stableSchur R mu))
        (stableSchur R nu) = (spechtKroneckerCoeff lam mu nu : R) := by
  rw [stableKroneckerMul_stableSchur, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, TauCeti.stableHallInner_stableSchur, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ nu) h]
theorem stableHallInner_stableKroneckerMul_left {R : Type*} [CommRing R] {n : ℕ}
    (f g p : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableKroneckerMul R n f g) p =
      stableHallInner R n f (stableKroneckerMul R n g p) := by
  rw [TauCeti.stableHallInner_eq_hallInner (le_rfl : n ≤ n),
    TauCeti.stableHallInner_eq_hallInner (le_rfl : n ≤ n),
    stableSymmetricProj_stableKroneckerMul le_rfl,
    stableSymmetricProj_stableKroneckerMul le_rfl, TauCeti.hallInner_internalKroneckerMul_left]
/-- **Graded internal Kronecker product** on `TauCeti.SymmetricFunction R`. -/
noncomputable def kroneckerMul (R : Type*) [CommRing R] : TauCeti.SymmetricFunction R →ₗ[R]
      TauCeti.SymmetricFunction R →ₗ[R] TauCeti.SymmetricFunction R :=
  DirectSum.toModule R ℕ _ fun n ↦
    ((stableKroneckerMul R n).compr₂
      (DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) n)).compl₂
      (DirectSum.component R ℕ (fun k ↦ stableSymmetricSubmodule R k) n)
theorem kroneckerMul_def (R : Type*) [CommRing R] :
    kroneckerMul R = DirectSum.toModule R ℕ _ fun n ↦
      ((stableKroneckerMul R n).compr₂
        (DirectSum.lof R ℕ (fun k ↦ stableSymmetricSubmodule R k) n)).compl₂
        (DirectSum.component R ℕ (fun k ↦ stableSymmetricSubmodule R k) n) := (rfl)
@[simp, grind =] theorem kroneckerMul_of_left {R : Type*} [CommRing R] (n : ℕ)
    (f : stableSymmetricSubmodule R n) (y : TauCeti.SymmetricFunction R) :
    kroneckerMul R (DirectSum.of _ n f) y = DirectSum.of _ n (stableKroneckerMul R n f (y n)) := by
  change (kroneckerMul R (DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n f)) y = _
  rw [kroneckerMul_def, DirectSum.toModule_lof, LinearMap.compl₂_apply, LinearMap.compr₂_apply,
    ← DirectSum.apply_eq_component]; rfl
@[grind =] theorem kroneckerMul_of_same {R : Type*} [CommRing R] (n : ℕ)
    (f g : stableSymmetricSubmodule R n) :
    kroneckerMul R (DirectSum.of _ n f) (DirectSum.of _ n g) =
      DirectSum.of _ n (stableKroneckerMul R n f g) := by
  rw [kroneckerMul_of_left, DirectSum.of_eq_same]
theorem kroneckerMul_of_ne {R : Type*} [CommRing R] {n m : ℕ} (hnm : n ≠ m)
    (f : stableSymmetricSubmodule R n) (g : stableSymmetricSubmodule R m) :
    kroneckerMul R (DirectSum.of _ n f) (DirectSum.of _ m g) = 0 := by
  rw [kroneckerMul_of_left, DirectSum.of_eq_of_ne _ _ _ hnm, map_zero, map_zero]
@[simp, grind =] theorem kroneckerMul_apply_degree {R : Type*} [CommRing R]
    (x y : TauCeti.SymmetricFunction R) (n : ℕ) :
    kroneckerMul R x y n = stableKroneckerMul R n (x n) (y n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [kroneckerMul_of_left]
    obtain rfl | hne := eq_or_ne m n
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero,
        LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, DirectSum.add_apply, DirectSum.add_apply, map_add,
      LinearMap.add_apply, hx₁, hx₂]
theorem kroneckerMul_comm {R : Type*} [CommRing R] (x y : TauCeti.SymmetricFunction R) :
    kroneckerMul R x y = kroneckerMul R y x :=
  DFinsupp.ext fun n ↦ by
    rw [kroneckerMul_apply_degree, kroneckerMul_apply_degree, stableKroneckerMul_comm]
theorem kroneckerMul_assoc {R : Type*} [CommRing R] (x y z : TauCeti.SymmetricFunction R) :
    kroneckerMul R (kroneckerMul R x y) z = kroneckerMul R x (kroneckerMul R y z) :=
  DFinsupp.ext fun n ↦ by simp only [kroneckerMul_apply_degree, stableKroneckerMul_assoc]
theorem hallInner_kroneckerMul_left {R : Type*} [CommRing R]
    (x y z : TauCeti.SymmetricFunction R) :
    hallInner R (kroneckerMul R x y) z = hallInner R x (kroneckerMul R y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f =>
    rw [kroneckerMul_of_left, TauCeti.SymmetricFunction.hallInner_of_left,
      TauCeti.SymmetricFunction.hallInner_of_left, kroneckerMul_apply_degree,
      stableHallInner_stableKroneckerMul_left]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
/-- **Diagram-indexed Schur symmetric function** $s_\alpha \in \Lambda_R$ of degree $|\alpha|$. -/
noncomputable def schurSym (R : Type*) [CommRing R] (α : YoungDiagram) :
    TauCeti.SymmetricFunction R :=
  DirectSum.of _ α.card (stableSchur R (shapePartition α))
theorem schurSym_def (R : Type*) [CommRing R] (α : YoungDiagram) :
    schurSym R α = DirectSum.of _ α.card (stableSchur R (shapePartition α)) := (rfl)
@[simp, grind =] theorem schurSym_ofPartition {R : Type*} [CommRing R] {n : ℕ}
    (lam : n.Partition) :
    schurSym R (ofPartition lam) = DirectSum.of _ n (stableSchur R lam) :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [schurSym_def, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_fin_shapePartition,
      TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
@[simp, grind =] theorem schurSym_bot (R : Type*) [CommRing R] : schurSym R ⊥ = 1 :=
  (TauCeti.SymmetricFunction.of_stableSkewSchur_bot ⊥).symm.trans
    (TauCeti.SymmetricFunction.of_stableSkewSchur_self ⊥)
@[simp, grind =] theorem hallInner_schurSym {R : Type*} [CommRing R] (α β : YoungDiagram) :
    hallInner R (schurSym R α) (schurSym R β) = if α = β then 1 else 0 := by
  obtain rfl | hne := eq_or_ne α β
  · rw [schurSym_def, TauCeti.SymmetricFunction.hallInner_of_same,
      TauCeti.stableHallInner_stableSchur]; simp only [↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    obtain hcard | hcard_ne := eq_or_ne α.card β.card
    · have hβ : schurSym R β =
          DirectSum.of _ α.card (stableSchur R (β.toPartition hcard.symm)) := by
        conv_lhs => rw [← YoungDiagram.ofPartition_toPartition hcard.symm]
        exact schurSym_ofPartition _
      have hpne : shapePartition α ≠ β.toPartition hcard.symm := fun hp ↦ hne <| by
        have h1 := congrArg ofPartition hp
        rwa [TauCeti.ofPartition_shapePartition, YoungDiagram.ofPartition_toPartition] at h1
      rw [schurSym_def, hβ, TauCeti.SymmetricFunction.hallInner_of_same,
        TauCeti.stableHallInner_stableSchur, ite_eq_right_iff.mpr fun h ↦ absurd h hpne]
    · rw [schurSym_def, schurSym_def, TauCeti.SymmetricFunction.hallInner_of_ne hcard_ne]
private lemma ext_hallInner_right {R : Type*} [CommRing R] {x y : TauCeti.SymmetricFunction R}
    (h : ∀ z, hallInner R x z = hallInner R y z) : x = y :=
  sub_eq_zero.mp <| (TauCeti.SymmetricFunction.nondegenerate_hallInner (R := R)).1 _ fun z ↦ by
    rw [map_sub, LinearMap.sub_apply, h z, sub_self]
private lemma ext_hallInner_schur {R : Type*} [CommRing R] {x y : TauCeti.SymmetricFunction R}
    (h : ∀ (n : ℕ) (mu : n.Partition),
      hallInner R x (schurSym R (ofPartition mu)) =
        hallInner R y (schurSym R (ofPartition mu))) : x = y :=
  ext_hallInner_right fun z ↦ by
    have hl : hallInner R x = hallInner R y := (schurBasis R).ext fun ⟨n, mu⟩ ↦ by
      simpa only [TauCeti.SymmetricFunction.schurBasis_apply, ← schurSym_ofPartition] using h n mu
    exact congr($hl z)
end StableKronecker

/-! ### 2. Bi-Hall inner product and product-alphabet substitution $f[X Y]$ -/

section MulXYAndBiHall
/-- **Bi-Hall inner product** on `BiSym R`, characterized by
$\langle u_1 \otimes v_1,\, u_2 \otimes v_2 \rangle =
\langle u_1, u_2 \rangle \cdot \langle v_1, v_2 \rangle$. -/
noncomputable def biHallInner (R : Type*) [CommRing R] : LinearMap.BilinForm R (BiSym R) :=
  (TensorProduct.map₂ (hallInner R) (hallInner R)).compr₂ (TensorProduct.lid R R).toLinearMap
theorem biHallInner_def (R : Type*) [CommRing R] :
    biHallInner R = (TensorProduct.map₂ (hallInner R) (hallInner R)).compr₂
      (TensorProduct.lid R R).toLinearMap := (rfl)
@[simp, grind =] theorem biHallInner_tmul {R : Type*} [CommRing R]
    (u₁ v₁ u₂ v₂ : TauCeti.SymmetricFunction R) :
    biHallInner R (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂) = hallInner R u₁ u₂ * hallInner R v₁ v₂ := (rfl)
theorem biHallInner_comm {R : Type*} [CommRing R] (F G : BiSym R) :
    biHallInner R F G = biHallInner R G F := by
  induction F using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction G using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      rw [biHallInner_tmul, biHallInner_tmul, TauCeti.SymmetricFunction.hallInner_comm u₁ u₂,
        TauCeti.SymmetricFunction.hallInner_comm v₁ v₂]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy]
@[simp, grind =] theorem biHallInner_biSchur_left {R : Type*} [CommRing R] {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (F : BiSym R) :
    biHallInner R (biSchur R lam mu) F = biSchurCoeff R lam mu F := by
  induction F using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TauCeti.SymmetricFunction.biSchur_def, biHallInner_tmul,
      TauCeti.SymmetricFunction.biSchurCoeff_tmul,
      TauCeti.SymmetricFunction.hallInner_of_left, TauCeti.SymmetricFunction.hallInner_of_left,
      TauCeti.stableHallInner_stableSchur_left, TauCeti.stableHallInner_stableSchur_left]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
@[simp, grind =] theorem biHallInner_biSchur_right {R : Type*} [CommRing R] {a b : ℕ}
    (F : BiSym R) (lam : a.Partition) (mu : b.Partition) :
    biHallInner R F (biSchur R lam mu) = biSchurCoeff R lam mu F := by
  rw [biHallInner_comm, biHallInner_biSchur_left]
theorem biHallInner_swap {R : Type*} [CommRing R] (F G : BiSym R) :
    biHallInner R (Algebra.TensorProduct.comm R _ _ F) (Algebra.TensorProduct.comm R _ _ G) =
      biHallInner R F G := by
  induction F using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction G using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, biHallInner_tmul,
        biHallInner_tmul, mul_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy]
/-- **Product-alphabet substitution (Kronecker comultiplication)** $f \mapsto f[X Y]$. -/
noncomputable def mulXY (R : Type*) [CommRing R] : TauCeti.SymmetricFunction R →ₐ[R] BiSym R :=
  (MvPolynomial.aeval fun r : ℕ ↦ ∑ lam : (r + 1).Partition, biSchur R lam lam).comp
    (hsymmAlgEquiv R).symm.toAlgHom
theorem mulXY_def (R : Type*) [CommRing R] :
    mulXY R = (MvPolynomial.aeval fun r : ℕ ↦ ∑ lam : (r + 1).Partition, biSchur R lam lam).comp
      (hsymmAlgEquiv R).symm.toAlgHom := (rfl)
@[simp, grind =] theorem mulXY_of_stableHsymm {R : Type*} [CommRing R] (n : ℕ) :
    mulXY R (DirectSum.of _ n (stableHsymm R n)) = ∑ lam : n.Partition, biSchur R lam lam := by
  cases n with
  | zero =>
    rw [TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, map_one]
    have huniq : (Finset.univ : Finset (Nat.Partition 0)) = {default} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun p _ ↦ Subsingleton.elim p _⟩
    rw [huniq, Finset.sum_singleton, TauCeti.SymmetricFunction.biSchur_def,
      TauCeti.stableSchur_partition_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne,
      Algebra.TensorProduct.one_def]
  | succ r =>
    rw [mulXY_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X]
private lemma splitSpecialization_biSchur {R : Type*} [CommRing R] (d e : ℕ) {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) :
    splitSpecialization R d e (biSchur R lam mu) =
      aeval (fun i : Fin d ↦ (X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin e) R))
          (schurPoly (Fin d) R lam) *
        aeval (fun j : Fin e ↦ (X (Sum.inr j) : MvPolynomial (Fin d ⊕ Fin e) R))
          (schurPoly (Fin e) R mu) := by
  rw [TauCeti.SymmetricFunction.biSchur_def, TauCeti.SymmetricFunction.splitSpecialization_tmul,
    TauCeti.SymmetricFunction.specialization_of, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.coe_stableSymmetricProj_stableSchur,
    MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]; rfl
/-- **Finite-variable compatibility of `mulXY`** in $(d, e)$ variables. -/
theorem splitSpecialization_mulXY {R : Type*} [CommRing R] (d e : ℕ)
    (f : TauCeti.SymmetricFunction R) :
    splitSpecialization R d e (mulXY R f) =
      MvPolynomial.aeval
        (fun k : Fin (d * e) ↦
          (X (Sum.inl (finProdFinEquiv.symm k).1) : MvPolynomial (Fin d ⊕ Fin e) R) *
            X (Sum.inr (finProdFinEquiv.symm k).2))
        (specialization R (d * e) f) := by
  let ψ : Fin (d * e) → MvPolynomial (Fin d ⊕ Fin e) R := fun k ↦
    X (Sum.inl (finProdFinEquiv.symm k).1) * X (Sum.inr (finProdFinEquiv.symm k).2)
  have hψ : ψ ∘ finProdFinEquiv = fun p : Fin d × Fin e ↦ X (Sum.inl p.1) * X (Sum.inr p.2) :=
    funext fun p ↦ by simp only [ψ, Function.comp_apply, Equiv.symm_apply_apply]
  have hhom : (splitSpecialization R d e).comp (mulXY R) =
      (MvPolynomial.aeval ψ).comp (specialization R (d * e)) :=
    TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, mulXY_of_stableHsymm, map_sum,
        TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableHsymm]
      simp_rw [splitSpecialization_biSchur]
      rw [TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly,
        ← MvPolynomial.rename_hsymm _ _ (r + 1) finProdFinEquiv, MvPolynomial.aeval_rename, hψ]
  exact DFunLike.congr_fun hhom f
@[simp, grind =] theorem mulXY_of_stableEsymm {R : Type*} [CommRing R] (n : ℕ) :
    mulXY R (DirectSum.of _ n (stableEsymm R n)) =
      ∑ lam : n.Partition, biSchur R lam lam.conjugate :=
  TauCeti.SymmetricFunction.ext_splitSpecialization R fun d ↦ by
    have hψ : ((fun k : Fin (d * d) ↦
          (X (Sum.inl (finProdFinEquiv.symm k).1) : MvPolynomial (Fin d ⊕ Fin d) R) *
            X (Sum.inr (finProdFinEquiv.symm k).2)) ∘ finProdFinEquiv) =
        fun p : Fin d × Fin d ↦ X (Sum.inl p.1) * X (Sum.inr p.2) :=
      funext fun p ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [splitSpecialization_mulXY, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymm, map_sum]
    simp_rw [splitSpecialization_biSchur]
    rw [TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate,
      ← MvPolynomial.rename_esymm _ _ n finProdFinEquiv, MvPolynomial.aeval_rename, hψ]
@[simp, grind =] theorem mulXY_of_stablePsum {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    mulXY R (DirectSum.of _ n (stablePsum R hn)) =
      (DirectSum.of _ n (stablePsum R hn) : TauCeti.SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ n (stablePsum R hn) :=
  TauCeti.SymmetricFunction.ext_splitSpecialization R fun d ↦ by
    have hψ : ((fun k : Fin (d * d) ↦
          (X (Sum.inl (finProdFinEquiv.symm k).1) : MvPolynomial (Fin d ⊕ Fin d) R) *
            X (Sum.inr (finProdFinEquiv.symm k).2)) ∘ finProdFinEquiv) =
        fun p : Fin d × Fin d ↦ X (Sum.inl p.1) * X (Sum.inr p.2) :=
      funext fun p ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [splitSpecialization_mulXY, TauCeti.SymmetricFunction.splitSpecialization_tmul,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stablePsum, TauCeti.coe_stableSymmetricProj_stablePsum,
      ← MvPolynomial.rename_psum _ _ n finProdFinEquiv, MvPolynomial.aeval_rename, hψ,
      psum, psum, map_sum, map_sum, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_pow, aeval_X, rename_X, mul_pow]
@[simp, grind =] theorem mulXY_of_stablePsumPart {R : Type*} [CommRing R] {n : ℕ}
    (ρ : n.Partition) :
    mulXY R (DirectSum.of _ n (stablePsumPartBases R ρ)) =
      (DirectSum.of _ n (stablePsumPartBases R ρ) : TauCeti.SymmetricFunction R) ⊗ₜ[R]
        DirectSum.of _ n (stablePsumPartBases R ρ) := by
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases]
  have hprod (m : Multiset (TauCeti.SymmetricFunction R))
      (hm : ∀ x ∈ m, mulXY R x = x ⊗ₜ[R] x) : mulXY R m.prod = m.prod ⊗ₜ[R] m.prod := by
    induction m using Multiset.induction_on with
    | empty => simp [Algebra.TensorProduct.one_def]
    | cons a s ih =>
      rw [Multiset.prod_cons, map_mul, hm a (Multiset.mem_cons_self a s),
        ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx), Algebra.TensorProduct.tmul_mul_tmul]
  refine hprod _ fun x hx ↦ ?_
  obtain ⟨_, _, rfl⟩ := Multiset.mem_pmap.mp hx; exact mulXY_of_stablePsum _
private noncomputable def symIntHom (R : Type*) [CommRing R] :
    TauCeti.SymmetricFunction ℤ →ₐ[ℤ] TauCeti.SymmetricFunction R :=
  (MvPolynomial.aeval (R := ℤ) fun r : ℕ ↦ DirectSum.of _ (r + 1) (stableHsymm R (r + 1))).comp
    (hsymmAlgEquiv ℤ).symm.toAlgHom
private noncomputable def biSymIntHom (R : Type*) [CommRing R] : BiSym ℤ →ₐ[ℤ] BiSym R :=
  Algebra.TensorProduct.productMap (((inlX R).restrictScalars ℤ).comp (symIntHom R))
    (((inrY R).restrictScalars ℤ).comp (symIntHom R))
private lemma biSymIntHom_tmul (R : Type*) [CommRing R] (x y : TauCeti.SymmetricFunction ℤ) :
    biSymIntHom R (x ⊗ₜ[ℤ] y) = symIntHom R x ⊗ₜ[R] symIntHom R y := by
  rw [biSymIntHom, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply,
    TauCeti.SymmetricFunction.inlX_mul_inrY]
private lemma symIntHom_of_stableHsymm (R : Type*) [CommRing R] (n : ℕ) :
    symIntHom R (DirectSum.of _ n (stableHsymm ℤ n)) = DirectSum.of _ n (stableHsymm R n) := by
  cases n with
  | zero =>
    rw [TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, map_one,
      TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne]
  | succ r =>
    rw [symIntHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.SymmetricFunction.hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X]
private lemma symIntHom_of_stableSchur (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    symIntHom R (DirectSum.of _ n (stableSchur ℤ lam)) = DirectSum.of _ n (stableSchur R lam) :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    let mapAlg : MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) R :=
      MvPolynomial.aeval (X : Fin d → MvPolynomial (Fin d) R)
    have hmap (p : MvPolynomial (Fin d) ℤ) : mapAlg p = MvPolynomial.map (Int.castRingHom R) p := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [mapAlg, eq_intCast]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_X]
    have hhom : ((specialization R d).restrictScalars ℤ).comp (symIntHom R) =
        mapAlg.comp (specialization ℤ d) :=
      TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          symIntHom_of_stableHsymm, TauCeti.SymmetricFunction.specialization_of,
          TauCeti.SymmetricFunction.specialization_of,
          TauCeti.coe_stableSymmetricProj_stableHsymm,
          TauCeti.coe_stableSymmetricProj_stableHsymm, hmap, MvPolynomial.map_hsymm]
    have hx := DFunLike.congr_fun hhom (DirectSum.of _ n (stableSchur ℤ lam))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hmap,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.map_schurPoly] at hx
    rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur]
    exact hx
private lemma biSymIntHom_mulXY (R : Type*) [CommRing R] (x : TauCeti.SymmetricFunction ℤ) :
    biSymIntHom R (mulXY ℤ x) = mulXY R (symIntHom R x) := by
  have hhom : (biSymIntHom R).comp (mulXY ℤ) = ((mulXY R).restrictScalars ℤ).comp (symIntHom R) :=
    TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        symIntHom_of_stableHsymm, mulXY_of_stableHsymm, mulXY_of_stableHsymm, map_sum]
      exact Finset.sum_congr rfl fun lam _ ↦ by
        rw [TauCeti.SymmetricFunction.biSchur_def, biSymIntHom_tmul,
          symIntHom_of_stableSchur, TauCeti.SymmetricFunction.biSchur_def]
  exact DFunLike.congr_fun hhom x
private lemma factorial_smul_stableSchur_int {n : ℕ} (lam : n.Partition) :
    (n.factorial : ℤ) • stableSchur ℤ lam =
      ∑ ρ : n.Partition, (((n.factorial / zPart ρ : ℕ) : ℤ) * spechtCharValue lam ρ) •
        stablePsumPartBases ℤ ρ := by
  refine sub_eq_zero.mp ((TauCeti.nondegenerate_stableHallInner (R := ℤ) (n := n)).1 _ fun g ↦ ?_)
  have hlin : stableHallInner ℤ n ((n.factorial : ℤ) • stableSchur ℤ lam -
      ∑ ρ : n.Partition, (((n.factorial / zPart ρ : ℕ) : ℤ) * spechtCharValue lam ρ) •
        stablePsumPartBases ℤ ρ) = 0 :=
    (stableSchurBasis ℤ n).ext fun mu ↦ by
      rw [TauCeti.stableSchurBasis_apply, LinearMap.zero_apply, map_sub, LinearMap.sub_apply,
        sub_eq_zero, map_smul, LinearMap.smul_apply, TauCeti.stableHallInner_stableSchur,
        map_sum, LinearMap.sum_apply]
      simp_rw [map_smul, LinearMap.smul_apply, TauCeti.stableHallInner_stablePsumPart_stableSchur,
        Int.cast_id, smul_eq_mul]
      have horth := TauCeti.symmetricCharacterTable_row_orthogonality lam mu
      simp only [TauCeti.symmetricCharacterTable_apply] at horth
      have hsum : ∑ ρ : n.Partition,
          ((n.factorial / zPart ρ : ℕ) : ℤ) * spechtCharValue lam ρ * spechtCharValue mu ρ =
          if lam = mu then (n.factorial : ℤ) else 0 := by simpa only [mul_assoc] using horth
      rw [hsum]; split_ifs <;> ring
  exact congr($hlin g)
private lemma mulXY_of_stableSchur_int {n : ℕ} (lam : n.Partition) :
    mulXY ℤ (DirectSum.of _ n (stableSchur ℤ lam)) =
      ∑ mu : n.Partition, ∑ nu : n.Partition,
        spechtKroneckerCoeff lam mu nu • biSchur ℤ mu nu := by
  refine TauCeti.SymmetricFunction.ext_biSchurCoeff fun {a b} α β ↦ ?_
  have hzmul (c x : ℤ) : c • x = c * x := by rw [zsmul_eq_mul, Int.cast_id]
  let ofn := DirectSum.of (fun k ↦ stableSymmetricSubmodule ℤ k) n
  let Φ : stableSymmetricSubmodule ℤ n →+ ℤ :=
    ((biHallInner ℤ (biSchur ℤ α β)).toAddMonoidHom.comp (mulXY ℤ).toAddMonoidHom).comp ofn
  have hΦ_psum (ρ : n.Partition) : Φ (stablePsumPartBases ℤ ρ) =
      hallInner ℤ (DirectSum.of _ a (stableSchur ℤ α))
        (DirectSum.of _ n (stablePsumPartBases ℤ ρ)) *
      hallInner ℤ (DirectSum.of _ b (stableSchur ℤ β))
        (DirectSum.of _ n (stablePsumPartBases ℤ ρ)) := by
    change biHallInner ℤ (biSchur ℤ α β) (mulXY ℤ (ofn (stablePsumPartBases ℤ ρ))) = _
    rw [TauCeti.SymmetricFunction.biSchur_def, mulXY_of_stablePsumPart, biHallInner_tmul]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℤ) ≠ 0) ?_
  rw [← biHallInner_biSchur_left α β (mulXY ℤ _)]
  change (n.factorial : ℤ) * Φ (stableSchur ℤ lam) = _
  rw [← hzmul, ← map_zsmul Φ, factorial_smul_stableSchur_int, map_sum Φ]
  simp_rw [map_zsmul Φ, hzmul, hΦ_psum, map_sum, map_nsmul, nsmul_eq_mul,
    TauCeti.SymmetricFunction.biSchurCoeff_biSchur, mul_ite, mul_one, mul_zero]
  by_cases ha : a = n
  · subst a
    by_cases hb : b = n
    · subst b
      have hchar (γ ρ : n.Partition) :
          hallInner ℤ (DirectSum.of _ n (stableSchur ℤ γ))
            (DirectSum.of _ n (stablePsumPartBases ℤ ρ)) = spechtCharValue γ ρ := by
        rw [TauCeti.SymmetricFunction.hallInner_comm, TauCeti.SymmetricFunction.hallInner_of_same,
          TauCeti.stableHallInner_stablePsumPart_stableSchur, Int.cast_id]
      have hsimp (m' n' : n.Partition) :
          (((⟨n, m'⟩ : Σ k : ℕ, k.Partition) = ⟨n, α⟩ ∧
            (⟨n, n'⟩ : Σ k : ℕ, k.Partition) = ⟨n, β⟩)) ↔ (m' = α ∧ n' = β) :=
        ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(Sigma.mk.inj_iff.mp h₁).2.eq, (Sigma.mk.inj_iff.mp h₂).2.eq⟩,
          fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl⟩⟩
      simp_rw [hchar, hsimp, ite_and]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, ← mul_assoc,
        ← TauCeti.factorial_mul_spechtKroneckerCoeff_eq_sum_spechtCharValue]
    · simp_rw [TauCeti.SymmetricFunction.hallInner_of_ne hb, mul_zero]
      rw [Finset.sum_const_zero, eq_comm, mul_eq_zero]; right
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h₂⟩ ↦ absurd (congrArg Sigma.fst h₂).symm hb
  · simp_rw [TauCeti.SymmetricFunction.hallInner_of_ne ha, zero_mul, mul_zero]
    rw [Finset.sum_const_zero, eq_comm, mul_eq_zero]; right
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun ⟨h₁, _⟩ ↦ absurd (congrArg Sigma.fst h₁).symm ha
@[simp, grind =] theorem mulXY_of_stableSchur {R : Type*} [CommRing R] {n : ℕ}
    (lam : n.Partition) :
    mulXY R (DirectSum.of _ n (stableSchur R lam)) =
      ∑ mu : n.Partition, ∑ nu : n.Partition,
        (spechtKroneckerCoeff lam mu nu : R) • biSchur R mu nu := by
  rw [← symIntHom_of_stableSchur R lam, ← biSymIntHom_mulXY, mulXY_of_stableSchur_int, map_sum]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_; rw [map_sum]; refine Finset.sum_congr rfl fun nu _ ↦ ?_
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul R, TauCeti.SymmetricFunction.biSchur_def,
    biSymIntHom_tmul, symIntHom_of_stableSchur, symIntHom_of_stableSchur,
    TauCeti.SymmetricFunction.biSchur_def]
@[grind =] theorem biHallInner_biSchur_mulXY_of_stableSchur {R : Type*} [CommRing R]
    {n a b : ℕ} (lam : n.Partition) (mu : a.Partition) (nu : b.Partition) :
    biHallInner R (biSchur R mu nu) (mulXY R (DirectSum.of _ n (stableSchur R lam))) =
      (diagramKroneckerCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) : R) := by
  rw [biHallInner_biSchur_left, mulXY_of_stableSchur, map_sum]
  simp_rw [map_sum, map_smul, TauCeti.SymmetricFunction.biSchurCoeff_biSchur, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases ha : a = n
  · subst a
    by_cases hb : b = n
    · subst b
      have hsimp (m' n' : n.Partition) :
          (((⟨n, m'⟩ : Σ k : ℕ, k.Partition) = ⟨n, mu⟩ ∧
            (⟨n, n'⟩ : Σ k : ℕ, k.Partition) = ⟨n, nu⟩)) ↔ (m' = mu ∧ n' = nu) :=
        ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(Sigma.mk.inj_iff.mp h₁).2.eq, (Sigma.mk.inj_iff.mp h₂).2.eq⟩,
          fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl⟩⟩
      simp_rw [hsimp, ite_and]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, TauCeti.diagramKroneckerCoeff_ofPartition]
    · rw [TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_right
        (by rw [card_ofPartition, card_ofPartition]; exact Ne.symm hb), Nat.cast_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨_, h₂⟩ ↦ absurd (congrArg Sigma.fst h₂).symm hb
  · rw [TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_left
      (by rw [card_ofPartition, card_ofPartition]; exact Ne.symm ha), Nat.cast_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun ⟨h₁, _⟩ ↦ absurd (congrArg Sigma.fst h₁).symm ha
/-- **Adjointness of `kroneckerMul` and `mulXY`**. -/
theorem hallInner_kroneckerMul {R : Type*} [CommRing R] (f g h : TauCeti.SymmetricFunction R) :
    hallInner R (kroneckerMul R f g) h = biHallInner R (f ⊗ₜ[R] g) (mulXY R h) := by
  let sb := schurBasis R
  have heq : (kroneckerMul R).compr₂ (hallInner R) =
      (TensorProduct.curry (biHallInner R)).compr₂ (LinearMap.lcomp R R (mulXY R).toLinearMap) :=
    sb.ext fun ⟨a, mu⟩ ↦ sb.ext fun ⟨b, nu⟩ ↦ sb.ext fun ⟨n, lam⟩ ↦ by
      change hallInner R (kroneckerMul R (sb ⟨a, mu⟩) (sb ⟨b, nu⟩)) (sb ⟨n, lam⟩) =
        biHallInner R (sb ⟨a, mu⟩ ⊗ₜ[R] sb ⟨b, nu⟩) (mulXY R (sb ⟨n, lam⟩))
      simp only [sb, TauCeti.SymmetricFunction.schurBasis_apply,
        ← TauCeti.SymmetricFunction.biSchur_def, biHallInner_biSchur_mulXY_of_stableSchur]
      obtain rfl | hab := eq_or_ne a b
      · rw [kroneckerMul_of_same]
        obtain rfl | han := eq_or_ne a n
        · rw [TauCeti.SymmetricFunction.hallInner_of_same,
            stableHallInner_stableKroneckerMul_stableSchur,
            TauCeti.diagramKroneckerCoeff_ofPartition, TauCeti.spechtKroneckerCoeff_rotate_right]
        · rw [TauCeti.SymmetricFunction.hallInner_of_ne han,
            TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_left
              (by rw [card_ofPartition, card_ofPartition]; exact han.symm), Nat.cast_zero]
      · rw [kroneckerMul_of_ne hab, map_zero, LinearMap.zero_apply,
          TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_right
            (by rw [card_ofPartition, card_ofPartition]; exact hab), Nat.cast_zero]
  exact congr($heq f g h)
@[simp, grind =] theorem comm_comp_mulXY (R : Type*) [CommRing R] :
    (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (mulXY R) = mulXY R :=
  TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mulXY_of_stableHsymm, map_sum]
    exact Finset.sum_congr rfl fun lam _ ↦ by
      rw [TauCeti.SymmetricFunction.biSchur_def, Algebra.TensorProduct.comm_tmul]
end MulXYAndBiHall

/-! ### 3. Littlewood–Richardson coefficients and plethystic substitution $f[X + Y + X Y]$ -/

section LittlewoodRichardsonAndAddMulXY
/-- **Diagram-indexed Littlewood–Richardson coefficient**
$c^{\mathrm{outer}}_{\mathrm{mid}_1, \mathrm{mid}_2} \in \mathbb{N}$. -/
noncomputable def lrCoeff (outer mid1 mid2 : YoungDiagram) : ℕ :=
  Nat.card (TauCeti.LRTableau mid1 outer mid2)
theorem lrCoeff_def (outer mid1 mid2 : YoungDiagram) :
    lrCoeff outer mid1 mid2 = Nat.card (TauCeti.LRTableau mid1 outer mid2) := (rfl)
theorem lrCoeff_eq_zero_of_card_ne {outer mid1 mid2 : YoungDiagram}
    (h : outer.card ≠ mid1.card + mid2.card) : lrCoeff outer mid1 mid2 = 0 :=
  @Nat.card_of_isEmpty _
    (TauCeti.isEmpty_lrTableau_of_card_ne (inner := mid1) (outer := outer) (μ := mid2) h)
theorem lrCoeff_eq_zero_of_not_le_left {outer mid1 mid2 : YoungDiagram}
    (h : ¬ mid1 ≤ outer) : lrCoeff outer mid1 mid2 = 0 :=
  @Nat.card_of_isEmpty _
    (TauCeti.isEmpty_lrTableau_of_not_le (inner := mid1) (outer := outer) (μ := mid2) h)
@[simp, grind =] theorem lrCoeff_bot_left (outer mid2 : YoungDiagram) :
    lrCoeff outer ⊥ mid2 = if outer = mid2 then 1 else 0 := by
  rw [lrCoeff_def, TauCeti.natCard_lrTableau_bot_left]; split_ifs <;> rfl
@[simp, grind =] theorem lrCoeff_bot_right (outer mid1 : YoungDiagram) :
    lrCoeff outer mid1 ⊥ = if outer = mid1 then 1 else 0 := by
  rw [lrCoeff_def, TauCeti.natCard_lrTableau_bot_right]; split_ifs <;> rfl
theorem schurSym_mul_schurSym {R : Type*} [CommRing R] (mid1 mid2 : YoungDiagram) :
    schurSym R mid1 * schurSym R mid2 =
      ∑ lam : (mid1.card + mid2.card).Partition,
        (lrCoeff (ofPartition lam) mid1 mid2 : R) •
          DirectSum.of _ (mid1.card + mid2.card) (stableSchur R lam) :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [map_mul, schurSym_def, schurSym_def, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
      TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_fin_shapePartition,
      TauCeti.schurPoly_fin_shapePartition,
      TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau, map_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableSchur, lrCoeff_def, Nat.cast_smul_eq_nsmul,
      TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
@[simp, grind =] theorem hallInner_schurSym_mul {R : Type*} [CommRing R]
    (outer mid1 mid2 : YoungDiagram) :
    hallInner R (schurSym R mid1 * schurSym R mid2) (schurSym R outer) =
      (lrCoeff outer mid1 mid2 : R) := by
  classical
  rw [schurSym_mul_schurSym, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, ← schurSym_ofPartition, hallInner_schurSym,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  obtain hcard | hne := eq_or_ne outer.card (mid1.card + mid2.card)
  · let p := outer.toPartition hcard
    have hp (lam : (mid1.card + mid2.card).Partition) : ofPartition lam = outer ↔ lam = p :=
      ⟨fun h ↦ YoungDiagram.ofPartition_injective
          (h.trans (YoungDiagram.ofPartition_toPartition hcard).symm),
        fun h ↦ by rw [h, YoungDiagram.ofPartition_toPartition]⟩
    simp_rw [hp]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ p) h,
      YoungDiagram.ofPartition_toPartition]
  · rw [lrCoeff_eq_zero_of_card_ne hne, Nat.cast_zero]
    exact Finset.sum_eq_zero fun lam _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ card_ofPartition lam) hne
theorem lrCoeff_comm (outer mid1 mid2 : YoungDiagram) :
    lrCoeff outer mid1 mid2 = lrCoeff outer mid2 mid1 :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← hallInner_schurSym_mul, ← hallInner_schurSym_mul, mul_comm]
theorem lrCoeff_eq_zero_of_not_le_right {outer mid1 mid2 : YoungDiagram}
    (h : ¬ mid2 ≤ outer) : lrCoeff outer mid1 mid2 = 0 := by
  rw [lrCoeff_comm]; exact lrCoeff_eq_zero_of_not_le_left h
private lemma eq_bot_of_card_eq_zero {D : YoungDiagram} (h : D.card = 0) : D = ⊥ := by
  ext x; simp [Finset.card_eq_zero.mp h]
theorem of_stableSkewSchur_eq_sum_subdiagrams {R : Type*} [CommRing R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) :
    DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) (outer.card - inner.card)
        (stableSkewSchur R inner outer) =
      ∑ σ ∈ outer.subdiagrams, (lrCoeff outer inner σ : R) • schurSym R σ := by
  classical
  refine ext_hallInner_schur fun m nu ↦ ?_
  let μ := ofPartition nu
  rw [schurSym_ofPartition, TauCeti.SymmetricFunction.hallInner_of_stableSkewSchur_left h,
    ← schurSym_def R outer, ← schurSym_def R inner, ← schurSym_ofPartition,
    TauCeti.SymmetricFunction.hallInner_comm, hallInner_schurSym_mul, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, hallInner_schurSym, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hμ : μ ∈ outer.subdiagrams
  · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hm ↦ absurd hμ hm]
  · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun hm ↦ absurd hm hμ,
      lrCoeff_eq_zero_of_not_le_right (mt YoungDiagram.mem_subdiagrams.mpr hμ), Nat.cast_zero]
theorem addXY_schurSym_eq_sum_lrCoeff {R : Type*} [CommRing R] (outer : YoungDiagram) :
    addXY R (schurSym R outer) =
      ∑ δ ∈ outer.subdiagrams, ∑ σ ∈ outer.subdiagrams,
        (lrCoeff outer δ σ : R) • (schurSym R δ ⊗ₜ[R] schurSym R σ) := by
  rw [TauCeti.SymmetricFunction.addXY_def, Bialgebra.comulAlgHom_apply, schurSym_def,
    TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  rw [← schurSym_def, of_stableSkewSchur_eq_sum_subdiagrams (YoungDiagram.mem_subdiagrams.mp hδ),
    TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.tmul_smul _ _ _
@[grind =] theorem biHallInner_biSchur_addXY_schurSym {R : Type*} [CommRing R]
    (outer mid1 mid2 : YoungDiagram) :
    biHallInner R (biSchur R (shapePartition mid1) (shapePartition mid2))
        (addXY R (schurSym R outer)) = (lrCoeff outer mid1 mid2 : R) := by
  classical
  rw [TauCeti.SymmetricFunction.biSchur_def, ← schurSym_def, ← schurSym_def,
    addXY_schurSym_eq_sum_lrCoeff, map_sum]
  simp_rw [map_sum, map_smul, biHallInner_tmul, hallInner_schurSym, smul_eq_mul,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
  split_ifs with h1 h2
  · rfl
  · rw [lrCoeff_eq_zero_of_not_le_right (mt YoungDiagram.mem_subdiagrams.mpr h2), Nat.cast_zero]
  · rw [lrCoeff_eq_zero_of_not_le_left (mt YoungDiagram.mem_subdiagrams.mpr h1), Nat.cast_zero]
theorem hallInner_mul_eq_biHallInner_addXY {R : Type*} [CommRing R]
    (f g h : TauCeti.SymmetricFunction R) :
    hallInner R (f * g) h = biHallInner R (f ⊗ₜ[R] g) (addXY R h) := by
  let sb := schurBasis R
  have heq : (LinearMap.mul R _).compr₂ (hallInner R) =
      (TensorProduct.curry (biHallInner R)).compr₂ (LinearMap.lcomp R R (addXY R).toLinearMap) :=
    sb.ext fun ⟨a, mu⟩ ↦ sb.ext fun ⟨b, nu⟩ ↦ sb.ext fun ⟨n, lam⟩ ↦ by
      change hallInner R (sb ⟨a, mu⟩ * sb ⟨b, nu⟩) (sb ⟨n, lam⟩) =
        biHallInner R (sb ⟨a, mu⟩ ⊗ₜ[R] sb ⟨b, nu⟩) (addXY R (sb ⟨n, lam⟩))
      simp only [sb, TauCeti.SymmetricFunction.schurBasis_apply, ← schurSym_ofPartition,
        hallInner_schurSym_mul]
      rw [show schurSym R (ofPartition mu) ⊗ₜ[R] schurSym R (ofPartition nu) =
          biSchur R (shapePartition (ofPartition mu)) (shapePartition (ofPartition nu)) by
          rw [TauCeti.SymmetricFunction.biSchur_def, ← schurSym_def, ← schurSym_def],
        biHallInner_biSchur_addXY_schurSym]
  exact congr($heq f g h)
/-- **Threefold Littlewood–Richardson coefficient**
$c^\gamma_{\zeta, \rho, \sigma} := \sum_{\eta \subseteq \gamma} c^\eta_{\zeta, \rho}\,
c^\gamma_{\eta, \sigma}$. -/
noncomputable def lrCoeff3 (γ ζ ρ σ : YoungDiagram) : ℕ :=
  ∑ η ∈ γ.subdiagrams, lrCoeff η ζ ρ * lrCoeff γ η σ
theorem lrCoeff3_def (γ ζ ρ σ : YoungDiagram) :
    lrCoeff3 γ ζ ρ σ = ∑ η ∈ γ.subdiagrams, lrCoeff η ζ ρ * lrCoeff γ η σ := (rfl)
@[simp, grind =] theorem hallInner_schurSym_mul_three {R : Type*} [CommRing R]
    (γ ζ ρ σ : YoungDiagram) :
    hallInner R (schurSym R ζ * schurSym R ρ * schurSym R σ) (schurSym R γ) =
      (lrCoeff3 γ ζ ρ σ : R) := by
  by_cases hσ : σ ≤ γ
  · rw [mul_comm (schurSym R ζ * schurSym R ρ) (schurSym R σ),
      TauCeti.SymmetricFunction.hallInner_comm, schurSym_def R γ, schurSym_def R σ,
      ← TauCeti.SymmetricFunction.hallInner_of_stableSkewSchur_left hσ,
      of_stableSkewSchur_eq_sum_subdiagrams hσ, map_sum, LinearMap.sum_apply, lrCoeff3_def,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, TauCeti.SymmetricFunction.hallInner_comm,
      hallInner_schurSym_mul, smul_eq_mul, lrCoeff_comm γ σ η, Nat.cast_mul, mul_comm]
  · have hzero : lrCoeff3 γ ζ ρ σ = 0 := by
      rw [lrCoeff3_def]
      exact Finset.sum_eq_zero fun _ _ ↦ by rw [lrCoeff_eq_zero_of_not_le_right hσ, mul_zero]
    rw [hzero, Nat.cast_zero, schurSym_mul_schurSym ζ ρ, Finset.sum_mul, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, ← schurSym_ofPartition,
      hallInner_schurSym_mul, lrCoeff_eq_zero_of_not_le_right hσ, Nat.cast_zero, smul_zero]
theorem lrCoeff3_comm_12 (γ ζ ρ σ : YoungDiagram) : lrCoeff3 γ ζ ρ σ = lrCoeff3 γ ρ ζ σ :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← hallInner_schurSym_mul_three, ← hallInner_schurSym_mul_three,
      mul_comm (schurSym ℤ ζ) (schurSym ℤ ρ)]
theorem lrCoeff3_comm_23 (γ ζ ρ σ : YoungDiagram) : lrCoeff3 γ ζ ρ σ = lrCoeff3 γ ζ σ ρ :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← hallInner_schurSym_mul_three, ← hallInner_schurSym_mul_three, mul_right_comm]
theorem lrCoeff3_eq_zero_of_card_ne {γ ζ ρ σ : YoungDiagram}
    (h : γ.card ≠ ζ.card + ρ.card + σ.card) : lrCoeff3 γ ζ ρ σ = 0 := by
  rw [lrCoeff3_def]; refine Finset.sum_eq_zero fun η _ ↦ ?_
  by_cases hη : η.card = ζ.card + ρ.card
  · rw [lrCoeff_eq_zero_of_card_ne fun hc ↦ h (hη ▸ hc), mul_zero]
  · rw [lrCoeff_eq_zero_of_card_ne hη, zero_mul]
theorem lrCoeff3_eq_zero_of_not_le_first {γ ζ ρ σ : YoungDiagram} (h : ¬ ζ ≤ γ) :
    lrCoeff3 γ ζ ρ σ = 0 := by
  rw [lrCoeff3_def]; refine Finset.sum_eq_zero fun η hη ↦ ?_
  rw [lrCoeff_eq_zero_of_not_le_left fun hζη ↦ h (hζη.trans (YoungDiagram.mem_subdiagrams.mp hη)),
    zero_mul]
@[simp, grind =] theorem lrCoeff3_bot_first (γ ρ σ : YoungDiagram) :
    lrCoeff3 γ ⊥ ρ σ = lrCoeff γ ρ σ :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← hallInner_schurSym_mul_three, schurSym_bot, one_mul, hallInner_schurSym_mul]
@[simp, grind =] theorem lrCoeff3_bot_third (γ ζ ρ : YoungDiagram) :
    lrCoeff3 γ ζ ρ ⊥ = lrCoeff γ ζ ρ := by
  rw [lrCoeff3_comm_23, lrCoeff3_comm_12, lrCoeff3_bot_first]
/-- **Plethystic bi-alphabet substitution $f \mapsto f[X + Y + X Y]$** into `BiSym R`. -/
noncomputable def addMulXY (R : Type*) [CommRing R] : TauCeti.SymmetricFunction R →ₐ[R] BiSym R :=
  plethysmAdd (addXY R) (mulXY R)
theorem addMulXY_def (R : Type*) [CommRing R] :
    addMulXY R = plethysmAdd (addXY R) (mulXY R) := (rfl)
@[simp, grind =] theorem addMulXY_of_stablePsum {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    addMulXY R (DirectSum.of _ n (stablePsum R hn)) =
      DirectSum.of _ n (stablePsum R hn) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] DirectSum.of _ n (stablePsum R hn) +
        DirectSum.of _ n (stablePsum R hn) ⊗ₜ[R] DirectSum.of _ n (stablePsum R hn) := by
  rw [addMulXY_def, TauCeti.SymmetricFunction.plethysmAdd_of_stablePsum,
    TauCeti.SymmetricFunction.addXY_of_stablePsum, mulXY_of_stablePsum]
@[simp, grind =] theorem comm_comp_addMulXY (R : Type*) [CommRing R] :
    (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (addMulXY R) = addMulXY R := by
  have hcomm_add : (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (addXY R) = addXY R :=
    TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        TauCeti.SymmetricFunction.addXY_of_stableHsymm, map_sum,
        ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Algebra.TensorProduct.comm_tmul, Prod.fst_swap, Prod.snd_swap]
  refine TauCeti.SymmetricFunction.algHom_ext_hsymm fun r ↦ ?_
  rw [AlgHom.comp_apply, addMulXY_def, TauCeti.SymmetricFunction.plethysmAdd_of_stableHsymm,
    map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, ← AlgHom.comp_apply, hcomm_add, ← AlgHom.comp_apply, comm_comp_mulXY]
end LittlewoodRichardsonAndAddMulXY

/-! ### 4. The Heisenberg product, adjointness, and Schur structure constants -/

section HeisenbergProduct
/-- **The Heisenberg (smash) product** $f \# g$ on `TauCeti.SymmetricFunction R`, given by
$f \# g = \sum_{(f), (g)} (f_{(1)} *_{\mathrm{K}} g_{(1)}) \cdot f_{(2)} \cdot g_{(2)}$. -/
noncomputable def heisenbergMul (R : Type*) [CommRing R] : TauCeti.SymmetricFunction R →ₗ[R]
      TauCeti.SymmetricFunction R →ₗ[R] TauCeti.SymmetricFunction R :=
  ((TensorProduct.map₂ (kroneckerMul R)
    (LinearMap.mul R (TauCeti.SymmetricFunction R))).compr₂
    (Algebra.TensorProduct.lmul' R).toLinearMap).compl₁₂ Coalgebra.comul Coalgebra.comul
theorem heisenbergMul_def (R : Type*) [CommRing R] (f g : TauCeti.SymmetricFunction R) :
    heisenbergMul R f g = Algebra.TensorProduct.lmul' R
      (TensorProduct.map₂ (kroneckerMul R) (LinearMap.mul R (TauCeti.SymmetricFunction R))
        (Coalgebra.comul f) (Coalgebra.comul g)) := (rfl)
private lemma heisenbergMul_schurSym_eq_sum_subdiagrams {R : Type*} [CommRing R]
    (α β : YoungDiagram) :
    heisenbergMul R (schurSym R α) (schurSym R β) =
      ∑ δ ∈ α.subdiagrams, ∑ σ ∈ α.subdiagrams, ∑ ε ∈ β.subdiagrams, ∑ ρ ∈ β.subdiagrams,
        ((lrCoeff α δ σ * lrCoeff β ε ρ : ℕ) : R) •
          (kroneckerMul R (schurSym R δ) (schurSym R ε) * (schurSym R σ * schurSym R ρ)) := by
  have hcomul (D : YoungDiagram) : Coalgebra.comul (R := R) (schurSym R D) =
      ∑ d ∈ D.subdiagrams, ∑ s ∈ D.subdiagrams,
        (lrCoeff D d s : R) • (schurSym R d ⊗ₜ[R] schurSym R s) := by
    rw [← Bialgebra.comulAlgHom_apply, ← TauCeti.SymmetricFunction.addXY_def,
      addXY_schurSym_eq_sum_lrCoeff]
  rw [heisenbergMul_def, hcomul α, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hcomul β, map_sum, map_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_smul,
    TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, LinearMap.mul_apply',
    Algebra.TensorProduct.lmul'_apply_tmul, Nat.cast_mul, mul_comm]
private lemma biHallInner_schurSym_tmul_mul {R : Type*} [CommRing R]
    (α β : YoungDiagram) (U V : BiSym R) :
    biHallInner R (schurSym R α ⊗ₜ[R] schurSym R β) (U * V) =
      ∑ δ ∈ α.subdiagrams, ∑ σ ∈ α.subdiagrams, ∑ ε ∈ β.subdiagrams, ∑ ρ ∈ β.subdiagrams,
        ((lrCoeff α δ σ * lrCoeff β ε ρ : ℕ) : R) *
          (biHallInner R (schurSym R δ ⊗ₜ[R] schurSym R ε) U *
            biHallInner R (schurSym R σ ⊗ₜ[R] schurSym R ρ) V) := by
  induction U using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    induction V using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, biHallInner_tmul,
        TauCeti.SymmetricFunction.hallInner_comm (schurSym R α),
        TauCeti.SymmetricFunction.hallInner_comm (schurSym R β),
        hallInner_mul_eq_biHallInner_addXY, hallInner_mul_eq_biHallInner_addXY,
        addXY_schurSym_eq_sum_lrCoeff, addXY_schurSym_eq_sum_lrCoeff,
        map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [map_smul, map_smul, biHallInner_tmul, biHallInner_tmul, biHallInner_tmul,
        biHallInner_tmul, TauCeti.SymmetricFunction.hallInner_comm u₁,
        TauCeti.SymmetricFunction.hallInner_comm v₁, TauCeti.SymmetricFunction.hallInner_comm u₂,
        TauCeti.SymmetricFunction.hallInner_comm v₂, smul_eq_mul, smul_eq_mul, Nat.cast_mul]
      ring
    | add x y hx hy =>
      rw [mul_add, map_add, hx, hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [map_add, mul_add, mul_add]
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_add, add_mul, mul_add]
/-- **Hall inner-product adjointness of `heisenbergMul` and `addMulXY`**:
$\langle f \# g,\, h \rangle = \langle f \otimes g,\, h[X + Y + X Y] \rangle$. -/
theorem hallInner_heisenbergMul {R : Type*} [CommRing R] (f g h : TauCeti.SymmetricFunction R) :
    hallInner R (heisenbergMul R f g) h = biHallInner R (f ⊗ₜ[R] g) (addMulXY R h) := by
  have hschur (α β γ : YoungDiagram) :
      hallInner R (heisenbergMul R (schurSym R α) (schurSym R β)) (schurSym R γ) =
        biHallInner R (schurSym R α ⊗ₜ[R] schurSym R β) (addMulXY R (schurSym R γ)) := by
    have hH (H : BiSym R) :
        biHallInner R (schurSym R α ⊗ₜ[R] schurSym R β)
            (Algebra.TensorProduct.productMap (mulXY R) (addXY R) H) =
          ∑ δ ∈ α.subdiagrams, ∑ σ ∈ α.subdiagrams, ∑ ε ∈ β.subdiagrams, ∑ ρ ∈ β.subdiagrams,
            ((lrCoeff α δ σ * lrCoeff β ε ρ : ℕ) : R) *
              biHallInner R (kroneckerMul R (schurSym R δ) (schurSym R ε) ⊗ₜ[R]
                (schurSym R σ * schurSym R ρ)) H := by
      induction H using TensorProduct.inductionOn with
      | tmul h₁ h₂ =>
        rw [Algebra.TensorProduct.productMap_apply_tmul, biHallInner_schurSym_tmul_mul]
        refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun σ _ ↦
          Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [← hallInner_kroneckerMul, ← hallInner_mul_eq_biHallInner_addXY, biHallInner_tmul]
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [map_add, mul_add]
    rw [addMulXY_def, TauCeti.SymmetricFunction.plethysmAdd_comm,
      TauCeti.SymmetricFunction.plethysmAdd_def, AlgHom.comp_apply,
      ← TauCeti.SymmetricFunction.addXY_def, hH, heisenbergMul_schurSym_eq_sum_subdiagrams,
      map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, hallInner_mul_eq_biHallInner_addXY, smul_eq_mul]
  let sb := schurBasis R
  have heq : (heisenbergMul R).compr₂ (hallInner R) =
      (TensorProduct.curry (biHallInner R)).compr₂
        (LinearMap.lcomp R R (addMulXY R).toLinearMap) :=
    sb.ext fun ⟨a, lam⟩ ↦ sb.ext fun ⟨b, mu⟩ ↦ sb.ext fun ⟨n, nu⟩ ↦ by
      change hallInner R (heisenbergMul R (sb ⟨a, lam⟩) (sb ⟨b, mu⟩)) (sb ⟨n, nu⟩) =
        biHallInner R (sb ⟨a, lam⟩ ⊗ₜ[R] sb ⟨b, mu⟩) (addMulXY R (sb ⟨n, nu⟩))
      simp only [sb, TauCeti.SymmetricFunction.schurBasis_apply, ← schurSym_ofPartition, hschur]
  exact congr($heq f g h)
/-- **Left multiplicative identity of `heisenbergMul`**: $1 \# f = f$. -/
@[simp, grind =] theorem heisenbergMul_one_left {R : Type*} [CommRing R]
    (f : TauCeti.SymmetricFunction R) : heisenbergMul R 1 f = f := by
  have hk1 (g₁ : TauCeti.SymmetricFunction R) :
      kroneckerMul R 1 g₁ = algebraMap R _ (Coalgebra.counit g₁) := by
    induction g₁ using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      obtain rfl | hn := eq_or_ne n 0
      · have huniq : (Finset.univ : Finset (Nat.Partition 0)) = {default} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_univ _, fun p _ ↦ Subsingleton.elim p _⟩
        have hx : DirectSum.of _ 0 x =
            ((stableSchurBasis R 0).repr x default) • (1 : TauCeti.SymmetricFunction R) := by
          conv_lhs => rw [← (stableSchurBasis R 0).sum_repr x]
          rw [huniq, Finset.sum_singleton, TauCeti.stableSchurBasis_apply,
            TauCeti.stableSchur_partition_zero, DirectSum.of_smul,
            TauCeti.SymmetricFunction.of_stableSymmetricOne]
        rw [hx, map_smul, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one,
          Algebra.algebraMap_eq_smul_one, ← TauCeti.SymmetricFunction.of_stableSymmetricOne,
          ← TauCeti.stableHsymm_zero, kroneckerMul_of_same, stableKroneckerMul_stableHsymm_left]
      · rw [← TauCeti.SymmetricFunction.of_stableSymmetricOne, kroneckerMul_of_ne hn.symm,
          TauCeti.SymmetricFunction.counit_of_ne_zero R hn, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have hstep (G : BiSym R) :
      Algebra.TensorProduct.lmul' R
          (TensorProduct.map₂ (kroneckerMul R) (LinearMap.mul R _) (1 ⊗ₜ[R] 1) G) =
        TensorProduct.lid R _ (Coalgebra.counit.rTensor _ G) := by
    induction G using TensorProduct.inductionOn with
    | tmul g₁ g₂ =>
      rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, LinearMap.mul_apply',
        Algebra.TensorProduct.lmul'_apply_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        hk1, one_mul, Algebra.smul_def]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  rw [heisenbergMul_def, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hstep,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
/-- **Commutativity of `heisenbergMul`**: $f \# g = g \# f$. -/
theorem heisenbergMul_comm {R : Type*} [CommRing R] (f g : TauCeti.SymmetricFunction R) :
    heisenbergMul R f g = heisenbergMul R g f :=
  ext_hallInner_right fun h ↦ by
    rw [hallInner_heisenbergMul, hallInner_heisenbergMul,
      ← biHallInner_swap (f ⊗ₜ[R] g) (addMulXY R h), Algebra.TensorProduct.comm_tmul]
    have hswap := DFunLike.congr_fun (comm_comp_addMulXY R) h
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hswap; rw [hswap]
/-- **Right multiplicative identity of `heisenbergMul`**: $f \# 1 = f$. -/
@[simp, grind =] theorem heisenbergMul_one_right {R : Type*} [CommRing R]
    (f : TauCeti.SymmetricFunction R) : heisenbergMul R f 1 = f := by
  rw [heisenbergMul_comm, heisenbergMul_one_left]
/-- **Heisenberg structure constant** $h^\gamma_{\alpha, \beta} \in \mathbb{N}$. -/
noncomputable def heisenbergCoeff (α β γ : YoungDiagram) : ℕ :=
  (hallInner ℤ (heisenbergMul ℤ (schurSym ℤ α) (schurSym ℤ β)) (schurSym ℤ γ)).toNat
theorem heisenbergCoeff_def (α β γ : YoungDiagram) : heisenbergCoeff α β γ =
      (hallInner ℤ (heisenbergMul ℤ (schurSym ℤ α) (schurSym ℤ β)) (schurSym ℤ γ)).toNat := (rfl)
private lemma hallInner_kroneckerMul_schurSym_mul_schurSym {R : Type*} [CommRing R]
    (δ ε σ ρ γ : YoungDiagram) :
    hallInner R (kroneckerMul R (schurSym R δ) (schurSym R ε) * (schurSym R σ * schurSym R ρ))
        (schurSym R γ) =
      ∑ ζ ∈ γ.subdiagrams, ((diagramKroneckerCoeff δ ε ζ * lrCoeff3 γ ζ ρ σ : ℕ) : R) := by
  classical
  obtain hcard | hne := eq_or_ne δ.card ε.card
  · have hε : schurSym R ε =
        DirectSum.of _ δ.card (stableSchur R (ε.toPartition hcard.symm)) := by
      conv_lhs => rw [← YoungDiagram.ofPartition_toPartition hcard.symm]
      exact schurSym_ofPartition _
    rw [schurSym_def R δ, hε, kroneckerMul_of_same, stableKroneckerMul_stableSchur,
      map_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply]
    have hlhs (nu : δ.card.Partition) :
        hallInner R (DirectSum.of _ δ.card
            ((spechtKroneckerCoeff (shapePartition δ) (ε.toPartition hcard.symm) nu : R) •
              stableSchur R nu) * (schurSym R σ * schurSym R ρ)) (schurSym R γ) =
          (diagramKroneckerCoeff δ ε (ofPartition nu) : R) *
            (lrCoeff3 γ (ofPartition nu) ρ σ : R) := by
      rw [DirectSum.of_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        ← schurSym_ofPartition, mul_comm (schurSym R σ) (schurSym R ρ), ← mul_assoc,
        hallInner_schurSym_mul_three, smul_eq_mul,
        TauCeti.diagramKroneckerCoeff_of_card_eq rfl hcard.symm (card_ofPartition nu),
        TauCeti.toPartition_eq_shapePartition, YoungDiagram.toPartition_ofPartition]
    simp_rw [hlhs]
    rw [← Finset.sum_filter_of_ne (p := fun nu ↦ ofPartition nu ≤ γ) fun nu _ hnz ↦ by
      by_contra hle
      exact hnz (by rw [lrCoeff3_eq_zero_of_not_le_first hle, Nat.cast_zero, mul_zero])]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun ζ ↦ ζ.card = δ.card) fun ζ _ hnz ↦ by
      by_contra hc
      exact hnz (by rw [TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_outer (Ne.symm hc),
        zero_mul, Nat.cast_zero])]
    exact Finset.sum_bij'
      (fun ζ hζ ↦ ζ.toPartition (Finset.mem_filter.mp hζ).2) (fun nu _ ↦ ofPartition nu)
      (fun ζ hζ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [YoungDiagram.ofPartition_toPartition]
        exact YoungDiagram.mem_subdiagrams.mp (Finset.mem_filter.mp hζ).1⟩)
      (fun nu hnu ↦ Finset.mem_filter.mpr
        ⟨YoungDiagram.mem_subdiagrams.mpr (Finset.mem_filter.mp hnu).2, card_ofPartition nu⟩)
      (fun _ _ ↦ YoungDiagram.ofPartition_toPartition _)
      (fun _ _ ↦ YoungDiagram.ofPartition_injective (YoungDiagram.ofPartition_toPartition _))
      (fun _ _ ↦ by rw [YoungDiagram.ofPartition_toPartition, Nat.cast_mul])
  · rw [schurSym_def R δ, schurSym_def R ε, kroneckerMul_of_ne hne, zero_mul, map_zero,
      LinearMap.zero_apply]
    exact (Finset.sum_eq_zero fun _ _ ↦ by
      rw [TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_left hne, zero_mul, Nat.cast_zero]).symm
private lemma hallInner_heisenbergMul_schurSym_eq_sum {R : Type*} [CommRing R]
    (α β γ : YoungDiagram) :
    hallInner R (heisenbergMul R (schurSym R α) (schurSym R β)) (schurSym R γ) =
      ∑ δ ∈ α.subdiagrams, ∑ σ ∈ α.subdiagrams, ∑ ε ∈ β.subdiagrams,
        ∑ ρ ∈ β.subdiagrams, ∑ ζ ∈ γ.subdiagrams,
          ((diagramKroneckerCoeff δ ε ζ * lrCoeff α δ σ *
            lrCoeff β ε ρ * lrCoeff3 γ ζ ρ σ : ℕ) : R) := by
  rw [heisenbergMul_schurSym_eq_sum_subdiagrams, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, hallInner_kroneckerMul_schurSym_mul_schurSym, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
/-- **Explicit five-diagram Littlewood–Richardson–Kronecker expansion** of `heisenbergCoeff`
(Ying 2022, Lemma 4.2). -/
theorem heisenbergCoeff_eq_sum (α β γ : YoungDiagram) : heisenbergCoeff α β γ =
      ∑ δ ∈ α.subdiagrams, ∑ σ ∈ α.subdiagrams, ∑ ε ∈ β.subdiagrams,
        ∑ ρ ∈ β.subdiagrams, ∑ ζ ∈ γ.subdiagrams,
          diagramKroneckerCoeff δ ε ζ * lrCoeff α δ σ * lrCoeff β ε ρ * lrCoeff3 γ ζ ρ σ := by
  rw [heisenbergCoeff_def, hallInner_heisenbergMul_schurSym_eq_sum]
  exact_mod_cast Int.toNat_natCast _
theorem heisenbergCoeff_eq_sum_filter (α β γ : YoungDiagram) : heisenbergCoeff α β γ =
      ∑ δ ∈ α.subdiagrams,
        ∑ σ ∈ α.subdiagrams.filter (fun σ ↦ α.card = δ.card + σ.card),
          ∑ ε ∈ β.subdiagrams.filter (fun ε ↦ δ.card = ε.card),
            ∑ ρ ∈ β.subdiagrams.filter (fun ρ ↦ β.card = ε.card + ρ.card),
              ∑ ζ ∈ γ.subdiagrams.filter
                  (fun ζ ↦ ε.card = ζ.card ∧ γ.card = ζ.card + ρ.card + σ.card),
                diagramKroneckerCoeff δ ε ζ * lrCoeff α δ σ * lrCoeff β ε ρ * lrCoeff3 γ ζ ρ σ := by
  rw [heisenbergCoeff_eq_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with hσ
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    split_ifs with hε
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      split_ifs with hρ
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        split_ifs with hζ
        · rfl
        · push Not at hζ
          by_cases hεζ : ε.card = ζ.card
          · rw [lrCoeff3_eq_zero_of_card_ne (hζ hεζ), mul_zero]
          · rw [TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_right hεζ,
              zero_mul, zero_mul, zero_mul]
      · exact Finset.sum_eq_zero fun _ _ ↦ by rw [lrCoeff_eq_zero_of_card_ne hρ, mul_zero, zero_mul]
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_left hε, zero_mul, zero_mul, zero_mul]
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [lrCoeff_eq_zero_of_card_ne hσ, mul_zero, zero_mul, zero_mul]
@[simp, grind =] theorem hallInner_heisenbergMul_schurSym {R : Type*} [CommRing R]
    (α β γ : YoungDiagram) :
    hallInner R (heisenbergMul R (schurSym R α) (schurSym R β)) (schurSym R γ) =
      (heisenbergCoeff α β γ : R) := by
  rw [hallInner_heisenbergMul_schurSym_eq_sum, heisenbergCoeff_eq_sum]; push_cast; rfl
theorem cast_heisenbergCoeff_eq_hallInner {R : Type*} [CommRing R] (α β γ : YoungDiagram) :
    (heisenbergCoeff α β γ : R) =
      hallInner R (heisenbergMul R (schurSym R α) (schurSym R β)) (schurSym R γ) :=
  (hallInner_heisenbergMul_schurSym α β γ).symm
@[grind =] theorem biHallInner_biSchur_addMulXY_schurSym {R : Type*} [CommRing R]
    (α β γ : YoungDiagram) :
    biHallInner R (biSchur R (shapePartition α) (shapePartition β)) (addMulXY R (schurSym R γ)) =
      (heisenbergCoeff α β γ : R) := by
  rw [TauCeti.SymmetricFunction.biSchur_def, ← schurSym_def, ← schurSym_def,
    ← hallInner_heisenbergMul, hallInner_heisenbergMul_schurSym]
@[grind =] theorem biHallInner_biSchur_addMulXY_of_stableSchur {R : Type*} [CommRing R]
    {a b c : ℕ} (lam : a.Partition) (mu : b.Partition) (nu : c.Partition) :
    biHallInner R (biSchur R lam mu) (addMulXY R (DirectSum.of _ c (stableSchur R nu))) =
      (heisenbergCoeff (ofPartition lam) (ofPartition mu) (ofPartition nu) : R) := by
  rw [TauCeti.SymmetricFunction.biSchur_def, ← schurSym_ofPartition, ← schurSym_ofPartition,
    ← schurSym_ofPartition, ← hallInner_heisenbergMul, hallInner_heisenbergMul_schurSym]
theorem heisenbergCoeff_comm (α β γ : YoungDiagram) :
    heisenbergCoeff α β γ = heisenbergCoeff β α γ :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← hallInner_heisenbergMul_schurSym, ← hallInner_heisenbergMul_schurSym, heisenbergMul_comm]
@[simp, grind =] theorem heisenbergCoeff_bot_left (β γ : YoungDiagram) :
    heisenbergCoeff ⊥ β γ = if β = γ then 1 else 0 :=
  Nat.cast_injective (R := ℤ) <| by
    rw [← hallInner_heisenbergMul_schurSym, schurSym_bot, heisenbergMul_one_left,
      hallInner_schurSym]
    split_ifs <;> simp
@[simp, grind =] theorem heisenbergCoeff_bot_right (α γ : YoungDiagram) :
    heisenbergCoeff α ⊥ γ = if α = γ then 1 else 0 := by
  rw [heisenbergCoeff_comm, heisenbergCoeff_bot_left]
private lemma card_eqs_of_summand_ne_zero {α β γ δ σ ε ρ ζ : YoungDiagram}
    (h : diagramKroneckerCoeff δ ε ζ * lrCoeff α δ σ * lrCoeff β ε ρ * lrCoeff3 γ ζ ρ σ ≠ 0) :
    δ.card = ε.card ∧ ε.card = ζ.card ∧ α.card = δ.card + σ.card ∧
      β.card = ε.card + ρ.card ∧ γ.card = ζ.card + ρ.card + σ.card := by
  have h123 := left_ne_zero_of_mul h
  have h12 := left_ne_zero_of_mul h123
  have h1 := left_ne_zero_of_mul h12
  exact ⟨by_contra fun hne ↦ h1 (TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_left hne),
    by_contra fun hne ↦ h1 (TauCeti.diagramKroneckerCoeff_eq_zero_of_card_ne_right hne),
    by_contra fun hne ↦ right_ne_zero_of_mul h12 (lrCoeff_eq_zero_of_card_ne hne),
    by_contra fun hne ↦ right_ne_zero_of_mul h123 (lrCoeff_eq_zero_of_card_ne hne),
    by_contra fun hne ↦ right_ne_zero_of_mul h (lrCoeff3_eq_zero_of_card_ne hne)⟩
theorem card_bounds_of_heisenbergCoeff_ne_zero {α β γ : YoungDiagram}
    (h : heisenbergCoeff α β γ ≠ 0) :
    max α.card β.card ≤ γ.card ∧ γ.card ≤ α.card + β.card := by
  rw [heisenbergCoeff_eq_sum] at h
  obtain ⟨δ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨σ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ε, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ρ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ζ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨_, _, _, _, _⟩ := card_eqs_of_summand_ne_zero h; omega
theorem heisenbergCoeff_eq_zero_of_lt_max {α β γ : YoungDiagram}
    (h : γ.card < max α.card β.card) : heisenbergCoeff α β γ = 0 :=
  by_contra fun hne ↦ not_le_of_gt h (card_bounds_of_heisenbergCoeff_ne_zero hne).1
theorem heisenbergCoeff_eq_zero_of_add_lt {α β γ : YoungDiagram}
    (h : α.card + β.card < γ.card) : heisenbergCoeff α β γ = 0 :=
  by_contra fun hne ↦ not_le_of_gt h (card_bounds_of_heisenbergCoeff_ne_zero hne).2
private lemma sum_five_ite {α β γ : YoungDiagram} (d₀ s₀ e₀ r₀ z₀ : YoungDiagram) (val : ℕ)
    (hd₀ : d₀ ∈ α.subdiagrams) (hs₀ : s₀ ∈ α.subdiagrams)
    (he₀ : e₀ ∈ β.subdiagrams) (hr₀ : r₀ ∈ β.subdiagrams) (hz₀ : z₀ ∈ γ.subdiagrams) :
    (∑ δ ∈ α.subdiagrams, ∑ σ ∈ α.subdiagrams, ∑ ε ∈ β.subdiagrams,
      ∑ ρ ∈ β.subdiagrams, ∑ ζ ∈ γ.subdiagrams,
        if δ = d₀ ∧ σ = s₀ ∧ ε = e₀ ∧ ρ = r₀ ∧ ζ = z₀ then val else 0) = val := by
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    hd₀, hs₀, he₀, hr₀, hz₀, ↓reduceIte]
private lemma eq_of_lrCoeff_bot_left_ne_zero {a b : YoungDiagram} (h : lrCoeff a ⊥ b ≠ 0) :
    b = a := by rw [lrCoeff_bot_left] at h; split_ifs at h with heq; exacts [heq.symm, absurd rfl h]
private lemma eq_of_lrCoeff_bot_right_ne_zero {a b : YoungDiagram} (h : lrCoeff a b ⊥ ≠ 0) :
    b = a := by
  rw [lrCoeff_bot_right] at h; split_ifs at h with heq; exacts [heq.symm, absurd rfl h]
/-- **Top-degree interpolation**: when $|\gamma| = |\alpha| + |\beta|$, `heisenbergCoeff α β γ`
equals `lrCoeff γ α β`. -/
theorem heisenbergCoeff_of_card_eq_add {α β γ : YoungDiagram}
    (hγ : γ.card = α.card + β.card) : heisenbergCoeff α β γ = lrCoeff γ α β := by
  have hk0 : diagramKroneckerCoeff ⊥ ⊥ ⊥ = 1 := by
    have hb : (⊥ : YoungDiagram) = ofPartition (_root_.Nat.Partition.indiscrete 0) :=
      (eq_bot_of_card_eq_zero (card_ofPartition _)).symm
    rw [hb, TauCeti.diagramKroneckerCoeff_ofPartition,
      TauCeti.spechtKroneckerCoeff_indiscrete_left]; simp only [↓reduceIte]
  rw [heisenbergCoeff_eq_sum]
  have hterm (δ σ ε ρ ζ : YoungDiagram) :
      diagramKroneckerCoeff δ ε ζ * lrCoeff α δ σ * lrCoeff β ε ρ * lrCoeff3 γ ζ ρ σ =
        if δ = ⊥ ∧ σ = α ∧ ε = ⊥ ∧ ρ = β ∧ ζ = ⊥ then lrCoeff γ α β else 0 := by
    split_ifs with hcond
    · obtain ⟨hd, hs, he, hr, hz⟩ := hcond; rw [hd, hs, he, hr, hz]
      simp only [hk0, lrCoeff_bot_left, ↓reduceIte, lrCoeff3_bot_first, lrCoeff_comm γ β α, one_mul]
    · by_contra hnz
      obtain ⟨_, _, _, _, _⟩ := card_eqs_of_summand_ne_zero hnz
      have hd : δ = ⊥ := eq_bot_of_card_eq_zero (by omega)
      have he : ε = ⊥ := eq_bot_of_card_eq_zero (by omega)
      have hz : ζ = ⊥ := eq_bot_of_card_eq_zero (by omega)
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
      have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
      rw [hd] at h2; rw [he] at h3
      exact hcond ⟨hd, eq_of_lrCoeff_bot_left_ne_zero h2, he, eq_of_lrCoeff_bot_left_ne_zero h3, hz⟩
  simp_rw [hterm]
  exact sum_five_ite ⊥ α ⊥ β ⊥ (lrCoeff γ α β) (YoungDiagram.bot_mem_subdiagrams α)
    (YoungDiagram.self_mem_subdiagrams α) (YoungDiagram.bot_mem_subdiagrams β)
    (YoungDiagram.self_mem_subdiagrams β) (YoungDiagram.bot_mem_subdiagrams γ)
/-- **Bottom-degree interpolation**: when $|\alpha| = |\beta| = |\gamma|$, `heisenbergCoeff α β γ`
equals `diagramKroneckerCoeff α β γ`. -/
theorem heisenbergCoeff_of_card_eq {α β γ : YoungDiagram}
    (hαβ : α.card = β.card) (hβγ : β.card = γ.card) :
    heisenbergCoeff α β γ = diagramKroneckerCoeff α β γ := by
  rw [heisenbergCoeff_eq_sum]
  have hterm (δ σ ε ρ ζ : YoungDiagram) :
      diagramKroneckerCoeff δ ε ζ * lrCoeff α δ σ * lrCoeff β ε ρ * lrCoeff3 γ ζ ρ σ =
        if δ = α ∧ σ = ⊥ ∧ ε = β ∧ ρ = ⊥ ∧ ζ = γ then diagramKroneckerCoeff α β γ else 0 := by
    split_ifs with hcond
    · obtain ⟨hd, hs, he, hr, hz⟩ := hcond; rw [hd, hs, he, hr, hz]
      simp only [lrCoeff_bot_right, ↓reduceIte, lrCoeff3_bot_third, mul_one]
    · by_contra hnz
      obtain ⟨_, _, _, _, _⟩ := card_eqs_of_summand_ne_zero hnz
      have hs : σ = ⊥ := eq_bot_of_card_eq_zero (by omega)
      have hr : ρ = ⊥ := eq_bot_of_card_eq_zero (by omega)
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
      have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
      have h4 := right_ne_zero_of_mul hnz
      rw [hs] at h2; rw [hr] at h3; rw [hr, hs, lrCoeff3_bot_third] at h4
      exact hcond ⟨eq_of_lrCoeff_bot_right_ne_zero h2, hs, eq_of_lrCoeff_bot_right_ne_zero h3, hr,
        eq_of_lrCoeff_bot_right_ne_zero h4⟩
  simp_rw [hterm]
  exact sum_five_ite α ⊥ β ⊥ γ (diagramKroneckerCoeff α β γ) (YoungDiagram.self_mem_subdiagrams α)
    (YoungDiagram.bot_mem_subdiagrams α) (YoungDiagram.self_mem_subdiagrams β)
    (YoungDiagram.bot_mem_subdiagrams β) (YoungDiagram.self_mem_subdiagrams γ)
/-- **Schur expansion of $s_\alpha \# s_\beta$** across degrees
$\max(|\alpha|, |\beta|) \le n \le |\alpha| + |\beta|$. -/
theorem heisenbergMul_schurSym {R : Type*} [CommRing R] (α β : YoungDiagram) :
    heisenbergMul R (schurSym R α) (schurSym R β) =
      ∑ n ∈ Finset.Icc (max α.card β.card) (α.card + β.card), ∑ γ : n.Partition,
        (heisenbergCoeff α β (ofPartition γ) : R) • DirectSum.of _ n (stableSchur R γ) := by
  refine ext_hallInner_schur fun m mu ↦ ?_
  rw [hallInner_heisenbergMul_schurSym, map_sum, LinearMap.sum_apply]
  have hinner (n : ℕ) : hallInner R (∑ γ : n.Partition,
      (heisenbergCoeff α β (ofPartition γ) : R) • DirectSum.of _ n (stableSchur R γ))
      (schurSym R (ofPartition mu)) =
      if n = m then (heisenbergCoeff α β (ofPartition mu) : R) else 0 := by
    rw [map_sum, LinearMap.sum_apply, schurSym_ofPartition mu]
    simp_rw [map_smul, LinearMap.smul_apply]
    obtain rfl | hne := eq_or_ne n m
    · simp_rw [TauCeti.SymmetricFunction.hallInner_of_same, TauCeti.stableHallInner_stableSchur,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp_rw [TauCeti.SymmetricFunction.hallInner_of_ne hne, smul_zero]
      rw [Finset.sum_const_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  simp_rw [hinner]
  by_cases hm : m ∈ Finset.Icc (max α.card β.card) (α.card + β.card)
  · simp only [Finset.sum_ite_eq', hm, ↓reduceIte]
  · simp only [Finset.sum_ite_eq', hm, ↓reduceIte]
    have hz : heisenbergCoeff α β (ofPartition mu) = 0 := by_contra fun hne ↦ hm <| by
      have hb := card_bounds_of_heisenbergCoeff_ne_zero hne
      rw [card_ofPartition] at hb; exact Finset.mem_Icc.mpr hb
    rw [hz, Nat.cast_zero]
private lemma hallInner_heisenbergMul_assoc_of_stablePsumPart {R : Type*} [CommRing R]
    (f g k : TauCeti.SymmetricFunction R) {n : ℕ} (ρ : n.Partition) :
    hallInner R (heisenbergMul R (heisenbergMul R f g) k)
        (DirectSum.of _ n (stablePsumPartBases R ρ)) =
      hallInner R (heisenbergMul R f (heisenbergMul R g k))
        (DirectSum.of _ n (stablePsumPartBases R ρ)) := by
  let lhs := hallInner R (heisenbergMul R (heisenbergMul R f g) k)
  let rhs := hallInner R (heisenbergMul R f (heisenbergMul R g k))
  have hgl {G : TauCeti.SymmetricFunction R} (hG : addMulXY R G = G ⊗ₜ[R] G) : lhs G = rhs G := by
    dsimp only [lhs, rhs]; rw [hallInner_heisenbergMul, hallInner_heisenbergMul, hG,
      biHallInner_tmul, biHallInner_tmul, hallInner_heisenbergMul, hallInner_heisenbergMul, hG,
      biHallInner_tmul, biHallInner_tmul, mul_assoc]
  have hprod (m : Multiset (TauCeti.SymmetricFunction R))
      (hm : ∀ x ∈ m, addMulXY R (1 + x) = (1 + x) ⊗ₜ[R] (1 + x)) (G : TauCeti.SymmetricFunction R)
      (hG : addMulXY R G = G ⊗ₜ[R] G) : lhs (G * m.prod) = rhs (G * m.prod) := by
    induction m using Multiset.induction_on generalizing G with
    | empty => rw [Multiset.prod_zero, mul_one]; exact hgl hG
    | cons a s ih =>
      have hGa : addMulXY R (G * (1 + a)) = (G * (1 + a)) ⊗ₜ[R] (G * (1 + a)) := by
        rw [map_mul, hG, hm a (Multiset.mem_cons_self a s), Algebra.TensorProduct.tmul_mul_tmul]
      have hsub : G * (a ::ₘ s).prod = G * (1 + a) * s.prod - G * s.prod := by
        rw [Multiset.prod_cons, mul_add, mul_one, add_mul, add_sub_cancel_left, mul_assoc]
      rw [hsub, map_sub, map_sub, ih (fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)) _ hGa,
        ih (fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)) _ hG]
  change lhs _ = rhs _
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases, ← one_mul (Multiset.prod _)]
  refine hprod _ (fun x hx ↦ ?_) 1 (by rw [map_one, Algebra.TensorProduct.one_def])
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_pmap.mp hx
  let pm : TauCeti.SymmetricFunction R :=
    DirectSum.of _ m (stablePsum R (Nat.pos_iff_ne_zero.mp (ρ.parts_pos hm)))
  change addMulXY R (1 + pm) = (1 + pm) ⊗ₜ[R] (1 + pm)
  rw [map_add, map_one, addMulXY_of_stablePsum, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_add, ← Algebra.TensorProduct.one_def, add_assoc (pm ⊗ₜ[R] 1),
    add_assoc 1 (1 ⊗ₜ[R] pm), add_left_comm (1 ⊗ₜ[R] pm) (pm ⊗ₜ[R] 1), ← add_assoc 1]
private lemma heisenbergMul_assoc_int (f g k : TauCeti.SymmetricFunction ℤ) :
    heisenbergMul ℤ (heisenbergMul ℤ f g) k = heisenbergMul ℤ f (heisenbergMul ℤ g k) := by
  have hzmul (c x : ℤ) : c • x = c * x := by rw [zsmul_eq_mul, Int.cast_id]
  refine ext_hallInner_schur fun n lam ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℤ) ≠ 0) ?_
  let ofn := DirectSum.of (fun m ↦ stableSymmetricSubmodule ℤ m) n
  let ΦL := (hallInner ℤ (heisenbergMul ℤ (heisenbergMul ℤ f g) k)).toAddMonoidHom.comp ofn
  let ΦR := (hallInner ℤ (heisenbergMul ℤ f (heisenbergMul ℤ g k))).toAddMonoidHom.comp ofn
  rw [schurSym_ofPartition]
  change (n.factorial : ℤ) * ΦL (stableSchur ℤ lam) = (n.factorial : ℤ) * ΦR (stableSchur ℤ lam)
  rw [← hzmul, ← hzmul, ← map_zsmul ΦL, ← map_zsmul ΦR,
    factorial_smul_stableSchur_int, map_sum ΦL, map_sum ΦR]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [map_zsmul ΦL, map_zsmul ΦR]
    exact congrArg (_ • ·) (hallInner_heisenbergMul_assoc_of_stablePsumPart f g k ρ)
private lemma symIntHom_heisenbergMul (R : Type*) [CommRing R]
    (x y : TauCeti.SymmetricFunction ℤ) :
    symIntHom R (heisenbergMul ℤ x y) = heisenbergMul R (symIntHom R x) (symIntHom R y) := by
  have hns (k : ℕ) (v : TauCeti.SymmetricFunction ℤ) :
      symIntHom R ((k : ℤ) • v) = (k : R) • symIntHom R v := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, map_add, ih, Nat.cast_succ, add_smul,
        one_smul]
  have hz (c : ℤ) (L : TauCeti.SymmetricFunction R →ₗ[R] TauCeti.SymmetricFunction R) (v) :
      (c • L) v = c • L v :=
    map_zsmul (AddMonoidHom.mk' (fun M : _ →ₗ[R] _ ↦ M v) fun _ _ ↦ rfl) c L
  have heq : (heisenbergMul ℤ).compr₂ (symIntHom R).toLinearMap =
      LinearMap.mk₂ ℤ (fun a b ↦ heisenbergMul R (symIntHom R a) (symIntHom R b))
        (fun _ _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by rw [map_zsmul, map_zsmul, hz]) (fun _ _ _ ↦ by rw [map_add, map_add])
        (fun _ _ _ ↦ by rw [map_zsmul, map_zsmul]) :=
    (schurBasis ℤ).ext fun ⟨a, lam⟩ ↦ (schurBasis ℤ).ext fun ⟨b, mu⟩ ↦ by
      change symIntHom R (heisenbergMul ℤ (schurBasis ℤ ⟨a, lam⟩) (schurBasis ℤ ⟨b, mu⟩)) =
        heisenbergMul R (symIntHom R (schurBasis ℤ ⟨a, lam⟩)) (symIntHom R (schurBasis ℤ ⟨b, mu⟩))
      rw [TauCeti.SymmetricFunction.schurBasis_apply, TauCeti.SymmetricFunction.schurBasis_apply,
        symIntHom_of_stableSchur, symIntHom_of_stableSchur, ← schurSym_ofPartition,
        ← schurSym_ofPartition, ← schurSym_ofPartition, ← schurSym_ofPartition,
        heisenbergMul_schurSym, heisenbergMul_schurSym, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [hns, symIntHom_of_stableSchur]
  exact congr($heq x y)
/-- **Associativity of `heisenbergMul`**: $(f \# g) \# k = f \# (g \# k)$. -/
theorem heisenbergMul_assoc {R : Type*} [CommRing R] (f g k : TauCeti.SymmetricFunction R) :
    heisenbergMul R (heisenbergMul R f g) k = heisenbergMul R f (heisenbergMul R g k) := by
  let sb := schurBasis R
  have heq : (heisenbergMul R).compr₂ (heisenbergMul R) =
      LinearMap.mk₂ R (fun a b ↦ (heisenbergMul R a).comp (heisenbergMul R b))
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.comp_apply])
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.comp_apply])
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.comp_apply])
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [LinearMap.comp_apply]) :=
    sb.ext fun ⟨a, lam⟩ ↦ sb.ext fun ⟨b, mu⟩ ↦ sb.ext fun ⟨c, nu⟩ ↦ by
      change heisenbergMul R (heisenbergMul R (sb ⟨a, lam⟩) (sb ⟨b, mu⟩)) (sb ⟨c, nu⟩) =
        heisenbergMul R (sb ⟨a, lam⟩) (heisenbergMul R (sb ⟨b, mu⟩) (sb ⟨c, nu⟩))
      simp only [sb, TauCeti.SymmetricFunction.schurBasis_apply, ← symIntHom_of_stableSchur R]
      rw [← symIntHom_heisenbergMul, ← symIntHom_heisenbergMul, ← symIntHom_heisenbergMul,
        ← symIntHom_heisenbergMul, heisenbergMul_assoc_int]
  exact congr($heq f g k)
/-- **Dual coassociativity of `addMulXY`** on `BiSym R`. -/
theorem addMulXY_coassoc {R : Type*} [CommRing R] (f g k h : TauCeti.SymmetricFunction R) :
    biHallInner R (heisenbergMul R f g ⊗ₜ[R] k) (addMulXY R h) =
      biHallInner R (f ⊗ₜ[R] heisenbergMul R g k) (addMulXY R h) := by
  rw [← hallInner_heisenbergMul, ← hallInner_heisenbergMul, heisenbergMul_assoc]
/-! ### 5. Concrete inhomogeneous witness: $s_{(1)} \# s_{(1)} = s_{(2)} + s_{(1,1)} + s_{(1)}$ -/
/-- **Explicit evaluation of $s_{(1)} \# s_{(1)}$**:
$s_{(1)} \# s_{(1)} = s_{(2)} + s_{(1,1)} + s_{(1)}$. -/
theorem heisenbergMul_schur_one_one (R : Type*) [CommRing R] : heisenbergMul R
      (DirectSum.of _ 1 (stableSchur R (_root_.Nat.Partition.indiscrete 1)))
      (DirectSum.of _ 1 (stableSchur R (_root_.Nat.Partition.indiscrete 1))) =
    DirectSum.of _ 2 (stableSchur R (_root_.Nat.Partition.indiscrete 2)) +
      DirectSum.of _ 2 (stableSchur R (TauCeti.Nat.Partition.ones 2)) +
      DirectSum.of _ 1 (stableSchur R (_root_.Nat.Partition.indiscrete 1)) := by
  let h1 : TauCeti.SymmetricFunction R := DirectSum.of _ 1 (stableHsymm R 1)
  have he1 : DirectSum.of _ 1 (stableEsymm R 1) = h1 := by
    have hr :=
      TauCeti.SymmetricFunction.sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm
        (R := R) 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.reduceSub, pow_zero, pow_one, TauCeti.stableHsymm_zero, TauCeti.stableEsymm_zero,
      TauCeti.SymmetricFunction.of_stableSymmetricOne, Nat.one_ne_zero, ↓reduceIte] at hr
    linear_combination -hr
  have hsq : h1 * h1 = DirectSum.of _ 2 (stableHsymm R 2) + DirectSum.of _ 2 (stableEsymm R 2) := by
    have hr :=
      TauCeti.SymmetricFunction.sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm
        (R := R) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.reduceSub, pow_zero, pow_one, neg_one_sq, TauCeti.stableHsymm_zero,
      TauCeti.stableEsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, he1,
      OfNat.ofNat_ne_zero, ↓reduceIte] at hr
    linear_combination -hr
  have hcomul : Coalgebra.comul (R := R) h1 = 1 ⊗ₜ[R] h1 + h1 ⊗ₜ[R] 1 := by
    dsimp only [h1]; rw [TauCeti.SymmetricFunction.comul_of_stableHsymm,
      Finset.Nat.sum_antidiagonal_succ', Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      TauCeti.stableHsymm_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, add_comm]
  rw [stableSchur_indiscrete_eq_stableHsymm, stableSchur_indiscrete_eq_stableHsymm R 2,
    stableSchur_ones_eq_stableEsymm, heisenbergMul_def]; conv_lhs => rw [hcomul]
  simp only [map_add, LinearMap.add_apply, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
    LinearMap.mul_apply', Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul]
  have hk11 : kroneckerMul R (1 : TauCeti.SymmetricFunction R) 1 = 1 := by
    rw [← TauCeti.SymmetricFunction.of_stableSymmetricOne, ← TauCeti.stableHsymm_zero,
      kroneckerMul_of_same, stableKroneckerMul_stableHsymm_left]
  have hk01 : kroneckerMul R (1 : TauCeti.SymmetricFunction R) h1 = 0 := by
    dsimp only [h1]; rw [← TauCeti.SymmetricFunction.of_stableSymmetricOne,
      kroneckerMul_of_ne (by decide : 0 ≠ 1)]
  have hk10 : kroneckerMul R h1 1 = 0 := by rw [kroneckerMul_comm, hk01]
  have hkuu : kroneckerMul R h1 h1 = h1 := by
    dsimp only [h1]; rw [kroneckerMul_of_same, stableKroneckerMul_stableHsymm_left]
  rw [hk11, hk01, hk10, hkuu, one_mul, zero_mul, add_zero, zero_add, hsq]
theorem heisenbergCoeff_one_one_two :
    heisenbergCoeff (ofPartition (_root_.Nat.Partition.indiscrete 1))
      (ofPartition (_root_.Nat.Partition.indiscrete 1))
      (ofPartition (_root_.Nat.Partition.indiscrete 2)) = 1 := by
  let p1 := ofPartition (_root_.Nat.Partition.indiscrete 1)
  have h := hallInner_heisenbergMul_schurSym (R := ℤ) p1 p1
    (ofPartition (_root_.Nat.Partition.indiscrete 2))
  simp only [p1, schurSym_ofPartition] at h; rw [heisenbergMul_schur_one_one] at h
  have hne := (TauCeti.stableHallInner_stableHsymm_two_ne_zero (R := ℤ)).1
  simp only [map_add, LinearMap.add_apply, TauCeti.SymmetricFunction.hallInner_of_same,
    TauCeti.SymmetricFunction.hallInner_of_ne (by decide : 1 ≠ 2),
    TauCeti.stableHallInner_stableSchur, ↓reduceIte, hne] at h
  exact Nat.cast_injective (by linarith : (1 : ℤ) = (heisenbergCoeff _ _ _ : ℤ)).symm
theorem heisenbergCoeff_one_one_ones_two :
    heisenbergCoeff (ofPartition (_root_.Nat.Partition.indiscrete 1))
      (ofPartition (_root_.Nat.Partition.indiscrete 1))
      (ofPartition (TauCeti.Nat.Partition.ones 2)) = 1 := by
  let p1 := ofPartition (_root_.Nat.Partition.indiscrete 1)
  have h := hallInner_heisenbergMul_schurSym (R := ℤ) p1 p1
    (ofPartition (TauCeti.Nat.Partition.ones 2))
  simp only [p1, schurSym_ofPartition] at h; rw [heisenbergMul_schur_one_one] at h
  have hne := (TauCeti.stableHallInner_stableHsymm_two_ne_zero (R := ℤ)).1.symm
  simp only [map_add, LinearMap.add_apply, TauCeti.SymmetricFunction.hallInner_of_same,
    TauCeti.SymmetricFunction.hallInner_of_ne (by decide : 1 ≠ 2),
    TauCeti.stableHallInner_stableSchur, ↓reduceIte, hne] at h
  exact Nat.cast_injective (by linarith : (1 : ℤ) = (heisenbergCoeff _ _ _ : ℤ)).symm
theorem heisenbergCoeff_one_one_one :
    heisenbergCoeff (ofPartition (_root_.Nat.Partition.indiscrete 1))
      (ofPartition (_root_.Nat.Partition.indiscrete 1))
      (ofPartition (_root_.Nat.Partition.indiscrete 1)) = 1 := by
  rw [heisenbergCoeff_of_card_eq rfl rfl, TauCeti.diagramKroneckerCoeff_ofPartition,
    TauCeti.spechtKroneckerCoeff_indiscrete_left]; simp only [↓reduceIte]
end HeisenbergProduct
end SymmetricFunction
