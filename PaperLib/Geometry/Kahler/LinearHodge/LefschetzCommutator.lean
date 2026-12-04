module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import PaperLib.Geometry.Kahler.LinearHodge.KahlerBidegree

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Lefschetz Operators and the $\mathfrak{sl}_2$-Commutation Relations

Constructs the degree-wise and global Lefschetz wedge operator `L = ω ∧ ·`, its Hermitian metric
adjoint `Λ = L*`, and the degree-counting Cartan operator `H = (k - n) · id` on
`TotalExteriorSpace K = ⨁_{k=0}^{2n} (ℂ ⊗[ℝ] ⋀^k V)`, proves bidegree shifts
`(p, q) ↦ (p ± 1, q ± 1)`, and establishes the exact `𝔰𝔩_2(ℂ)` commutation relations `[L, Λ] = H`,
`[H, L] = 2 L`, `[H, Λ] = -2 Λ`, and `IsSl2Triple H L Λ` (for `0 < dim_ℂ V`).

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.TotalExteriorSpace`, `realLefschetzMap`, `lefschetzMap`,
  `lambdaMap`, `lefschetzL`, `lefschetzLambda`, `lefschetzH`:
  degree-wise and global Lefschetz, dual Lefschetz, and Cartan degree-counting operators.
- `Geometry.Kahler.LinearHodge.lefschetzMap_mem_bidegreeSubspace`,
  `lambdaMap_mem_bidegreeSubspace`: `(±1, ±1)` bidegree shifts.
- `Geometry.Kahler.LinearHodge.lefschetzL_comp_lefschetzLambda_sub`,
  `lefschetzH_comp_lefschetzL_sub`, `lefschetzH_comp_lefschetzLambda_sub`,
  `isSelfAdjoint_lefschetzH`, `lefschetzOperators_sl2_commutation`:
  the exact `𝔰𝔩_2(ℂ)` commutation relations and `IsSl2Triple` realization.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace RealInnerProductSpace
  TensorProduct WithLp

namespace Geometry.Kahler.LinearHodge

/-! ### 4. Lefschetz $\mathfrak{sl}_2$-Representation (`L`, `Λ`, `H`) -/

section LefschetzSl2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Total complexified exterior space `⨁_{k=0}^{2n} ExteriorComplexSpace V k` equipped with
the orthogonal `L²` Hilbert space structure. -/
abbrev TotalExteriorSpace (K : KahlerVectorSpace V) : Type _ :=
  PiLp 2 (fun k : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V k.val)

/-- Real degree-`k` Lefschetz operator `x ↦ ω ∧ x : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^(k + 2) V`. -/
def realLefschetzMap (K : KahlerVectorSpace V) (k : ℕ) :
    ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^(k + 2) V :=
  (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) (Nat.add_comm 2 k))).toLinearMap ∘ₗ
    exteriorPower.wedge ℝ V 2 k K.kahlerBivector

theorem realLefschetzMap_def (K : KahlerVectorSpace V) (k : ℕ) :
    realLefschetzMap K k =
      (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) (Nat.add_comm 2 k))).toLinearMap ∘ₗ
        exteriorPower.wedge ℝ V 2 k K.kahlerBivector := by rfl

@[simp]
theorem coe_realLefschetzMap_apply (K : KahlerVectorSpace V) (k : ℕ) (x : ⋀[ℝ]^k V) :
    (realLefschetzMap K k x : _root_.ExteriorAlgebra ℝ V) =
      (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) * x := by
  simp [realLefschetzMap]

/-- Real dual Lefschetz contraction operator `Λ_k = (L_k)* : ⋀[ℝ]^(k + 2) V →ₗ[ℝ] ⋀[ℝ]^k V`. -/
def realLambdaMap (K : KahlerVectorSpace V) (k : ℕ) :
    ⋀[ℝ]^(k + 2) V →ₗ[ℝ] ⋀[ℝ]^k V :=
  LinearMap.adjoint (realLefschetzMap K k)

theorem realLambdaMap_def (K : KahlerVectorSpace V) (k : ℕ) :
    realLambdaMap K k = LinearMap.adjoint (realLefschetzMap K k) := by rfl

@[simp]
theorem inner_realLefschetzMap_eq (K : KahlerVectorSpace V) (k : ℕ)
    (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^(k + 2) V) :
    ⟪realLefschetzMap K k x, y⟫_ℝ = ⟪x, realLambdaMap K k y⟫_ℝ :=
  (LinearMap.adjoint_inner_right (realLefschetzMap K k) x y).symm

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ r : Fin (2 * n), f r =
      ∑ i : Fin n, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  have heq : ∑ r : Fin (2 * n), f r =
      ∑ p : Fin n × Fin 2, f (Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv p)) := by
    refine Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))).symm _ _
      fun r ↦ congrArg f (Fin.ext ?_)
    simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast, finProdFinEquiv_symm_apply]
    simp [finProdFinEquiv]
    omega
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  congr 1
  · exact congrArg f (Fin.ext (by simp [finProdFinEquiv]))
  · exact congrArg f (Fin.ext (by simp [finProdFinEquiv]; omega))

private lemma kahlerBivector_eq_sum_adapted (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ i : Fin K.complexDim,
      b ⟨2 * i.val + 1, by omega⟩ = K.J (b ⟨2 * i.val, by omega⟩)) :
    K.kahlerBivector = ∑ i : Fin K.complexDim,
      exteriorPower.ιMulti ℝ 2 ![b ⟨2 * i.val, by omega⟩, b ⟨2 * i.val + 1, by omega⟩] := by
  refine exteriorPower.ext_inner_ιMulti_two fun u w ↦ ?_
  rw [K.inner_kahlerBivector_ιMulti, sum_inner]
  simp only [exteriorPower.inner_ιMulti_two]
  have hterm : ∀ i : Fin K.complexDim,
      ⟪b ⟨2 * i.val, by omega⟩, u⟫_ℝ * ⟪b ⟨2 * i.val + 1, by omega⟩, w⟫_ℝ -
        ⟪b ⟨2 * i.val, by omega⟩, w⟫_ℝ * ⟪b ⟨2 * i.val + 1, by omega⟩, u⟫_ℝ =
      ⟪u, b ⟨2 * i.val, by omega⟩⟫_ℝ * ⟪b ⟨2 * i.val, by omega⟩, -K.J w⟫_ℝ +
        ⟪u, b ⟨2 * i.val + 1, by omega⟩⟫_ℝ * ⟪b ⟨2 * i.val + 1, by omega⟩, -K.J w⟫_ℝ := by
    intro i
    have h1 : ⟪b ⟨2 * i.val, by omega⟩, u⟫_ℝ = ⟪u, b ⟨2 * i.val, by omega⟩⟫_ℝ := real_inner_comm _ _
    have h2 : ⟪b ⟨2 * i.val + 1, by omega⟩, u⟫_ℝ = ⟪u, b ⟨2 * i.val + 1, by omega⟩⟫_ℝ :=
      real_inner_comm _ _
    rw [h1, h2]
    change ⟪u, b ⟨2 * i.val, by omega⟩⟫_ℝ * ⟪b ⟨2 * i.val + 1, by omega⟩, w⟫_ℝ -
        ⟪b ⟨2 * i.val, by omega⟩, w⟫_ℝ * ⟪u, b ⟨2 * i.val + 1, by omega⟩⟫_ℝ =
      ⟪u, b ⟨2 * i.val, by omega⟩⟫_ℝ * ⟪b ⟨2 * i.val, by omega⟩, -K.J w⟫_ℝ +
        ⟪u, b ⟨2 * i.val + 1, by omega⟩⟫_ℝ * ⟪b ⟨2 * i.val + 1, by omega⟩, -K.J w⟫_ℝ
    rw [hb i, inner_neg_right, inner_neg_right, K.inner_J_left, K.inner_J_right,
      K.inner_J_right, K.inner_J_J]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sum_fin_two_mul K.complexDim
    (fun r : Fin (2 * K.complexDim) ↦ ⟪u, b r⟫_ℝ * ⟪b r, -K.J w⟫_ℝ),
    b.sum_inner_mul_inner u (-K.J w), inner_neg_right, K.inner_J_right, neg_neg]

private lemma coe_realLefschetzMap_eq_sum (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ i : Fin K.complexDim,
      b ⟨2 * i.val + 1, by omega⟩ = K.J (b ⟨2 * i.val, by omega⟩))
    (k : ℕ) (x : ⋀[ℝ]^k V) :
    (realLefschetzMap K k x : _root_.ExteriorAlgebra ℝ V) =
      ∑ i : Fin K.complexDim,
        _root_.ExteriorAlgebra.ι ℝ (b ⟨2 * i.val, by omega⟩) *
          (_root_.ExteriorAlgebra.ι ℝ (b ⟨2 * i.val + 1, by omega⟩) * x) := by
  rw [coe_realLefschetzMap_apply, kahlerBivector_eq_sum_adapted K b hb, Submodule.coe_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (_root_.ExteriorAlgebra.ιMulti ℝ 2
      ![b ⟨2 * i.val, by omega⟩, b ⟨2 * i.val + 1, by omega⟩]) * (x : _root_.ExteriorAlgebra ℝ V) =
    _root_.ExteriorAlgebra.ι ℝ (b ⟨2 * i.val, by omega⟩) *
      (_root_.ExteriorAlgebra.ι ℝ (b ⟨2 * i.val + 1, by omega⟩) * x)
  rw [_root_.ExteriorAlgebra.ιMulti_succ_apply, _root_.ExteriorAlgebra.ιMulti_succ_apply,
    _root_.ExteriorAlgebra.ιMulti_zero_apply]
  simp [mul_assoc]

private lemma coe_realLambdaMap_eq_sum (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ i : Fin K.complexDim,
      b ⟨2 * i.val + 1, by omega⟩ = K.J (b ⟨2 * i.val, by omega⟩))
    (k : ℕ) (y : ⋀[ℝ]^(k + 2) V) :
    (realLambdaMap K k y : _root_.ExteriorAlgebra ℝ V) =
      ∑ i : Fin K.complexDim,
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
          (b.toBasis.coord ⟨2 * i.val + 1, by omega⟩)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
            (b.toBasis.coord ⟨2 * i.val, by omega⟩) y) := by
  let rhs : ⋀[ℝ]^(k + 2) V →ₗ[ℝ] ⋀[ℝ]^k V :=
    ∑ i : Fin K.complexDim,
      TauCeti.koszulDifferential (innerₗ V (b ⟨2 * i.val + 1, by omega⟩)) k ∘ₗ
        TauCeti.koszulDifferential (innerₗ V (b ⟨2 * i.val, by omega⟩)) (k + 1)
  have hadj : realLambdaMap K k = rhs := by
    refine LinearMap.ext fun z ↦
      InnerProductSpace.ext_inner_left_basis (b.toBasis.exteriorPower k) fun s ↦ ?_
    have hcomm1 : ⟪(b.toBasis.exteriorPower k) s, realLambdaMap K k z⟫_ℝ =
        ⟪realLefschetzMap K k ((b.toBasis.exteriorPower k) s), z⟫_ℝ :=
      (inner_realLefschetzMap_eq K k _ z).symm
    rw [hcomm1]
    have hL : realLefschetzMap K k (b.toBasis.exteriorPower k s) =
        ∑ i : Fin K.complexDim,
          TauCeti.ExteriorAlgebra.wedgeLeft (b ⟨2 * i.val, by omega⟩) (k + 1)
            (TauCeti.ExteriorAlgebra.wedgeLeft (b ⟨2 * i.val + 1, by omega⟩) k
              (b.toBasis.exteriorPower k s)) := by
      apply Subtype.ext
      rw [coe_realLefschetzMap_eq_sum K b hb]
      simp [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
    rw [hL, sum_inner]
    simp only [rhs, LinearMap.sum_apply, LinearMap.comp_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential,
      TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential]
  rw [hadj]
  simp only [rhs, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_sum,
    TauCeti.coe_koszulDifferential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : ∀ r : Fin (2 * K.complexDim), innerₗ V (b r) = b.toBasis.coord r := fun r ↦ by
    ext v; rw [innerₗ_apply_apply, b.toBasis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  rw [hc, hc]

omit [FiniteDimensional ℝ V] in
private lemma coe_ofEq_exteriorPower {a c : ℕ} (hac : a = c) (z : ⋀[ℝ]^a V) :
    (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hac) z : _root_.ExteriorAlgebra ℝ V) =
      (z : _root_.ExteriorAlgebra ℝ V) := by
  subst hac; rfl

private lemma realLefschetzMap_realLambdaMap_commutator (K : KahlerVectorSpace V) (k : ℕ)
    (x : ⋀[ℝ]^k V) :
    (if hk : 2 ≤ k then
      LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k - 2) + 2) V) (⋀[ℝ]^k V)
        (congrArg (⋀[ℝ]^· V) (by omega : (k - 2) + 2 = k))
        (realLefschetzMap K (k - 2)
          (realLambdaMap K (k - 2)
            (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k V) (⋀[ℝ]^((k - 2) + 2) V)
              (congrArg (⋀[ℝ]^· V) (by omega : k = (k - 2) + 2)) x)))
    else 0) -
    realLambdaMap K k (realLefschetzMap K k x) = (((k : ℤ) - K.complexDim) : ℝ) • x := by
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  let B := b.toBasis
  let Lhs : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V :=
    (if hk : 2 ≤ k then
      (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k - 2) + 2) V) (⋀[ℝ]^k V)
        (congrArg (⋀[ℝ]^· V) (by omega : (k - 2) + 2 = k))).toLinearMap ∘ₗ
        realLefschetzMap K (k - 2) ∘ₗ realLambdaMap K (k - 2) ∘ₗ
        (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k V) (⋀[ℝ]^((k - 2) + 2) V)
          (congrArg (⋀[ℝ]^· V) (by omega : k = (k - 2) + 2))).toLinearMap
    else 0) - realLambdaMap K k ∘ₗ realLefschetzMap K k
  let Rhs : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V := (((k : ℤ) - K.complexDim) : ℝ) • LinearMap.id
  suffices hLR : Lhs = Rhs by
    have hx := LinearMap.congr_fun hLR x
    simpa only [Lhs, Rhs, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.smul_apply, LinearMap.id_apply,
      apply_dite (fun (f : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V) ↦ f x),
      LinearMap.zero_apply] using hx
  refine (B.exteriorPower k).ext fun s ↦ ?_
  simp only [Lhs, Rhs, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.smul_apply, LinearMap.id_apply,
    apply_dite (fun (f : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V) ↦ f (B.exteriorPower k s)),
    LinearMap.zero_apply]
  apply Subtype.ext
  have hLΛ : ((if hk : 2 ≤ k then
      LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k - 2) + 2) V) (⋀[ℝ]^k V)
        (congrArg (⋀[ℝ]^· V) (by omega : (k - 2) + 2 = k))
        (realLefschetzMap K (k - 2)
          (realLambdaMap K (k - 2)
            (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k V) (⋀[ℝ]^((k - 2) + 2) V)
              (congrArg (⋀[ℝ]^· V) (by omega : k = (k - 2) + 2))
              (B.exteriorPower k s))))
      else 0 : ⋀[ℝ]^k V) : _root_.ExteriorAlgebra ℝ V) =
      ∑ i : Fin K.complexDim, ∑ j : Fin K.complexDim,
        _root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val, by omega⟩) *
          (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val + 1, by omega⟩) *
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
              (B.coord ⟨2 * j.val + 1, by omega⟩)
              (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
                (B.coord ⟨2 * j.val, by omega⟩) (B.ExteriorAlgebra s.val)))) := by
    split_ifs with hk
    · rw [coe_ofEq_exteriorPower (by omega), coe_realLefschetzMap_eq_sum K b hb,
        coe_realLambdaMap_eq_sum K b hb, coe_ofEq_exteriorPower (by omega)]
      simp only [Finset.mul_sum, B, OrthonormalBasis.coe_toBasis,
        ← _root_.ExteriorAlgebra.basis_eq_coe_basis]
    · rw [Submodule.coe_zero]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hcard : s.val.card < 2 := by rw [s.2]; omega
      have h0 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
          (B.coord ⟨2 * j.val + 1, by omega⟩)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
            (B.coord ⟨2 * j.val, by omega⟩) (B.ExteriorAlgebra s.val)) = 0 := by
        rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
        split_ifs with hj0
        · rw [LinearMap.map_smul_of_tower, TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
          split_ifs with hj1
          · have hsub : ({⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩} :
                Finset (Fin (2 * K.complexDim))) ⊆ s.val := by
              intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact hj0
              · exact (Finset.mem_erase.mp hj1).2
            have hcard2 : ({⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩} :
                Finset (Fin (2 * K.complexDim))).card = 2 := by
              rw [Finset.card_pair (by simp [Fin.ext_iff])]
            have := Finset.card_le_card hsub
            omega
          · simp
        · simp
      rw [h0, mul_zero, mul_zero]
  have hΛL : ((realLambdaMap K k (realLefschetzMap K k (B.exteriorPower k s)) : ⋀[ℝ]^k V) :
      _root_.ExteriorAlgebra ℝ V) =
      ∑ j : Fin K.complexDim, ∑ i : Fin K.complexDim,
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
          (B.coord ⟨2 * j.val + 1, by omega⟩)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
            (B.coord ⟨2 * j.val, by omega⟩)
            (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val, by omega⟩) *
              (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val + 1, by omega⟩) *
                (B.ExteriorAlgebra s.val)))) := by
    rw [coe_realLambdaMap_eq_sum K b hb, coe_realLefschetzMap_eq_sum K b hb]
    simp only [map_sum, B, OrthonormalBasis.coe_toBasis,
      ← _root_.ExteriorAlgebra.basis_eq_coe_basis]
  have hswap : ∀ (a₁ a₂ c₁ c₂ : Fin (2 * K.complexDim)) (S : Finset (Fin (2 * K.complexDim))),
      a₁ ≠ c₁ → a₁ ≠ c₂ → a₂ ≠ c₁ → a₂ ≠ c₂ →
      _root_.ExteriorAlgebra.ι ℝ (B a₁) * (_root_.ExteriorAlgebra.ι ℝ (B a₂) *
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord c₁)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord c₂)
            (B.ExteriorAlgebra S)))) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord c₁)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord c₂)
          (_root_.ExteriorAlgebra.ι ℝ (B a₁) * (_root_.ExteriorAlgebra.ι ℝ (B a₂) *
            (B.ExteriorAlgebra S)))) := by
    intro a₁ a₂ c₁ c₂ S h11 h12 h21 h22
    have hstep : ∀ (u v : Fin (2 * K.complexDim)) (y : _root_.ExteriorAlgebra ℝ V),
        u ≠ v →
        _root_.ExteriorAlgebra.ι ℝ (B u) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord v) y =
        -(CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord v)
          (_root_.ExteriorAlgebra.ι ℝ (B u) * y)) := by
      intro u v y huv
      have hcl := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℝ V))
        (B.coord v) (B u) y
      have hcoord : B.coord v (B u) = 0 := by simp [huv.symm]
      rw [hcoord, zero_smul, zero_sub] at hcl
      rw [hcl, neg_neg]
    rw [hstep a₂ c₁ _ h21, mul_neg, hstep a₁ c₁ _ h11, neg_neg,
      hstep a₂ c₂ _ h22, mul_neg, hstep a₁ c₂ _ h12, neg_neg]
  have hdiag : ∀ i : Fin K.complexDim,
      (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val, by omega⟩) *
        (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val + 1, by omega⟩) *
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
            (B.coord ⟨2 * i.val + 1, by omega⟩)
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
              (B.coord ⟨2 * i.val, by omega⟩) (B.ExteriorAlgebra s.val))))) -
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
        (B.coord ⟨2 * i.val + 1, by omega⟩)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
          (B.coord ⟨2 * i.val, by omega⟩)
          (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val, by omega⟩) *
            (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val + 1, by omega⟩) *
              (B.ExteriorAlgebra s.val))))) =
      ((if (⟨2 * i.val, by omega⟩ : Fin (2 * K.complexDim)) ∈ s.val then (1 : ℝ) else 0) +
        (if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ∈ s.val then (1 : ℝ) else 0) - 1) •
        B.ExteriorAlgebra s.val := by
    intro i
    set e₀ : Fin (2 * K.complexDim) := ⟨2 * i.val, by omega⟩
    set e₁ : Fin (2 * K.complexDim) := ⟨2 * i.val + 1, by omega⟩
    have h01 : e₀ ≠ e₁ := by simp [e₀, e₁, Fin.ext_iff]
    have h1 : _root_.ExteriorAlgebra.ι ℝ (B e₀) *
        (_root_.ExteriorAlgebra.ι ℝ (B e₁) *
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
              (B.ExteriorAlgebra s.val)))) =
        if e₀ ∈ s.val ∧ e₁ ∈ s.val then B.ExteriorAlgebra s.val else 0 := by
      have h1' := TauCeti.ExteriorAlgebra.ι_mul_ι_mul_contractLeft_contractLeft_coord_basis
        B h01.symm s.val
      simpa [and_comm] using h1'
    have hcl0 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
        (_root_.ExteriorAlgebra.ι ℝ (B e₀) * (_root_.ExteriorAlgebra.ι ℝ (B e₁) *
          B.ExteriorAlgebra s.val)) =
        _root_.ExteriorAlgebra.ι ℝ (B e₁) * B.ExteriorAlgebra s.val -
          _root_.ExteriorAlgebra.ι ℝ (B e₀) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
              (_root_.ExteriorAlgebra.ι ℝ (B e₁) * B.ExteriorAlgebra s.val) := by
      rw [CliffordAlgebra.contractLeft_ι_mul]; simp [e₀]
    have hcl01 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
        (_root_.ExteriorAlgebra.ι ℝ (B e₁) * B.ExteriorAlgebra s.val) =
        -(_root_.ExteriorAlgebra.ι ℝ (B e₁) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
            (B.ExteriorAlgebra s.val)) := by
      rw [CliffordAlgebra.contractLeft_ι_mul]
      have hc : B.coord e₀ (B e₁) = 0 := by simp [h01]
      rw [hc, zero_smul, zero_sub]
    have hcl10 : ∀ y : _root_.ExteriorAlgebra ℝ V,
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
          (_root_.ExteriorAlgebra.ι ℝ (B e₀) * y) =
        -(_root_.ExteriorAlgebra.ι ℝ (B e₀) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁) y) := fun y ↦ by
      rw [CliffordAlgebra.contractLeft_ι_mul]
      have hc : B.coord e₁ (B e₀) = 0 := by simp [h01.symm]
      rw [hc, zero_smul, zero_sub]
    have hcl11 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
        (_root_.ExteriorAlgebra.ι ℝ (B e₁) * B.ExteriorAlgebra s.val) =
        B.ExteriorAlgebra s.val - _root_.ExteriorAlgebra.ι ℝ (B e₁) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
            (B.ExteriorAlgebra s.val) := by
      rw [CliffordAlgebra.contractLeft_ι_mul]; simp [e₁]
    have h2 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
          (_root_.ExteriorAlgebra.ι ℝ (B e₀) * (_root_.ExteriorAlgebra.ι ℝ (B e₁) *
            B.ExteriorAlgebra s.val))) =
        if e₀ ∉ s.val ∧ e₁ ∉ s.val then B.ExteriorAlgebra s.val else 0 := by
      rw [hcl0, hcl01, mul_neg, sub_neg_eq_add, map_add, hcl11, hcl10,
        TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis B e₁ s.val,
        show _root_.ExteriorAlgebra.ι ℝ (B e₀) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
            (_root_.ExteriorAlgebra.ι ℝ (B e₁) *
              CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
                (B.ExteriorAlgebra s.val)) =
          _root_.ExteriorAlgebra.ι ℝ (B e₀) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
              (B.ExteriorAlgebra s.val) -
          _root_.ExteriorAlgebra.ι ℝ (B e₀) * (_root_.ExteriorAlgebra.ι ℝ (B e₁) *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₁)
              (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V)) (B.coord e₀)
                (B.ExteriorAlgebra s.val))) by
          rw [CliffordAlgebra.contractLeft_ι_mul]; simp [e₁, mul_sub],
        TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis B e₀ s.val, h1]
      by_cases he₀ : e₀ ∈ s.val <;> by_cases he₁ : e₁ ∈ s.val <;> simp [he₀, he₁]
    rw [h1, h2]
    by_cases he₀ : e₀ ∈ s.val <;> by_cases he₁ : e₁ ∈ s.val <;> simp [he₀, he₁]
  rw [Submodule.coe_sub, hLΛ, hΛL]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hoff : ∀ i : Fin K.complexDim,
      (∑ j : Fin K.complexDim,
        (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val, by omega⟩) *
          (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val + 1, by omega⟩) *
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
              (B.coord ⟨2 * j.val + 1, by omega⟩)
              (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
                (B.coord ⟨2 * j.val, by omega⟩) (B.ExteriorAlgebra s.val)))))) -
      (∑ j : Fin K.complexDim,
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
          (B.coord ⟨2 * j.val + 1, by omega⟩)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ V))
            (B.coord ⟨2 * j.val, by omega⟩)
            (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val, by omega⟩) *
              (_root_.ExteriorAlgebra.ι ℝ (B ⟨2 * i.val + 1, by omega⟩) *
                (B.ExteriorAlgebra s.val)))))) =
      ((if (⟨2 * i.val, by omega⟩ : Fin (2 * K.complexDim)) ∈ s.val then (1 : ℝ) else 0) +
        (if (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ∈ s.val then (1 : ℝ) else 0) - 1) •
        B.ExteriorAlgebra s.val := by
    intro i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · exact hdiag i
    · intro j _ hji
      have h11 : (⟨2 * i.val, by omega⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have h12 : (⟨2 * i.val, by omega⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * j.val, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have h21 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ≠
          ⟨2 * j.val + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      have h22 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ≠
          ⟨2 * j.val, by omega⟩ := by simp [Fin.ext_iff]; omega
      rw [hswap _ _ _ _ s.val h11 h12 h21 h22, sub_self]
    · simp
  rw [Finset.sum_congr rfl fun i _ ↦ hoff i, ← Finset.sum_smul]
  simp only [Submodule.coe_smul_of_tower, ← _root_.ExteriorAlgebra.basis_eq_coe_basis]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpair_s := sum_fin_two_mul K.complexDim (fun r : Fin (2 * K.complexDim) ↦
    if r ∈ s.val then (1 : ℝ) else 0)
  have hsum_s : ∑ r : Fin (2 * K.complexDim), (if r ∈ s.val then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      s.2, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_add_distrib, ← hpair_s, hsum_s]
  push_cast; rfl

private lemma realLefschetzMap_comm_lieMap (K : KahlerVectorSpace V) (k : ℕ) (x : ⋀[ℝ]^k V) :
    exteriorPower.lieMap (k + 2) K.J.toLinearMap (realLefschetzMap K k x) =
      realLefschetzMap K k (exteriorPower.lieMap k K.J.toLinearMap x) := by
  have h1 : ∀ {a b : ℕ} (hab : a = b) (y : ⋀[ℝ]^a V),
      exteriorPower.lieMap b K.J.toLinearMap
          (LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hab) y) =
        LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· V) hab)
          (exteriorPower.lieMap a K.J.toLinearMap y) := by
    rintro a _ rfl y; rfl
  rw [realLefschetzMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h1 (Nat.add_comm 2 k),
    exteriorPower.lieMap_wedge, K.kahlerBivector_def,
    K.J.lieMap_kahlerForm, map_zero, LinearMap.zero_apply, zero_add]
  rfl

private lemma complexifyL2_equivTensor {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (T : E →ₗ[ℝ] F) (x : ℂ ⊗[ℝ] E) :
    (T.toContinuousLinearMap).complexifyL2 (WithLp.complexificationEquivTensorLeft x) =
      WithLp.complexificationEquivTensorLeft (T.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [WithLp.complexificationEquivTensorLeft_tmul_ofRealLI, map_smul,
      WithLp.complexificationOfRealLI_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal,
      LinearMap.baseChange_tmul, WithLp.complexificationEquivTensorLeft_tmul_ofRealLI,
      WithLp.complexificationOfRealLI_apply]
    rfl
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

/-- The complexified degree-`k` Lefschetz operator
`L_k : ExteriorComplexSpace V k →L[ℂ] ExteriorComplexSpace V (k + 2)`. -/
def lefschetzMap (K : KahlerVectorSpace V) (k : ℕ) :
    ExteriorComplexSpace V k →L[ℂ] ExteriorComplexSpace V (k + 2) :=
  ((realLefschetzMap K k).toContinuousLinearMap).complexifyL2

theorem lefschetzMap_def (K : KahlerVectorSpace V) (k : ℕ) :
    lefschetzMap K k = ((realLefschetzMap K k).toContinuousLinearMap).complexifyL2 := by rfl

/-- The complexified degree-`k` dual Lefschetz operator
`Λ_k = L_k* : ExteriorComplexSpace V (k + 2) →L[ℂ] ExteriorComplexSpace V k`. -/
def lambdaMap (K : KahlerVectorSpace V) (k : ℕ) :
    ExteriorComplexSpace V (k + 2) →L[ℂ] ExteriorComplexSpace V k :=
  ContinuousLinearMap.adjoint (lefschetzMap K k)

theorem lambdaMap_def (K : KahlerVectorSpace V) (k : ℕ) :
    lambdaMap K k = ContinuousLinearMap.adjoint (lefschetzMap K k) := by rfl

theorem lambdaMap_eq_complexify (K : KahlerVectorSpace V) (k : ℕ) :
    lambdaMap K k = ((realLambdaMap K k).toContinuousLinearMap).complexifyL2 := by
  rw [lambdaMap, lefschetzMap, ContinuousLinearMap.adjoint_complexifyL2, realLambdaMap,
    LinearMap.adjoint_toContinuousLinearMap]

@[simp]
theorem inner_lefschetzMap_eq (K : KahlerVectorSpace V) (k : ℕ)
    (x : ExteriorComplexSpace V k) (y : ExteriorComplexSpace V (k + 2)) :
    ⟪lefschetzMap K k x, y⟫_ℂ = ⟪x, lambdaMap K k y⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (lefschetzMap K k) x y).symm

/-- `L_k` shifts bidegree `(p, q)` to `(p + 1, q + 1)`. -/
theorem lefschetzMap_mem_bidegreeSubspace (K : KahlerVectorSpace V) {k p q : ℕ}
    {z : ExteriorComplexSpace V k} (hz : z ∈ bidegreeSubspace K k p q) :
    lefschetzMap K k z ∈ bidegreeSubspace K (k + 2) (p + 1) (q + 1) := by
  by_cases hpq : p + q = k
  · rw [mem_bidegreeSubspace_iff] at hz ⊢
    obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective z
    simp only [LinearEquiv.symm_apply_apply] at hz ⊢
    rw [lefschetzMap, complexifyL2_equivTensor, LinearEquiv.symm_apply_apply,
      mem_bidegreeSubmodule_iff K (by omega)]
    have hcomm : (exteriorPower.lieMap (k + 2) K.J.toLinearMap).baseChange ℂ
        ((realLefschetzMap K k).baseChange ℂ x) =
        (realLefschetzMap K k).baseChange ℂ
          ((exteriorPower.lieMap k K.J.toLinearMap).baseChange ℂ x) := by
      change ((exteriorPower.lieMap (k + 2) K.J.toLinearMap).baseChange ℂ ∘ₗ
          (realLefschetzMap K k).baseChange ℂ) x =
        ((realLefschetzMap K k).baseChange ℂ ∘ₗ
          (exteriorPower.lieMap k K.J.toLinearMap).baseChange ℂ) x
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      congr 2; exact LinearMap.ext fun y ↦ realLefschetzMap_comm_lieMap K k y
    rw [hcomm, (mem_bidegreeSubmodule_iff K hpq x).mp hz, map_smul]
    congr 1; push_cast; ring
  · rw [mem_bidegreeSubspace_iff, bidegreeSubmodule_eq_bot K hpq] at hz
    have hz0 : z = 0 := WithLp.complexificationEquivTensorLeft.symm.injective (by simpa using hz)
    simp [hz0]

/-- `Λ_k` shifts bidegree `(p, q)` to `(p - 1, q - 1)`. -/
theorem lambdaMap_mem_bidegreeSubspace (K : KahlerVectorSpace V) {k p q : ℕ}
    {z : ExteriorComplexSpace V (k + 2)} (hz : z ∈ bidegreeSubspace K (k + 2) p q) :
    lambdaMap K k z ∈ bidegreeSubspace K k (p - 1) (q - 1) := by
  have hz_sum : lambdaMap K k z =
      ∑ r : Fin (k + 1), bidegreeProjection K k r.val (k - r.val) (lambdaMap K k z) := by
    have h1 := DFunLike.congr_fun (bidegreeDecomposition_exterior K k).2.2.1 (lambdaMap K k z)
    simpa using h1.symm
  rw [hz_sum]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  by_cases hr : r.val + 1 = p ∧ (k - r.val) + 1 = q
  · have hrp : r.val = p - 1 := by omega
    have hrq : k - r.val = q - 1 := by omega
    rw [hrq, hrp]
    exact Submodule.starProjection_apply_mem _ _
  · have hproj0 : bidegreeProjection K k r.val (k - r.val) (lambdaMap K k z) = 0 := by
      rw [bidegreeProjection_def]
      refine (Submodule.starProjection_apply_eq_zero_iff _).mpr fun w hw ↦ ?_
      rw [← inner_lefschetzMap_eq]
      have hLw := lefschetzMap_mem_bidegreeSubspace K hw
      have hne : (r.val + 1, (k - r.val) + 1) ≠ (p, q) := fun h ↦
        hr ⟨Prod.ext_iff.mp h |>.1, Prod.ext_iff.mp h |>.2⟩
      exact (bidegreeSubspace_orthogonal K (k + 2) hne).inner_eq hLw hz
    rw [hproj0]; exact Submodule.zero_mem _

private lemma piLp_single_smul {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℂ (β i)] (i : ι) (c : ℂ) (x : β i) :
    (PiLp.single 2 i (c • x) : PiLp 2 β) = c • (PiLp.single 2 i x : PiLp 2 β) := by
  ext j; simp only [PiLp.smul_apply]
  by_cases h : j = i
  · subst h; simp
  · have h0 : (PiLp.single 2 i (c • x) : PiLp 2 β) j = 0 :=
      PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) h (c • x)
    have h1 : (PiLp.single 2 i x : PiLp 2 β) j = 0 :=
      PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) h x
    rw [h0, h1, smul_zero]

private lemma piLp_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] (x : PiLp 2 β) :
    x = ∑ j : ι, (PiLp.single 2 j (x j) : PiLp 2 β) := by
  ext r
  have hsum : ∀ (S : Finset ι) (f : ι → PiLp 2 β),
      (∑ j ∈ S, f j) r = ∑ j ∈ S, (f j) r := fun S f ↦ by
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hsum, Finset.sum_eq_single r]
  · simp
  · intro j _ hjk; exact PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) hjk.symm (x j)
  · intro h; exact False.elim (h (Finset.mem_univ r))

private lemma piLp_inner_single_left {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℂ (β i)]
    (k : ι) (z : β k) (x : PiLp 2 β) :
    ⟪(PiLp.single 2 k z : PiLp 2 β), x⟫_ℂ = ⟪z, x k⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have h0 : (PiLp.single 2 k z : PiLp 2 β) j = 0 :=
      PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞)) hjk z
    rw [h0, inner_zero_left]
  · intro h; exact False.elim (h (Finset.mem_univ k))

private lemma piLp_inner_single_right {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, InnerProductSpace ℂ (β i)]
    (k : ι) (x : PiLp 2 β) (z : β k) :
    ⟪x, (PiLp.single 2 k z : PiLp 2 β)⟫_ℂ = ⟪x k, z⟫_ℂ := by
  rw [← inner_conj_symm, piLp_inner_single_left, inner_conj_symm]

/-- Canonical embedding of the degree-`k` component into `TotalExteriorSpace K`. -/
def singleExteriorCLM (K : KahlerVectorSpace V) (k : Fin (2 * K.complexDim + 1)) :
    ExteriorComplexSpace V k.val →L[ℂ] TotalExteriorSpace K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ PiLp.single 2 k z
      map_add' := fun _ _ ↦ PiLp.single_add 2 k
      map_smul' := fun c x ↦
        piLp_single_smul (β := fun j : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V j.val)
          k c x }

@[simp]
theorem singleExteriorCLM_apply (K : KahlerVectorSpace V) (k : Fin (2 * K.complexDim + 1))
    (z : ExteriorComplexSpace V k.val) :
    singleExteriorCLM K k z = PiLp.single 2 k z := by rfl

/-- Canonical projection of `TotalExteriorSpace K` onto its degree-`k` component. -/
def projExteriorCLM (K : KahlerVectorSpace V) (k : Fin (2 * K.complexDim + 1)) :
    TotalExteriorSpace K →L[ℂ] ExteriorComplexSpace V k.val :=
  PiLp.proj 2 (fun j : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V j.val) k

@[simp]
theorem projExteriorCLM_apply (K : KahlerVectorSpace V) (k : Fin (2 * K.complexDim + 1))
    (x : TotalExteriorSpace K) :
    projExteriorCLM K k x = x k := by rfl

/-- The global Lefschetz operator `L = ω ∧ · : TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K`. -/
def lefschetzL (K : KahlerVectorSpace V) :
    TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K :=
  ∑ j : Fin (2 * K.complexDim + 1),
    if h : j.val + 2 < 2 * K.complexDim + 1 then
      (singleExteriorCLM K ⟨j.val + 2, h⟩).comp ((lefschetzMap K j.val).comp (projExteriorCLM K j))
    else 0

theorem lefschetzL_def (K : KahlerVectorSpace V) :
    lefschetzL K = ∑ j : Fin (2 * K.complexDim + 1),
      if h : j.val + 2 < 2 * K.complexDim + 1 then
        (singleExteriorCLM K ⟨j.val + 2, h⟩).comp
          ((lefschetzMap K j.val).comp (projExteriorCLM K j))
      else 0 := by rfl

@[simp]
theorem lefschetzL_apply_single (K : KahlerVectorSpace V) (k : Fin (2 * K.complexDim + 1))
    (z : ExteriorComplexSpace V k.val) :
    lefschetzL K (PiLp.single 2 k z) =
      if h : k.val + 2 < 2 * K.complexDim + 1 then
        PiLp.single 2 ⟨k.val + 2, h⟩ (lefschetzMap K k.val z)
      else 0 := by
  simp only [lefschetzL, sum_apply]
  rw [Finset.sum_eq_single k]
  · split_ifs with h
    · simp only [ContinuousLinearMap.comp_apply, projExteriorCLM_apply, PiLp.single_eq_same]
      rw [singleExteriorCLM_apply]
    · simp
  · intro j _ hjk
    split_ifs with h
    · have h0 : projExteriorCLM K j (PiLp.single 2 k z) = 0 := by
        rw [projExteriorCLM_apply]
        exact PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞))
          (β := fun i : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V i.val) hjk z
      simp only [ContinuousLinearMap.comp_apply, h0, map_zero]
    · simp
  · intro h; exact False.elim (h (Finset.mem_univ k))

/-- The global dual Lefschetz operator
`Λ = L* : TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K`. -/
def lefschetzLambda (K : KahlerVectorSpace V) :
    TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K :=
  ContinuousLinearMap.adjoint (lefschetzL K)

theorem lefschetzLambda_def (K : KahlerVectorSpace V) :
    lefschetzLambda K = ContinuousLinearMap.adjoint (lefschetzL K) := by rfl

@[simp]
theorem lefschetzLambda_apply_single_add_two (K : KahlerVectorSpace V) (k : ℕ)
    (hk : k + 2 < 2 * K.complexDim + 1) (z : ExteriorComplexSpace V (k + 2)) :
    lefschetzLambda K (PiLp.single 2 ⟨k + 2, hk⟩ z) =
      PiLp.single 2 ⟨k, by omega⟩ (lambdaMap K k z) := by
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [lefschetzLambda, ContinuousLinearMap.adjoint_inner_right,
    piLp_inner_single_right, piLp_inner_single_right, ← inner_lefschetzMap_eq]
  have hLx : (lefschetzL K x) ⟨k + 2, hk⟩ = lefschetzMap K k (x ⟨k, by omega⟩) := by
    conv_lhs => rw [piLp_sum_single x, map_sum]
    have hsum : ∀ (S : Finset (Fin (2 * K.complexDim + 1)))
        (f : Fin (2 * K.complexDim + 1) → TotalExteriorSpace K),
        (∑ j ∈ S, f j) ⟨k + 2, hk⟩ = ∑ j ∈ S, (f j) ⟨k + 2, hk⟩ := fun S f ↦ by
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [ha, ih]
    rw [hsum, Finset.sum_eq_single ⟨k, by omega⟩]
    · simp only [lefschetzL_apply_single, hk, ↓reduceDIte, PiLp.single_eq_same]
    · intro j _ hj
      rw [lefschetzL_apply_single]
      split_ifs with hj2
      · have hne : (⟨k + 2, hk⟩ : Fin (2 * K.complexDim + 1)) ≠ ⟨j.val + 2, hj2⟩ := fun h ↦ by
          have hv : k + 2 = j.val + 2 := congrArg Fin.val h
          exact hj (Fin.ext (by dsimp; omega))
        exact PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞))
          (β := fun i : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V i.val)
          hne (lefschetzMap K j.val (x j))
      · rfl
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hLx]

@[simp]
theorem lefschetzLambda_apply_single_of_lt (K : KahlerVectorSpace V) (k : ℕ)
    (hk : k < 2) (hk' : k < 2 * K.complexDim + 1) (z : ExteriorComplexSpace V k) :
    lefschetzLambda K (PiLp.single 2 ⟨k, hk'⟩ z) = 0 := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [lefschetzLambda, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  conv_lhs => rw [piLp_sum_single x, map_sum]
  simp only [lefschetzL_apply_single, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj2
  · rw [piLp_inner_single_left]
    have hne : (⟨k, hk'⟩ : Fin (2 * K.complexDim + 1)) ≠ ⟨j.val + 2, hj2⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h0 : (PiLp.single 2 (⟨j.val + 2, hj2⟩ : Fin (2 * K.complexDim + 1))
        (lefschetzMap K j.val (x j)) : TotalExteriorSpace K) ⟨k, hk'⟩ = 0 :=
      PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞))
        (β := fun i : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V i.val)
        hne (lefschetzMap K j.val (x j))
    rw [h0, inner_zero_right]
  · simp

/-- The degree counting Cartan operator `H : TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K`,
acting on `⋀^k` by multiplication by `(k - n)`. -/
def lefschetzH (K : KahlerVectorSpace V) :
    TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K :=
  ∑ j : Fin (2 * K.complexDim + 1),
    (((j.val : ℂ) - K.complexDim) • (singleExteriorCLM K j).comp (projExteriorCLM K j))

theorem lefschetzH_def (K : KahlerVectorSpace V) :
    lefschetzH K = ∑ j : Fin (2 * K.complexDim + 1),
      (((j.val : ℂ) - K.complexDim) • (singleExteriorCLM K j).comp (projExteriorCLM K j)) := by rfl

@[simp]
theorem lefschetzH_apply_single (K : KahlerVectorSpace V) (k : Fin (2 * K.complexDim + 1))
    (z : ExteriorComplexSpace V k.val) :
    lefschetzH K (PiLp.single 2 k z) =
      (((k.val : ℂ) - K.complexDim) • PiLp.single 2 k z) := by
  simp only [lefschetzH, sum_apply, smul_apply]
  rw [Finset.sum_eq_single k]
  · simp only [ContinuousLinearMap.comp_apply, projExteriorCLM_apply, PiLp.single_eq_same,
      singleExteriorCLM_apply]
  · intro j _ hjk
    have h0 : projExteriorCLM K j (PiLp.single 2 k z) = 0 := by
      rw [projExteriorCLM_apply]
      exact PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞))
        (β := fun i : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V i.val) hjk z
    simp only [ContinuousLinearMap.comp_apply, h0, map_zero, smul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ k))

private lemma ext_single_totalExteriorSpace (K : KahlerVectorSpace V)
    (A B : TotalExteriorSpace K →L[ℂ] TotalExteriorSpace K)
    (h : ∀ (k : Fin (2 * K.complexDim + 1)) (z : ExteriorComplexSpace V k.val),
      A (PiLp.single 2 k z) = B (PiLp.single 2 k z)) :
    A = B := by
  ext x r
  conv_lhs => rw [piLp_sum_single x, map_sum]
  conv_rhs => rw [piLp_sum_single x, map_sum]
  have hsum : ∀ (S : Finset (Fin (2 * K.complexDim + 1)))
      (f : Fin (2 * K.complexDim + 1) → TotalExteriorSpace K),
      (∑ j ∈ S, f j) r = ∑ j ∈ S, (f j) r := fun S f ↦ by
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hsum, hsum]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun u ↦ u r) (h j (x j))

private lemma single_ofEq {K : KahlerVectorSpace V} {a b : ℕ} (hab : a = b)
    (ha : a < 2 * K.complexDim + 1) (hb : b < 2 * K.complexDim + 1)
    (z : ExteriorComplexSpace V a) :
    (PiLp.single 2 (⟨b, hb⟩ : Fin (2 * K.complexDim + 1))
        (cast (congrArg (ExteriorComplexSpace V) hab) z) : TotalExteriorSpace K) =
      PiLp.single 2 ⟨a, ha⟩ z := by
  subst hab; rfl

/-- CLM commutator identity `L ∘ Λ - Λ ∘ L = H` on `TotalExteriorSpace K`. -/
theorem lefschetzL_comp_lefschetzLambda_sub (K : KahlerVectorSpace V) :
    lefschetzL K ∘L lefschetzLambda K - lefschetzLambda K ∘L lefschetzL K = lefschetzH K := by
  refine ext_single_totalExteriorSpace K _ _ fun k z ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, lefschetzH_apply_single]
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective z
  set z := WithLp.complexificationEquivTensorLeft x
  have h1 : lefschetzL K (lefschetzLambda K (PiLp.single 2 k z)) =
      PiLp.single 2 k (WithLp.complexificationEquivTensorLeft
        ((if hk : 2 ≤ k.val then
          (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k.val - 2) + 2) V) (⋀[ℝ]^k.val V)
            (congrArg (⋀[ℝ]^· V) (by omega : (k.val - 2) + 2 = k.val))).toLinearMap.comp
            ((realLefschetzMap K (k.val - 2)).comp ((realLambdaMap K (k.val - 2)).comp
              (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k.val V) (⋀[ℝ]^((k.val - 2) + 2) V)
                (congrArg (⋀[ℝ]^· V) (by omega : k.val = (k.val - 2) + 2))).toLinearMap))
        else 0).baseChange ℂ x)) := by
    rcases k with ⟨kv, hkv⟩
    dsimp only
    split_ifs with hk
    · have hkm : kv - 2 + 2 = kv := by omega
      set m := kv - 2
      have hstep : ∀ (a : ℕ) (ha : a = m + 2) (ha_lt : a < 2 * K.complexDim + 1)
          (y : ℂ ⊗[ℝ] ⋀[ℝ]^a V),
          lefschetzL K (lefschetzLambda K (PiLp.single 2 ⟨a, ha_lt⟩
            (WithLp.complexificationEquivTensorLeft y))) =
          PiLp.single 2 ⟨a, ha_lt⟩ (WithLp.complexificationEquivTensorLeft
            (((LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^(m + 2) V) (⋀[ℝ]^a V)
                (congrArg (⋀[ℝ]^· V) ha.symm)).toLinearMap.comp
              ((realLefschetzMap K m).comp ((realLambdaMap K m).comp
                (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^a V) (⋀[ℝ]^(m + 2) V)
                  (congrArg (⋀[ℝ]^· V) ha)).toLinearMap))).baseChange ℂ y)) :=
        by
          rintro a rfl ha_lt y
          rw [lefschetzLambda_apply_single_add_two K m ha_lt, lefschetzL_apply_single,
            dite_eq_left ha_lt, lambdaMap_eq_complexify, lefschetzMap, complexifyL2_equivTensor,
            complexifyL2_equivTensor]
          simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
            LinearMap.id_comp, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      exact hstep kv hkm.symm hkv x
    · rw [LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero,
        lefschetzLambda_apply_single_of_lt K kv (by omega) hkv z, map_zero]
      conv_rhs => rw [← singleExteriorCLM_apply, map_zero]
  have h2 : lefschetzLambda K (lefschetzL K (PiLp.single 2 k z)) =
      PiLp.single 2 k (WithLp.complexificationEquivTensorLeft
        (((realLambdaMap K k.val).comp (realLefschetzMap K k.val)).baseChange ℂ x)) := by
    rw [lefschetzL_apply_single]
    split_ifs with htop
    · rw [lefschetzLambda_apply_single_add_two K k.val htop, lefschetzMap,
        lambdaMap_eq_complexify, complexifyL2_equivTensor, complexifyL2_equivTensor]
      have hcomp : ((realLambdaMap K k.val).baseChange ℂ)
          (((realLefschetzMap K k.val).baseChange ℂ) x) =
          ((realLambdaMap K k.val).comp (realLefschetzMap K k.val)).baseChange ℂ x := by
        change (((realLambdaMap K k.val).baseChange ℂ) ∘ₗ
          ((realLefschetzMap K k.val).baseChange ℂ)) x = _
        rw [← LinearMap.baseChange_comp]
      rw [hcomp]
    · rw [map_zero]
      have hzero : realLefschetzMap K k.val = 0 := by
        ext v
        have hfin : Module.finrank ℝ V < k.val + 2 := by rw [K.finrank_eq]; omega
        have h0 := exteriorPower.eq_zero_of_finrank_lt (k.val + 2) hfin
          (realLefschetzMap K k.val (exteriorPower.ιMulti ℝ k.val v))
        simp [h0]
      rw [hzero, LinearMap.comp_zero, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
      conv_rhs => rw [← singleExteriorCLM_apply, map_zero]
  have hsub_bc : ((LinearMap.baseChange ℂ
      (if hk : 2 ≤ k.val then
        (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k.val - 2) + 2) V) (⋀[ℝ]^k.val V)
          (congrArg (⋀[ℝ]^· V) (by omega : (k.val - 2) + 2 = k.val))).toLinearMap.comp
          ((realLefschetzMap K (k.val - 2)).comp ((realLambdaMap K (k.val - 2)).comp
            (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k.val V) (⋀[ℝ]^((k.val - 2) + 2) V)
              (congrArg (⋀[ℝ]^· V) (by omega : k.val = (k.val - 2) + 2))).toLinearMap))
      else 0)) x -
      (LinearMap.baseChange ℂ ((realLambdaMap K k.val).comp (realLefschetzMap K k.val))) x) =
      (LinearMap.baseChange ℂ
        ((if hk : 2 ≤ k.val then
          (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k.val - 2) + 2) V) (⋀[ℝ]^k.val V)
            (congrArg (⋀[ℝ]^· V) (by omega : (k.val - 2) + 2 = k.val))).toLinearMap.comp
            ((realLefschetzMap K (k.val - 2)).comp ((realLambdaMap K (k.val - 2)).comp
              (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k.val V) (⋀[ℝ]^((k.val - 2) + 2) V)
                (congrArg (⋀[ℝ]^· V) (by omega : k.val = (k.val - 2) + 2))).toLinearMap))
        else 0) - (realLambdaMap K k.val).comp (realLefschetzMap K k.val))) x := by
    rw [LinearMap.baseChange_sub, LinearMap.sub_apply]
  rw [h1, h2, ← PiLp.single_sub, ← map_sub, hsub_bc]
  have hlin : (if hk : 2 ≤ k.val then
      (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^((k.val - 2) + 2) V) (⋀[ℝ]^k.val V)
        (congrArg (⋀[ℝ]^· V) (by omega : (k.val - 2) + 2 = k.val))).toLinearMap.comp
        ((realLefschetzMap K (k.val - 2)).comp ((realLambdaMap K (k.val - 2)).comp
          (LinearEquiv.ofEq (R := ℝ) (⋀[ℝ]^k.val V) (⋀[ℝ]^((k.val - 2) + 2) V)
            (congrArg (⋀[ℝ]^· V) (by omega : k.val = (k.val - 2) + 2))).toLinearMap))
      else 0) - (realLambdaMap K k.val).comp (realLefschetzMap K k.val) =
      (((k.val : ℤ) - K.complexDim) : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    have hcomm := realLefschetzMap_realLambdaMap_commutator K k.val v
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    split_ifs with hk
    · rw [dite_eq_left hk] at hcomm
      exact hcomm
    · rw [dite_eq_right hk] at hcomm
      exact hcomm
  have hsmul_bc : (LinearMap.baseChange ℂ ((((k.val : ℤ) - K.complexDim) : ℝ) •
      (LinearMap.id : Module.End ℝ (⋀[ℝ]^k.val V)))) x =
      (((k.val : ℝ) - K.complexDim) : ℂ) • x := by
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
      LinearMap.id_apply]
    change ((((k.val : ℤ) - K.complexDim) : ℝ) : ℂ) • x = _
    push_cast; rfl
  rw [hlin, hsmul_bc, map_smul, piLp_single_smul]
  push_cast; rfl

/-- CLM commutator identity `H ∘ L - L ∘ H = 2 L` on `TotalExteriorSpace K`. -/
theorem lefschetzH_comp_lefschetzL_sub (K : KahlerVectorSpace V) :
    lefschetzH K ∘L lefschetzL K - lefschetzL K ∘L lefschetzH K = (2 : ℂ) • lefschetzL K := by
  refine ext_single_totalExteriorSpace K _ _ fun k z ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, lefschetzH_apply_single,
    map_smul, lefschetzL_apply_single]
  split_ifs with h
  · rw [lefschetzH_apply_single, ← sub_smul]
    congr 1; push_cast; ring
  · simp

/-- CLM commutator identity `H ∘ Λ - Λ ∘ H = -2 Λ` on `TotalExteriorSpace K`. -/
theorem lefschetzH_comp_lefschetzLambda_sub (K : KahlerVectorSpace V) :
    lefschetzH K ∘L lefschetzLambda K - lefschetzLambda K ∘L lefschetzH K =
      -((2 : ℂ) • lefschetzLambda K) := by
  refine ext_single_totalExteriorSpace K _ _ fun k z ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    lefschetzH_apply_single, map_smul]
  rcases Nat.lt_or_ge k.val 2 with hk2 | hk2
  · have hk_eq : k = ⟨k.val, k.isLt⟩ := Fin.ext rfl
    revert z; rw [hk_eq]; intro z
    rw [lefschetzLambda_apply_single_of_lt K k.val hk2 k.isLt z]; simp
  · set m := k.val - 2
    have hkm : m + 2 = k.val := by omega
    rw [← single_ofEq hkm.symm k.isLt (by omega) z,
      lefschetzLambda_apply_single_add_two K m (by omega), lefschetzH_apply_single,
      ← sub_smul, ← neg_smul]
    congr 1; dsimp [m]; rw [Nat.cast_sub hk2]; push_cast; ring

/-- The degree counting operator `H` is self-adjoint on `TotalExteriorSpace K`. -/
theorem isSelfAdjoint_lefschetzH (K : KahlerVectorSpace V) : IsSelfAdjoint (lefschetzH K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  conv_lhs => rw [piLp_sum_single x, piLp_sum_single y, map_sum]
  conv_rhs => rw [piLp_sum_single x, piLp_sum_single y]
  simp only [ContinuousLinearMap.coe_coe, map_sum, lefschetzH_apply_single, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piLp_inner_single_left]
  by_cases hij : j = i
  · subst hij; simp
  · rw [PiLp.single_eq_of_ne (p := (2 : ℝ≥0∞))
      (β := fun r : Fin (2 * K.complexDim + 1) ↦ ExteriorComplexSpace V r.val) hij (y i)]
    simp

/-- **Lefschetz $\mathfrak{sl}_2$-commutation relations**:
1. `[L, Λ] = H`,
2. `[H, L] = 2 L`,
3. `[H, Λ] = -2 Λ`,
4. For `0 < dim_ℂ V`, `(H, L, Λ)` forms an `IsSl2Triple` on `TotalExteriorSpace K`,
5. `Λ = L*` and `H = H*`. -/
theorem lefschetzOperators_sl2_commutation (K : KahlerVectorSpace V) :
    ⁅(lefschetzL K : Module.End ℂ (TotalExteriorSpace K)),
        (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))⁆ =
      (lefschetzH K : Module.End ℂ (TotalExteriorSpace K)) ∧
    ⁅(lefschetzH K : Module.End ℂ (TotalExteriorSpace K)),
        (lefschetzL K : Module.End ℂ (TotalExteriorSpace K))⁆ =
      (2 : ℂ) • (lefschetzL K : Module.End ℂ (TotalExteriorSpace K)) ∧
    ⁅(lefschetzH K : Module.End ℂ (TotalExteriorSpace K)),
        (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))⁆ =
      -((2 : ℂ) • (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))) ∧
    (0 < K.complexDim → @IsSl2Triple (Module.End ℂ (TotalExteriorSpace K))
      LieRing.ofAssociativeRing
      (lefschetzH K : Module.End ℂ (TotalExteriorSpace K))
      (lefschetzL K : Module.End ℂ (TotalExteriorSpace K))
      (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))) ∧
    lefschetzLambda K = ContinuousLinearMap.adjoint (lefschetzL K) ∧
    IsSelfAdjoint (lefschetzH K) := by
  have hLΛ : ⁅(lefschetzL K : Module.End ℂ (TotalExteriorSpace K)),
      (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))⁆ =
      (lefschetzH K : Module.End ℂ (TotalExteriorSpace K)) := by
    ext x r
    exact congrArg (fun u ↦ u r) (DFunLike.congr_fun (lefschetzL_comp_lefschetzLambda_sub K) x)
  have hHL : ⁅(lefschetzH K : Module.End ℂ (TotalExteriorSpace K)),
      (lefschetzL K : Module.End ℂ (TotalExteriorSpace K))⁆ =
      (2 : ℂ) • (lefschetzL K : Module.End ℂ (TotalExteriorSpace K)) := by
    ext x r
    exact congrArg (fun u ↦ u r) (DFunLike.congr_fun (lefschetzH_comp_lefschetzL_sub K) x)
  have hHΛ : ⁅(lefschetzH K : Module.End ℂ (TotalExteriorSpace K)),
      (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))⁆ =
      -((2 : ℂ) • (lefschetzLambda K : Module.End ℂ (TotalExteriorSpace K))) := by
    ext x r
    exact congrArg (fun u ↦ u r) (DFunLike.congr_fun (lefschetzH_comp_lefschetzLambda_sub K) x)
  refine ⟨hLΛ, hHL, hHΛ, fun hn ↦ @IsSl2Triple.mk (Module.End ℂ (TotalExteriorSpace K))
      LieRing.ofAssociativeRing _ _ _ ?_ hLΛ (by rw [hHL, two_smul, two_smul])
      (by rw [hHΛ, two_smul, two_smul]), rfl, isSelfAdjoint_lefschetzH K⟩
  intro h0
  have h0' := LinearMap.congr_fun h0 (PiLp.single 2 ⟨0, by omega⟩
    (WithLp.complexificationEquivTensorLeft ((1 : ℂ) ⊗ₜ[ℝ] (exteriorPower.zeroEquiv ℝ V).symm 1)))
  rw [LinearMap.zero_apply, ContinuousLinearMap.coe_coe, lefschetzH_apply_single] at h0'
  have hne0 : (PiLp.single 2 (⟨0, by omega⟩ : Fin (2 * K.complexDim + 1))
      (WithLp.complexificationEquivTensorLeft ((1 : ℂ) ⊗ₜ[ℝ]
        (exteriorPower.zeroEquiv ℝ V).symm 1)) : TotalExteriorSpace K) ≠ 0 := by
    intro hz
    have h1 : WithLp.complexificationEquivTensorLeft
        ((1 : ℂ) ⊗ₜ[ℝ] (exteriorPower.zeroEquiv ℝ V).symm 1) = 0 := by
      have h0 := congrArg (fun f : TotalExteriorSpace K ↦ f ⟨0, by omega⟩) hz
      simpa only [PiLp.single_eq_same, PiLp.zero_apply] using h0
    have h2 : ((1 : ℂ) ⊗ₜ[ℝ] (exteriorPower.zeroEquiv ℝ V).symm 1 : ℂ ⊗[ℝ] ⋀[ℝ]^0 V) = 0 :=
      WithLp.complexificationEquivTensorLeft.injective (h1.trans (map_zero _).symm)
    have h4 := congrArg (LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^0 V))
      ((1 : ℂ) ⊗ₜ[ℝ] (exteriorPower.zeroEquiv ℝ V).symm 1)) h2
    simp only [map_zero, LinearMap.BilinForm.sesqComplexification_tmul_tmul, map_one, one_mul,
      innerₗ_apply_apply] at h4
    have hne_real : ((exteriorPower.zeroEquiv ℝ V).symm 1 : ⋀[ℝ]^0 V) ≠ 0 := fun h5 ↦ by
      have h6 := congrArg (exteriorPower.zeroEquiv ℝ V) h5; simp at h6
    have hpos := real_inner_self_pos.mpr hne_real
    have hre := congrArg Complex.re h4
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  rcases smul_eq_zero.mp h0' with hc | hv
  · simp only [Nat.cast_zero, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at hc
    omega
  · exact hne0 hv

end LefschetzSl2

end Geometry.Kahler.LinearHodge
