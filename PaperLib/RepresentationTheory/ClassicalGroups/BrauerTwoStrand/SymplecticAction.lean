module

public import PaperLib.RepresentationTheory.ClassicalGroups.BrauerTwoStrand.Peirce
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Symplectic.TraceSplitting
public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Symplectic.TwoStrands

/-!
# Two-Strand Symplectic Brauer Action and Centralizer Isomorphism

This module constructs the two-strand symplectic Brauer action `brauerActionSympTwo` and the
symplectic trace projection `symplecticTraceProjection`, characterizes its kernel and range,
proves faithfulness for `2 ≤ n` (together with non-injectivity at `n = 1`), and establishes the
characteristic-zero algebra isomorphism onto the `Sp_{2n}(K)`-centralizer on
`⨂[K]^2 ((Fin n ⊕ Fin n) → K)` of dimension `3`.

## Main declarations

- `TauCeti.brauerActionSympTwo`, `TauCeti.symplecticTraceProjection`
- `TauCeti.ker_symplecticCupCap`, `TauCeti.ker_symplecticTraceProjection`,
  `TauCeti.range_symplecticTraceProjection`
- `TauCeti.range_brauerActionSympTwo_eq_adjoin`, `TauCeti.range_brauerActionSympTwo_le_centralizer`,
  `TauCeti.range_brauerActionSympTwo_eq_centralizer`
- `TauCeti.brauerActionSympTwo_injective`,
  `TauCeti.one_add_symplecticCrossing_add_symplecticCupCap_one`,
  `TauCeti.not_injective_brauerActionSympTwo_one`
- `TauCeti.range_brauerActionSympTwo_eq_centralizer_of_charZero`,
  `TauCeti.brauerActionSympTwoCentralizerAlgEquiv`,
  `TauCeti.finrank_centralizer_stdSymplecticRep_tensorPower_two`
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti

/-! ### Symplectic two-strand Brauer action, trace projection, and faithfulness -/

section SymplecticTwoStrand
section CommRing
variable (k : Type u) [CommRing k] (n : ℕ)

/-- Symplectic Brauer action sending `s ↦ symplecticCrossing k n`, `e ↦ symplecticCupCap k n`. -/
noncomputable def brauerActionSympTwo :
    BrauerAlgebra k (-(2 * n : k)) 2 →ₐ[k] Module.End k (⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :=
  BrauerAlgebra.liftTwo (symplecticCrossing k n) (symplecticCupCap k n)
    (symplecticCrossing_mul_self k n) (symplecticCupCap_mul_self k n)
    (symplecticCrossing_mul_symplecticCupCap k n) (symplecticCupCap_mul_symplecticCrossing k n)

/-- Explicit formula for `brauerActionSympTwo` via `BrauerAlgebra.liftTwo`. -/
theorem brauerActionSympTwo_def :
    brauerActionSympTwo k n =
      BrauerAlgebra.liftTwo (symplecticCrossing k n) (symplecticCupCap k n)
        (symplecticCrossing_mul_self k n) (symplecticCupCap_mul_self k n)
        (symplecticCrossing_mul_symplecticCupCap k n)
        (symplecticCupCap_mul_symplecticCrossing k n) := (rfl)

/-- Image of the crossing diagram `s` under `brauerActionSympTwo k n` is `symplecticCrossing`. -/
@[simp, grind =] theorem brauerActionSympTwo_of_permToBrauer_swap :
    brauerActionSympTwo k n (BrauerAlgebra.of (permToBrauer (Equiv.swap 0 1))) =
      symplecticCrossing k n :=
  BrauerAlgebra.liftTwo_of_permToBrauer_swap ..

/-- Image of the cap-cup diagram `e` under `brauerActionSympTwo k n` is `symplecticCupCap`. -/
@[simp, grind =] theorem brauerActionSympTwo_of_capCup :
    brauerActionSympTwo k n (BrauerAlgebra.of (capCup 0 1)) = symplecticCupCap k n :=
  BrauerAlgebra.liftTwo_of_capCup ..

/-- Symplectic trace projection `(-(2 * n)⁻¹) • symplecticCupCap k n` when `2 * n` is a unit. -/
noncomputable def symplecticTraceProjection (hn : IsUnit (2 * n : k)) :
    Module.End k (⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :=
  (-((hn.unit⁻¹ : kˣ) : k)) • symplecticCupCap k n

/-- Explicit formula for `symplecticTraceProjection`. -/
theorem symplecticTraceProjection_def (hn : IsUnit (2 * n : k)) :
    symplecticTraceProjection k n hn = (-((hn.unit⁻¹ : kˣ) : k)) • symplecticCupCap k n := (rfl)

/-- Pointwise evaluation of `symplecticTraceProjection` via `symplecticCup` and `symplecticCap`. -/
@[simp, grind =] theorem symplecticTraceProjection_apply (hn : IsUnit (2 * n : k))
    (x : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :
    symplecticTraceProjection k n hn x =
      (-((hn.unit⁻¹ : kˣ) : k)) • symplecticCup k n (symplecticCap k n x) := by
  rw [symplecticTraceProjection_def, LinearMap.smul_apply, symplecticCupCap_apply]

/-- `brauerActionSympTwo` maps `traceIdempotent` to `symplecticTraceProjection`. -/
@[simp] theorem brauerActionSympTwo_traceIdempotent (hn : IsUnit (2 * n : k)) :
    brauerActionSympTwo k n (BrauerAlgebra.traceIdempotent hn.neg) =
      symplecticTraceProjection k n hn := by
  rw [BrauerAlgebra.traceIdempotent_def, AlgHom.map_smul_of_tower, brauerActionSympTwo_of_capCup,
    symplecticTraceProjection_def,
    show ((hn.neg.unit⁻¹ : kˣ) : k) = -((hn.unit⁻¹ : kˣ) : k) from
      hn.neg.mul_right_inj.mp (by rw [hn.neg.mul_val_inv, neg_mul_neg, hn.mul_val_inv])]

/-- The symplectic trace projection is idempotent. -/
theorem isIdempotentElem_symplecticTraceProjection (hn : IsUnit (2 * n : k)) :
    IsIdempotentElem (symplecticTraceProjection k n hn) := by
  rw [← brauerActionSympTwo_traceIdempotent]
  exact (BrauerAlgebra.isIdempotentElem_traceIdempotent hn.neg).map (brauerActionSympTwo k n)

/-- The kernel of `symplecticCupCap k n` coincides with `symplecticHarmonicTensors k n 2`. -/
theorem ker_symplecticCupCap :
    LinearMap.ker (symplecticCupCap k n) = symplecticHarmonicTensors k n 2 := by
  rw [symplecticHarmonicTensors_eq_iInf_ker_symplecticCupCapAt]
  ext x; simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun hx i j hij ↦ ?_, fun h ↦ by
    rw [← symplecticCupCapAt_zero_one]; exact h 0 1 (by decide)⟩
  have key : symplecticCupCapAt k n 2 0 1 x = 0 := by rwa [symplecticCupCapAt_zero_one]
  rcases (by decide : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rwa [symplecticCupCapAt_comm]

/-- The kernel of `symplecticTraceProjection k n hn` equals `symplecticHarmonicTensors k n 2`. -/
@[simp] theorem ker_symplecticTraceProjection (hn : IsUnit (2 * n : k)) :
    LinearMap.ker (symplecticTraceProjection k n hn) = symplecticHarmonicTensors k n 2 := by
  rw [← ker_symplecticCupCap]; ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, symplecticTraceProjection_def, LinearMap.smul_apply,
    hn.unit⁻¹.isUnit.neg.smul_eq_zero]

/-- The range of `symplecticTraceProjection k n hn` equals the symplectic trace line. -/
@[simp] theorem range_symplecticTraceProjection (hn : IsUnit (2 * n : k)) :
    LinearMap.range (symplecticTraceProjection k n hn) =
      (symplecticTraceLine k n).toSubmodule := by
  have h : (-(2 * n : k)) • symplecticTraceProjection k n hn = symplecticCupCap k n := by
    rw [symplecticTraceProjection_def, smul_smul, neg_mul_neg, hn.mul_val_inv, one_smul]
  rw [symplecticTraceLine_toSubmodule, ← range_symplecticCupCap]
  exact le_antisymm
    (symplecticTraceProjection_def k n hn ▸ LinearMap.range_smul_le_range _ _)
    (h ▸ LinearMap.range_smul_le_range _ _)

/-- `(brauerActionSympTwo k n).range` is generated by crossing and cap-cup operators. -/
theorem range_brauerActionSympTwo_eq_adjoin :
    (brauerActionSympTwo k n).range =
      Algebra.adjoin k {symplecticCrossing k n, symplecticCupCap k n} := by
  refine le_antisymm ?_ (Algebra.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    change brauerActionSympTwo k n x ∈ _
    rw [BrauerAlgebra.brauerAlgebra_two_eq x, map_add, map_add, AlgHom.map_smul_of_tower,
      AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, map_one,
      brauerActionSympTwo_of_permToBrauer_swap, brauerActionSympTwo_of_capCup]
    exact add_mem (add_mem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _))
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  · rintro _ (rfl | rfl)
    · exact ⟨BrauerAlgebra.of (permToBrauer (Equiv.swap 0 1)),
        brauerActionSympTwo_of_permToBrauer_swap k n⟩
    · exact ⟨BrauerAlgebra.of (capCup 0 1), brauerActionSympTwo_of_capCup k n⟩

/-- `(brauerActionSympTwo k n).range` lies in the `Sp_{2n}(k)`-centralizer on `⨂[k]^2 V`. -/
theorem range_brauerActionSympTwo_le_centralizer :
    (brauerActionSympTwo k n).range ≤
      Subalgebra.centralizer k (Set.range ((stdSymplecticRep k n).tensorPower 2)) := by
  rw [range_brauerActionSympTwo_eq_adjoin, Algebra.adjoin_le_iff]
  rintro _ (rfl | rfl)
  · exact symplecticCrossing_mem_centralizer
  · exact symplecticCupCap_mem_centralizer

/-- Over a domain with a unit `t` (`t ^ m ≠ 1` for `0 < m ≤ 4`), `(brauerActionSympTwo k n).range`
equals the centralizer of `Matrix.symplecticGroup (Fin n) k` on `⨂[k]^2 ((Fin n ⊕ Fin n) → k)`. -/
theorem range_brauerActionSympTwo_eq_centralizer [IsDomain k]
    (ht : ∃ t : kˣ, ∀ m : ℕ, 0 < m → m ≤ 4 → t ^ m ≠ 1) :
    (brauerActionSympTwo k n).range =
      Subalgebra.centralizer k (Set.range ((stdSymplecticRep k n).tensorPower 2)) := by
  rw [range_brauerActionSympTwo_eq_adjoin,
    adjoin_symplecticCrossing_symplecticCupCap_eq_centralizer ht]

private noncomputable def sympPairCoord (x y : Fin n ⊕ Fin n) :
    (⨂[k]^2 ((Fin n ⊕ Fin n) → k)) →ₗ[k] k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin 2) k).compLinearMap ![LinearMap.proj x, LinearMap.proj y])

private theorem sympPairCoord_tprod (x y : Fin n ⊕ Fin n)
    (v : Fin 2 → ((Fin n ⊕ Fin n) → k)) :
    sympPairCoord k n x y (PiTensorProduct.tprod k v) = v 0 x * v 1 y := by
  simp [sympPairCoord, Fin.prod_univ_two]

/-- Whenever `2 ≤ n` and `k` is a commutative ring, `brauerActionSympTwo k n` is injective. -/
theorem brauerActionSympTwo_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (brauerActionSympTwo k n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx_exp := BrauerAlgebra.brauerAlgebra_two_eq x
  set α := x.coeff (permToBrauer 1)
  set β := x.coeff (permToBrauer (Equiv.swap 0 1))
  set γ := x.coeff (capCup 0 1)
  have hact (z : ⨂[k]^2 ((Fin n ⊕ Fin n) → k)) :
      α • z + β • symplecticCrossing k n z + γ • symplecticCupCap k n z = 0 := by
    have h0 := LinearMap.congr_fun hx z
    rw [hx_exp, map_add, map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower,
      AlgHom.map_smul_of_tower, map_one, brauerActionSympTwo_of_permToBrauer_swap,
      brauerActionSympTwo_of_capCup] at h0
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.zero_apply] using h0
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e_l0 : (Fin n ⊕ Fin n) → k := Pi.single (Sum.inl i₀) 1
  let e_r0 : (Fin n ⊕ Fin n) → k := Pi.single (Sum.inr i₀) 1
  let e_l1 : (Fin n ⊕ Fin n) → k := Pi.single (Sum.inl i₁) 1
  have h1 := congrArg (sympPairCoord k n (Sum.inl i₀) (Sum.inl i₀))
    (hact (PiTensorProduct.tprod k ![e_l0, e_l0]))
  have hcap1 : symplecticCap k n (PiTensorProduct.tprod k ![e_l0, e_l0]) = 0 := by
    rw [symplecticCap_tprod_single]; simp [Matrix.J]
  have hcross1 : symplecticCrossing k n (PiTensorProduct.tprod k ![e_l0, e_l0]) =
      -PiTensorProduct.tprod k ![e_l0, e_l0] := by rw [symplecticCrossing_tprod]; rfl
  rw [symplecticCupCap_apply, hcap1, map_zero, smul_zero, add_zero, hcross1, smul_neg,
    map_add, map_neg, map_smul, map_smul, sympPairCoord_tprod, map_zero] at h1
  have hab_eq : α = β := by
    simp only [e_l0, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
      mul_one, smul_eq_mul] at h1
    linear_combination h1
  have h2 := congrArg (sympPairCoord k n (Sum.inl i₀) (Sum.inl i₁))
    (hact (PiTensorProduct.tprod k ![e_l0, e_l1]))
  have hcap2 : symplecticCap k n (PiTensorProduct.tprod k ![e_l0, e_l1]) = 0 := by
    rw [symplecticCap_tprod_single]; simp [Matrix.J]
  rw [symplecticCupCap_apply, hcap2, map_zero, smul_zero, add_zero, symplecticCrossing_tprod,
    smul_neg, map_add, map_neg, map_smul, map_smul, sympPairCoord_tprod, sympPairCoord_tprod,
    map_zero] at h2
  have hα : α = 0 := by
    have hneq : (Sum.inl i₁ : Fin n ⊕ Fin n) ≠ Sum.inl i₀ := by simp [i₀, i₁, Fin.ext_iff]
    simpa only [e_l0, e_l1, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
      Pi.single_eq_of_ne hneq, mul_zero, mul_one, smul_eq_mul, neg_zero, add_zero] using h2
  have hβ : β = 0 := hab_eq.symm.trans hα
  have h3 := congrArg (sympPairCoord k n (Sum.inl i₀) (Sum.inr i₀))
    (hact (PiTensorProduct.tprod k ![e_l0, e_r0]))
  rw [hα, hβ, zero_smul, zero_smul, zero_add, zero_add, symplecticCupCap_apply,
    symplecticCap_tprod_single, map_smul, map_zero] at h3
  have hcup3 : sympPairCoord k n (Sum.inl i₀) (Sum.inr i₀) (symplecticCup k n 1) = 1 := by
    rw [symplecticCup_apply_one, map_neg, map_sum]
    simp only [map_sum, map_smul, sympPairCoord_tprod, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    have hinner (p : Fin n ⊕ Fin n) :
        ∑ q : Fin n ⊕ Fin n,
          Matrix.J (Fin n) k p q *
            ((Pi.single p (1 : k) : (Fin n ⊕ Fin n) → k) (Sum.inl i₀) *
              (Pi.single q (1 : k) : (Fin n ⊕ Fin n) → k) (Sum.inr i₀)) =
          if p = Sum.inl i₀ then -1 else 0 := by
      rw [Finset.sum_eq_single (Sum.inr i₀)]
      · by_cases hp : p = Sum.inl i₀
        · subst hp; simp [Matrix.J]
        · simp [hp]
      · intro q _ hq; simp [Pi.single_eq_of_ne (Ne.symm hq)]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hinner]
  have hcup3_neg : (symplecticCup k n) (Matrix.J (Fin n) k (Sum.inl i₀) (Sum.inr i₀)) =
      -(symplecticCup k n 1) := by rw [show Matrix.J (Fin n) k (Sum.inl i₀) (Sum.inr i₀) = -1
        by simp [Matrix.J], map_neg]
  rw [hcup3_neg, map_neg, hcup3, smul_neg, smul_eq_mul, mul_one, neg_eq_zero] at h3
  rw [hx_exp, hα, hβ, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- At `n = 1` (`dim V = 2`), `1 + symplecticCrossing k 1 + symplecticCupCap k 1 = 0`. -/
theorem one_add_symplecticCrossing_add_symplecticCupCap_one :
    (1 : Module.End k (⨂[k]^2 ((Fin 1 ⊕ Fin 1) → k))) +
      symplecticCrossing k 1 + symplecticCupCap k 1 = 0 := by
  apply (Basis.piTensorProduct fun _ : Fin 2 ↦ Pi.basisFun k (Fin 1 ⊕ Fin 1)).ext
  intro u
  have hu : PiTensorProduct.tprod k (fun i ↦ Pi.basisFun k (Fin 1 ⊕ Fin 1) (u i)) =
      PiTensorProduct.tprod k ![Pi.single (u 0) (1 : k), Pi.single (u 1) (1 : k)] := by
    rw [tprod_fin_two]; simp [Pi.basisFun_apply]
  have hneg (y : ⨂[k]^2 ((Fin 1 ⊕ Fin 1) → k)) : (-1 : k) • y = -y := by
    apply eq_neg_of_add_eq_zero_left
    nth_rewrite 2 [← one_smul k y]; rw [← add_smul, neg_add_cancel, zero_smul]
  rw [Basis.piTensorProduct_apply, hu]
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.zero_apply,
    symplecticCrossing_tprod, symplecticCupCap_apply, symplecticCap_tprod_single,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcup (c : k) : symplecticCup k 1 c =
      c • (PiTensorProduct.tprod k ![Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1] -
        PiTensorProduct.tprod k ![Pi.single (Sum.inr 0) 1, Pi.single (Sum.inl 0) 1]) := by
    rw [symplecticCup_apply]; congr 1
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    have h00 : Matrix.J (Fin 1) k (Sum.inl 0) (Sum.inl 0) = 0 := by simp [Matrix.J]
    have h01 : Matrix.J (Fin 1) k (Sum.inl 0) (Sum.inr 0) = -1 := by simp [Matrix.J]
    have h10 : Matrix.J (Fin 1) k (Sum.inr 0) (Sum.inl 0) = 1 := by simp [Matrix.J]
    have h11 : Matrix.J (Fin 1) k (Sum.inr 0) (Sum.inr 0) = 0 := by simp [Matrix.J]
    rw [h00, h01, h10, h11, zero_smul, zero_smul, one_smul, hneg]; abel
  rw [hcup]
  rcases u0 : u 0 with i | i <;> rcases u1 : u 1 with j | j <;>
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  · simp [Matrix.J]
  · rw [show Matrix.J (Fin 1) k (Sum.inl 0) (Sum.inr 0) = -1 by simp [Matrix.J], hneg]; abel
  · rw [show Matrix.J (Fin 1) k (Sum.inr 0) (Sum.inl 0) = 1 by simp [Matrix.J], one_smul]; abel
  · simp [Matrix.J]

/-- At `n = 1`, `brauerActionSympTwo k 1` annihilates `1 + s + e`. -/
@[simp] theorem brauerActionSympTwo_one_add_swap_add_capCup :
    brauerActionSympTwo k 1
      (1 + BrauerAlgebra.of (permToBrauer (Equiv.swap 0 1)) + BrauerAlgebra.of (capCup 0 1)) =
      0 := by
  rw [map_add, map_add, map_one, brauerActionSympTwo_of_permToBrauer_swap,
    brauerActionSympTwo_of_capCup]
  exact one_add_symplecticCrossing_add_symplecticCupCap_one k

/-- Over any nontrivial commutative ring `k`, `1 + s + e ≠ 0` in `BrauerAlgebra k δ 2`. -/
theorem one_add_swap_add_capCup_ne_zero [Nontrivial k] {δ : k} :
    (1 + BrauerAlgebra.of (permToBrauer (Equiv.swap 0 1)) +
      BrauerAlgebra.of (capCup 0 1) : BrauerAlgebra k δ 2) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun z : BrauerAlgebra k δ 2 ↦ z.coeff (capCup 0 1)) h
  have h1 := permToBrauer_ne_capCup (by decide : (0 : Fin 2) ≠ 1) 1
  have h2 := permToBrauer_ne_capCup (by decide : (0 : Fin 2) ≠ 1) (Equiv.swap 0 1)
  rw [BrauerAlgebra.one_def, BrauerAlgebra.coeff_add, BrauerAlgebra.coeff_add,
    BrauerAlgebra.coeff_of, BrauerAlgebra.coeff_of, BrauerAlgebra.coeff_of,
    BrauerAlgebra.coeff_zero] at hc
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_of_ne' h1,
    Finsupp.single_eq_of_ne' h2, Finsupp.single_eq_same, zero_add] at hc
  exact one_ne_zero hc

/-- At `n = 1` over `[Nontrivial k]`, `brauerActionSympTwo k 1` is not injective. -/
theorem not_injective_brauerActionSympTwo_one [Nontrivial k] :
    ¬Function.Injective (brauerActionSympTwo k 1) := fun hinj ↦
  one_add_swap_add_capCup_ne_zero (k := k) (δ := -(2 * (1 : ℕ) : k)) <|
    hinj <| by rw [brauerActionSympTwo_one_add_swap_add_capCup, map_zero]

end CommRing

section CharZeroField
variable (K : Type u) [Field K] [CharZero K]

/-- Over characteristic-zero `K`, `(brauerActionSympTwo K n).range` is the full centralizer. -/
theorem range_brauerActionSympTwo_eq_centralizer_of_charZero (n : ℕ) :
    (brauerActionSympTwo K n).range =
      Subalgebra.centralizer K (Set.range ((stdSymplecticRep K n).tensorPower 2)) := by
  rw [range_brauerActionSympTwo_eq_adjoin,
    adjoin_symplecticCrossing_symplecticCupCap_eq_centralizer_of_charZero]

/-- Over a characteristic-zero field `K` with `2 ≤ n`, `brauerActionSympTwo K n` induces a
`K`-algebra isomorphism onto the `Sp_{2n}(K)`-centralizer on `⨂[K]^2 ((Fin n ⊕ Fin n) → K)`. -/
noncomputable def brauerActionSympTwoCentralizerAlgEquiv {n : ℕ} (hn : 2 ≤ n) :
    BrauerAlgebra K (-(2 * n : K)) 2 ≃ₐ[K]
      Subalgebra.centralizer K (Set.range ((stdSymplecticRep K n).tensorPower 2)) :=
  AlgEquiv.ofBijective
    ((brauerActionSympTwo K n).codRestrict
      (Subalgebra.centralizer K (Set.range ((stdSymplecticRep K n).tensorPower 2)))
      fun x ↦ range_brauerActionSympTwo_le_centralizer K n ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ brauerActionSympTwo_injective K hn (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by
       rw [← range_brauerActionSympTwo_eq_centralizer_of_charZero] at hy
       obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩

/-- Underlying endomorphism of `brauerActionSympTwoCentralizerAlgEquiv K hn x` equals
`brauerActionSympTwo K n x`. -/
@[simp, grind =] theorem coe_brauerActionSympTwoCentralizerAlgEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    (x : BrauerAlgebra K (-(2 * n : K)) 2) :
    (brauerActionSympTwoCentralizerAlgEquiv K hn x :
        Module.End K (⨂[K]^2 ((Fin n ⊕ Fin n) → K))) =
      brauerActionSympTwo K n x :=
  AlgHom.coe_codRestrict ..

/-- Over characteristic-zero `K` with `2 ≤ n`, the `Sp_{2n}(K)`-centralizer has dimension `3`. -/
theorem finrank_centralizer_stdSymplecticRep_tensorPower_two {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K
      (Subalgebra.centralizer K (Set.range ((stdSymplecticRep K n).tensorPower 2))) = 3 := by
  rw [← (brauerActionSympTwoCentralizerAlgEquiv K hn).toLinearEquiv.finrank_eq,
    BrauerAlgebra.finrank_eq_doubleFactorial]
  rfl

end CharZeroField
end SymplecticTwoStrand

end TauCeti

end
