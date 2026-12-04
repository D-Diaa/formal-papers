module

public import PaperLib.Algebra.Bialgebra.EulerianIdempotent
public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Prepend

import TauCeti.LinearAlgebra.TensorCoalgebra.Coassoc

/-!
# Infinitesimal Bialgebra Rigidity and the Eulerian Idempotent on Tensor Words

This module develops Loday–Ronco unital and connected non-unital infinitesimal bialgebra structures
connecting concatenation and deconcatenation on `TauCeti.TensorWords` and
`TauCeti.ReducedTensorWords`, identifies Quillen's primitive filtration on
`TauCeti.ReducedTensorWords` with the bounded tensor-length filtration, and specializes the
Loday–Ronco Eulerian idempotent onto single letters with a `[Nontrivial]` witness over `ℤ`.

## Main declarations

- `TauCeti.TensorWords.bilinear_ext`, `TauCeti.TensorWords.counit_mul`,
  `TauCeti.TensorWords.reducedInclusion_ofLetter_mul`,
  `TauCeti.TensorWords.deconcatenation_reducedInclusion_ofLetter`,
  `TauCeti.TensorWords.letter_reducedProjection_mul_ofLetter_mul`,
  `TauCeti.TensorWords.eq_reducedInclusion_ofLetter_of_isSkewPrimitiveElem`: concatenation, counit,
  single-letter insertion, and `(1, 1)`-skew-primitive identities on `TauCeti.TensorWords`.
- `TauCeti.TensorWords.instGRingTensorPower`, `TauCeti.TensorWords.deconcatenation_mul`,
  `TauCeti.TensorWords.isUnitalInfinitesimalBialgebra_deconcatenation`: graded concatenation ring
  and Loday–Ronco unital infinitesimal bialgebra structure on `TauCeti.TensorWords`.
- `TauCeti.ReducedTensorWords.instMul`, `TauCeti.ReducedTensorWords.mul_def`,
  `TauCeti.ReducedTensorWords.instNonUnitalRing`,
  `TauCeti.ReducedTensorWords.instIsScalarTower`, `TauCeti.ReducedTensorWords.instSMulCommClass`,
  `TauCeti.ReducedTensorWords.reducedInclusion_mul`,
  `TauCeti.ReducedTensorWords.reducedConcatNonUnitalAlgHom`,
  `TauCeti.ReducedTensorWords.of_tprod_mul_of_tprod`,
  `TauCeti.ReducedTensorWords.deconcatenation_mul`,
  `TauCeti.ReducedTensorWords.isNonUnitalInfinitesimalBialgebra_deconcatenation`: reduced
  concatenation non-unital ring and Loday–Ronco non-unital infinitesimal bialgebra structure on
  `TauCeti.ReducedTensorWords`.
- `TauCeti.ReducedTensorWords.primFiltration_deconcatenation`,
  `TauCeti.ReducedTensorWords.isConnectedCoalgebra_deconcatenation`,
  `TauCeti.ReducedTensorWords.eulerianIdempotent`,
  `TauCeti.ReducedTensorWords.eulerianIdempotent_comp_self`,
  `TauCeti.ReducedTensorWords.isIdempotentElem_eulerianIdempotent`,
  `TauCeti.ReducedTensorWords.eulerianIdempotent_ofLetter`,
  `TauCeti.ReducedTensorWords.range_eulerianIdempotent_eq_range_ofLetter`,
  `TauCeti.ReducedTensorWords.eulerianIdempotent_mul_eq_zero`,
  `TauCeti.ReducedTensorWords.exists_eulerianIdempotent_witness_int`: Quillen's primitive
  filtration, connectedness, Eulerian primitive retraction, and product annihilation.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-! ### 1. Unital & non-unital concatenation–deconcatenation infinitesimal bialgebras -/

namespace TensorWords

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two `R`-bilinear maps out of `TensorWords R M` agree if they agree on all pairs of pure tensor
words. -/
theorem bilinear_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {L R' : TensorWords R M →ₗ[R] TensorWords R M →ₗ[R] N}
    (h : ∀ (m n : ℕ) (x : Fin m → M) (y : Fin n → M),
      L (of R M m (PiTensorProduct.tprod R x)) (of R M n (PiTensorProduct.tprod R y)) =
        R' (of R M m (PiTensorProduct.tprod R x)) (of R M n (PiTensorProduct.tprod R y))) :
    L = R' :=
  linearMap_ext R M fun m x ↦ linearMap_ext R M fun n y ↦ h m n x y

private lemma of_zero_tprod (x : Fin 0 → M) :
    of R M 0 (PiTensorProduct.tprod R x) = 1 :=
  one_eq_of_zero R M ▸ of_tprod_congr R M fun i ↦ i.elim0

/-- The counit `ε : TensorWords R M →ₗ[R] R` is multiplicative with respect to word concatenation.
-/
@[simp, grind =]
theorem counit_mul (a b : TensorWords R M) :
    counit R M (a * b) = counit R M a * counit R M b := by
  let L := TensorProduct.curry (counit R M ∘ₗ LinearMap.mul' R (TensorWords R M))
  let R' := TensorProduct.curry (LinearMap.mul' R R ∘ₗ TensorProduct.map (counit R M) (counit R M))
  suffices h : L = R' from LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine bilinear_ext fun m n x y ↦ ?_
  change counit R M (of R M m (PiTensorProduct.tprod R x) * of R M n (PiTensorProduct.tprod R y)) =
    counit R M (of R M m (PiTensorProduct.tprod R x)) *
      counit R M (of R M n (PiTensorProduct.tprod R y))
  rcases m with _ | m
  · rw [of_zero_tprod, one_mul, counit_one, one_mul]
  · rw [of_tprod_mul_of_tprod, counit_of_of_ne_zero R M (by omega),
      counit_of_of_ne_zero R M (by omega), zero_mul]

/-- Left concatenation by a single included letter `ι_M(a)` agrees with prepending `a`. -/
theorem reducedInclusion_ofLetter_mul (a : M) (w : TensorWords R M) :
    reducedInclusion R M (ReducedTensorWords.ofLetter R M a) * w =
      reducedInclusion R M (prepend R M a w) := by
  let L := LinearMap.mulLeft R (reducedInclusion R M (ReducedTensorWords.ofLetter R M a))
  let R' := reducedInclusion R M ∘ₗ prepend R M a
  suffices h : L = R' from LinearMap.congr_fun h w
  refine linearMap_ext R M fun n y ↦ ?_
  change reducedInclusion R M (ReducedTensorWords.ofLetter R M a) *
      of R M n (PiTensorProduct.tprod R y) =
    reducedInclusion R M (prepend R M a (of R M n (PiTensorProduct.tprod R y)))
  rw [ReducedTensorWords.ofLetter_eq_of_tprod, reducedInclusion_of, of_tprod_mul_of_tprod,
    prepend_of_tprod]
  have h1 : (1 : {k : ℕ // 0 < k}).1 = 1 := rfl
  rw [h1, ← reducedInclusion_of R M ⟨1 + n, by omega⟩]
  exact congrArg (reducedInclusion R M)
    (ReducedTensorWords.of_tprod_congr R M _ (Nat.add_comm 1 n) fun i ↦ by
      rw [Fin.append_left_eq_cons]; rfl)

/-- Every included single letter `ι_M(m)` has primitive full deconcatenation
`Δ(ι_M(m)) = 1 ⊗ ι_M(m) + ι_M(m) ⊗ 1`. -/
@[grind =]
theorem deconcatenation_reducedInclusion_ofLetter (m : M) :
    deconcatenation R M (reducedInclusion R M (ReducedTensorWords.ofLetter R M m)) =
      1 ⊗ₜ[R] reducedInclusion R M (ReducedTensorWords.ofLetter R M m) +
        reducedInclusion R M (ReducedTensorWords.ofLetter R M m) ⊗ₜ[R] 1 := by
  rw [deconcatenation_comp_reducedInclusion_apply, ReducedTensorWords.deconcatenation_ofLetter,
    map_zero, add_zero]

/-- Projecting `a * ι_M(m) * b` onto its length-one letter component extracts
`(ε(a) * ε(b)) • m`. -/
theorem letter_reducedProjection_mul_ofLetter_mul (a b : TensorWords R M) (m : M) :
    ReducedTensorWords.letter R M (reducedProjection R M
      (a * reducedInclusion R M (ReducedTensorWords.ofLetter R M m) * b)) =
      (counit R M a * counit R M b) • m := by
  let L : TensorWords R M →ₗ[R] TensorWords R M →ₗ[R] M :=
    { toFun u := ReducedTensorWords.letter R M ∘ₗ reducedProjection R M ∘ₗ
        LinearMap.mulLeft R (u * reducedInclusion R M (ReducedTensorWords.ofLetter R M m))
      map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul,
          map_add]
      map_smul' r u := LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.mulLeft_apply, smul_mul_assoc, map_smul] }
  let R' := TensorProduct.curry (LinearMap.toSpanSingleton R M m ∘ₗ
    LinearMap.mul' R R ∘ₗ TensorProduct.map (counit R M) (counit R M))
  suffices h : L = R' from LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine bilinear_ext fun p q x y ↦ ?_
  change ReducedTensorWords.letter R M (reducedProjection R M
      (of R M p (PiTensorProduct.tprod R x) *
        reducedInclusion R M (ReducedTensorWords.ofLetter R M m) *
        of R M q (PiTensorProduct.tprod R y))) =
    (counit R M (of R M p (PiTensorProduct.tprod R x)) *
      counit R M (of R M q (PiTensorProduct.tprod R y))) • m
  rcases p with _ | p
  · rcases q with _ | q
    · rw [of_zero_tprod, of_zero_tprod, one_mul, mul_one, counit_one, mul_one, one_smul,
        reducedProjection_reducedInclusion, ReducedTensorWords.letter_ofLetter]
    · rw [of_zero_tprod, one_mul, counit_one, one_mul, counit_of_of_ne_zero R M (by omega),
        zero_smul, ReducedTensorWords.ofLetter_eq_of_tprod, reducedInclusion_of,
        of_tprod_mul_of_tprod]
      have h1 : (1 : {k : ℕ // 0 < k}).1 = 1 := rfl
      rw [h1, reducedProjection_of_of_pos R M (by omega),
        ReducedTensorWords.letter_of_of_ne_one R M
          (by simp only [ne_eq, Subtype.ext_iff, Positive.val_one]; omega)]
  · rw [counit_of_of_ne_zero R M (by omega), zero_mul, zero_smul,
      ReducedTensorWords.ofLetter_eq_of_tprod, reducedInclusion_of, of_tprod_mul_of_tprod,
      of_tprod_mul_of_tprod]
    have h1 : (1 : {k : ℕ // 0 < k}).1 = 1 := rfl
    rw [h1, reducedProjection_of_of_pos R M (by omega),
      ReducedTensorWords.letter_of_of_ne_one R M
        (by simp only [ne_eq, Subtype.ext_iff, Positive.val_one]; omega)]

/-- Every `(1, 1)`-skew-primitive element of `TensorWords R M` is the inclusion of its single-letter
projection. -/
theorem eq_reducedInclusion_ofLetter_of_isSkewPrimitiveElem {w : TensorWords R M}
    (hw : Coalgebra.IsSkewPrimitiveElem R (1 : TensorWords R M) (1 : TensorWords R M) w) :
    w = reducedInclusion R M (ReducedTensorWords.ofLetter R M
      (ReducedTensorWords.letter R M (reducedProjection R M w))) := by
  have hw_inc : w = reducedInclusion R M (reducedProjection R M w) := by
    have h := reducedInclusion_reducedProjection_add_algebraMap_counit R M w
    rw [show counit R M w = 0 from hw.counit_eq_zero, map_zero, add_zero] at h
    exact h.symm
  have hdec0 : ReducedTensorWords.deconcatenation R M (reducedProjection R M w) = 0 := by
    have h := congrArg (TensorProduct.map (reducedProjection R M) (reducedProjection R M))
      hw.comul_eq_tmul_add_tmul
    rw [comul_eq_deconcatenation, ← LinearMap.comp_apply,
      map_reducedProjection_comp_deconcatenation, LinearMap.comp_apply, map_add,
      TensorProduct.map_tmul, TensorProduct.map_tmul, reducedProjection_one,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero] at h
    exact h
  obtain ⟨m, hm⟩ := (ReducedTensorWords.deconcatenation_eq_zero_iff R M).1 hdec0
  conv_lhs => rw [hw_inc]
  rw [← hm, ReducedTensorWords.letter_ofLetter]

end Semiring

section Ring

/-- Graded ring instance on `fun n : ℕ ↦ TensorPower K n M` over a commutative ring `K`, endowing
`TensorWords K M = ⨁ n : ℕ, TensorPower K n M` with its concatenation `Ring` structure compatible
with `Algebra K (TensorWords K M)`. -/
noncomputable instance instGRingTensorPower {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] : DirectSum.GRing (fun n : ℕ ↦ TensorPower K n M) where
  intCast z := TensorPower.algebraMap₀ (z : K)
  intCast_ofNat n := by rw [Int.cast_natCast]; rfl
  intCast_negSucc_ofNat n := by
    change TensorPower.algebraMap₀ (Int.negSucc n : K) =
      -TensorPower.algebraMap₀ ((n + 1 : ℕ) : K)
    rw [Int.cast_negSucc, map_neg]

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

private noncomputable def mulLeftRTensorHom :
    TensorWords K M →ₗ[K] (TensorWords K M ⊗[K] TensorWords K M →ₗ[K]
      TensorWords K M ⊗[K] TensorWords K M) where
  toFun w := (LinearMap.mulLeft K w).rTensor (TensorWords K M)
  map_add' w₁ w₂ := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulLeft K (w₁ + w₂) = LinearMap.mulLeft K w₁ + LinearMap.mulLeft K w₂ :=
      LinearMap.ext fun z ↦ add_mul w₁ w₂ z
    rw [hm, LinearMap.rTensor_add, LinearMap.add_apply]
  map_smul' r w := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulLeft K (r • w) = r • LinearMap.mulLeft K w :=
      LinearMap.ext fun z ↦ smul_mul_assoc r w z
    rw [hm, LinearMap.rTensor_smul, RingHom.id_apply, LinearMap.smul_apply]

private noncomputable def mulRightLTensorHom :
    TensorWords K M →ₗ[K] (TensorWords K M ⊗[K] TensorWords K M →ₗ[K]
      TensorWords K M ⊗[K] TensorWords K M) where
  toFun w := (LinearMap.mulRight K w).lTensor (TensorWords K M)
  map_add' w₁ w₂ := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulRight K (w₁ + w₂) = LinearMap.mulRight K w₁ + LinearMap.mulRight K w₂ :=
      LinearMap.ext fun z ↦ mul_add z w₁ w₂
    rw [hm, LinearMap.lTensor_add, LinearMap.add_apply]
  map_smul' r w := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulRight K (r • w) = r • LinearMap.mulRight K w :=
      LinearMap.ext fun z ↦ mul_smul_comm r z w
    rw [hm, LinearMap.lTensor_smul, RingHom.id_apply, LinearMap.smul_apply]

/-- Loday–Ronco unital infinitesimal compatibility between word concatenation and full
deconcatenation on `TensorWords K M`:
`Δ(u * v) = (L_u ⊗ id)(Δ v) + (id ⊗ R_v)(Δ u) - u ⊗ v`. -/
theorem deconcatenation_mul (u v : TensorWords K M) :
    deconcatenation K M (u * v) =
      (LinearMap.mulLeft K u).rTensor (TensorWords K M) (deconcatenation K M v) +
        (LinearMap.mulRight K v).lTensor (TensorWords K M) (deconcatenation K M u) -
        u ⊗ₜ[K] v := by
  let L := TensorProduct.curry (deconcatenation K M ∘ₗ LinearMap.mul' K (TensorWords K M))
  let R1 : TensorWords K M →ₗ[K] TensorWords K M →ₗ[K] TensorWords K M ⊗[K] TensorWords K M :=
    (LinearMap.lcomp K _ (deconcatenation K M)).comp mulLeftRTensorHom
  let R2 : TensorWords K M →ₗ[K] TensorWords K M →ₗ[K] TensorWords K M ⊗[K] TensorWords K M :=
    ((LinearMap.lcomp K _ (deconcatenation K M)).comp mulRightLTensorHom).flip
  have h : L + TensorProduct.mk K (TensorWords K M) (TensorWords K M) = R1 + R2 := by
    refine bilinear_ext fun m n x y ↦ ?_
    change deconcatenation K M (of K M m (PiTensorProduct.tprod K x) *
        of K M n (PiTensorProduct.tprod K y)) +
        of K M m (PiTensorProduct.tprod K x) ⊗ₜ[K] of K M n (PiTensorProduct.tprod K y) =
      (LinearMap.mulLeft K (of K M m (PiTensorProduct.tprod K x))).rTensor (TensorWords K M)
          (deconcatenation K M (of K M n (PiTensorProduct.tprod K y))) +
        (LinearMap.mulRight K (of K M n (PiTensorProduct.tprod K y))).lTensor (TensorWords K M)
          (deconcatenation K M (of K M m (PiTensorProduct.tprod K x)))
    induction m with
    | zero =>
      have hL1 : LinearMap.mulLeft K (1 : TensorWords K M) = LinearMap.id := LinearMap.ext one_mul
      rw [of_zero_tprod, one_mul, hL1, LinearMap.rTensor_id, LinearMap.id_apply,
        deconcatenation_one, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, one_mul]
    | succ m ih =>
      let a := x 0
      let x' := Fin.tail x
      set Ia := reducedInclusion K M (ReducedTensorWords.ofLetter K M a)
      set U := of K M m (PiTensorProduct.tprod K x')
      set V := of K M n (PiTensorProduct.tprod K y)
      have hx_eq : of K M (m + 1) (PiTensorProduct.tprod K x) = Ia * U := by
        rw [reducedInclusion_ofLetter_mul, prepend_of_tprod,
          reducedInclusion_of K M ⟨m + 1, Nat.succ_pos m⟩]
        exact of_tprod_congr K M (n := m + 1) fun i ↦ congrFun (Fin.cons_self_tail x).symm i
      have hprep (w : TensorWords K M) :
          deconcatenation K M (Ia * w) =
            1 ⊗ₜ[K] (Ia * w) + (LinearMap.mulLeft K Ia).rTensor (TensorWords K M)
              (deconcatenation K M w) := by
        have hw := deconcatenation_reducedInclusion_prepend (R := K) a w
        have heq : reducedInclusion K M ∘ₗ prepend K M a = LinearMap.mulLeft K Ia :=
          LinearMap.ext fun z ↦ (reducedInclusion_ofLetter_mul a z).symm
        rw [reducedInclusion_ofLetter_mul, hw, heq]
      have h1 : (LinearMap.mulLeft K Ia).rTensor (TensorWords K M)
            ((LinearMap.mulLeft K U).rTensor (TensorWords K M) (deconcatenation K M V)) =
          (LinearMap.mulLeft K (Ia * U)).rTensor (TensorWords K M) (deconcatenation K M V) := by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        exact LinearMap.congr_fun (congrArg (LinearMap.rTensor (TensorWords K M))
          (LinearMap.ext fun z ↦ (mul_assoc Ia U z).symm)) _
      have hcomm : (LinearMap.mulLeft K Ia).rTensor (TensorWords K M) ∘ₗ
            (LinearMap.mulRight K V).lTensor (TensorWords K M) =
          (LinearMap.mulRight K V).lTensor (TensorWords K M) ∘ₗ
            (LinearMap.mulLeft K Ia).rTensor (TensorWords K M) :=
        TensorProduct.ext' fun _ _ ↦ rfl
      have h2 := LinearMap.congr_fun hcomm (deconcatenation K M U)
      simp only [LinearMap.comp_apply] at h2
      have ih_map : (LinearMap.mulLeft K Ia).rTensor (TensorWords K M)
            (deconcatenation K M (U * V)) + (Ia * U) ⊗ₜ[K] V =
          (LinearMap.mulLeft K Ia).rTensor (TensorWords K M)
            ((LinearMap.mulLeft K U).rTensor (TensorWords K M) (deconcatenation K M V)) +
          (LinearMap.mulLeft K Ia).rTensor (TensorWords K M)
            ((LinearMap.mulRight K V).lTensor (TensorWords K M) (deconcatenation K M U)) := by
        have h := congrArg ((LinearMap.mulLeft K Ia).rTensor (TensorWords K M)) (ih x')
        simpa only [U, V, map_add, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply] using h
      rw [hx_eq, mul_assoc Ia U V, hprep (U * V), hprep U, add_assoc, ih_map, h1, h2]
      simp only [map_add, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, mul_assoc Ia U V]
      abel
  exact eq_sub_of_add_eq (LinearMap.congr_fun (LinearMap.congr_fun h u) v)

variable (K M) in
/-- Equipped with word concatenation and full deconcatenation `deconcatenation K M`,
`TensorWords K M` is a Loday–Ronco unital infinitesimal bialgebra over `K`. -/
theorem isUnitalInfinitesimalBialgebra_deconcatenation :
    InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra (deconcatenation K M) :=
  ⟨deconcatenation_coassoc K M, deconcatenation_one K M, deconcatenation_mul⟩

end Ring

end TensorWords

namespace ReducedTensorWords

section Ring

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

variable (K M) in
/-- Reduced concatenation multiplication on `ReducedTensorWords K M`:
`x * y := p_+(j_+(x) * j_+(y))`. -/
noncomputable instance instMul : Mul (ReducedTensorWords K M) where
  mul x y := TensorWords.reducedProjection K M
    (TensorWords.reducedInclusion K M x * TensorWords.reducedInclusion K M y)

/-- Definitional formula for reduced concatenation on `ReducedTensorWords K M`. -/
theorem mul_def (x y : ReducedTensorWords K M) :
    x * y = TensorWords.reducedProjection K M
      (TensorWords.reducedInclusion K M x * TensorWords.reducedInclusion K M y) := rfl

/-- Including reduced tensor words into `TensorWords K M` preserves concatenation products. -/
@[simp, grind =]
theorem reducedInclusion_mul (x y : ReducedTensorWords K M) :
    TensorWords.reducedInclusion K M (x * y) =
      TensorWords.reducedInclusion K M x * TensorWords.reducedInclusion K M y := by
  rw [mul_def]
  have hc : TensorWords.counit K M
      (TensorWords.reducedInclusion K M x * TensorWords.reducedInclusion K M y) = 0 := by
    rw [TensorWords.counit_mul, TensorWords.counit_reducedInclusion, zero_mul]
  simpa only [hc, map_zero, add_zero] using
    TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit K M
      (TensorWords.reducedInclusion K M x * TensorWords.reducedInclusion K M y)

variable (K M) in
/-- Associative non-unital ring structure on `ReducedTensorWords K M` given by reduced word
concatenation. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (ReducedTensorWords K M) :=
  { (inferInstance : AddCommGroup (ReducedTensorWords K M)), instMul K M with
    left_distrib x y z := TensorWords.reducedInclusion_injective K M <| by
      rw [reducedInclusion_mul, map_add, map_add, reducedInclusion_mul,
        reducedInclusion_mul, mul_add]
    right_distrib x y z := TensorWords.reducedInclusion_injective K M <| by
      rw [reducedInclusion_mul, map_add, map_add, reducedInclusion_mul,
        reducedInclusion_mul, add_mul]
    zero_mul x := TensorWords.reducedInclusion_injective K M <| by
      rw [reducedInclusion_mul, map_zero, zero_mul]
    mul_zero x := TensorWords.reducedInclusion_injective K M <| by
      rw [reducedInclusion_mul, map_zero, mul_zero]
    mul_assoc x y z := TensorWords.reducedInclusion_injective K M <| by
      rw [reducedInclusion_mul, reducedInclusion_mul,
        reducedInclusion_mul, reducedInclusion_mul, mul_assoc] }

variable (K M) in
/-- Left scalar-tower compatibility `(r • x) * y = r • (x * y)` for reduced concatenation on
`ReducedTensorWords K M`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower K (ReducedTensorWords K M) (ReducedTensorWords K M) where
  smul_assoc r x y := TensorWords.reducedInclusion_injective K M <| by
    change TensorWords.reducedInclusion K M ((r • x) * y) =
      TensorWords.reducedInclusion K M (r • (x * y))
    rw [reducedInclusion_mul, map_smul, map_smul, reducedInclusion_mul, smul_mul_assoc]

variable (K M) in
/-- Right scalar-multiplication compatibility `r • (x * y) = x * (r • y)` for reduced
concatenation on `ReducedTensorWords K M`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass K (ReducedTensorWords K M) (ReducedTensorWords K M) where
  smul_comm r x y := TensorWords.reducedInclusion_injective K M <| by
    change TensorWords.reducedInclusion K M (r • (x * y)) =
      TensorWords.reducedInclusion K M (x * (r • y))
    rw [map_smul, reducedInclusion_mul, reducedInclusion_mul, map_smul, mul_smul_comm]

variable (K M) in
/-- `TensorWords.reducedInclusion K M` bundled as a non-unital `K`-algebra homomorphism
`ReducedTensorWords K M →ₙₐ[K] TensorWords K M` onto `ker(counit K M)`. -/
noncomputable def reducedConcatNonUnitalAlgHom :
    ReducedTensorWords K M →ₙₐ[K] TensorWords K M where
  toFun := TensorWords.reducedInclusion K M
  map_smul' := (TensorWords.reducedInclusion K M).map_smul'
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := reducedInclusion_mul

/-- Definitional underlying linear map of `ReducedTensorWords.reducedConcatNonUnitalAlgHom`. -/
theorem reducedConcatNonUnitalAlgHom_def :
    (reducedConcatNonUnitalAlgHom K M : ReducedTensorWords K M →ₗ[K] TensorWords K M) =
      TensorWords.reducedInclusion K M := (rfl)

/-- Pointwise evaluation of `ReducedTensorWords.reducedConcatNonUnitalAlgHom` agrees with
`TensorWords.reducedInclusion`. -/
@[simp, grind =]
theorem reducedConcatNonUnitalAlgHom_apply (x : ReducedTensorWords K M) :
    reducedConcatNonUnitalAlgHom K M x = TensorWords.reducedInclusion K M x := (rfl)

/-- Reduced concatenation of pure tensor words appends their letter tuples. -/
theorem of_tprod_mul_of_tprod {l n : {k : ℕ // 0 < k}} (x : Fin l.1 → M) (y : Fin n.1 → M) :
    of K M l (PiTensorProduct.tprod K x) * of K M n (PiTensorProduct.tprod K y) =
      of K M ⟨l.1 + n.1, Nat.add_pos_left l.2 n.1⟩
        (PiTensorProduct.tprod K (Fin.append x y)) :=
  TensorWords.reducedInclusion_injective K M <| by
    rw [reducedInclusion_mul, TensorWords.reducedInclusion_of, TensorWords.reducedInclusion_of,
      TensorWords.of_tprod_mul_of_tprod, TensorWords.reducedInclusion_of]

/-- Loday–Ronco non-unital infinitesimal compatibility between reduced word concatenation and
reduced deconcatenation on `ReducedTensorWords K M`:
`Δ̄(x * y) = (L_x ⊗ id)(Δ̄ y) + (id ⊗ R_y)(Δ̄ x) + x ⊗ y`. -/
theorem deconcatenation_mul (x y : ReducedTensorWords K M) :
    deconcatenation K M (x * y) =
      (LinearMap.mulLeft K x).rTensor (ReducedTensorWords K M) (deconcatenation K M y) +
        (LinearMap.mulRight K y).lTensor (ReducedTensorWords K M) (deconcatenation K M x) +
        x ⊗ₜ[K] y := by
  let P := TensorProduct.map (TensorWords.reducedProjection K M)
    (TensorWords.reducedProjection K M)
  have h1 : P ((LinearMap.mulLeft K (TensorWords.reducedInclusion K M x)).rTensor
        (TensorWords K M) (TensorWords.deconcatenation K M (TensorWords.reducedInclusion K M y))) =
      (LinearMap.mulLeft K x).rTensor (ReducedTensorWords K M) (deconcatenation K M y) +
        x ⊗ₜ[K] y := by
    rw [TensorWords.deconcatenation_comp_reducedInclusion_apply]
    simp only [P, map_add, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one,
      TensorProduct.map_tmul, TensorWords.reducedProjection_reducedInclusion,
      TensorWords.reducedProjection_one, TensorProduct.tmul_zero, add_zero]
    have hL : P ∘ₗ (LinearMap.mulLeft K (TensorWords.reducedInclusion K M x)).rTensor
          (TensorWords K M) ∘ₗ TensorProduct.map (TensorWords.reducedInclusion K M)
            (TensorWords.reducedInclusion K M) =
        (LinearMap.mulLeft K x).rTensor (ReducedTensorWords K M) :=
      TensorProduct.ext' fun a b ↦ by
        simp [P, ← reducedInclusion_mul, TensorWords.reducedProjection_reducedInclusion]
    have hL' := LinearMap.congr_fun hL (deconcatenation K M y)
    simp only [LinearMap.comp_apply] at hL'
    rw [hL', add_comm]
  have h2 : P ((LinearMap.mulRight K (TensorWords.reducedInclusion K M y)).lTensor
        (TensorWords K M) (TensorWords.deconcatenation K M (TensorWords.reducedInclusion K M x))) =
      (LinearMap.mulRight K y).lTensor (ReducedTensorWords K M) (deconcatenation K M x) +
        x ⊗ₜ[K] y := by
    rw [TensorWords.deconcatenation_comp_reducedInclusion_apply]
    simp only [P, map_add, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, one_mul,
      TensorProduct.map_tmul, TensorWords.reducedProjection_reducedInclusion,
      TensorWords.reducedProjection_one, TensorProduct.zero_tmul, zero_add]
    have hR : P ∘ₗ (LinearMap.mulRight K (TensorWords.reducedInclusion K M y)).lTensor
          (TensorWords K M) ∘ₗ TensorProduct.map (TensorWords.reducedInclusion K M)
            (TensorWords.reducedInclusion K M) =
        (LinearMap.mulRight K y).lTensor (ReducedTensorWords K M) :=
      TensorProduct.ext' fun a b ↦ by
        simp [P, ← reducedInclusion_mul, TensorWords.reducedProjection_reducedInclusion]
    have hR' := LinearMap.congr_fun hR (deconcatenation K M x)
    simp only [LinearMap.comp_apply] at hR'
    rw [hR', add_comm]
  rw [← TensorWords.map_reducedProjection_deconcatenation_reducedInclusion K M (x * y),
    reducedInclusion_mul, TensorWords.deconcatenation_mul]
  change P _ = _
  rw [map_sub, map_add, h1, h2]
  simp only [P, TensorProduct.map_tmul, TensorWords.reducedProjection_reducedInclusion]
  abel

variable (K M) in
/-- Equipped with reduced concatenation and reduced deconcatenation `deconcatenation K M`,
`ReducedTensorWords K M` is a Loday–Ronco non-unital infinitesimal bialgebra over `K`. -/
theorem isNonUnitalInfinitesimalBialgebra_deconcatenation :
    InfinitesimalBialgebra.IsNonUnitalInfinitesimalBialgebra (deconcatenation K M) :=
  ⟨deconcatenation_coassoc K M, deconcatenation_mul⟩

/-! ### 2. Quillen's primitive filtration and the Loday–Ronco Eulerian idempotent -/

variable (K M) in
/-- For every `p : ℕ`, Quillen's primitive filtration step
`InfinitesimalBialgebra.primFiltration (deconcatenation K M) p` coincides with the bounded
tensor-length submodule `ReducedTensorWords.filtration K M p`. -/
@[simp, grind =]
theorem primFiltration_deconcatenation (p : ℕ) :
    InfinitesimalBialgebra.primFiltration (deconcatenation K M) p = filtration K M p := by
  induction p with
  | zero => rw [InfinitesimalBialgebra.primFiltration_zero, filtration_zero]
  | succ p ih =>
    refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rw [InfinitesimalBialgebra.mem_primFiltration_succ_iff, ih] at hz
      rw [mem_filtration_iff]
      intro k hk
      have hcut := LinearMap.congr_fun (map_component_deconcatenation K M k (by omega)) z
      simp only [LinearMap.comp_apply] at hcut
      obtain ⟨t, ht⟩ := hz
      have hvan : TensorProduct.map (component K M 1) (component K M ⟨k.1 - 1, by omega⟩)
          (TensorProduct.map (filtration K M p).subtype (filtration K M p).subtype t) = 0 :=
        TensorProduct.inductionOn t
          (fun a b ↦ by
            simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
            rw [(mem_filtration_iff K M p b.1).1 b.2 ⟨k.1 - 1, by omega⟩ (by dsimp only; omega),
              TensorProduct.tmul_zero])
          (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
      rw [ht] at hvan
      rw [hvan] at hcut
      exact TensorPower.splitAt_injective K M k.1 1 (by omega)
        (hcut.symm.trans (map_zero _).symm)
    · rw [InfinitesimalBialgebra.mem_primFiltration_succ_iff, ih]
      exact map_deconcatenation_filtration_succ_le K M p ⟨z, hz, rfl⟩

variable (K M) in
/-- Reduced deconcatenation on `ReducedTensorWords K M` forms a connected non-counital coalgebra in
Quillen's primitive filtration sense. -/
theorem isConnectedCoalgebra_deconcatenation :
    InfinitesimalBialgebra.IsConnectedCoalgebra (deconcatenation K M) := by
  rw [InfinitesimalBialgebra.isConnectedCoalgebra_iff]
  exact fun z ↦ let ⟨p, hp⟩ := exists_mem_filtration K M z
    ⟨p, (primFiltration_deconcatenation K M p).symm ▸ hp⟩

variable (K M) in
/-- The Loday–Ronco Eulerian idempotent on `ReducedTensorWords K M`, retracting nonempty tensor
words onto single letters while annihilating all reduced concatenation products. -/
noncomputable def eulerianIdempotent :
    ReducedTensorWords K M →ₗ[K] ReducedTensorWords K M :=
  InfinitesimalBialgebra.eulerianIdempotent (isConnectedCoalgebra_deconcatenation K M)

variable (K M) in
/-- Definitional unfolding of `ReducedTensorWords.eulerianIdempotent`. -/
theorem eulerianIdempotent_def :
    eulerianIdempotent K M =
      InfinitesimalBialgebra.eulerianIdempotent
        (isConnectedCoalgebra_deconcatenation K M) := (rfl)

/-- `eulerianIdempotent K M` is idempotent under composition (`e ∘ₗ e = e`). -/
@[simp, grind =]
theorem eulerianIdempotent_comp_self :
    (eulerianIdempotent K M).comp (eulerianIdempotent K M) = eulerianIdempotent K M :=
  InfinitesimalBialgebra.eulerianIdempotent_comp_self
    (isNonUnitalInfinitesimalBialgebra_deconcatenation K M)
    (isConnectedCoalgebra_deconcatenation K M)

/-- Pointwise idempotence of `eulerianIdempotent K M`: applying it twice equals applying it once.
-/
@[simp, grind =]
theorem eulerianIdempotent_eulerianIdempotent (x : ReducedTensorWords K M) :
    eulerianIdempotent K M (eulerianIdempotent K M x) = eulerianIdempotent K M x :=
  LinearMap.congr_fun eulerianIdempotent_comp_self x

/-- `eulerianIdempotent K M` is an idempotent element of `Module.End K (ReducedTensorWords K M)`. -/
theorem isIdempotentElem_eulerianIdempotent :
    IsIdempotentElem (eulerianIdempotent K M) :=
  eulerianIdempotent_comp_self

/-- Every single letter `ofLetter K M m` is fixed by `eulerianIdempotent K M`. -/
@[simp, grind =]
theorem eulerianIdempotent_ofLetter (m : M) :
    eulerianIdempotent K M (ofLetter K M m) = ofLetter K M m :=
  InfinitesimalBialgebra.eulerianIdempotent_apply_of_mem_prim
    (isConnectedCoalgebra_deconcatenation K M)
    ((InfinitesimalBialgebra.mem_prim_iff _ _).2 (deconcatenation_ofLetter K M m))

/-- The linear range of `eulerianIdempotent K M` equals the single-letter submodule
`LinearMap.range (ofLetter K M)`. -/
@[simp]
theorem range_eulerianIdempotent_eq_range_ofLetter :
    LinearMap.range (eulerianIdempotent K M) = LinearMap.range (ofLetter K M) := by
  rw [eulerianIdempotent_def,
    InfinitesimalBialgebra.range_eulerianIdempotent
      (isNonUnitalInfinitesimalBialgebra_deconcatenation K M)
      (isConnectedCoalgebra_deconcatenation K M)]
  ext x
  rw [InfinitesimalBialgebra.mem_prim_iff, deconcatenation_eq_zero_iff]

/-- `eulerianIdempotent K M` annihilates every reduced concatenation product `x * y` of nonempty
tensor words. -/
@[simp, grind =]
theorem eulerianIdempotent_mul_eq_zero (x y : ReducedTensorWords K M) :
    eulerianIdempotent K M (x * y) = 0 :=
  InfinitesimalBialgebra.eulerianIdempotent_mul_eq_zero
    (isNonUnitalInfinitesimalBialgebra_deconcatenation K M)
    (isConnectedCoalgebra_deconcatenation K M) x y

end Ring

/-! ### 3. Non-vacuity witness on `[Nontrivial]` carriers -/

/-- Concrete `[Nontrivial]` witness on `ReducedTensorWords ℤ ℤ`: the single letter `ofLetter 1` is
nonzero and fixed by `eulerianIdempotent ℤ ℤ`, while its reduced concatenation square
`ofLetter 1 * ofLetter 1` is nonzero and annihilated by `eulerianIdempotent ℤ ℤ`. -/
theorem exists_eulerianIdempotent_witness_int :
    let u := ofLetter ℤ ℤ (1 : ℤ)
    u ≠ 0 ∧ eulerianIdempotent ℤ ℤ u = u ∧
      u * u ≠ 0 ∧ eulerianIdempotent ℤ ℤ (u * u) = 0 := by
  intro u
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hl := congrArg (letter ℤ ℤ) h0
    rw [letter_ofLetter, map_zero] at hl
    exact one_ne_zero hl
  have huu_ne : u * u ≠ 0 := fun h0 ↦ by
    have htwo : u * u = of ℤ ℤ (2 : ℕ+) (PiTensorProduct.tprod ℤ ![1, 1]) := by
      change ofLetter ℤ ℤ (1 : ℤ) * ofLetter ℤ ℤ (1 : ℤ) = _
      rw [ofLetter_eq_of_tprod, of_tprod_mul_of_tprod]
      exact of_tprod_congr ℤ ℤ _ rfl fun i ↦ by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hd := congrArg (TensorProduct.map (letter ℤ ℤ) (letter ℤ ℤ) ∘ₗ deconcatenation ℤ ℤ)
      (htwo.symm.trans h0)
    simp only [LinearMap.comp_apply, deconcatenation_of_two, TensorProduct.map_tmul,
      letter_ofLetter, map_zero] at hd
    have h1 := congrArg (TensorProduct.lid ℤ ℤ) hd
    simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h1
    exact one_ne_zero h1
  exact ⟨hu_ne, eulerianIdempotent_ofLetter (1 : ℤ), huu_ne, eulerianIdempotent_mul_eq_zero u u⟩

end ReducedTensorWords

end TauCeti

end
