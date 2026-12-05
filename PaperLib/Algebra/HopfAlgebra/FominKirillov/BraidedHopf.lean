module

public import PaperLib.Algebra.HopfAlgebra.FominKirillov.Basic
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedCoproduct

/-!
# Fomin–Kirillov Algebras: Braided Hopf Structure and Primitives

Construction (under standard Lean axioms) of the braided Hopf algebra structure on the
Fomin–Kirillov
algebra
$\mathcal{E}_n$ over a commutative ring `K`: the braided coproduct `comul`, bidegree components
`comulDegComp`, graded coassociativity, the braided antipode `antipode` with its anti-coalgebra
law `comul_antipode`, and braided primitives `IsBraidedPrimitive`.

## Main declarations

- **Braided coproduct and bidegree components**: `PaperLib.FominKirillov.comul`,
  `PaperLib.FominKirillov.counitLeft_comul`, `PaperLib.FominKirillov.counitRight_comul`,
  `PaperLib.FominKirillov.comul_coassoc`, `PaperLib.FominKirillov.comul_single_one_smul`,
  `PaperLib.FominKirillov.comul_mem_weightSpace`, `PaperLib.FominKirillov.comulDegComp`,
  `PaperLib.FominKirillov.comulDegComp_zero_right`, `PaperLib.FominKirillov.comulDegComp_zero_left`,
  `PaperLib.FominKirillov.comul_degSpace_sum`,
  `PaperLib.FominKirillov.comulDegComp_eq_zero_of_add_ne`,
  `PaperLib.FominKirillov.comulDegComp_coassoc`.
- **Braided antipode**: `PaperLib.FominKirillov.antipode`,
  `PaperLib.FominKirillov.antipode_mul_of_mem_weightSpace`,
  `PaperLib.FominKirillov.antipode_mem_degSpace`,
  `PaperLib.FominKirillov.antipode_mem_weightSpace`,
  `PaperLib.FominKirillov.antipode_single_one_smul`,
  `PaperLib.FominKirillov.antipode_antipode_of_mem`, `PaperLib.FominKirillov.antipode_bijective`,
  `PaperLib.FominKirillov.antipode_left_axiom`, `PaperLib.FominKirillov.antipode_right_axiom`,
  `PaperLib.FominKirillov.comul_antipode`, `PaperLib.FominKirillov.comulDegComp_antipode`,
  `PaperLib.FominKirillov.comulDegComp_antipode_eq_zero_iff`.
- **Braided primitives**: `PaperLib.FominKirillov.IsBraidedPrimitive`,
  `PaperLib.FominKirillov.not_isBraidedPrimitive_one`,
  `PaperLib.FominKirillov.isBraidedPrimitive_iff_comulDegComp_eq_zero`.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace mem_weightSpace)
open NicholsAlgebra (BraidedTensor btMapLin btMapLin_btmul btmulMul btmulMul_btmul btSwap
  btSwap_btmul_of_mem_weightSpace)

namespace PaperLib

namespace FominKirillov

/-! ### 1. Braided Coproduct and Bidegree Components -/

section BraidedCoproduct

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma primGen_mul {i j k l : Fin n} (hij : i ≠ j) :
    (BraidedTensor.btmul (K := K) (G := Equiv.Perm (Fin n)) (gen (K := K) i j)
        (1 : FominKirillovAlgebra K n) +
      BraidedTensor.btmul (1 : FominKirillovAlgebra K n) (gen (K := K) i j)) *
    (BraidedTensor.btmul (gen (K := K) k l) (1 : FominKirillovAlgebra K n) +
      BraidedTensor.btmul (1 : FominKirillovAlgebra K n) (gen (K := K) k l)) =
      BraidedTensor.btmul (gen (K := K) i j * gen k l) (1 : FominKirillovAlgebra K n) +
      BraidedTensor.btmul (gen (K := K) i j) (gen k l) +
      BraidedTensor.btmul (gen (K := K) (Equiv.swap i j k) (Equiv.swap i j l)) (gen i j) +
      BraidedTensor.btmul (1 : FominKirillovAlgebra K n) (gen (K := K) i j * gen k l) := by
  have h1 := NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
    (K := K) (G := Equiv.Perm (Fin n)) (A := FominKirillovAlgebra K n)
  have hswap := gen_mem_weightSpace (K := K) hij
  simp only [add_mul, mul_add]
  rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace h1,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace h1,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hswap,
    BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hswap,
    NicholsAlgebra.single_one_one_smul, NicholsAlgebra.single_one_one_smul,
    NicholsAlgebra.IsYDAlgebra.smul_one, single_one_smul_gen, mul_one, one_mul, one_mul, mul_one]
  abel

variable (K n) in
/-- Braided coproduct `Δ : E_n →ₐ[K] E_n ⊗_c E_n` making `FominKirillovAlgebra K n` a
`Perm (Fin n)`-Yetter–Drinfeld bialgebra. -/
noncomputable def comul :
    FominKirillovAlgebra K n →ₐ[K]
      BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) (FominKirillovAlgebra K n) :=
  lift (fun i j ↦ BraidedTensor.btmul (gen (K := K) i j) (1 : FominKirillovAlgebra K n) +
      BraidedTensor.btmul (1 : FominKirillovAlgebra K n) (gen (K := K) i j))
    (fun i ↦ by simp)
    (fun i j ↦ by rw [gen_swap i j, BraidedTensor.neg_btmul, BraidedTensor.btmul_neg]; abel)
    (fun {i j} hij ↦ by
      rw [primGen_mul hij, Equiv.swap_apply_left, Equiv.swap_apply_right, gen_mul_self,
        gen_swap j i, BraidedTensor.neg_btmul, BraidedTensor.zero_btmul, BraidedTensor.btmul_zero]
      abel)
    (fun {i j k l} hij hkl hik hil hjk hjl ↦ by
      rw [primGen_mul hij, primGen_mul hkl, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
        Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm, Equiv.swap_apply_of_ne_of_ne hik hil,
        Equiv.swap_apply_of_ne_of_ne hjk hjl, gen_comm_of_disjoint hik hil hjk hjl]
      abel)
    (fun {i j k} hij hjk hki ↦ by
      let BT := BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n)
      let tm (u v : FominKirillovAlgebra K n) : BT := BraidedTensor.btmul u v
      rw [primGen_mul hij, primGen_mul hjk, primGen_mul hki,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hki hjk.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hki.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hjk hij.symm]
      change (tm (gen i j * gen j k) 1 + tm (gen i j) (gen j k) + tm (gen i k) (gen i j) +
          tm 1 (gen i j * gen j k)) +
        (tm (gen j k * gen k i) 1 + tm (gen j k) (gen k i) + tm (gen j i) (gen j k) +
          tm 1 (gen j k * gen k i)) +
        (tm (gen k i * gen i j) 1 + tm (gen k i) (gen i j) + tm (gen k j) (gen k i) +
          tm 1 (gen k i * gen i j)) = 0
      have hsw : ∀ a b c d : Fin n, tm (gen b a) (gen c d) = -tm (gen a b) (gen c d) :=
        fun a b c d ↦ by
          change BraidedTensor.btmul (gen b a) (gen c d) = -BraidedTensor.btmul (gen a b) (gen c d)
          rw [gen_swap a b, BraidedTensor.neg_btmul]
      have hleft : tm (gen i j * gen j k) 1 + tm (gen j k * gen k i) 1 +
          tm (gen k i * gen i j) 1 = 0 := by
        change BraidedTensor.btmul _ 1 + BraidedTensor.btmul _ 1 + BraidedTensor.btmul _ 1 = 0
        rw [← BraidedTensor.add_btmul, ← BraidedTensor.add_btmul, gen_three_term,
          BraidedTensor.zero_btmul]
      have hright : tm 1 (gen i j * gen j k) + tm 1 (gen j k * gen k i) +
          tm 1 (gen k i * gen i j) = 0 := by
        change BraidedTensor.btmul 1 _ + BraidedTensor.btmul 1 _ + BraidedTensor.btmul 1 _ = 0
        rw [← BraidedTensor.btmul_add, ← BraidedTensor.btmul_add, gen_three_term,
          BraidedTensor.btmul_zero]
      rw [hsw k i i j, hsw i j j k, hsw j k k i]
      calc
        _ = (tm (gen i j * gen j k) 1 + tm (gen j k * gen k i) 1 + tm (gen k i * gen i j) 1) +
            (tm 1 (gen i j * gen j k) + tm 1 (gen j k * gen k i) +
              tm 1 (gen k i * gen i j)) := by abel
        _ = 0 := by rw [hleft, hright, add_zero])

@[simp] theorem comul_gen (i j : Fin n) :
    comul K n (gen i j) = BraidedTensor.btmul (gen i j) 1 + BraidedTensor.btmul 1 (gen i j) :=
  lift_gen _ _ _ _ _ _ i j

@[simp] theorem comul_ι (v : GenSpace K n) :
    comul K n (ι K n v) = BraidedTensor.btmul (ι K n v) 1 + BraidedTensor.btmul 1 (ι K n v) := by
  let f := (comul K n).toLinearMap.comp (ι K n)
  let g := (BraidedTensor.inl K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)).toLinearMap.comp (ι K n) +
    (BraidedTensor.inr K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)).toLinearMap.comp (ι K n)
  exact LinearMap.congr_fun
    (GenSpace.linearMap_ext (f := f) (g := g) fun i j ↦ by
      simp only [f, g, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        ← gen_def, comul_gen]; rfl) v

theorem comul_one : comul K n (1 : FominKirillovAlgebra K n) = BraidedTensor.btmul 1 1 := map_one _

theorem comul_algebraMap (r : K) :
    comul K n (algebraMap K (FominKirillovAlgebra K n) r) =
      BraidedTensor.btmul (algebraMap K (FominKirillovAlgebra K n) r) 1 :=
  AlgHom.commutes (comul K n) r

/-- Left counit axiom `(ε ⊗ id) ∘ Δ = id` for `FominKirillovAlgebra K n`. -/
theorem counitLeft_comul (a : FominKirillovAlgebra K n) :
    BraidedTensor.counitLeft (G := Equiv.Perm (Fin n)) (counit K n)
      (counit_single_one_smul (K := K) (n := n)) (comul K n a) = a :=
  AlgHom.congr_fun
    (algHom_ext
      (f := (BraidedTensor.counitLeft (G := Equiv.Perm (Fin n)) (counit K n)
        (counit_single_one_smul (K := K) (n := n))).comp (comul K n))
      (g := AlgHom.id K (FominKirillovAlgebra K n)) fun i j ↦ by simp) a

/-- Right counit axiom `(id ⊗ ε) ∘ Δ = id` for `FominKirillovAlgebra K n`. -/
theorem counitRight_comul (a : FominKirillovAlgebra K n) :
    BraidedTensor.counitRight (G := Equiv.Perm (Fin n)) (counit K n)
      (fun _ _ hg hb ↦ counit_eq_zero_of_mem_weightSpace hg hb) (comul K n a) = a :=
  AlgHom.congr_fun
    (algHom_ext
      (f := (BraidedTensor.counitRight (G := Equiv.Perm (Fin n)) (counit K n)
        (fun _ _ hg hb ↦ counit_eq_zero_of_mem_weightSpace hg hb)).comp (comul K n))
      (g := AlgHom.id K (FominKirillovAlgebra K n)) fun i j ↦ by simp) a

/-- `Perm (Fin n)`-equivariance of the braided coproduct `comul K n`. -/
theorem comul_single_one_smul (σ : Equiv.Perm (Fin n)) (a : FominKirillovAlgebra K n) :
    comul K n (MonoidAlgebra.single σ (1 : K) • a) =
      MonoidAlgebra.single σ (1 : K) • comul K n a :=
  AlgHom.congr_fun
    (algHom_ext
      (f := (comul K n).comp (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) σ))
      (g := (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) σ).comp (comul K n))
      fun i j ↦ by simp [NicholsAlgebra.IsYDAlgebra.smul_one]) a

/-- Weight preservation of the braided coproduct `comul K n`. -/
theorem comul_mem_weightSpace {g : Equiv.Perm (Fin n)} {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g) :
    comul K n a ∈ weightSpace K (Equiv.Perm (Fin n))
      (BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) (FominKirillovAlgebra K n))
      g := by
  have heq : (NicholsAlgebra.IsYDAlgebra.coactAlgHom (K := K) (G := Equiv.Perm (Fin n))).comp
        (comul K n) =
      (Algebra.TensorProduct.map (comul K n)
        (AlgHom.id K (MonoidAlgebra K (Equiv.Perm (Fin n))))).comp
        (NicholsAlgebra.IsYDAlgebra.coactAlgHom (K := K) (G := Equiv.Perm (Fin n))) :=
    algHom_ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have h1 := BraidedTensor.btmul_mem_weightSpace (gen_mem_weightSpace (K := K) hij)
          (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
            (A := FominKirillovAlgebra K n))
        have h2 := BraidedTensor.btmul_mem_weightSpace
          (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := Equiv.Perm (Fin n))
            (A := FominKirillovAlgebra K n))
          (gen_mem_weightSpace (K := K) hij)
        rw [mul_one] at h1; rw [one_mul] at h2
        simp only [AlgHom.comp_apply, comul_gen, NicholsAlgebra.IsYDAlgebra.coactAlgHom_apply,
          mem_weightSpace.mp (Submodule.add_mem _ h1 h2),
          mem_weightSpace.mp (gen_mem_weightSpace (K := K) hij),
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [mem_weightSpace] at ha ⊢
  simpa [ha] using AlgHom.congr_fun heq a

/-- Coassociativity of the braided coproduct `comul K n`. -/
theorem comul_coassoc :
    (BraidedTensor.assoc K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (FominKirillovAlgebra K n)).toAlgHom.comp
      ((BraidedTensor.map (comul K n) (AlgHom.id K (FominKirillovAlgebra K n))
        (comul_single_one_smul (K := K) (n := n))
        (fun _ _ h ↦ by simpa using h)).comp (comul K n)) =
    (BraidedTensor.map (AlgHom.id K (FominKirillovAlgebra K n)) (comul K n)
      (fun _ _ ↦ by simp) (fun _ _ h ↦ comul_mem_weightSpace h)).comp (comul K n) :=
  algHom_ext fun i j ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, comul_gen, map_add,
      BraidedTensor.map_btmul, map_one, AlgHom.id_apply, BraidedTensor.add_btmul,
      BraidedTensor.btmul_add, BraidedTensor.assoc_btmul, add_assoc]
    have h1 : (1 : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n)) = BraidedTensor.btmul 1 1 := BraidedTensor.one_def
    rw [h1, BraidedTensor.assoc_btmul]

variable (K n) in
/-- Homogeneous bidegree-`(p, q)` component `Δ_{p, q} : E_n →ₗ[K] E_n ⊗[K] E_n` of the
braided coproduct. -/
noncomputable def comulDegComp (p q : ℕ) :
    FominKirillovAlgebra K n →ₗ[K] FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n :=
  (TensorProduct.map (degProj K n p) (degProj K n q)).comp
    ((BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)).toLinearMap.comp (comul K n).toLinearMap)

theorem comulDegComp_def (p q : ℕ) (a : FominKirillovAlgebra K n) :
    comulDegComp K n p q a =
      TensorProduct.map (degProj K n p) (degProj K n q)
        (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
          (FominKirillovAlgebra K n) (comul K n a)) := by
  simp only [comulDegComp, LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]

/-- Any degree-preserving `K`-linear endomorphism of `E_n` commutes with `degProj K n d`. -/
theorem degProj_comm_of_preserves
    (f : FominKirillovAlgebra K n →ₗ[K] FominKirillovAlgebra K n)
    (hf : ∀ d a, a ∈ degSpace K n d → f a ∈ degSpace K n d) (d : ℕ)
    (a : FominKirillovAlgebra K n) :
    degProj K n d (f a) = f (degProj K n d a) := by
  obtain ⟨N, ha⟩ := exists_finset_sum_degProj a
  conv_lhs => rw [ha, map_sum, map_sum]
  by_cases hle : d ≤ N
  · rw [Finset.sum_eq_single d]
    · exact degProj_of_mem (hf d _ (degProj_mem_degSpace d a))
    · intro k _ hkd
      exact degProj_of_mem_of_ne (Ne.symm hkd) (hf k _ (degProj_mem_degSpace k a))
    · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hd
  · have h0 : degProj K n d a = 0 := by
      conv_lhs => rw [ha, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact degProj_of_mem_of_ne (by omega) (degProj_mem_degSpace k a)
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact degProj_of_mem_of_ne (by omega) (hf k _ (degProj_mem_degSpace k a))

/-- Each homogeneous degree projection preserves `Perm (Fin n)`-weight spaces. -/
theorem degProj_mem_weightSpace {g : Equiv.Perm (Fin n)} (d : ℕ)
    {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g) :
    degProj K n d a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g := by
  rw [← TauCeti.Comodule.weightProj_of_mem ha,
    degProj_comm_of_preserves (weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g)
      (fun _ _ h ↦ weightProj_mem_degSpace g h)]
  exact weightProj_mem_weightSpace g _

private theorem degProj_comul_mem_total (d : ℕ) {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d) :
    (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (comul K n a)) ∈
      Submodule.span K {z : FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n |
        ∃ (p q : ℕ) (u v : FominKirillovAlgebra K n),
          p + q = d ∧ u ∈ degSpace K n p ∧ v ∈ degSpace K n q ∧ z = u ⊗ₜ[K] v} := by
  classical
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let S (m : ℕ) : Submodule K (A ⊗[K] A) :=
    Submodule.span K {z : A ⊗[K] A |
      ∃ (p q : ℕ) (u v : A),
        p + q = m ∧ u ∈ degSpace K n p ∧ v ∈ degSpace K n q ∧ z = u ⊗ₜ[K] v}
  have hS_mul : ∀ {m₁ m₂ : ℕ} {x y : BraidedTensor K G A A},
      x.toTensor ∈ S m₁ → y.toTensor ∈ S m₂ → (x * y).toTensor ∈ S (m₁ + m₂) := by
    intro m₁ m₂ x y hx hy
    have hmul : ∀ t₁ t₂ : A ⊗[K] A, t₁ ∈ S m₁ → t₂ ∈ S m₂ →
        ((BraidedTensor.toTensorEquiv K G A A).symm t₁ *
          (BraidedTensor.toTensorEquiv K G A A).symm t₂).toTensor ∈ S (m₁ + m₂) := by
      intro t₁ t₂ ht₁ ht₂
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by
          rw [map_add, add_mul, BraidedTensor.toTensor_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h₁ ↦ by
          rw [map_smul, smul_mul_assoc, BraidedTensor.toTensor_smul]
          exact Submodule.smul_mem _ r h₁) ht₁
      rintro _ ⟨p₁, q₁, u₁, v₁, hm₁, hu₁, hv₁, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by
          rw [map_add, mul_add, BraidedTensor.toTensor_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h₁ ↦ by
          rw [map_smul, mul_smul_comm, BraidedTensor.toTensor_smul]
          exact Submodule.smul_mem _ r h₁) ht₂
      rintro _ ⟨p₂, q₂, u₂, v₂, hm₂, hu₂, hv₂, rfl⟩
      rw [BraidedTensor.toTensorEquiv_symm_tmul, BraidedTensor.toTensorEquiv_symm_tmul,
        ← weightDecomposition_sum (R := K) (G := G) v₁, Finsupp.sum,
        BraidedTensor.btmul_sum, Finset.sum_mul, BraidedTensor.toTensor_sum]
      refine Submodule.sum_mem _ fun g _ ↦ ?_
      rw [weightDecomposition_apply,
        BraidedTensor.btmul_mul_btmul_of_mem_weightSpace (weightProj_mem_weightSpace g v₁),
        BraidedTensor.toTensor_btmul]
      exact Submodule.subset_span ⟨p₁ + p₂, q₁ + q₂, _, _, by omega,
        mul_mem_degSpace hu₁ (single_one_smul_mem_degSpace g hu₂),
        mul_mem_degSpace (weightProj_mem_degSpace g hv₁) hv₂, rfl⟩
    exact hmul x.toTensor y.toTensor hx hy
  have hall : ∀ x : A, ∀ m : ℕ, (comul K n (degProj K n m x)).toTensor ∈ S m := fun x ↦ by
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      intro m
      by_cases hm : m = 0
      · subst hm; rw [degProj_of_mem (algebraMap_mem_degSpace_zero r), comul_algebraMap,
          BraidedTensor.toTensor_btmul]
        exact Submodule.subset_span ⟨0, 0, _, 1, rfl, algebraMap_mem_degSpace_zero r,
          one_mem_degSpace, rfl⟩
      · rw [degProj_of_mem_of_ne hm (algebraMap_mem_degSpace_zero r), map_zero,
          BraidedTensor.toTensor_zero]; exact Submodule.zero_mem _
    | gen _ =>
      intro m
      by_cases hm : m = 1
      · subst hm; rw [degProj_of_mem (gen_mem_degSpace _ _), comul_gen, BraidedTensor.toTensor_add,
          BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨1, 0, _, 1, rfl, gen_mem_degSpace _ _, one_mem_degSpace, rfl⟩)
          (Submodule.subset_span ⟨0, 1, 1, _, rfl, one_mem_degSpace, gen_mem_degSpace _ _, rfl⟩)
      · rw [degProj_of_mem_of_ne hm (gen_mem_degSpace _ _), map_zero, BraidedTensor.toTensor_zero]
        exact Submodule.zero_mem _
    | add _ _ ihx ihy =>
      intro m; simp only [map_add, BraidedTensor.toTensor_add]
      exact Submodule.add_mem _ (ihx m) (ihy m)
    | mul x y ihx ihy =>
      intro m
      obtain ⟨N₁, hx⟩ := exists_finset_sum_degProj x
      obtain ⟨N₂, hy⟩ := exists_finset_sum_degProj y
      have hprod : degProj K n m (x * y) =
          ∑ d₁ ∈ Finset.range (N₁ + 1), ∑ d₂ ∈ Finset.range (N₂ + 1),
            if d₁ + d₂ = m then degProj K n d₁ x * degProj K n d₂ y else 0 := by
        conv_lhs => rw [hx, hy]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
        have hmem := mul_mem_degSpace (degProj_mem_degSpace d₁ x) (degProj_mem_degSpace d₂ y)
        split_ifs with h
        · rw [← h, degProj_of_mem hmem]
        · exact degProj_of_mem_of_ne (Ne.symm h) hmem
      rw [hprod, map_sum, BraidedTensor.toTensor_sum]
      refine Submodule.sum_mem _ fun d₁ _ ↦ ?_
      rw [map_sum, BraidedTensor.toTensor_sum]
      refine Submodule.sum_mem _ fun d₂ _ ↦ ?_
      split_ifs with h
      · rw [map_mul, ← h]; exact hS_mul (ihx d₁) (ihy d₂)
      · rw [map_zero, BraidedTensor.toTensor_zero]; exact Submodule.zero_mem _
  have hres := hall a d; rwa [degProj_of_mem ha] at hres

/-- On homogeneous elements of degree `d`, `comul K n` decomposes as the sum of its `(k, d - k)`
bidegree components for `0 ≤ k ≤ d`. -/
theorem comul_degSpace_sum {d : ℕ} {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) :
    BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (comul K n a) =
      ∑ k ∈ Finset.range (d + 1), comulDegComp K n k (d - k) a := by
  change _ = ∑ k ∈ Finset.range (d + 1),
    TensorProduct.map (degProj K n k) (degProj K n (d - k))
      (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n) (comul K n a))
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, Finset.sum_add_distrib, ← h₁, ← h₂])
    (fun r _ _ h₁ ↦ by simp only [map_smul, ← Finset.smul_sum, ← h₁])
    (degProj_comul_mem_total d ha)
  rintro _ ⟨p, q, u, v, hpq, hu, hv, rfl⟩
  rw [Finset.sum_eq_single p]
  · have hq : d - p = q := by omega
    rw [hq, TensorProduct.map_tmul, degProj_of_mem hu, degProj_of_mem hv]
  · intro k _ hkp
    rw [TensorProduct.map_tmul, degProj_of_mem_of_ne hkp hu, TensorProduct.zero_tmul]
  · intro hp; exact absurd (Finset.mem_range.mpr (by omega)) hp

/-- Bidegree components `comulDegComp K n p q` vanish on `degSpace K n d` whenever `p + q ≠ d`. -/
theorem comulDegComp_eq_zero_of_add_ne {d p q : ℕ} (hne : p + q ≠ d)
    {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) :
    comulDegComp K n p q a = 0 := by
  rw [comulDegComp_def]
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [map_smul, h₁, smul_zero]) (degProj_comul_mem_total d ha)
  rintro _ ⟨r, s, u, v, hrs, hu, hv, rfl⟩
  rw [TensorProduct.map_tmul]
  by_cases hpr : p = r
  · rw [degProj_of_mem_of_ne (by omega : q ≠ s) hv, TensorProduct.tmul_zero]
  · rw [degProj_of_mem_of_ne hpr hu, TensorProduct.zero_tmul]

private lemma comulDegComp_degProj_add (p q : ℕ) (a : FominKirillovAlgebra K n) :
    comulDegComp K n p q (degProj K n (p + q) a) = comulDegComp K n p q a := by
  obtain ⟨N, ha⟩ := exists_finset_sum_degProj a
  by_cases hle : p + q ≤ N
  · conv_rhs => rw [ha, map_sum]
    exact (Finset.sum_eq_single (p + q)
      (fun d _ hd ↦ comulDegComp_eq_zero_of_add_ne (Ne.symm hd) (degProj_mem_degSpace d a))
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) h)).symm
  · have h0 : degProj K n (p + q) a = 0 := by
      conv_lhs => rw [ha, map_sum]
      exact Finset.sum_eq_zero fun d hd ↦
        degProj_of_mem_of_ne (by have := Finset.mem_range.mp hd; omega) (degProj_mem_degSpace d a)
    rw [h0, map_zero]; conv_rhs => rw [ha, map_sum]
    exact (Finset.sum_eq_zero fun d hd ↦
      comulDegComp_eq_zero_of_add_ne (by have := Finset.mem_range.mp hd; omega)
        (degProj_mem_degSpace d a)).symm

/-- Left-counit evaluation `Δ_{0, d}(a) = 1 ⊗ a` for `a ∈ degSpace d`. -/
theorem comulDegComp_zero_left {d : ℕ} {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d) :
    comulDegComp K n 0 d a = 1 ⊗ₜ[K] a := by
  have h1 : ∀ z : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n),
      TensorProduct.map (degProj K n 0) LinearMap.id z.toTensor =
        1 ⊗ₜ[K] BraidedTensor.counitLeft (G := Equiv.Perm (Fin n)) (counit K n)
          (counit_single_one_smul (K := K) (n := n)) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [BraidedTensor.toTensor_add, map_add, TensorProduct.tmul_add, h₁, h₂]
    | btmul_case u v =>
      simp only [BraidedTensor.toTensor_btmul, TensorProduct.map_tmul, LinearMap.id_apply,
        BraidedTensor.counitLeft_btmul, degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
  have h2 : TensorProduct.map LinearMap.id (degProj K n d)
        (TensorProduct.map (degProj K n 0) LinearMap.id (comul K n a).toTensor) =
      comulDegComp K n 0 d a := by
    simpa [comulDegComp_def] using (LinearMap.congr_fun
      (TensorProduct.map_comp LinearMap.id (degProj K n d) (degProj K n 0) LinearMap.id)
      (comul K n a).toTensor).symm
  rw [← h2, h1, counitLeft_comul, TensorProduct.map_tmul, LinearMap.id_apply, degProj_of_mem ha]

/-- Right-counit evaluation `Δ_{d, 0}(a) = a ⊗ 1` for `a ∈ degSpace d`. -/
theorem comulDegComp_zero_right {d : ℕ} {a : FominKirillovAlgebra K n}
    (ha : a ∈ degSpace K n d) :
    comulDegComp K n d 0 a = a ⊗ₜ[K] 1 := by
  have h1 : ∀ z : BraidedTensor K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n),
      TensorProduct.map LinearMap.id (degProj K n 0) z.toTensor =
        BraidedTensor.counitRight (G := Equiv.Perm (Fin n)) (counit K n)
          (fun _ _ hg hb ↦ counit_eq_zero_of_mem_weightSpace hg hb) z ⊗ₜ[K] 1 := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [BraidedTensor.toTensor_add, map_add, TensorProduct.add_tmul, h₁, h₂]
    | btmul_case u v =>
      simp only [BraidedTensor.toTensor_btmul, TensorProduct.map_tmul, LinearMap.id_apply,
        BraidedTensor.counitRight_btmul, degProj_zero_eq_counit, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have h2 : TensorProduct.map (degProj K n d) LinearMap.id
        (TensorProduct.map LinearMap.id (degProj K n 0) (comul K n a).toTensor) =
      comulDegComp K n d 0 a := by
    simpa [comulDegComp_def] using (LinearMap.congr_fun
      (TensorProduct.map_comp (degProj K n d) LinearMap.id LinearMap.id (degProj K n 0))
      (comul K n a).toTensor).symm
  rw [← h2, h1, counitRight_comul, TensorProduct.map_tmul, LinearMap.id_apply, degProj_of_mem ha]

/-- Graded coassociativity
`α ∘ (Δ_{a, b} ⊗ id) ∘ Δ_{a+b, c} = (id ⊗ Δ_{b, c}) ∘ Δ_{a, b+c}`. -/
theorem comulDegComp_coassoc (a b c : ℕ) (x : FominKirillovAlgebra K n) :
    (TensorProduct.assoc K (FominKirillovAlgebra K n) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n))
      ((TensorProduct.map (comulDegComp K n a b) LinearMap.id)
        (comulDegComp K n (a + b) c x)) =
    (TensorProduct.map LinearMap.id (comulDegComp K n b c))
      (comulDegComp K n a (b + c) x) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let proj3 : BraidedTensor K G A (BraidedTensor K G A A) →ₗ[K] A ⊗[K] (A ⊗[K] A) :=
    TensorProduct.map (degProj K n a) (TensorProduct.map (degProj K n b) (degProj K n c)) ∘ₗ
      TensorProduct.map LinearMap.id (BraidedTensor.toTensorEquiv K G A A).toLinearMap ∘ₗ
      (BraidedTensor.toTensorEquiv K G A (BraidedTensor K G A A)).toLinearMap
  have hco := congrArg proj3 (AlgHom.congr_fun (comul_coassoc (K := K) (n := n)) x)
  have hsplitL : ∀ (z : BraidedTensor K G A A) (v : A),
      proj3 (BraidedTensor.assoc K G A A A (BraidedTensor.btmul z v)) =
        TensorProduct.assoc K A A A
          (TensorProduct.map (degProj K n a) (degProj K n b) z.toTensor ⊗ₜ[K]
            degProj K n c v) := fun z v ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [BraidedTensor.add_btmul, map_add, BraidedTensor.toTensor_add,
        TensorProduct.add_tmul, h₁, h₂]
    | btmul_case _ _ => simp [proj3]
  have hlhs : ∀ z : BraidedTensor K G A A,
      proj3 (BraidedTensor.assoc K G A A A
        (BraidedTensor.map (comul K n) (AlgHom.id K A)
          (comul_single_one_smul (K := K) (n := n)) (fun _ _ h ↦ by simpa using h) z)) =
      TensorProduct.assoc K A A A
        (TensorProduct.map (comulDegComp K n a b) LinearMap.id
          (TensorProduct.map (degProj K n (a + b)) (degProj K n c) z.toTensor)) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, BraidedTensor.toTensor_add, h₁, h₂]
    | btmul_case u v =>
      rw [BraidedTensor.map_btmul, AlgHom.id_apply, BraidedTensor.toTensor_btmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, hsplitL]
      change TensorProduct.assoc K A A A (comulDegComp K n a b u ⊗ₜ[K] degProj K n c v) = _
      rw [comulDegComp_degProj_add]
  have hid : ∀ (g : G) (u : A),
      AlgHom.id K A (MonoidAlgebra.single g (1 : K) • u) =
        MonoidAlgebra.single g (1 : K) • AlgHom.id K A u := fun _ _ ↦ rfl
  have hrhs : ∀ z : BraidedTensor K G A A,
      proj3 (BraidedTensor.map (AlgHom.id K A) (comul K n) hid
        (fun _ _ h ↦ comul_mem_weightSpace h) z) =
      TensorProduct.map LinearMap.id (comulDegComp K n b c)
        (TensorProduct.map (degProj K n a) (degProj K n (b + c)) z.toTensor) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, BraidedTensor.toTensor_add, h₁, h₂]
    | btmul_case u v =>
      rw [BraidedTensor.map_btmul, AlgHom.id_apply, BraidedTensor.toTensor_btmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      change degProj K n a u ⊗ₜ[K] comulDegComp K n b c v = _
      rw [comulDegComp_degProj_add]
  have hco' : proj3 (BraidedTensor.assoc K G A A A
        (BraidedTensor.map (comul K n) (AlgHom.id K A)
          (comul_single_one_smul (K := K) (n := n)) (fun _ _ h ↦ by simpa using h)
          (comul K n x))) =
      proj3 (BraidedTensor.map (AlgHom.id K A) (comul K n) hid
        (fun _ _ h ↦ comul_mem_weightSpace h) (comul K n x)) := hco
  rw [hlhs, hrhs] at hco'; exact hco'

end BraidedCoproduct

/-! ### 2. Braided Antipode -/

section BraidedAntipode

variable {K : Type*} [CommRing K] {n : ℕ}

variable (K n) in
private noncomputable def twistedOpMul :
    (FominKirillovAlgebra K n ⊗[K] FominKirillovAlgebra K n) →ₗ[K] FominKirillovAlgebra K n :=
  LinearMap.mul' K (FominKirillovAlgebra K n) ∘ₗ
    NicholsAlgebra.ydSwap K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)

private lemma twistedOpMul_tmul_of_mem {g : Equiv.Perm (Fin n)}
    {a : FominKirillovAlgebra K n} (ha : a ∈ weightSpace K (Equiv.Perm (Fin n))
      (FominKirillovAlgebra K n) g) (b : FominKirillovAlgebra K n) :
    twistedOpMul K n (a ⊗ₜ[K] b) = (MonoidAlgebra.single g (1 : K) • b) * a := by
  simp [twistedOpMul, NicholsAlgebra.ydSwap_tmul_of_mem_weightSpace ha]

private lemma twistedOpMul_one_right (a : FominKirillovAlgebra K n) :
    twistedOpMul K n (a ⊗ₜ[K] 1) = a := by
  conv_lhs => rw [← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n)) a, Finsupp.sum]
  conv_rhs => rw [← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n)) a, Finsupp.sum]
  simp only [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [weightDecomposition_apply, twistedOpMul_tmul_of_mem
    (weightProj_mem_weightSpace (R := K) (G := Equiv.Perm (Fin n)) g a),
    NicholsAlgebra.IsYDAlgebra.smul_one, one_mul]

private lemma twistedOpMul_algebraMap_left (r : K) (x : FominKirillovAlgebra K n) :
    twistedOpMul K n (algebraMap K (FominKirillovAlgebra K n) r ⊗ₜ[K] x) = r • x := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul,
    twistedOpMul_tmul_of_mem (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
      (K := K) (G := Equiv.Perm (Fin n))),
    NicholsAlgebra.single_one_one_smul, mul_one]

variable (K n) in
private structure BraidOp where
  val : FominKirillovAlgebra K n

private lemma BraidOp.ext {x y : BraidOp K n} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance : Zero (BraidOp K n) := ⟨⟨0⟩⟩

private noncomputable instance : Add (BraidOp K n) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private noncomputable instance : Neg (BraidOp K n) := ⟨fun x ↦ ⟨-x.val⟩⟩

private noncomputable instance : Sub (BraidOp K n) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private noncomputable instance : SMul ℕ (BraidOp K n) := ⟨fun m x ↦ ⟨m • x.val⟩⟩

private noncomputable instance : SMul ℤ (BraidOp K n) := ⟨fun m x ↦ ⟨m • x.val⟩⟩

private noncomputable instance : SMul K (BraidOp K n) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

private noncomputable instance instAddCommGroupBraidOp : AddCommGroup (BraidOp K n) :=
  Function.Injective.addCommGroup BraidOp.val (fun _ _ h ↦ BraidOp.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance instModuleBraidOp : Module K (BraidOp K n) :=
  Function.Injective.module K
    { toFun := BraidOp.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ BraidOp.ext h) (fun _ _ ↦ rfl)

private noncomputable instance instRingBraidOp : Ring (BraidOp K n) where
  toAddCommGroup := instAddCommGroupBraidOp
  mul x y := ⟨twistedOpMul K n (x.val ⊗ₜ[K] y.val)⟩
  mul_assoc x y z := BraidOp.ext <| by
    change twistedOpMul K n (twistedOpMul K n (x.val ⊗ₜ[K] y.val) ⊗ₜ[K] z.val) =
      twistedOpMul K n (x.val ⊗ₜ[K] twistedOpMul K n (y.val ⊗ₜ[K] z.val))
    let G := Equiv.Perm (Fin n)
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) x.val,
      ← weightDecomposition_sum (R := K) (G := G) y.val, Finsupp.sum, Finsupp.sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) x.val,
      ← weightDecomposition_sum (R := K) (G := G) y.val, Finsupp.sum, Finsupp.sum]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have ha := weightProj_mem_weightSpace (R := K) (G := G) g₁ x.val
    have hb := weightProj_mem_weightSpace (R := K) (G := G) g₂ y.val
    have hab := NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace
      (NicholsAlgebra.ydAct_mem_weightSpace g₁ g₂ hb) ha
    rw [twistedOpMul_tmul_of_mem ha, twistedOpMul_tmul_of_mem hab,
      twistedOpMul_tmul_of_mem hb, twistedOpMul_tmul_of_mem ha,
      NicholsAlgebra.IsYDAlgebra.smul_mul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
      NicholsAlgebra.conjAct_apply, inv_mul_cancel_right, mul_assoc]
  one := ⟨1⟩
  one_mul x := BraidOp.ext <| by
    change twistedOpMul K n (1 ⊗ₜ[K] x.val) = x.val
    rw [twistedOpMul_tmul_of_mem (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
      (K := K) (G := Equiv.Perm (Fin n))), NicholsAlgebra.single_one_one_smul, mul_one]
  mul_one x := BraidOp.ext (twistedOpMul_one_right x.val)
  left_distrib a b c := BraidOp.ext (by
    change twistedOpMul K n (a.val ⊗ₜ[K] (b.val + c.val)) =
      twistedOpMul K n (a.val ⊗ₜ[K] b.val) + twistedOpMul K n (a.val ⊗ₜ[K] c.val)
    rw [TensorProduct.tmul_add, map_add])
  right_distrib a b c := BraidOp.ext (by
    change twistedOpMul K n ((a.val + b.val) ⊗ₜ[K] c.val) =
      twistedOpMul K n (a.val ⊗ₜ[K] c.val) + twistedOpMul K n (b.val ⊗ₜ[K] c.val)
    rw [TensorProduct.add_tmul, map_add])
  zero_mul a := BraidOp.ext (by
    change twistedOpMul K n ((0 : FominKirillovAlgebra K n) ⊗ₜ[K] a.val) = 0
    rw [TensorProduct.zero_tmul, map_zero])
  mul_zero a := BraidOp.ext (by
    change twistedOpMul K n (a.val ⊗ₜ[K] (0 : FominKirillovAlgebra K n)) = 0
    rw [TensorProduct.tmul_zero, map_zero])

variable (K n) in
private noncomputable def braidOpAlgebraMap : K →+* BraidOp K n where
  toFun r := ⟨algebraMap K (FominKirillovAlgebra K n) r⟩
  map_one' := BraidOp.ext (map_one _)
  map_mul' r s := BraidOp.ext <| by
    change algebraMap K (FominKirillovAlgebra K n) (r * s) =
      twistedOpMul K n (algebraMap K _ r ⊗ₜ[K] algebraMap K _ s)
    rw [twistedOpMul_algebraMap_left, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul]
  map_zero' := BraidOp.ext (map_zero _)
  map_add' r s := BraidOp.ext (map_add _ r s)

private noncomputable instance instAlgebraBraidOp : Algebra K (BraidOp K n) where
  smul := (· • ·)
  algebraMap := braidOpAlgebraMap K n
  commutes' r x := BraidOp.ext <| by
    change twistedOpMul K n (algebraMap K _ r ⊗ₜ[K] x.val) =
      twistedOpMul K n (x.val ⊗ₜ[K] algebraMap K _ r)
    rw [twistedOpMul_algebraMap_left, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      map_smul, twistedOpMul_one_right]
  smul_def' r x := BraidOp.ext <| by
    change r • x.val = twistedOpMul K n (algebraMap K _ r ⊗ₜ[K] x.val)
    exact (twistedOpMul_algebraMap_left r x.val).symm

variable (K n) in
private noncomputable def antipodeAlgHom : FominKirillovAlgebra K n →ₐ[K] BraidOp K n :=
  lift (fun i j ↦ BraidOp.mk (-gen (K := K) i j))
    (fun i ↦ BraidOp.ext (by change -gen i i = 0; simp))
    (fun i j ↦ BraidOp.ext (by change -gen j i = -(-gen i j); rw [gen_swap]))
    (fun {i j} hij ↦ BraidOp.ext (by
      change twistedOpMul K n ((-gen i j) ⊗ₜ[K] (-gen i j)) = 0
      rw [twistedOpMul_tmul_of_mem (Submodule.neg_mem _ (gen_mem_weightSpace (K := K) hij)),
        smul_neg, single_one_smul_gen, Equiv.swap_apply_left, Equiv.swap_apply_right,
        gen_swap j i, neg_neg, neg_mul, gen_mul_self, neg_zero]))
    (fun {i j k l} hij hkl hik hil hjk hjl ↦ BraidOp.ext (by
      change twistedOpMul K n ((-gen i j) ⊗ₜ[K] (-gen k l)) =
        twistedOpMul K n ((-gen k l) ⊗ₜ[K] (-gen i j))
      rw [twistedOpMul_tmul_of_mem (Submodule.neg_mem _ (gen_mem_weightSpace (K := K) hij)),
        twistedOpMul_tmul_of_mem (Submodule.neg_mem _ (gen_mem_weightSpace (K := K) hkl)),
        smul_neg, smul_neg, single_one_smul_gen, single_one_smul_gen,
        Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
        Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
        Equiv.swap_apply_of_ne_of_ne hik hil,
        Equiv.swap_apply_of_ne_of_ne hjk hjl,
        neg_mul_neg, neg_mul_neg, gen_comm_of_disjoint hik hil hjk hjl]))
    (fun {i j k} hij hjk hki ↦ BraidOp.ext (by
      change twistedOpMul K n ((-gen i j) ⊗ₜ[K] (-gen j k)) +
        twistedOpMul K n ((-gen j k) ⊗ₜ[K] (-gen k i)) +
        twistedOpMul K n ((-gen k i) ⊗ₜ[K] (-gen i j)) = 0
      rw [twistedOpMul_tmul_of_mem (Submodule.neg_mem _ (gen_mem_weightSpace (K := K) hij)),
        twistedOpMul_tmul_of_mem (Submodule.neg_mem _ (gen_mem_weightSpace (K := K) hjk)),
        twistedOpMul_tmul_of_mem (Submodule.neg_mem _ (gen_mem_weightSpace (K := K) hki)),
        smul_neg, smul_neg, smul_neg,
        single_one_smul_gen, single_one_smul_gen, single_one_smul_gen,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hki hjk.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hki.symm,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hjk hij.symm,
        gen_swap k i, gen_swap i j, gen_swap j k,
        neg_neg, neg_neg, neg_neg, mul_neg, mul_neg, mul_neg]
      have h3 := gen_three_term (K := K) i j k
      calc
        -(gen k i * gen i j) + -(gen i j * gen j k) + -(gen j k * gen k i) =
            -(gen i j * gen j k + gen j k * gen k i + gen k i * gen i j) := by abel
        _ = 0 := by rw [h3, neg_zero]))

variable (K n) in
/-- Braided antipode `S : E_n →ₗ[K] E_n` sending `1 ↦ 1`, `gen i j ↦ -gen i j`, and
satisfying `S(a * b) = S(g • b) * S(a)` for `a ∈ weightSpace g`. -/
noncomputable def antipode : FominKirillovAlgebra K n →ₗ[K] FominKirillovAlgebra K n where
  toFun a := (antipodeAlgHom K n a).val
  map_add' a b := congrArg BraidOp.val (map_add (antipodeAlgHom K n) a b)
  map_smul' r a := congrArg BraidOp.val (map_smul (antipodeAlgHom K n) r a)

@[simp] theorem antipode_one : antipode K n (1 : FominKirillovAlgebra K n) = 1 :=
  congrArg BraidOp.val (map_one (antipodeAlgHom K n))

@[simp] theorem antipode_algebraMap (r : K) :
    antipode K n (algebraMap K (FominKirillovAlgebra K n) r) =
      algebraMap K (FominKirillovAlgebra K n) r :=
  congrArg BraidOp.val (AlgHom.commutes (antipodeAlgHom K n) r)

@[simp] theorem antipode_gen (i j : Fin n) :
    antipode K n (gen i j) = -gen i j :=
  congrArg BraidOp.val (lift_gen _ _ _ _ _ _ i j)

@[simp] theorem antipode_ι (v : GenSpace K n) :
    antipode K n (ι K n v) = -ι K n v :=
  LinearMap.congr_fun
    (GenSpace.linearMap_ext (f := (antipode K n).comp (ι K n)) (g := -(ι K n))
      fun i j ↦ by simp only [LinearMap.comp_apply, LinearMap.neg_apply, ← gen_def, antipode_gen]) v

private lemma antipode_mul_raw (a b : FominKirillovAlgebra K n) :
    antipode K n (a * b) = twistedOpMul K n (antipode K n a ⊗ₜ[K] antipode K n b) :=
  congrArg BraidOp.val (map_mul (antipodeAlgHom K n) a b)

private lemma tensorComponent_map_antipode {M : Type*} [AddCommMonoid M] [Module K M]
    (φ : Module.Dual K M) (t : FominKirillovAlgebra K n ⊗[K] M) :
    LinearMap.tensorComponent (R := K) φ (TensorProduct.map (antipode K n) LinearMap.id t) =
      antipode K n (LinearMap.tensorComponent (R := K) φ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The braided antipode preserves each `Perm (Fin n)`-weight space. -/
theorem antipode_mem_weightSpace {g : Equiv.Perm (Fin n)} {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g) :
    antipode K n a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have heq : ∀ x : A,
      ydCoact K n (antipode K n x) =
        TensorProduct.map (antipode K n) LinearMap.id (ydCoact K n x) := fun x ↦ by
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      rw [antipode_algebraMap, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        TensorProduct.map_tmul, antipode_algebraMap, LinearMap.id_apply]
    | gen _ =>
      rw [antipode_gen, map_neg, ydCoact_gen, TensorProduct.map_tmul, antipode_gen,
        LinearMap.id_apply, TensorProduct.neg_tmul]
    | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
    | mul u v ihu ihv =>
      rw [antipode_mul_raw, map_mul]
      have hcomm : ∀ x : A,
          (ydCoact K n (antipode K n x) =
            TensorProduct.map (antipode K n) LinearMap.id (ydCoact K n x)) →
          ∀ g : G, antipode K n (weightProj K G A g x) ∈ weightSpace K G A g := by
        intro x hx g
        have hproj := congrArg
          (LinearMap.tensorComponent (R := K) (TauCeti.Comodule.monoidCoeff K G g)) hx
        rw [tensorComponent_map_antipode] at hproj
        have hl : LinearMap.tensorComponent (R := K) (TauCeti.Comodule.monoidCoeff K G g)
            (ydCoact K n (antipode K n x)) = weightProj K G A g (antipode K n x) := by
          rw [TauCeti.Comodule.weightProj_apply]; rfl
        have hr : LinearMap.tensorComponent (R := K) (TauCeti.Comodule.monoidCoeff K G g)
            (ydCoact K n x) = weightProj K G A g x := by
          rw [TauCeti.Comodule.weightProj_apply]; rfl
        rw [hl, hr] at hproj; rw [← hproj]; exact weightProj_mem_weightSpace g (antipode K n x)
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) u,
        ← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, Finsupp.sum]
      conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) u,
        ← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, Finsupp.sum]
      simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have hu₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ u
      have hv₂ := weightProj_mem_weightSpace (R := K) (G := G) g₂ v
      have hSu₁ := hcomm u ihu g₁
      have hact := mem_weightSpace.mp
        (NicholsAlgebra.ydAct_mem_weightSpace g₁ g₂ (hcomm v ihv g₂))
      change ydCoact K n _ = _ at hact
      have hSu₁' := mem_weightSpace.mp hSu₁; change ydCoact K n _ = _ at hSu₁'
      have hu₁' := mem_weightSpace.mp hu₁; change ydCoact K n _ = _ at hu₁'
      have hv₂' := mem_weightSpace.mp hv₂; change ydCoact K n _ = _ at hv₂'
      rw [twistedOpMul_tmul_of_mem hSu₁, map_mul, hact, hSu₁', hu₁', hv₂',
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, antipode_mul_raw,
        twistedOpMul_tmul_of_mem hSu₁, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul,
        NicholsAlgebra.conjAct_apply, inv_mul_cancel_right]
  rw [mem_weightSpace] at ha ⊢
  change ydCoact K n (antipode K n a) = _; change ydCoact K n a = _ at ha
  rw [heq a, ha, TensorProduct.map_tmul, LinearMap.id_apply]

/-- `Perm (Fin n)`-equivariance of the braided antipode `antipode K n`. -/
theorem antipode_single_one_smul (σ : Equiv.Perm (Fin n)) (a : FominKirillovAlgebra K n) :
    antipode K n (MonoidAlgebra.single σ (1 : K) • a) =
      MonoidAlgebra.single σ (1 : K) • antipode K n a := by
  induction a using FominKirillovAlgebra.inductionOn with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, NicholsAlgebra.single_one_smul_smul,
      NicholsAlgebra.IsYDAlgebra.smul_one, map_smul, antipode_one,
      NicholsAlgebra.single_one_smul_smul, NicholsAlgebra.IsYDAlgebra.smul_one]
  | gen _ => rw [single_one_smul_gen, antipode_gen, antipode_gen, smul_neg, single_one_smul_gen]
  | add _ _ ihx ihy => simp only [smul_add, map_add, ihx, ihy]
  | mul x y ihx ihy =>
    rw [NicholsAlgebra.IsYDAlgebra.smul_mul, antipode_mul_raw, ihx, ihy, antipode_mul_raw]
    conv_lhs => rw [← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n)) (antipode K n x),
      Finsupp.sum]
    conv_rhs => rw [← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n)) (antipode K n x),
      Finsupp.sum]
    simp only [Finset.smul_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [weightDecomposition_apply]
    have hgx := weightProj_mem_weightSpace (R := K) (G := Equiv.Perm (Fin n)) g (antipode K n x)
    rw [twistedOpMul_tmul_of_mem (NicholsAlgebra.ydAct_mem_weightSpace σ g hgx),
      twistedOpMul_tmul_of_mem hgx, NicholsAlgebra.IsYDAlgebra.smul_mul, ← mul_smul, ← mul_smul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      NicholsAlgebra.conjAct_apply, inv_mul_cancel_right]

/-- Braided anti-multiplicativity `S(a * b) = S(g • b) * S(a)` for `a ∈ weightSpace g`. -/
theorem antipode_mul_of_mem_weightSpace {g : Equiv.Perm (Fin n)} {a : FominKirillovAlgebra K n}
    (ha : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g)
    (b : FominKirillovAlgebra K n) :
    antipode K n (a * b) =
      antipode K n (MonoidAlgebra.single g (1 : K) • b) * antipode K n a := by
  rw [antipode_mul_raw, twistedOpMul_tmul_of_mem (antipode_mem_weightSpace ha),
    antipode_single_one_smul]

/-- The braided antipode preserves each homogeneous degree subspace `degSpace K n d`. -/
theorem antipode_mem_degSpace {d : ℕ} {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) :
    antipode K n a ∈ degSpace K n d := by
  let A := FominKirillovAlgebra K n
  have hcomp_deg : ∀ (m : ℕ) (x : A),
      LinearMap.tensorComponent (R := K)
        (TauCeti.Comodule.monoidCoeff K (Multiplicative ℤ) (Multiplicative.ofAdd (m : ℤ)))
        (degCoact K n x) = degProj K n m x := fun m x ↦ by
    let _ := degComodule K n
    exact (TauCeti.Comodule.weightProj_apply (R := K) (G := Multiplicative ℤ)
      (Multiplicative.ofAdd (m : ℤ)) x).symm
  have heq : ∀ x : A,
      degCoact K n (antipode K n x) =
        TensorProduct.map (antipode K n) LinearMap.id (degCoact K n x) := fun x ↦ by
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      rw [antipode_algebraMap, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        TensorProduct.map_tmul, antipode_algebraMap, LinearMap.id_apply]
    | gen _ =>
      rw [antipode_gen, map_neg, degCoact_gen, TensorProduct.map_tmul, antipode_gen,
        LinearMap.id_apply, TensorProduct.neg_tmul]
    | add _ _ ihx ihy => simp only [map_add, ihx, ihy]
    | mul u v ihu ihv =>
      rw [antipode_mul_raw, map_mul]
      obtain ⟨Nu, hu⟩ := exists_finset_sum_degProj u
      obtain ⟨Nv, hv⟩ := exists_finset_sum_degProj v
      have hcomm : ∀ x : A,
          (degCoact K n (antipode K n x) =
            TensorProduct.map (antipode K n) LinearMap.id (degCoact K n x)) →
          ∀ m : ℕ, antipode K n (degProj K n m x) ∈ degSpace K n m := fun x hx m ↦ by
        have hproj := congrArg (LinearMap.tensorComponent (R := K)
          (TauCeti.Comodule.monoidCoeff K (Multiplicative ℤ) (Multiplicative.ofAdd (m : ℤ)))) hx
        rw [tensorComponent_map_antipode, hcomp_deg, hcomp_deg] at hproj
        rw [← hproj]; exact degProj_mem_degSpace m (antipode K n x)
      conv_lhs => rw [hu, hv]
      conv_rhs => rw [hu, hv]
      simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
      have hmem_lhs : twistedOpMul K n
            (antipode K n (degProj K n d₁ u) ⊗ₜ[K] antipode K n (degProj K n d₂ v)) ∈
          degSpace K n (d₁ + d₂) := by
        rw [← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n))
            (antipode K n (degProj K n d₁ u)), Finsupp.sum, TensorProduct.sum_tmul, map_sum]
        refine Submodule.sum_mem _ fun g _ ↦ ?_
        rw [weightDecomposition_apply, twistedOpMul_tmul_of_mem
          (weightProj_mem_weightSpace g (antipode K n (degProj K n d₁ u))), add_comm]
        exact mul_mem_degSpace (single_one_smul_mem_degSpace g (hcomm v ihv d₂))
          (weightProj_mem_degSpace g (hcomm u ihu d₁))
      rw [mem_degSpace_iff.mp hmem_lhs, mem_degSpace_iff.mp (degProj_mem_degSpace d₁ u),
        mem_degSpace_iff.mp (degProj_mem_degSpace d₂ v), Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply, antipode_mul_raw,
        MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Nat.cast_add]
  rw [mem_degSpace_iff] at ha ⊢; rw [heq a, ha, TensorProduct.map_tmul, LinearMap.id_apply]

private lemma sum_degProj_weightProj (y : FominKirillovAlgebra K n) {N : ℕ}
    (hy : y = ∑ k ∈ Finset.range (N + 1), degProj K n k y) :
    y = ∑ k ∈ Finset.range (N + 1),
      ∑ g' ∈ (weightDecomposition K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
          (degProj K n k y)).support,
        weightProj K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g' (degProj K n k y) := by
  conv_lhs => rw [hy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [← weightDecomposition_sum (R := K) (G := Equiv.Perm (Fin n)) (degProj K n k y),
    Finsupp.sum]
  exact Finset.sum_congr rfl fun g' _ ↦
    weightDecomposition_apply (R := K) (G := Equiv.Perm (Fin n)) (degProj K n k y) g'

/-- Square of the braided antipode on homogeneous elements:
`S(S(a)) = (-1)^d • (g • a)` for `a ∈ degSpace d` and `a ∈ weightSpace g`. -/
theorem antipode_antipode_of_mem {d : ℕ} {g : Equiv.Perm (Fin n)}
    {a : FominKirillovAlgebra K n} (hd : a ∈ degSpace K n d)
    (hg : a ∈ weightSpace K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n) g) :
    antipode K n (antipode K n a) = ((-1 : K) ^ d) • (MonoidAlgebra.single g (1 : K) • a) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have hS2_alg : ∀ x : A, ∀ (m : ℕ) (h : G),
      antipode K n (antipode K n (weightProj K G A h (degProj K n m x))) =
      ((-1 : K) ^ m) • (MonoidAlgebra.single h (1 : K) •
        weightProj K G A h (degProj K n m x)) := fun x ↦ by
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      intro m h
      have hr1 : algebraMap K A r ∈ weightSpace K G A 1 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace)
      by_cases hm : m = 0
      · subst hm; rw [degProj_of_mem (algebraMap_mem_degSpace_zero r)]
        by_cases hh : h = 1
        · subst hh; rw [TauCeti.Comodule.weightProj_of_mem hr1, antipode_algebraMap,
            antipode_algebraMap, pow_zero, one_smul, NicholsAlgebra.single_one_one_smul]
        · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hh hr1, map_zero, map_zero, smul_zero,
            smul_zero]
      · rw [degProj_of_mem_of_ne hm (algebraMap_mem_degSpace_zero r), map_zero, map_zero, map_zero,
          smul_zero, smul_zero]
    | @gen i j hlt =>
      intro m h; have hij : i ≠ j := ne_of_lt hlt
      by_cases hm : m = 1
      · subst hm; rw [degProj_of_mem (gen_mem_degSpace i j)]
        by_cases hh : h = Equiv.swap i j
        · subst hh; rw [TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij), antipode_gen,
            map_neg, antipode_gen, neg_neg, pow_one, neg_one_smul, single_one_smul_gen,
            Equiv.swap_apply_left, Equiv.swap_apply_right, gen_swap j i]
        · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hh (gen_mem_weightSpace hij), map_zero,
            map_zero, smul_zero, smul_zero]
      · rw [degProj_of_mem_of_ne hm (gen_mem_degSpace i j), map_zero, map_zero, map_zero,
          smul_zero, smul_zero]
    | add _ _ ihx ihy => intro m h; simp only [map_add, smul_add, ihx, ihy]
    | mul u v ihu ihv =>
      intro m h
      obtain ⟨Nu, hu⟩ := exists_finset_sum_degProj u
      obtain ⟨Nv, hv⟩ := exists_finset_sum_degProj v
      have hu' := sum_degProj_weightProj u hu; have hv' := sum_degProj_weightProj v hv
      conv_lhs => rw [hu', hv']
      conv_rhs => rw [hu', hv']
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦
        Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦ ?_
      set x₁ := weightProj K G A g₁ (degProj K n d₁ u)
      set x₂ := weightProj K G A g₂ (degProj K n d₂ v)
      have hx₁g : x₁ ∈ weightSpace K G A g₁ := weightProj_mem_weightSpace g₁ _
      have hx₂g : x₂ ∈ weightSpace K G A g₂ := weightProj_mem_weightSpace g₂ _
      have hmul_d : x₁ * x₂ ∈ degSpace K n (d₁ + d₂) :=
        mul_mem_degSpace (weightProj_mem_degSpace g₁ (degProj_mem_degSpace d₁ u))
          (weightProj_mem_degSpace g₂ (degProj_mem_degSpace d₂ v))
      have hmul_g := NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace hx₁g hx₂g
      by_cases hmd : m = d₁ + d₂
      · subst hmd; rw [degProj_of_mem hmul_d]
        by_cases hhg : h = g₁ * g₂
        · subst hhg
          rw [TauCeti.Comodule.weightProj_of_mem hmul_g,
            antipode_mul_of_mem_weightSpace hx₁g x₂,
            antipode_mul_of_mem_weightSpace
              (antipode_mem_weightSpace (NicholsAlgebra.ydAct_mem_weightSpace g₁ g₂ hx₂g)),
            antipode_single_one_smul, antipode_single_one_smul, antipode_single_one_smul,
            ihu d₁ g₁, ihv d₂ g₂, NicholsAlgebra.single_one_smul_smul,
            NicholsAlgebra.single_one_smul_smul, ← mul_smul, ← mul_smul,
            MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
            NicholsAlgebra.conjAct_apply, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
            smul_mul_smul_comm, pow_add, ← NicholsAlgebra.IsYDAlgebra.smul_mul]
        · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hhg hmul_g, map_zero, map_zero, smul_zero,
            smul_zero]
      · rw [degProj_of_mem_of_ne hmd hmul_d, map_zero, map_zero, map_zero, smul_zero, smul_zero]
  have hres := hS2_alg a d g
  rwa [degProj_of_mem hd, TauCeti.Comodule.weightProj_of_mem hg] at hres

/-- The braided antipode `antipode K n` is bijective (a `K`-linear automorphism of `E_n`). -/
theorem antipode_bijective : Function.Bijective (antipode K n) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have hpiece : ∀ (d : ℕ) (g : G) (x : A),
      let y := ((-1 : K) ^ d) • (MonoidAlgebra.single g (1 : K) •
        weightProj K G A g (degProj K n d x))
      y ∈ degSpace K n d ∧ y ∈ weightSpace K G A g := fun d g x ↦ by
    refine ⟨Submodule.smul_mem _ _ (single_one_smul_mem_degSpace g
        (weightProj_mem_degSpace g (degProj_mem_degSpace d x))), ?_⟩
    have h1 := NicholsAlgebra.ydAct_mem_weightSpace g g
      (weightProj_mem_weightSpace (R := K) (G := G) g (degProj K n d x))
    simp only [NicholsAlgebra.conjAct_apply, mul_inv_cancel_right] at h1
    exact Submodule.smul_mem _ _ h1
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · have h0 : antipode K n (antipode K n (a - b)) = 0 := by rw [map_sub, hab, sub_self, map_zero]
    obtain ⟨N, hN⟩ := exists_finset_sum_degProj (a - b)
    have hsum0 : ∑ d ∈ Finset.range (N + 1),
        ∑ g ∈ (weightDecomposition K G A (degProj K n d (a - b))).support,
          ((-1 : K) ^ d) • (MonoidAlgebra.single g (1 : K) •
            weightProj K G A g (degProj K n d (a - b))) = 0 := by
      rw [← h0]; conv_rhs => rw [sum_degProj_weightProj (a - b) hN, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦
        (antipode_antipode_of_mem (weightProj_mem_degSpace g (degProj_mem_degSpace d (a - b)))
          (weightProj_mem_weightSpace g _)).symm
    refine sub_eq_zero.mp ?_
    rw [sum_degProj_weightProj (a - b) hN]
    refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun g hg ↦ ?_
    have hproj := congrArg (fun x ↦ weightProj K G A g (degProj K n d x)) hsum0
    simp only [map_zero, map_sum] at hproj
    rw [Finset.sum_eq_single d
      (fun k _ hkd ↦ Finset.sum_eq_zero fun g' _ ↦ by
        rw [degProj_of_mem_of_ne (Ne.symm hkd) (hpiece k g' (a - b)).1, map_zero])
      (fun habs ↦ absurd hd habs),
      Finset.sum_eq_single g
      (fun g' _ hg' ↦ by
        rw [degProj_of_mem (hpiece d g' (a - b)).1,
          TauCeti.Comodule.weightProj_of_mem_of_ne (Ne.symm hg') (hpiece d g' (a - b)).2])
      (fun habs ↦ absurd hg habs),
      degProj_of_mem (hpiece d g (a - b)).1,
      TauCeti.Comodule.weightProj_of_mem (hpiece d g (a - b)).2] at hproj
    have hinv := congrArg
      (fun x : A ↦ ((-1 : K) ^ d) • (MonoidAlgebra.single g⁻¹ (1 : K) • x)) hproj
    simpa [NicholsAlgebra.single_one_smul_smul, smul_smul, ← mul_pow, ← mul_smul,
      MonoidAlgebra.single_mul_single, NicholsAlgebra.single_one_one_smul] using hinv
  · obtain ⟨N, hN⟩ := exists_finset_sum_degProj a
    refine ⟨antipode K n (∑ d ∈ Finset.range (N + 1),
      ∑ g ∈ (weightDecomposition K G A (degProj K n d a)).support,
        ((-1 : K) ^ d) • (MonoidAlgebra.single g⁻¹ (1 : K) •
          weightProj K G A g (degProj K n d a))), ?_⟩
    rw [map_sum, map_sum]; conv_rhs => rw [sum_degProj_weightProj a hN]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, map_smul]
    have hg_mem : MonoidAlgebra.single g⁻¹ (1 : K) • weightProj K G A g (degProj K n d a) ∈
        weightSpace K G A g := by
      simpa [NicholsAlgebra.conjAct_apply] using NicholsAlgebra.ydAct_mem_weightSpace g⁻¹ g
        (weightProj_mem_weightSpace (R := K) (G := G) g (degProj K n d a))
    rw [antipode_antipode_of_mem
        (single_one_smul_mem_degSpace g⁻¹ (weightProj_mem_degSpace g (degProj_mem_degSpace d a)))
        hg_mem,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, ← mul_smul,
      MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel, NicholsAlgebra.single_one_one_smul]

/-- Left braided antipode axiom `m ∘ (S ⊗ id) ∘ Δ = η ∘ ε`. -/
theorem antipode_left_axiom (a : FominKirillovAlgebra K n) :
    btmulMul (K := K) (G := Equiv.Perm (Fin n))
      (btMapLin (antipode K n) LinearMap.id (comul K n a)) =
    algebraMap K (FominKirillovAlgebra K n) (counit K n a) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have hmul_S : ∀ (u : A) (z : BraidedTensor K G A A),
      btmulMul (K := K) (G := G) (btMapLin (antipode K n) LinearMap.id (comul K n u * z)) =
        counit K n u • btmulMul (K := K) (G := G) (btMapLin (antipode K n) LinearMap.id z) :=
    fun u ↦ by
      induction u using FominKirillovAlgebra.inductionOn with
      | algebraMap r =>
        intro z
        rw [comul_algebraMap, counit_algebraMap, ← BraidedTensor.algebraMap_apply,
          ← Algebra.smul_def, map_smul, map_smul]
      | @gen i j hlt =>
        intro z; have hij : i ≠ j := ne_of_lt hlt
        rw [counit_gen, zero_smul, comul_gen]
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, add_zero]
        | btmul_case a₁ b₁ =>
          rw [add_mul,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
              (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace (gen_mem_weightSpace hij),
            NicholsAlgebra.single_one_one_smul, one_mul, one_mul, map_add, map_add,
            btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
            btmulMul_btmul, btmulMul_btmul,
            antipode_mul_of_mem_weightSpace (gen_mem_weightSpace hij) a₁, antipode_gen,
            mul_neg, neg_mul, mul_assoc, neg_add_cancel]
      | add _ _ ih₁ ih₂ => intro z; simp only [map_add, add_mul, ih₁, ih₂, add_smul]
      | mul _ _ ih₁ ih₂ =>
        intro z; rw [map_mul (comul K n), mul_assoc, ih₁, ih₂, map_mul (counit K n), mul_smul]
  have h := hmul_S a (1 : BraidedTensor K G A A); rw [mul_one] at h
  rw [h, BraidedTensor.one_def, btMapLin_btmul, antipode_one, LinearMap.id_apply, btmulMul_btmul,
    mul_one, Algebra.algebraMap_eq_smul_one]

/-- Right braided antipode axiom `m ∘ (id ⊗ S) ∘ Δ = η ∘ ε`. -/
theorem antipode_right_axiom (a : FominKirillovAlgebra K n) :
    btmulMul (K := K) (G := Equiv.Perm (Fin n))
      (btMapLin LinearMap.id (antipode K n) (comul K n a)) =
    algebraMap K (FominKirillovAlgebra K n) (counit K n a) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have hmul_S : ∀ (u : A) (z : BraidedTensor K G A A),
      btmulMul (K := K) (G := G) (btMapLin LinearMap.id (antipode K n) (z * comul K n u)) =
        counit K n u • btmulMul (K := K) (G := G) (btMapLin LinearMap.id (antipode K n) z) :=
    fun u ↦ by
      induction u using FominKirillovAlgebra.inductionOn with
      | algebraMap r =>
        intro z
        rw [comul_algebraMap, counit_algebraMap, ← BraidedTensor.algebraMap_apply,
          ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul]
      | @gen i j hlt =>
        intro z; rw [counit_gen, zero_smul, comul_gen]
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, add_zero]
        | btmul_case a₁ b₁ =>
          rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum,
            BraidedTensor.btmul_sum, Finset.sum_mul, map_sum, map_sum]
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          rw [weightDecomposition_apply]
          have hbg := weightProj_mem_weightSpace (R := K) (G := G) g b₁
          rw [mul_add, BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hbg,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hbg,
            NicholsAlgebra.IsYDAlgebra.smul_one, mul_one, mul_one, map_add, map_add,
            btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
            btmulMul_btmul, btmulMul_btmul, antipode_mul_of_mem_weightSpace hbg,
            antipode_single_one_smul, antipode_gen, smul_neg, neg_mul, mul_neg, mul_assoc,
            add_neg_cancel]
      | add _ _ ih₁ ih₂ => intro z; simp only [map_add, mul_add, ih₁, ih₂, add_smul]
      | mul _ _ ih₁ ih₂ =>
        intro z
        rw [map_mul (comul K n), ← mul_assoc, ih₂, ih₁, map_mul (counit K n),
          mul_comm, mul_smul]
  have h := hmul_S a (1 : BraidedTensor K G A A); rw [one_mul] at h
  rw [h, BraidedTensor.one_def, btMapLin_btmul, LinearMap.id_apply, antipode_one, btmulMul_btmul,
    mul_one, Algebra.algebraMap_eq_smul_one]

/-- Braided anti-coalgebra law `Δ(S(a)) = c((S ⊗ S)(Δ(a)))`. -/
theorem comul_antipode (a : FominKirillovAlgebra K n) :
    comul K n (antipode K n a) =
      btSwap (K := K) (G := Equiv.Perm (Fin n))
        (btMapLin (antipode K n) (antipode K n) (comul K n a)) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let RHS : A →ₗ[K] BraidedTensor K G A A :=
    btSwap (K := K) (G := G) ∘ₗ btMapLin (antipode K n) (antipode K n) ∘ₗ
      (comul K n).toLinearMap
  have hRHS_mul : ∀ (g : G) (x y : A), x ∈ weightSpace K G A g →
      RHS (x * y) = RHS (MonoidAlgebra.single g (1 : K) • y) * RHS x := by
    intro g x y hxg
    change btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n) (comul K n (x * y))) =
      btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
        (comul K n (MonoidAlgebra.single g (1 : K) • y))) *
      btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n) (comul K n x))
    rw [map_mul (comul K n), comul_single_one_smul]
    have hpure : ∀ (g₁ g₂ : G) (a₁ a₂ : A), g₁ * g₂ = g →
        a₁ ∈ weightSpace K G A g₁ → a₂ ∈ weightSpace K G A g₂ →
        ∀ w : BraidedTensor K G A A,
          btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
            (BraidedTensor.btmul a₁ a₂ * w)) =
          btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
            (MonoidAlgebra.single g (1 : K) • w)) *
          btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
            (BraidedTensor.btmul a₁ a₂)) := by
      intro g₁ g₂ a₁ a₂ hg₁₂ ha₁ ha₂ w
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [mul_add, smul_add, map_add, add_mul, h₁, h₂]
      | btmul_case b₁ b₂ =>
        rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum,
          BraidedTensor.sum_btmul, Finset.mul_sum, Finset.smul_sum, map_sum, map_sum,
          map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [weightDecomposition_apply]
        set b₁' := weightProj K G A h₁ b₁
        have hb₁' : b₁' ∈ weightSpace K G A h₁ := weightProj_mem_weightSpace h₁ b₁
        rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace ha₂,
          BraidedTensor.single_one_smul_btmul, btMapLin_btmul, btMapLin_btmul, btMapLin_btmul,
          antipode_mul_of_mem_weightSpace ha₁, antipode_mul_of_mem_weightSpace ha₂]
        have hS_left : antipode K n (MonoidAlgebra.single g₁ (1 : K) •
            (MonoidAlgebra.single g₂ (1 : K) • b₁')) * antipode K n a₁ ∈
            weightSpace K G A (NicholsAlgebra.conjAct g h₁ * g₁) := by
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, hg₁₂]
          exact NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace
            (antipode_mem_weightSpace (NicholsAlgebra.ydAct_mem_weightSpace g h₁ hb₁'))
            (antipode_mem_weightSpace ha₁)
        have hS_gb₁ :=
          antipode_mem_weightSpace (NicholsAlgebra.ydAct_mem_weightSpace g h₁ hb₁')
        rw [btSwap_btmul_of_mem_weightSpace hS_left, btSwap_btmul_of_mem_weightSpace hS_gb₁,
          btSwap_btmul_of_mem_weightSpace (antipode_mem_weightSpace ha₁),
          BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hS_gb₁,
          NicholsAlgebra.IsYDAlgebra.smul_mul, ← mul_smul, ← mul_smul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, hg₁₂]
        have hleft_fac : MonoidAlgebra.single (NicholsAlgebra.conjAct g h₁ * g₁) (1 : K) •
              antipode K n (MonoidAlgebra.single g₂ (1 : K) • b₂) =
            MonoidAlgebra.single (NicholsAlgebra.conjAct g h₁) (1 : K) •
              antipode K n (MonoidAlgebra.single g (1 : K) • b₂) := by
          rw [← antipode_single_one_smul, ← antipode_single_one_smul, ← mul_smul,
            ← mul_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
            one_mul, mul_assoc, hg₁₂]
        rw [hleft_fac]
    have hproj_u : ∀ z : BraidedTensor K G A A,
        btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
          (weightProj K G (BraidedTensor K G A A) g z * comul K n y)) =
        btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
          (MonoidAlgebra.single g (1 : K) • comul K n y)) *
        btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
          (weightProj K G (BraidedTensor K G A A) g z)) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
      | btmul_case a₁ a₂ =>
        rw [← weightDecomposition_sum (R := K) (G := G) a₁,
          ← weightDecomposition_sum (R := K) (G := G) a₂, Finsupp.sum, Finsupp.sum,
          BraidedTensor.sum_btmul_sum, map_sum, Finset.sum_mul, map_sum, map_sum, map_sum,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [map_sum, Finset.sum_mul, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
        rw [weightDecomposition_apply, weightDecomposition_apply]
        have ha₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ a₁
        have ha₂ := weightProj_mem_weightSpace (R := K) (G := G) g₂ a₂
        have hmem := BraidedTensor.btmul_mem_weightSpace ha₁ ha₂
        by_cases hg₁₂ : g₁ * g₂ = g
        · rw [hg₁₂] at hmem; rw [TauCeti.Comodule.weightProj_of_mem hmem]
          exact hpure g₁ g₂ _ _ hg₁₂ ha₁ ha₂ (comul K n y)
        · rw [TauCeti.Comodule.weightProj_of_mem_of_ne (Ne.symm hg₁₂) hmem, zero_mul]
          simp only [map_zero, mul_zero]
    have := hproj_u (comul K n x)
    rwa [TauCeti.Comodule.weightProj_of_mem (comul_mem_weightSpace hxg)] at this
  have hRHS_smul : ∀ (σ : G) (x : A),
      RHS (MonoidAlgebra.single σ (1 : K) • x) = MonoidAlgebra.single σ (1 : K) • RHS x := by
    intro σ x
    change btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
        (comul K n (MonoidAlgebra.single σ (1 : K) • x))) =
      MonoidAlgebra.single σ (1 : K) • btSwap (K := K) (G := G)
        (btMapLin (antipode K n) (antipode K n) (comul K n x))
    rw [comul_single_one_smul]
    induction comul K n x using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | btmul_case u v =>
      rw [← weightDecomposition_sum (R := K) (G := G) u, Finsupp.sum, BraidedTensor.sum_btmul,
        Finset.smul_sum, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [weightDecomposition_apply]
      have hug := weightProj_mem_weightSpace (R := K) (G := G) g u
      rw [BraidedTensor.single_one_smul_btmul, btMapLin_btmul, btMapLin_btmul,
        antipode_single_one_smul, antipode_single_one_smul,
        btSwap_btmul_of_mem_weightSpace (NicholsAlgebra.ydAct_mem_weightSpace σ g
          (antipode_mem_weightSpace hug)),
        btSwap_btmul_of_mem_weightSpace (antipode_mem_weightSpace hug),
        BraidedTensor.single_one_smul_btmul, ← mul_smul, ← mul_smul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
        NicholsAlgebra.conjAct_apply, inv_mul_cancel_right]
  have hall : ∀ x : A, ∀ g : G,
      comul K n (antipode K n (weightProj K G A g x)) = RHS (weightProj K G A g x) := fun x ↦ by
    induction x using FominKirillovAlgebra.inductionOn with
    | algebraMap r =>
      intro g
      have hr1 : algebraMap K A r ∈ weightSpace K G A 1 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace
      by_cases hg : g = 1
      · subst hg; rw [TauCeti.Comodule.weightProj_of_mem hr1]
        change comul K n (antipode K n (algebraMap K A r)) =
          btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n)
            (comul K n (algebraMap K A r)))
        rw [antipode_algebraMap, comul_algebraMap, btMapLin_btmul, antipode_algebraMap,
          antipode_one, btSwap_btmul_of_mem_weightSpace hr1, NicholsAlgebra.IsYDAlgebra.smul_one,
          Algebra.algebraMap_eq_smul_one, BraidedTensor.btmul_smul, BraidedTensor.smul_btmul]
      · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg hr1, map_zero, map_zero, map_zero]
    | @gen i j hlt =>
      intro g; have hij : i ≠ j := ne_of_lt hlt
      by_cases hg : g = Equiv.swap i j
      · subst hg; rw [TauCeti.Comodule.weightProj_of_mem (gen_mem_weightSpace hij)]
        change comul K n (antipode K n (gen i j)) =
          btSwap (K := K) (G := G) (btMapLin (antipode K n) (antipode K n) (comul K n (gen i j)))
        rw [antipode_gen, map_neg, comul_gen, map_add, map_add, btMapLin_btmul, btMapLin_btmul,
          antipode_gen, antipode_one,
          btSwap_btmul_of_mem_weightSpace (Submodule.neg_mem _ (gen_mem_weightSpace hij)),
          btSwap_btmul_of_mem_weightSpace
            (NicholsAlgebra.IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
          NicholsAlgebra.IsYDAlgebra.smul_one, NicholsAlgebra.single_one_one_smul,
          BraidedTensor.neg_btmul, BraidedTensor.btmul_neg, neg_add, add_comm]
      · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg (gen_mem_weightSpace hij), map_zero,
          map_zero, map_zero]
    | add _ _ ihx ihy => intro g; simp only [map_add, ihx, ihy]
    | mul u v ihu ihv =>
      intro g
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) u,
        ← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, Finsupp.sum]
      conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) u,
        ← weightDecomposition_sum (R := K) (G := G) v, Finsupp.sum, Finsupp.sum]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have hu₁ := weightProj_mem_weightSpace (R := K) (G := G) g₁ u
      have hv₂ := weightProj_mem_weightSpace (R := K) (G := G) g₂ v
      have hmul := NicholsAlgebra.IsYDAlgebra.mul_mem_weightSpace hu₁ hv₂
      by_cases hg₁₂ : g = g₁ * g₂
      · subst hg₁₂
        rw [TauCeti.Comodule.weightProj_of_mem hmul, antipode_mul_of_mem_weightSpace hu₁,
          map_mul (comul K n), hRHS_mul g₁ _ _ hu₁, antipode_single_one_smul,
          comul_single_one_smul, hRHS_smul, ihu g₁, ihv g₂]
      · rw [TauCeti.Comodule.weightProj_of_mem_of_ne hg₁₂ hmul, map_zero, map_zero, map_zero]
  conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) a, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) a, Finsupp.sum, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ by rw [weightDecomposition_apply]; exact hall a g

/-- Bidegree antipode law `Δ_{q, p}(S(a)) = ydSwap ((S ⊗ S)(Δ_{p, q}(a)))`. -/
theorem comulDegComp_antipode (p q : ℕ) (a : FominKirillovAlgebra K n) :
    comulDegComp K n q p (antipode K n a) =
      NicholsAlgebra.ydSwap K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
        (FominKirillovAlgebra K n)
        (TensorProduct.map (antipode K n) (antipode K n) (comulDegComp K n p q a)) := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  have hS_deg : ∀ m (u : A), degProj K n m (antipode K n u) = antipode K n (degProj K n m u) :=
    fun m u ↦ degProj_comm_of_preserves (antipode K n) (fun _ _ h ↦ antipode_mem_degSpace h) m u
  have hact_deg : ∀ m (g : G) (u : A),
      degProj K n m (MonoidAlgebra.single g (1 : K) • u) =
        MonoidAlgebra.single g (1 : K) • degProj K n m u := fun m g u ↦
    degProj_comm_of_preserves (NicholsAlgebra.IsYDAlgebra.actAlgHom (K := K) g).toLinearMap
      (fun _ _ h ↦ single_one_smul_mem_degSpace g h) m u
  have hswap_deg : ∀ t : A ⊗[K] A,
      TensorProduct.map (degProj K n q) (degProj K n p)
        (NicholsAlgebra.ydSwap K G A A (TensorProduct.map (antipode K n) (antipode K n) t)) =
      NicholsAlgebra.ydSwap K G A A
        (TensorProduct.map (antipode K n) (antipode K n)
          (TensorProduct.map (degProj K n p) (degProj K n q) t)) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul u v =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
      conv_lhs => rw [← weightDecomposition_sum (R := K) (G := G) u, Finsupp.sum]
      conv_rhs => rw [← weightDecomposition_sum (R := K) (G := G) u, Finsupp.sum]
      simp only [map_sum, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [weightDecomposition_apply]
      have hug := weightProj_mem_weightSpace (R := K) (G := G) g u
      rw [NicholsAlgebra.ydSwap_tmul_of_mem_weightSpace (antipode_mem_weightSpace hug),
        NicholsAlgebra.ydSwap_tmul_of_mem_weightSpace
          (antipode_mem_weightSpace (degProj_mem_weightSpace p hug)),
        TensorProduct.map_tmul, hact_deg, hS_deg p, hS_deg q]
  rw [comulDegComp_def, comul_antipode, comulDegComp_def]
  exact hswap_deg (comul K n a).toTensor

/-- Equivalence `Δ_{q, p}(S(a)) = 0 ↔ Δ_{p, q}(a) = 0`, using bijectivity of `S` and `ydSwap`.
-/
theorem comulDegComp_antipode_eq_zero_iff (p q : ℕ) (a : FominKirillovAlgebra K n) :
    comulDegComp K n q p (antipode K n a) = 0 ↔ comulDegComp K n p q a = 0 := by
  let A := FominKirillovAlgebra K n
  let G := Equiv.Perm (Fin n)
  let eS : A ≃ₗ[K] A := LinearEquiv.ofBijective (antipode K n) antipode_bijective
  let invHom : MonoidAlgebra K G →ₐ[K] (MonoidAlgebra K G)ᵐᵒᵖ :=
    MonoidAlgebra.lift K (MonoidAlgebra K G)ᵐᵒᵖ G
      { toFun := fun σ ↦ MulOpposite.op (MonoidAlgebra.single σ⁻¹ (1 : K))
        map_one' := by simp [MonoidAlgebra.one_def]
        map_mul' := fun σ τ ↦ by
          rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, one_mul, mul_inv_rev] }
  let invAct : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
    (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp invHom.toLinearMap
  have hinv_single : ∀ σ : G, invAct (MonoidAlgebra.single σ (1 : K)) =
      MonoidAlgebra.single σ⁻¹ (1 : K) := fun σ ↦ by simp [invAct, invHom]
  let ydSwapInv : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
    LinearMap.lTensor A (NicholsAlgebra.ydActTensorMap K G A) ∘ₗ
      (TensorProduct.assoc K A (MonoidAlgebra K G) A).toLinearMap ∘ₗ
      LinearMap.rTensor A (TensorProduct.map LinearMap.id invAct ∘ₗ
        TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (M := A)) ∘ₗ
      (TensorProduct.comm K A A).toLinearMap
  have hswap_left_inv : ∀ t : A ⊗[K] A,
      ydSwapInv (NicholsAlgebra.ydSwap K G A A t) = t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul u v =>
      rw [← weightDecomposition_sum (R := K) (G := G) u, Finsupp.sum, TensorProduct.sum_tmul,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [weightDecomposition_apply]
      have hug := weightProj_mem_weightSpace (R := K) (G := G) g u
      rw [NicholsAlgebra.ydSwap_tmul_of_mem_weightSpace hug]
      simp only [ydSwapInv, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        LinearMap.rTensor_tmul, mem_weightSpace.mp hug, TensorProduct.map_tmul,
        LinearMap.id_apply, hinv_single, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        NicholsAlgebra.ydActTensorMap_tmul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
        inv_mul_cancel, NicholsAlgebra.single_one_one_smul]
  have hS_inj : Function.Injective (TensorProduct.map (antipode K n) (antipode K n)) :=
    (TensorProduct.congr eS eS).injective
  have hswap_inj : Function.Injective (NicholsAlgebra.ydSwap K G A A) :=
    Function.LeftInverse.injective hswap_left_inv
  rw [comulDegComp_antipode]
  exact ⟨fun h ↦ hS_inj (hswap_inj (by simpa using h)),
    fun h ↦ by rw [h, map_zero, map_zero]⟩

end BraidedAntipode

/-! ### 3. Braided Primitives -/

section BraidedPrimitives

variable {K : Type*} [CommRing K] {n : ℕ}

/-- An element `a ∈ E_n` is braided primitive if `Δ(a) = a ⊗ 1 + 1 ⊗ a`. -/
@[expose] def IsBraidedPrimitive (a : FominKirillovAlgebra K n) : Prop :=
  comul K n a = BraidedTensor.btmul a 1 + BraidedTensor.btmul 1 a

theorem isBraidedPrimitive_def (a : FominKirillovAlgebra K n) :
    IsBraidedPrimitive a ↔ comul K n a = BraidedTensor.btmul a 1 + BraidedTensor.btmul 1 a :=
  Iff.rfl

theorem isBraidedPrimitive_gen (i j : Fin n) : IsBraidedPrimitive (gen (K := K) i j) :=
  comul_gen i j

theorem isBraidedPrimitive_ι (v : GenSpace K n) : IsBraidedPrimitive (ι K n v) :=
  comul_ι v

theorem isBraidedPrimitive_zero : IsBraidedPrimitive (0 : FominKirillovAlgebra K n) := by
  simp [IsBraidedPrimitive]

theorem IsBraidedPrimitive.add {a b : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) (hb : IsBraidedPrimitive b) :
    IsBraidedPrimitive (a + b) := by
  rw [isBraidedPrimitive_def, map_add, ha, hb, BraidedTensor.add_btmul, BraidedTensor.btmul_add]
  abel

theorem IsBraidedPrimitive.smul (r : K) {a : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) : IsBraidedPrimitive (r • a) := by
  rw [isBraidedPrimitive_def, map_smul, ha, smul_add, BraidedTensor.smul_btmul,
    BraidedTensor.btmul_smul]

theorem IsBraidedPrimitive.single_one_smul (σ : Equiv.Perm (Fin n)) {a : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) :
    IsBraidedPrimitive (MonoidAlgebra.single σ (1 : K) • a) := by
  rw [isBraidedPrimitive_def, comul_single_one_smul, ha, smul_add,
    BraidedTensor.single_one_smul_btmul, BraidedTensor.single_one_smul_btmul,
    NicholsAlgebra.IsYDAlgebra.smul_one]

theorem IsBraidedPrimitive.counit_eq_zero {a : FominKirillovAlgebra K n}
    (ha : IsBraidedPrimitive a) : counit K n a = 0 := by
  have h := congrArg (BraidedTensor.counitLeft (G := Equiv.Perm (Fin n)) (counit K n)
    (counit_single_one_smul (K := K) (n := n))) ha
  rw [counitLeft_comul] at h
  simp only [map_add, BraidedTensor.counitLeft_btmul, map_one, one_smul] at h
  have h1 := congrArg (counit K n) h
  simp only [map_add, map_smul, map_one, smul_eq_mul, mul_one] at h1
  have h2 : counit K n a + counit K n a - counit K n a = counit K n a - counit K n a := by
    rw [← h1]
  simpa using h2

/-- Non-vacuity witness: over a nontrivial ring `K`, `1` is not braided primitive. -/
theorem not_isBraidedPrimitive_one [Nontrivial K] :
    ¬ IsBraidedPrimitive (1 : FominKirillovAlgebra K n) := fun h ↦ by
  have h0 := h.counit_eq_zero; rw [map_one] at h0; exact one_ne_zero h0

/-- A homogeneous element `a ∈ degSpace d` (`d ≥ 1`) is braided primitive iff all interior
bidegree components `Δ_{k, d - k}(a)` (`1 ≤ k < d`) vanish. -/
theorem isBraidedPrimitive_iff_comulDegComp_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {a : FominKirillovAlgebra K n} (ha : a ∈ degSpace K n d) :
    IsBraidedPrimitive a ↔ ∀ k, 1 ≤ k → k < d → comulDegComp K n k (d - k) a = 0 := by
  constructor
  · intro hprim k hk1 hkd
    rw [comulDegComp_def, hprim, BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_add,
      BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul, map_add,
      TensorProduct.map_tmul, TensorProduct.map_tmul,
      degProj_of_mem_of_ne (by omega : k ≠ d) ha,
      degProj_of_mem_of_ne (by omega : k ≠ 0) one_mem_degSpace,
      TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
  · intro hinter
    apply (BraidedTensor.toTensorEquiv K (Equiv.Perm (Fin n)) (FominKirillovAlgebra K n)
      (FominKirillovAlgebra K n)).injective
    rw [comul_degSpace_sum ha, BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_add,
      BraidedTensor.toTensor_btmul, BraidedTensor.toTensor_btmul,
      Finset.sum_range_succ, Nat.sub_self, comulDegComp_zero_right ha]
    have hhead : ∑ x ∈ Finset.range d, comulDegComp K n x (d - x) a = 1 ⊗ₜ[K] a := by
      rw [Finset.sum_eq_single 0
        (fun k hk hk0 ↦ hinter k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk))
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0),
        Nat.sub_zero, comulDegComp_zero_left ha]
    rw [hhead, add_comm]

end BraidedPrimitives

end FominKirillov

end PaperLib
