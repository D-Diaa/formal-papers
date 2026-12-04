module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.QSymFundamental
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Deconcatenation Coalgebra and Commutative Bialgebra Structure on `QSymAlgebra`

This module equips `NSym.QSymAlgebra R` with its deconcatenation coproduct $\Delta$ and
constant-term counit $\varepsilon$ over any commutative semiring $R$, together with the monomial
tensor coordinate functionals `NSym.coeffMTensor`, coassociativity, left and right counitality,
unitality, multiplicativity, and the canonical `CoalgebraStruct`, `Coalgebra`, and `Bialgebra`
instances.

## Main declarations

- **Deconcatenation coproduct & tensor coordinates**: `NSym.qsymComul`, `NSym.qsymComul_def`,
  `NSym.qsymComul_monomialQSymAlg`, `NSym.qsymComul_one`, `NSym.coeffMTensor`,
  `NSym.coeffMTensor_def`, `NSym.coeffMTensor_tmul`, `NSym.coeffMTensor_eq_repr`,
  `NSym.ext_coeffMTensor`, `NSym.coeffMTensor_qsymComul`,
  `NSym.tensorProduct_repr_qsymComul`.
- **Coalgebra and bialgebra laws**: `NSym.qsymComul_coassoc`,
  `NSym.rTensor_counitAlgHom_comp_qsymComul`, `NSym.lTensor_counitAlgHom_comp_qsymComul`,
  `NSym.qsymComul_mul`.
- **Instances & interface lemmas**: `NSym.instCoalgebraStruct`, `NSym.instCoalgebra`,
  `NSym.instBialgebra`, `NSym.comul_apply`, `NSym.counit_apply`.
-/

public section

namespace NSym

open Finset
open scoped TensorProduct

/-! ### 1. Deconcatenation coproduct and monomial tensor coordinates -/

section CoalgebraAndBialgebra

section ComulDefs

variable {R : Type*} [CommSemiring R]

/-- Deconcatenation coproduct $\Delta : \mathrm{QSymAlgebra}(R) \to_R \mathrm{QSymAlgebra}(R)
\otimes_R \mathrm{QSymAlgebra}(R)$, sending $M_\alpha \mapsto \sum_{i=0}^{\ell(\alpha)}
M_{\alpha_{<i}} \otimes M_{\alpha_{\ge i}}$. -/
noncomputable def qsymComul : QSymAlgebra R →ₗ[R] QSymAlgebra R ⊗[R] QSymAlgebra R :=
  (basisMAlg R).constr R fun α ↦
    ∑ i ∈ Finset.range (α.length + 1),
      (monomialQSymAlg (α.take i) : QSymAlgebra R) ⊗ₜ[R] monomialQSymAlg (α.drop i)

/-- Definitional unfolding of `NSym.qsymComul`. -/
theorem qsymComul_def :
    (qsymComul : QSymAlgebra R →ₗ[R] QSymAlgebra R ⊗[R] QSymAlgebra R) =
      (basisMAlg R).constr R fun α ↦
        ∑ i ∈ Finset.range (α.length + 1),
          (monomialQSymAlg (α.take i) : QSymAlgebra R) ⊗ₜ[R] monomialQSymAlg (α.drop i) := by
  rfl

/-- Evaluation of `NSym.qsymComul` on a monomial basis element $M_\alpha$. -/
@[simp] theorem qsymComul_monomialQSymAlg (α : List ℕ+) :
    qsymComul (monomialQSymAlg α : QSymAlgebra R) =
      ∑ i ∈ Finset.range (α.length + 1),
        monomialQSymAlg (α.take i) ⊗ₜ[R] monomialQSymAlg (α.drop i) := by
  rw [← basisMAlg_apply (R := R) α, qsymComul, Module.Basis.constr_basis]

/-- Unitality of `NSym.qsymComul`: $\Delta(1) = 1 \otimes 1$. -/
@[simp] theorem qsymComul_one :
    qsymComul (1 : QSymAlgebra R) = 1 := by
  rw [one_eq_monomialQSymAlg_nil, qsymComul_monomialQSymAlg]
  simp [Algebra.TensorProduct.one_def, ← one_eq_monomialQSymAlg_nil]

/-- Monomial tensor coordinate functional extracting the coefficient of $M_\alpha \otimes M_\beta$
in `QSymAlgebra R ⊗[R] QSymAlgebra R`. -/
noncomputable def coeffMTensor (α β : List ℕ+) :
    QSymAlgebra R ⊗[R] QSymAlgebra R →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (coeffMAlg α) (coeffMAlg β))

/-- Definitional unfolding of `NSym.coeffMTensor`. -/
theorem coeffMTensor_def (α β : List ℕ+) :
    (coeffMTensor α β : QSymAlgebra R ⊗[R] QSymAlgebra R →ₗ[R] R) =
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (coeffMAlg α) (coeffMAlg β)) := by
  rfl

/-- Evaluation of `NSym.coeffMTensor` on a pure tensor $x \otimes y$. -/
@[simp] theorem coeffMTensor_tmul (α β : List ℕ+) (x y : QSymAlgebra R) :
    coeffMTensor α β (x ⊗ₜ[R] y) = coeffMAlg α x * coeffMAlg β y := by
  rfl

/-- `NSym.coeffMTensor α β` agrees with the `(α, β)`-coordinate in the tensor-product monomial
basis `(basisMAlg R).tensorProduct (basisMAlg R)`. -/
theorem coeffMTensor_eq_repr (α β : List ℕ+) (t : QSymAlgebra R ⊗[R] QSymAlgebra R) :
    coeffMTensor α β t =
      ((basisMAlg R).tensorProduct (basisMAlg R)).repr t (α, β) := by
  let lhs : QSymAlgebra R ⊗[R] QSymAlgebra R →ₗ[R] R := coeffMTensor α β
  let rhs : QSymAlgebra R ⊗[R] QSymAlgebra R →ₗ[R] R :=
    Finsupp.lapply (α, β) ∘ₗ ((basisMAlg R).tensorProduct (basisMAlg R)).repr.toLinearMap
  have hEq : lhs = rhs := by
    apply TensorProduct.ext'
    intro x y
    simp [lhs, rhs, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  exact LinearMap.congr_fun hEq t

/-- Extensionality for tensors in `QSymAlgebra R ⊗[R] QSymAlgebra R` via `NSym.coeffMTensor`. -/
theorem ext_coeffMTensor {t₁ t₂ : QSymAlgebra R ⊗[R] QSymAlgebra R}
    (h : ∀ α β : List ℕ+, coeffMTensor α β t₁ = coeffMTensor α β t₂) : t₁ = t₂ :=
  ((basisMAlg R).tensorProduct (basisMAlg R)).ext_elem fun ⟨α, β⟩ ↦ by
    rw [← coeffMTensor_eq_repr, ← coeffMTensor_eq_repr, h]

/-- Tensor monomial coordinate of `qsymComul x` at $(M_\alpha, M_\beta)$ equals
`coeffMAlg (α ++ β) x`. -/
@[simp] theorem coeffMTensor_qsymComul (α β : List ℕ+) (x : QSymAlgebra R) :
    coeffMTensor α β (qsymComul x) = coeffMAlg (α ++ β) x := by
  let lhs : QSymAlgebra R →ₗ[R] R := (coeffMTensor α β).comp qsymComul
  have hEq : lhs = coeffMAlg (α ++ β) := by
    apply (basisMAlg R).ext
    intro γ
    simp only [lhs, basisMAlg_apply, LinearMap.comp_apply, qsymComul_monomialQSymAlg, map_sum,
      coeffMTensor_tmul, coeffMAlg_monomialQSymAlg]
    by_cases hγ : γ = α ++ β
    · subst hγ
      have hmem : α.length ∈ Finset.range ((α ++ β).length + 1) := by simp
      rw [ite_eq_left rfl, Finset.sum_eq_single α.length]
      · simp
      · intro i hi hne
        have hi_le : i ≤ (α ++ β).length := by
          rw [Finset.mem_range] at hi; omega
        have hne1 : (α ++ β).take i ≠ α := fun h ↦ by
          have hlen := congrArg List.length h
          rw [List.length_take, min_eq_left hi_le] at hlen
          exact hne hlen
        simp [hne1]
      · exact fun h ↦ absurd hmem h
    · rw [ite_eq_right hγ]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : γ.take i = α
      · have h2 : γ.drop i ≠ β := fun h2 ↦ hγ (by rw [← h1, ← h2, List.take_append_drop])
        simp [h1, h2]
      · simp [h1]
  exact LinearMap.congr_fun hEq x

/-- Tensor-product monomial basis representation of `qsymComul x` at `(α, β)`. -/
@[simp] theorem tensorProduct_repr_qsymComul (α β : List ℕ+) (x : QSymAlgebra R) :
    ((basisMAlg R).tensorProduct (basisMAlg R)).repr (qsymComul x) (α, β) =
      coeffMAlg (α ++ β) x := by
  rw [← coeffMTensor_eq_repr, coeffMTensor_qsymComul]

/-- Coassociativity of `NSym.qsymComul`. -/
theorem qsymComul_coassoc :
    TensorProduct.assoc R (QSymAlgebra R) (QSymAlgebra R) (QSymAlgebra R) ∘ₗ
      qsymComul.rTensor (QSymAlgebra R) ∘ₗ qsymComul =
    qsymComul.lTensor (QSymAlgebra R) ∘ₗ qsymComul := by
  let b3 := (basisMAlg R).tensorProduct ((basisMAlg R).tensorProduct (basisMAlg R))
  let mapL :=
    (TensorProduct.assoc R (QSymAlgebra R) (QSymAlgebra R) (QSymAlgebra R)).toLinearMap ∘ₗ
      qsymComul.rTensor (QSymAlgebra R) ∘ₗ qsymComul
  let mapR := qsymComul.lTensor (QSymAlgebra R) ∘ₗ (qsymComul (R := R))
  have heval1 : ∀ α β γ : List ℕ+,
      Finsupp.lapply (α, (β, γ)) ∘ₗ b3.repr.toLinearMap ∘ₗ mapL =
        coeffMAlg ((α ++ β) ++ γ) := fun α β γ ↦ by
    apply (basisMAlg R).ext
    intro δ
    simp only [mapL, basisMAlg_apply, LinearMap.comp_apply, qsymComul_monomialQSymAlg, map_sum,
      LinearMap.rTensor_tmul, TensorProduct.sum_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.assoc_tmul, Finsupp.lapply_apply, b3,
      Module.Basis.tensorProduct_repr_tmul_apply, basisMAlg_repr_apply, smul_eq_mul]
    rw [← coeffMTensor_qsymComul (R := R) (α ++ β) γ (monomialQSymAlg δ),
      qsymComul_monomialQSymAlg, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeffMTensor_tmul, ← coeffMTensor_qsymComul (R := R) α β (monomialQSymAlg (δ.take i)),
      qsymComul_monomialQSymAlg, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeffMTensor_tmul]
    ring
  have heval2 : ∀ α β γ : List ℕ+,
      Finsupp.lapply (α, (β, γ)) ∘ₗ b3.repr.toLinearMap ∘ₗ mapR =
        coeffMAlg (α ++ (β ++ γ)) := fun α β γ ↦ by
    apply (basisMAlg R).ext
    intro δ
    simp only [mapR, basisMAlg_apply, LinearMap.comp_apply, qsymComul_monomialQSymAlg, map_sum,
      LinearMap.lTensor_tmul, TensorProduct.tmul_sum, LinearEquiv.coe_coe, Finsupp.lapply_apply, b3,
      Module.Basis.tensorProduct_repr_tmul_apply, basisMAlg_repr_apply, smul_eq_mul]
    rw [← coeffMTensor_qsymComul (R := R) α (β ++ γ) (monomialQSymAlg δ),
      qsymComul_monomialQSymAlg, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeffMTensor_tmul, ← coeffMTensor_qsymComul (R := R) β γ (monomialQSymAlg (δ.drop i)),
      qsymComul_monomialQSymAlg, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeffMTensor_tmul]
    ring
  ext x : 1
  refine b3.ext_elem fun ⟨α, ⟨β, γ⟩⟩ ↦ ?_
  have h1 := LinearMap.congr_fun (heval1 α β γ) x
  have h2 := LinearMap.congr_fun (heval2 α β γ) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply] at h1 h2
  change b3.repr (mapL x) (α, (β, γ)) = b3.repr (mapR x) (α, (β, γ))
  rw [h1, h2, List.append_assoc]

/-- Left counit law $(\varepsilon \otimes \mathrm{id}) \circ \Delta = 1 \otimes \mathrm{id}$ for
`NSym.qsymComul`. -/
theorem rTensor_counitAlgHom_comp_qsymComul :
    (counitAlgHom R).toLinearMap.rTensor (QSymAlgebra R) ∘ₗ qsymComul =
      TensorProduct.mk R R (QSymAlgebra R) 1 := by
  apply (basisMAlg R).ext
  intro α
  simp only [basisMAlg_apply, LinearMap.comp_apply, qsymComul_monomialQSymAlg, map_sum,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, counitAlgHom_monomialQSymAlg,
    TensorProduct.mk_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hne_nil : α.take i ≠ [] := by
      intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with rfl | rfl
      · exact hne rfl
      · simp only [List.length_nil, zero_add, Nat.lt_one_iff] at hi
        exact hne hi
    simp [hne_nil]
  · simp

/-- Right counit law $(\mathrm{id} \otimes \varepsilon) \circ \Delta = \mathrm{id} \otimes 1$ for
`NSym.qsymComul`. -/
theorem lTensor_counitAlgHom_comp_qsymComul :
    (counitAlgHom R).toLinearMap.lTensor (QSymAlgebra R) ∘ₗ qsymComul =
      (TensorProduct.mk R (QSymAlgebra R) R).flip 1 := by
  apply (basisMAlg R).ext
  intro α
  simp only [basisMAlg_apply, LinearMap.comp_apply, qsymComul_monomialQSymAlg, map_sum,
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, counitAlgHom_monomialQSymAlg,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single α.length]
  · simp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hne_nil : α.drop i ≠ [] := by
      intro h
      rw [List.drop_eq_nil_iff] at h
      omega
    simp [hne_nil]
  · simp

end ComulDefs

/-! ### 2. Multiplicativity of the deconcatenation coproduct -/

section Multiplicativity

private def shiftPNatEmb (m : ℕ) : ℕ+ ↪o ℕ+ where
  toFun k := Nat.toPNat ((k : ℕ) + m) (Nat.add_pos_left k.pos m)
  inj' a b h := PNat.coe_injective (by
    have := congrArg PNat.val h
    change (a : ℕ) + m = (b : ℕ) + m at this
    omega)
  map_rel_iff' := ⟨fun h ↦ Nat.le_of_add_le_add_right h, fun h ↦ Nat.add_le_add_right h m⟩

private noncomputable def shiftExp (m : ℕ) (d : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  d.embDomain (shiftPNatEmb m).toEmbedding

private lemma shiftExp_shiftPNatEmb (m : ℕ) (d : ℕ+ →₀ ℕ) (j : ℕ+) :
    shiftExp m d (shiftPNatEmb m j) = d j :=
  Finsupp.embDomain_apply_self (shiftPNatEmb m).toEmbedding d j

private lemma shiftExp_apply (m : ℕ) (d : ℕ+ →₀ ℕ) (k : ℕ+) :
    shiftExp m d k =
      if hk : m < (k : ℕ) then d (Nat.toPNat ((k : ℕ) - m) (by omega)) else 0 := by
  by_cases hk : m < (k : ℕ)
  · rw [dite_eq_left hk]
    let j : ℕ+ := Nat.toPNat ((k : ℕ) - m) (by omega)
    have heq : shiftPNatEmb m j = k :=
      PNat.coe_injective (by change (k : ℕ) - m + m = (k : ℕ); omega)
    change shiftExp m d k = d j
    rw [← heq, shiftExp_shiftPNatEmb]
  · rw [dite_eq_right hk, shiftExp, Finsupp.embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    have hval := congrArg PNat.val hj
    change (j : ℕ) + m = (k : ℕ) at hval
    have := j.pos
    omega

private lemma stdExponent_append (γ₁ γ₂ : List ℕ+) :
    stdExponent (γ₁ ++ γ₂) = stdExponent γ₁ + shiftExp γ₁.length (stdExponent γ₂) := by
  ext k
  rw [Finsupp.add_apply, stdExponent_apply, stdExponent_apply, shiftExp_apply]
  by_cases h1 : (k : ℕ) ≤ γ₁.length
  · have h2 : (k : ℕ) ≤ (γ₁ ++ γ₂).length := by simp; omega
    have h3 : ¬ (γ₁.length < (k : ℕ)) := by omega
    rw [dite_eq_left h2, dite_eq_left h1, dite_eq_right h3, add_zero]
    congr 1
    exact List.getElem_append_left (by have := k.pos; omega)
  · have hgt : γ₁.length < (k : ℕ) := by omega
    let k' : ℕ+ := Nat.toPNat ((k : ℕ) - γ₁.length) (by omega)
    have hk' : (k' : ℕ) = (k : ℕ) - γ₁.length := rfl
    rw [dite_eq_right h1, dite_eq_left hgt, zero_add]
    change (if hk : (k : ℕ) ≤ (γ₁ ++ γ₂).length then
      ((γ₁ ++ γ₂)[(k : ℕ) - 1] : ℕ) else 0) = stdExponent γ₂ k'
    rw [stdExponent_apply]
    by_cases h2 : (k : ℕ) ≤ (γ₁ ++ γ₂).length
    · have h2' : (k' : ℕ) ≤ γ₂.length := by
        rw [hk']; rw [List.length_append] at h2; omega
      rw [dite_eq_left h2, dite_eq_left h2']
      congr 1
      rw [List.getElem_append_right (by omega)]
      congr 1
      rw [hk']; omega
    · have h2' : ¬ ((k' : ℕ) ≤ γ₂.length) := by
        rw [hk']; rw [List.length_append] at h2; omega
      rw [dite_eq_right h2, dite_eq_right h2']

private lemma shiftExp_add (m : ℕ) (d₁ d₂ : ℕ+ →₀ ℕ) :
    shiftExp m (d₁ + d₂) = shiftExp m d₁ + shiftExp m d₂ := by
  ext k; simp only [shiftExp_apply, Finsupp.add_apply]; split_ifs <;> rfl

private lemma shiftExp_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → (ℕ+ →₀ ℕ)) :
    shiftExp m (∑ i ∈ s, f i) = ∑ i ∈ s, shiftExp m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k; simp only [Finset.sum_empty, shiftExp_apply, Finsupp.coe_zero,
      Pi.zero_apply, dite_eq_ite, ite_self]
  | insert a s ha ih => rw [Finset.sum_insert ha, shiftExp_add, ih, Finset.sum_insert ha]

private lemma compOfExponent_add_shiftExp (m : ℕ) {a₁ : ℕ+ →₀ ℕ}
    (ha₁ : ∀ x ∈ a₁.support, (x : ℕ) ≤ m) (a₂ : ℕ+ →₀ ℕ) :
    compOfExponent (a₁ + shiftExp m a₂) = compOfExponent a₁ ++ compOfExponent a₂ := by
  let α₁ := compOfExponent a₁
  let α₂ := compOfExponent a₂
  let g₁ : Fin α₁.length ↪o ℕ+ := a₁.support.orderEmbOfFin (length_compOfExponent a₁).symm
  let g₂ : Fin α₂.length ↪o ℕ+ :=
    (a₂.support.orderEmbOfFin (length_compOfExponent a₂).symm).trans (shiftPNatEmb m)
  have hg₁_le : ∀ r : Fin α₁.length, (g₁ r : ℕ) ≤ m := fun r ↦
    ha₁ (g₁ r) (Finset.orderEmbOfFin_mem _ _ r)
  have hg₂_gt : ∀ s : Fin α₂.length, m < (g₂ s : ℕ) := fun s ↦ by
    change m < (a₂.support.orderEmbOfFin _ s : ℕ) + m
    exact Nat.lt_add_of_pos_left (a₂.support.orderEmbOfFin _ s).pos
  let f : Fin (α₁ ++ α₂).length → ℕ+ := fun i ↦
    if h : i.1 < α₁.length then g₁ ⟨i.1, h⟩
    else g₂ ⟨i.1 - α₁.length, by have := i.2; simp at this; omega⟩
  have hf_strict : StrictMono f := fun i j hij ↦ by
    dsimp [f]
    split_ifs with hi hj hj
    · exact g₁.strictMono (Fin.mk_lt_mk.mpr hij)
    · exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt (hg₁_le _) (hg₂_gt _))
    · omega
    · exact g₂.strictMono (Fin.mk_lt_mk.mpr (by omega))
  let g : Fin (α₁ ++ α₂).length ↪o ℕ+ :=
    ⟨⟨f, hf_strict.injective⟩, fun {_ _} ↦ hf_strict.le_iff_le⟩
  have hsum :
      (∑ t : Fin (α₁ ++ α₂).length, Finsupp.single (g t) ((α₁ ++ α₂)[t] : ℕ)) =
        a₁ + shiftExp m a₂ := by
    let e : Fin (α₁.length + α₂.length) ≃ Fin (α₁ ++ α₂).length :=
      finCongr List.length_append.symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fin.sum_univ_add]
    congr 1
    · conv_rhs => rw [eq_sum_orderEmbOfFin a₁]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (e (Fin.castAdd α₂.length r)).1 < α₁.length := r.2
      have hg_eq : g (e (Fin.castAdd α₂.length r)) = g₁ r := by
        change f (e (Fin.castAdd α₂.length r)) = g₁ r
        dsimp [f]; rw [dite_eq_left hr]; rfl
      have hget : ((α₁ ++ α₂)[e (Fin.castAdd α₂.length r)] : ℕ) = (α₁[r] : ℕ) :=
        congrArg PNat.val (List.getElem_append_left r.2)
      rw [hg_eq, hget]; rfl
    · conv_rhs => rw [eq_sum_orderEmbOfFin a₂, shiftExp_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : ¬ (α₁.length + s.1 < α₁.length) := by omega
      have hg_eq : g (e (Fin.natAdd α₁.length s)) = g₂ s := by
        change (if h : α₁.length + s.1 < α₁.length then g₁ ⟨α₁.length + s.1, h⟩
          else g₂ ⟨α₁.length + s.1 - α₁.length, _⟩) = g₂ s
        rw [dite_eq_right hs]; congr 1; ext; dsimp; omega
      have hget : ((α₁ ++ α₂)[e (Fin.natAdd α₁.length s)] : ℕ) = (α₂[s] : ℕ) := by
        change ((α₁ ++ α₂)[α₁.length + s.1] : ℕ) = (α₂[s.1] : ℕ)
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        congr 2; omega
      rw [hg_eq, hget, shiftExp, Finsupp.embDomain_single]; rfl
  rw [← hsum]
  exact compOfExponent_orderEmb_sum (α₁ ++ α₂) g

private noncomputable def splitLo (m : ℕ) (d : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  d.filter fun k ↦ (k : ℕ) ≤ m

private noncomputable def splitHi (m : ℕ) (d : ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  d.comapDomain (shiftPNatEmb m) (shiftPNatEmb m).injective.injOn

private lemma splitLo_add_shiftExp_splitHi (m : ℕ) (d : ℕ+ →₀ ℕ) :
    splitLo m d + shiftExp m (splitHi m d) = d := by
  ext k
  rw [Finsupp.add_apply, splitLo, Finsupp.filter_apply, shiftExp_apply]
  by_cases h : (k : ℕ) ≤ m
  · have hnot : ¬ (m < (k : ℕ)) := by omega
    rw [ite_eq_left h, dite_eq_right hnot, add_zero]
  · have hgt : m < (k : ℕ) := by omega
    rw [ite_eq_right h, dite_eq_left hgt, zero_add, splitHi, Finsupp.comapDomain_apply]
    congr 1
    exact PNat.coe_injective (by change (k : ℕ) - m + m = (k : ℕ); omega)

private lemma splitLo_eq_of_support_le (m : ℕ) {a₁ : ℕ+ →₀ ℕ}
    (ha₁ : ∀ x ∈ a₁.support, (x : ℕ) ≤ m) (a₂ : ℕ+ →₀ ℕ) :
    splitLo m (a₁ + shiftExp m a₂) = a₁ := by
  ext k
  rw [splitLo, Finsupp.filter_apply, Finsupp.add_apply, shiftExp_apply]
  by_cases h : (k : ℕ) ≤ m
  · have hnot : ¬ (m < (k : ℕ)) := by omega
    rw [ite_eq_left h, dite_eq_right hnot, add_zero]
  · rw [ite_eq_right h]
    exact (Finsupp.notMem_support_iff.mp fun hx ↦ h (ha₁ k hx)).symm

private lemma splitHi_eq_of_support_le (m : ℕ) {a₁ : ℕ+ →₀ ℕ}
    (ha₁ : ∀ x ∈ a₁.support, (x : ℕ) ≤ m) (a₂ : ℕ+ →₀ ℕ) :
    splitHi m (a₁ + shiftExp m a₂) = a₂ := by
  ext j
  rw [splitHi, Finsupp.comapDomain_apply, Finsupp.add_apply]
  have hgt : m < (shiftPNatEmb m j : ℕ) := by
    change m < (j : ℕ) + m
    exact Nat.lt_add_of_pos_left j.pos
  have hj1 : shiftPNatEmb m j ∉ a₁.support := fun hx ↦ by
    have := ha₁ _ hx; omega
  rw [Finsupp.notMem_support_iff.mp hj1, zero_add, shiftExp_shiftPNatEmb]

private lemma support_stdExponent_le (γ : List ℕ+) {x : ℕ+}
    (hx : x ∈ (stdExponent γ).support) : (x : ℕ) ≤ γ.length := by
  rw [Finsupp.mem_support_iff, stdExponent_apply] at hx
  by_contra h
  rw [dite_eq_right h] at hx
  exact hx rfl

private lemma support_le_of_mem_antidiagonal {d a b : ℕ+ →₀ ℕ}
    (hab : (a, b) ∈ Finset.antidiagonal d) {m : ℕ}
    (hd : ∀ x ∈ d.support, (x : ℕ) ≤ m) :
    (∀ x ∈ a.support, (x : ℕ) ≤ m) ∧ (∀ x ∈ b.support, (x : ℕ) ≤ m) := by
  rw [Finset.mem_antidiagonal] at hab
  refine ⟨fun x hx ↦ hd x (Finsupp.mem_support_iff.mpr ?_),
    fun x hx ↦ hd x (Finsupp.mem_support_iff.mpr ?_)⟩
  · rw [← hab, Finsupp.add_apply]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)) _)
  · rw [← hab, Finsupp.add_apply]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)))

/-- Multiplicativity of the deconcatenation coproduct on `QSymAlgebra R`. -/
@[simp] theorem qsymComul_mul {R : Type*} [CommSemiring R] (x y : QSymAlgebra R) :
    qsymComul (x * y) = qsymComul x * qsymComul y := by
  classical
  have hbasis : ∀ α β : List ℕ+,
      qsymComul (monomialQSymAlg α * monomialQSymAlg β : QSymAlgebra R) =
        qsymComul (monomialQSymAlg α) * qsymComul (monomialQSymAlg β) := fun α β ↦ by
    apply ext_coeffMTensor
    intro γ₁ γ₂
    rw [coeffMTensor_qsymComul, coeffMAlg_monomialQSymAlg_mul, qsymComul_monomialQSymAlg,
      qsymComul_monomialQSymAlg, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, coeffMTensor_tmul,
      coeffMAlg_monomialQSymAlg_mul, ← Nat.cast_mul, ← Nat.cast_sum]
    congr 1
    let m := γ₁.length
    let A₁ := Finset.antidiagonal (stdExponent γ₁)
    let A₂ := Finset.antidiagonal (stdExponent γ₂)
    have hbij : ((Finset.antidiagonal (stdExponent (γ₁ ++ γ₂))).filter fun p ↦
          compOfExponent p.1 = α ∧ compOfExponent p.2 = β).card =
        ((A₁ ×ˢ A₂).filter fun q ↦
          compOfExponent q.1.1 ++ compOfExponent q.2.1 = α ∧
          compOfExponent q.1.2 ++ compOfExponent q.2.2 = β).card := by
      symm
      refine Finset.card_bij
        (fun q _ ↦ (q.1.1 + shiftExp m q.2.1, q.1.2 + shiftExp m q.2.2))
        (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal, A₁, A₂]
          at hq ⊢
        obtain ⟨⟨h1, h2⟩, hα, hβ⟩ := hq
        have ha₁ := (support_le_of_mem_antidiagonal (Finset.mem_antidiagonal.mpr h1)
          (fun _ ↦ support_stdExponent_le γ₁)).1
        have hb₁ := (support_le_of_mem_antidiagonal (Finset.mem_antidiagonal.mpr h1)
          (fun _ ↦ support_stdExponent_le γ₁)).2
        refine ⟨?_, ?_, ?_⟩
        · rw [stdExponent_append, ← h1, ← h2, shiftExp_add]; abel
        · rwa [compOfExponent_add_shiftExp m ha₁]
        · rwa [compOfExponent_add_shiftExp m hb₁]
      · simp only [Finset.mem_filter, Finset.mem_product, A₁] at hq₁ hq₂
        obtain ⟨ha₁, hb₁⟩ := support_le_of_mem_antidiagonal hq₁.1.1
          (fun _ ↦ support_stdExponent_le γ₁)
        obtain ⟨ha₂, hb₂⟩ := support_le_of_mem_antidiagonal hq₂.1.1
          (fun _ ↦ support_stdExponent_le γ₁)
        have hfst := congrArg Prod.fst hEq
        have hsnd := congrArg Prod.snd hEq
        have h11 : q₁.1.1 = q₂.1.1 := by
          have := congrArg (splitLo m) hfst
          rwa [splitLo_eq_of_support_le m ha₁, splitLo_eq_of_support_le m ha₂] at this
        have h21 : q₁.2.1 = q₂.2.1 := by
          have := congrArg (splitHi m) hfst
          rwa [splitHi_eq_of_support_le m ha₁, splitHi_eq_of_support_le m ha₂] at this
        have h12 : q₁.1.2 = q₂.1.2 := by
          have := congrArg (splitLo m) hsnd
          rwa [splitLo_eq_of_support_le m hb₁, splitLo_eq_of_support_le m hb₂] at this
        have h22 : q₁.2.2 = q₂.2.2 := by
          have := congrArg (splitHi m) hsnd
          rwa [splitHi_eq_of_support_le m hb₁, splitHi_eq_of_support_le m hb₂] at this
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        obtain ⟨hsum, hα, hβ⟩ := hp
        rw [stdExponent_append] at hsum
        let q := ((splitLo m p.1, splitLo m p.2), (splitHi m p.1, splitHi m p.2))
        have hlo1 : ∀ x ∈ (splitLo m p.1).support, (x : ℕ) ≤ m := fun x hx ↦ by
          rw [splitLo, Finsupp.mem_support_iff, Finsupp.filter_apply] at hx
          by_contra hgt; rw [ite_eq_right hgt] at hx; exact hx rfl
        have hlo2 : ∀ x ∈ (splitLo m p.2).support, (x : ℕ) ≤ m := fun x hx ↦ by
          rw [splitLo, Finsupp.mem_support_iff, Finsupp.filter_apply] at hx
          by_contra hgt; rw [ite_eq_right hgt] at hx; exact hx rfl
        have hp1 : q.1.1 + shiftExp m q.2.1 = p.1 := splitLo_add_shiftExp_splitHi m p.1
        have hp2 : q.1.2 + shiftExp m q.2.2 = p.2 := splitLo_add_shiftExp_splitHi m p.2
        refine ⟨q, ?_, Prod.ext hp1 hp2⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal, A₁, A₂]
        have hadd_lo : q.1.1 + q.1.2 = stdExponent γ₁ := by
          ext k
          have hk := congrArg (fun v : ℕ+ →₀ ℕ ↦ v k) hsum
          simp only [Finsupp.add_apply, shiftExp_apply] at hk
          simp only [q, splitLo, Finsupp.add_apply, Finsupp.filter_apply]
          by_cases hle : (k : ℕ) ≤ m
          · have hnot : ¬ (m < (k : ℕ)) := by omega
            rw [dite_eq_right hnot, add_zero] at hk
            rwa [ite_eq_left hle, ite_eq_left hle]
          · rw [ite_eq_right hle, ite_eq_right hle, add_zero]
            exact (Finsupp.notMem_support_iff.mp
              fun hx ↦ hle (support_stdExponent_le γ₁ hx)).symm
        have hadd_hi : q.2.1 + q.2.2 = stdExponent γ₂ := by
          ext j
          have hj := congrArg (fun v : ℕ+ →₀ ℕ ↦ v (shiftPNatEmb m j)) hsum
          have hnot : shiftPNatEmb m j ∉ (stdExponent γ₁).support := fun hx ↦ by
            have h1 := support_stdExponent_le γ₁ hx
            have h2 : m < (shiftPNatEmb m j : ℕ) := Nat.lt_add_of_pos_left j.pos
            omega
          simp only [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hnot, zero_add] at hj
          rw [shiftExp_shiftPNatEmb] at hj
          simpa only [q, splitHi, Finsupp.add_apply, Finsupp.comapDomain_apply] using hj
        refine ⟨⟨hadd_lo, hadd_hi⟩, ?_, ?_⟩
        · rw [← compOfExponent_add_shiftExp m hlo1, hp1, hα]
        · rw [← compOfExponent_add_shiftExp m hlo2, hp2, hβ]
    rw [hbij]
    let S := (A₁ ×ˢ A₂).filter fun q ↦
      compOfExponent q.1.1 ++ compOfExponent q.2.1 = α ∧
      compOfExponent q.1.2 ++ compOfExponent q.2.2 = β
    let fib (i j : ℕ) := (A₁ ×ˢ A₂).filter fun q ↦
      (compOfExponent q.1.1 = α.take i ∧ compOfExponent q.1.2 = β.take j) ∧
      (compOfExponent q.2.1 = α.drop i ∧ compOfExponent q.2.2 = β.drop j)
    have hpart :
        S = (Finset.range (α.length + 1) ×ˢ Finset.range (β.length + 1)).biUnion
          (fun ij ↦ fib ij.1 ij.2) := by
      ext q
      simp only [S, fib, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
        Finset.mem_range]
      constructor
      · rintro ⟨hq, hα, hβ⟩
        refine ⟨((compOfExponent q.1.1).length, (compOfExponent q.1.2).length),
          ⟨⟨?_, ?_⟩, ?_⟩⟩
        · have := congrArg List.length hα; rw [List.length_append] at this; omega
        · have := congrArg List.length hβ; rw [List.length_append] at this; omega
        · refine ⟨hq, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · rw [← hα, List.take_append_of_le_length le_rfl, List.take_length]
          · rw [← hβ, List.take_append_of_le_length le_rfl, List.take_length]
          · rw [← hα, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
          · rw [← hβ, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
      · rintro ⟨⟨i, j⟩, -, hq, ⟨h11, h12⟩, ⟨h21, h22⟩⟩
        exact ⟨hq, by rw [h11, h21, List.take_append_drop],
          by rw [h12, h22, List.take_append_drop]⟩
    have hdisj : Set.PairwiseDisjoint
        ↑(Finset.range (α.length + 1) ×ˢ Finset.range (β.length + 1))
        (fun ij : ℕ × ℕ ↦ fib ij.1 ij.2) := by
      rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hne
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [fib, Finset.mem_filter] at hq1 hq2
      have hi : i₁ = i₂ := by
        have hlen1 := congrArg List.length hq1.2.1.1
        have hlen2 := congrArg List.length hq2.2.1.1
        rw [List.length_take, min_eq_left (by omega)] at hlen1
        rw [List.length_take, min_eq_left (by omega)] at hlen2
        omega
      have hj : j₁ = j₂ := by
        have hlen1 := congrArg List.length hq1.2.1.2
        have hlen2 := congrArg List.length hq2.2.1.2
        rw [List.length_take, min_eq_left (by omega)] at hlen1
        rw [List.length_take, min_eq_left (by omega)] at hlen2
        omega
      exact hne (Prod.ext hi hj)
    change S.card = _
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : fib i j =
        (A₁.filter fun p ↦
          compOfExponent p.1 = α.take i ∧ compOfExponent p.2 = β.take j) ×ˢ
        (A₂.filter fun p ↦
          compOfExponent p.1 = α.drop i ∧ compOfExponent p.2 = β.drop j) := by
      ext q
      simp only [fib, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hprod, Finset.card_product]
  have hlin : (LinearMap.mul R (QSymAlgebra R)).compr₂ qsymComul =
      (LinearMap.mul R (QSymAlgebra R ⊗[R] QSymAlgebra R)).compl₁₂ qsymComul qsymComul := by
    apply (basisMAlg R).ext
    intro α
    apply (basisMAlg R).ext
    intro β
    simp only [basisMAlg_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply']
    exact hbasis α β
  exact congr($hlin x y)

end Multiplicativity

/-! ### 3. Coalgebra and bialgebra instances -/

section BialgebraInstances

variable {R : Type*} [CommSemiring R]

/-- Deconcatenation `CoalgebraStruct` instance on `QSymAlgebra R`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (QSymAlgebra R) where
  comul := qsymComul
  counit := (counitAlgHom R).toLinearMap

/-- Deconcatenation `Coalgebra` instance on `QSymAlgebra R`. -/
noncomputable instance instCoalgebra : Coalgebra R (QSymAlgebra R) where
  coassoc := qsymComul_coassoc
  rTensor_counit_comp_comul := rTensor_counitAlgHom_comp_qsymComul
  lTensor_counit_comp_comul := lTensor_counitAlgHom_comp_qsymComul

/-- Commutative `Bialgebra` instance on `QSymAlgebra R`. -/
noncomputable instance instBialgebra : Bialgebra R (QSymAlgebra R) :=
  Bialgebra.mk' R (QSymAlgebra R)
    (counitAlgHom R).map_one
    (fun {a b} ↦ (counitAlgHom R).map_mul a b)
    qsymComul_one
    (fun {a b} ↦ qsymComul_mul a b)

/-- Pointwise evaluation of `Coalgebra.comul` on `QSymAlgebra R`. -/
@[simp] theorem comul_apply (x : QSymAlgebra R) :
    Coalgebra.comul (R := R) x = qsymComul x := by rfl

/-- Pointwise evaluation of `Coalgebra.counit` on `QSymAlgebra R`. -/
@[simp] theorem counit_apply (x : QSymAlgebra R) :
    Coalgebra.counit (R := R) x = coeffMAlg [] x := by
  exact counitAlgHom_apply x

end BialgebraInstances

end CoalgebraAndBialgebra

end NSym
