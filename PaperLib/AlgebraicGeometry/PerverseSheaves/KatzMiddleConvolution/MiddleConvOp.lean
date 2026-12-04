module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.KatzMiddleConvolution.JordanCentralizer
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dettweiler–Reiter Middle Convolution Operators and Irreducibility

This module develops the core linear-algebraic properties of the Dettweiler–Reiter middle
convolution operators on $V^n = (\mathrm{Fin}\,n \to \mathrm{Fin}\,r \to E)$:

* Definition of `IsIrreducibleGLTuple`, `mcConvEnd`, `mcKernelSubspace`, `mcInftySubspace`,
  `mcReducedSubspace`, and `mcQuotientEnd`;
* Explicit two-sided inverses `mcConvEndInv` showing every `mcConvEnd` and `mcQuotientEnd` is
  bijective (`mcQuotientEquiv`);
* Suffix products `dropProd`, the infinity embedding `mcInftyEmbed`, the sum map `mcSumMap`, the
  telescoping product formula `mcProdEnd_sub_smul`, and the exact identification of
  `mcInftySubspace` with $\ker(\mu P_g - I)$ (`mem_mcInftySubspace_iff_exists`,
  `finrank_mcInftySubspace`);
* Irreducibility preservation for the reduced quotient (`mcQuotient_irreducible_submodule`) for all
  ranks $r \ge 1$.

## References

* M. Dettweiler and S. Reiter (2000), *An algorithm of Katz and its application to the inverse
  Galois problem*, J. Symbolic Comput. 30 (6), 761–798, DOI `10.1006/jsco.2000.0382`.
* H. Völklein (2001), *The braid group and linear rigidity*, Geom. Dedicata 84, 135–150,
  DOI `10.1023/A:1010394025558`.
-/

public noncomputable section

open Finset Matrix

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Irreducibility Predicate and Dettweiler–Reiter Convolution Operators -/

/-- Irreducibility predicate for a tuple of matrices `g : Fin m → GL (Fin r) E`. -/
@[expose]
def IsIrreducibleGLTuple {E : Type*} [Field E] {m r : ℕ}
    (g : Fin m → GL (Fin r) E) : Prop :=
  0 < r ∧ ∀ W : Submodule E (Fin r → E),
    (∀ i : Fin m, ∀ v ∈ W, (g i : Matrix (Fin r) (Fin r) E).mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Dettweiler–Reiter convolution endomorphism $G_k$ on $E^{n \times r}$. -/
@[expose]
def mcConvEnd {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    (Fin n → Fin r → E) →ₗ[E] (Fin n → Fin r → E) where
  toFun v i :=
    if i = k then
      (μ : E) • (g k : Matrix (Fin r) (Fin r) E).mulVec (v k) +
        (∑ j ∈ univ.filter (· < k),
          (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
        (∑ j ∈ univ.filter (k < ·),
          ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j))
    else v i
  map_add' v w := by
    ext i p
    dsimp
    split_ifs with hik
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
        Matrix.mulVec_add, smul_eq_mul]
      have h1 :
          (∑ x ∈ univ.filter (· < k),
            (μ : E) * (((g x : Matrix _ _ E).mulVec (v x) p +
              (g x : Matrix _ _ E).mulVec (w x) p) - (v x p + w x p))) =
          (∑ x ∈ univ.filter (· < k),
            (μ : E) * ((g x : Matrix _ _ E).mulVec (v x) p - v x p)) +
          (∑ x ∈ univ.filter (· < k),
            (μ : E) * ((g x : Matrix _ _ E).mulVec (w x) p - w x p)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have h2 :
          (∑ x ∈ univ.filter (k < ·),
            (((g x : Matrix _ _ E).mulVec (v x) p +
              (g x : Matrix _ _ E).mulVec (w x) p) - (v x p + w x p))) =
          (∑ x ∈ univ.filter (k < ·),
            ((g x : Matrix _ _ E).mulVec (v x) p - v x p)) +
          (∑ x ∈ univ.filter (k < ·),
            ((g x : Matrix _ _ E).mulVec (w x) p - w x p)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, h2]; ring
    · rfl
  map_smul' c v := by
    ext i p
    dsimp
    split_ifs with hik
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
        Matrix.mulVec_smul, smul_eq_mul]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have h1 :
          (∑ x ∈ univ.filter (· < k),
            (μ : E) * (c * (g x : Matrix _ _ E).mulVec (v x) p - c * v x p)) =
          ∑ x ∈ univ.filter (· < k),
            c * ((μ : E) * ((g x : Matrix _ _ E).mulVec (v x) p - v x p)) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      have h2 :
          (∑ x ∈ univ.filter (k < ·),
            (c * (g x : Matrix _ _ E).mulVec (v x) p - c * v x p)) =
          ∑ x ∈ univ.filter (k < ·),
            c * ((g x : Matrix _ _ E).mulVec (v x) p - v x p) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, h2]; ring
    · rfl

/-- Explicit inverse of `mcConvEnd g μ k`. -/
def mcConvEndInv {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    (Fin n → Fin r → E) →ₗ[E] (Fin n → Fin r → E) where
  toFun v i :=
    if i = k then
      ((μ⁻¹ : Eˣ) : E) • (((g k)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec
        (v k -
          (∑ j ∈ univ.filter (· < k),
            (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) -
          (∑ j ∈ univ.filter (k < ·),
            ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)))
    else v i
  map_add' v w := by
    ext i p
    dsimp
    split_ifs with hik
    · have hsub :
          (v k + w k) -
            (∑ j ∈ univ.filter (· < k),
              (μ : E) • ((g j : Matrix _ _ E).mulVec (v j + w j) - (v j + w j))) -
            (∑ j ∈ univ.filter (k < ·),
              ((g j : Matrix _ _ E).mulVec (v j + w j) - (v j + w j))) =
          (v k -
            (∑ j ∈ univ.filter (· < k),
              (μ : E) • ((g j : Matrix _ _ E).mulVec (v j) - v j)) -
            (∑ j ∈ univ.filter (k < ·),
              ((g j : Matrix _ _ E).mulVec (v j) - v j))) +
          (w k -
            (∑ j ∈ univ.filter (· < k),
              (μ : E) • ((g j : Matrix _ _ E).mulVec (w j) - w j)) -
            (∑ j ∈ univ.filter (k < ·),
              ((g j : Matrix _ _ E).mulVec (w j) - w j))) := by
        ext q
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
          Matrix.mulVec_add, smul_eq_mul]
        have h1 :
            (∑ x ∈ univ.filter (· < k),
              (μ : E) * (((g x : Matrix _ _ E).mulVec (v x) q +
                (g x : Matrix _ _ E).mulVec (w x) q) - (v x q + w x q))) =
            (∑ x ∈ univ.filter (· < k),
              (μ : E) * ((g x : Matrix _ _ E).mulVec (v x) q - v x q)) +
            (∑ x ∈ univ.filter (· < k),
              (μ : E) * ((g x : Matrix _ _ E).mulVec (w x) q - w x q)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        have h2 :
            (∑ x ∈ univ.filter (k < ·),
              (((g x : Matrix _ _ E).mulVec (v x) q +
                (g x : Matrix _ _ E).mulVec (w x) q) - (v x q + w x q))) =
            (∑ x ∈ univ.filter (k < ·),
              ((g x : Matrix _ _ E).mulVec (v x) q - v x q)) +
            (∑ x ∈ univ.filter (k < ·),
              ((g x : Matrix _ _ E).mulVec (w x) q - w x q)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [h1, h2]; ring
      rw [hsub, Matrix.mulVec_add, smul_add]; rfl
    · rfl
  map_smul' c v := by
    ext i p
    dsimp
    split_ifs with hik
    · have hsc :
          (c • v k) -
            (∑ j ∈ univ.filter (· < k),
              (μ : E) • ((g j : Matrix _ _ E).mulVec (c • v j) - c • v j)) -
            (∑ j ∈ univ.filter (k < ·),
              ((g j : Matrix _ _ E).mulVec (c • v j) - c • v j)) =
          c • (v k -
            (∑ j ∈ univ.filter (· < k),
              (μ : E) • ((g j : Matrix _ _ E).mulVec (v j) - v j)) -
            (∑ j ∈ univ.filter (k < ·),
              ((g j : Matrix _ _ E).mulVec (v j) - v j))) := by
        ext q
        simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec_smul, smul_eq_mul]
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
        have h1 :
            (∑ x ∈ univ.filter (· < k),
              (μ : E) * (c * (g x : Matrix _ _ E).mulVec (v x) q - c * v x q)) =
            ∑ x ∈ univ.filter (· < k),
              c * ((μ : E) * ((g x : Matrix _ _ E).mulVec (v x) q - v x q)) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        have h2 :
            (∑ x ∈ univ.filter (k < ·),
              (c * (g x : Matrix _ _ E).mulVec (v x) q - c * v x q)) =
            ∑ x ∈ univ.filter (k < ·),
              c * ((g x : Matrix _ _ E).mulVec (v x) q - v x q) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        rw [h1, h2]
      rw [hsc, Matrix.mulVec_smul, smul_comm]; rfl
    · rfl

theorem mcConvEnd_comp_inv {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) (v : Fin n → Fin r → E) :
    mcConvEnd g μ k (mcConvEndInv g μ k v) = v := by
  ext i p
  have hneq_lt : ∀ j ∈ univ.filter (· < k), (mcConvEndInv g μ k v) j = v j := by
    intro j hj
    have hne : j ≠ k := ne_of_lt (mem_filter.mp hj).2
    simp [mcConvEndInv, hne]
  have hneq_gt : ∀ j ∈ univ.filter (k < ·), (mcConvEndInv g μ k v) j = v j := by
    intro j hj
    have hne : j ≠ k := ne_of_gt (mem_filter.mp hj).2
    simp [mcConvEndInv, hne]
  by_cases hik : i = k
  · subst hik
    simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
    have hs1 :
        ∑ j ∈ univ.filter (· < i),
          (μ : E) • ((g j : Matrix _ _ E).mulVec (mcConvEndInv g μ i v j) -
            mcConvEndInv g μ i v j) =
        ∑ j ∈ univ.filter (· < i),
          (μ : E) • ((g j : Matrix _ _ E).mulVec (v j) - v j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hneq_lt j hj]
    have hs2 :
        ∑ j ∈ univ.filter (i < ·),
          ((g j : Matrix _ _ E).mulVec (mcConvEndInv g μ i v j) -
            mcConvEndInv g μ i v j) =
        ∑ j ∈ univ.filter (i < ·),
          ((g j : Matrix _ _ E).mulVec (v j) - v j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hneq_gt j hj]
    rw [hs1, hs2]
    have hgk :
        (μ : E) • (g i : Matrix _ _ E).mulVec (mcConvEndInv g μ i v i) =
        v i -
          (∑ j ∈ univ.filter (· < i), (μ : E) • ((g j : Matrix _ _ E).mulVec (v j) - v j)) -
          (∑ j ∈ univ.filter (i < ·), ((g j : Matrix _ _ E).mulVec (v j) - v j)) := by
      simp only [mcConvEndInv, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        Matrix.mulVec_smul, smul_smul, Units.mul_inv, one_smul, Matrix.mulVec_mulVec,
        Matrix.one_mulVec]
    rw [hgk]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · simp [mcConvEnd, mcConvEndInv, hik]

theorem mcConvEnd_inv_comp {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) (v : Fin n → Fin r → E) :
    mcConvEndInv g μ k (mcConvEnd g μ k v) = v := by
  ext i p
  have hneq_lt : ∀ j ∈ univ.filter (· < k), (mcConvEnd g μ k v) j = v j := by
    intro j hj
    have hne : j ≠ k := ne_of_lt (mem_filter.mp hj).2
    simp [mcConvEnd, hne]
  have hneq_gt : ∀ j ∈ univ.filter (k < ·), (mcConvEnd g μ k v) j = v j := by
    intro j hj
    have hne : j ≠ k := ne_of_gt (mem_filter.mp hj).2
    simp [mcConvEnd, hne]
  by_cases hik : i = k
  · subst hik
    simp only [mcConvEndInv, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
    have hs1 :
        ∑ j ∈ univ.filter (· < i),
          (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (mcConvEnd g μ i v j) -
            mcConvEnd g μ i v j) =
        ∑ j ∈ univ.filter (· < i),
          (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hneq_lt j hj]
    have hs2 :
        ∑ j ∈ univ.filter (i < ·),
          ((g j : Matrix (Fin r) (Fin r) E).mulVec (mcConvEnd g μ i v j) -
            mcConvEnd g μ i v j) =
        ∑ j ∈ univ.filter (i < ·),
          ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hneq_gt j hj]
    rw [hs1, hs2]
    have hgk :
        mcConvEnd g μ i v i -
          (∑ j ∈ univ.filter (· < i),
            (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) -
          (∑ j ∈ univ.filter (i < ·),
            ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) =
        (μ : E) • (g i : Matrix (Fin r) (Fin r) E).mulVec (v i) := by
      simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      abel
    rw [hgk, Matrix.mulVec_smul, smul_smul, Units.inv_mul, one_smul, Matrix.mulVec_mulVec]
    have hmul : (((g i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *
        (g i : Matrix (Fin r) (Fin r) E) = 1 := Units.inv_mul (g i)
    rw [hmul, Matrix.one_mulVec]
  · simp [mcConvEnd, mcConvEndInv, hik]

/-- Pointwise formula for the Dettweiler–Reiter convolution endomorphism `mcConvEnd`. -/
theorem mcConvEnd_apply {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) (v : Fin n → Fin r → E) (i : Fin n) :
    mcConvEnd g μ k v i =
      if i = k then
        (μ : E) • (g k : Matrix (Fin r) (Fin r) E).mulVec (v k) +
          (∑ j ∈ univ.filter (· < k),
            (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
          (∑ j ∈ univ.filter (k < ·),
            ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j))
      else v i := rfl

/-- Invariant kernel subspace $\mathcal{K} = \bigoplus_j \ker(g_j - 1)$. -/
@[expose]
def mcKernelSubspace {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) : Submodule E (Fin n → Fin r → E) where
  carrier := {v | ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec (v j) = v j}
  zero_mem' j := Matrix.mulVec_zero _
  add_mem' {v w} hv hw j := by rw [Pi.add_apply, Matrix.mulVec_add, hv j, hw j]
  smul_mem' c {v} hv j := by rw [Pi.smul_apply, Matrix.mulVec_smul, hv j]

/-- Invariant infinity subspace $\mathcal{L} = \bigcap_k \ker(G_k - 1)$. -/
@[expose]
def mcInftySubspace {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) : Submodule E (Fin n → Fin r → E) :=
  ⨅ k : Fin n, LinearMap.ker (mcConvEnd g μ k - LinearMap.id)

/-- Membership characterization for `mcInftySubspace`. -/
theorem mem_mcInftySubspace_iff {E : Type*} [Field E] {n r : ℕ}
    {g : Fin n → GL (Fin r) E} {μ : Eˣ} {v : Fin n → Fin r → E} :
    v ∈ mcInftySubspace g μ ↔ ∀ k : Fin n, mcConvEnd g μ k v = v := by
  simp [mcInftySubspace, Submodule.mem_iInf, sub_eq_zero]

/-- Combined Dettweiler–Reiter invariant subspace $\mathcal{K} \sqcup \mathcal{L}$. -/
@[expose]
def mcReducedSubspace {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) : Submodule E (Fin n → Fin r → E) :=
  mcKernelSubspace g ⊔ mcInftySubspace g μ

/-- Unfolding identity for `mcReducedSubspace`. -/
theorem mcReducedSubspace_eq_sup {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) :
    mcReducedSubspace g μ = mcKernelSubspace g ⊔ mcInftySubspace g μ := rfl

theorem mcConvEnd_mem_mcKernel {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n)
    {v : Fin n → Fin r → E} (hv : v ∈ mcKernelSubspace g) :
    mcConvEnd g μ k v ∈ mcKernelSubspace g := by
  intro i
  dsimp [mcConvEnd]
  split_ifs with hik
  · subst hik
    have hsub : ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j = 0 :=
      fun j ↦ sub_eq_zero.mpr (hv j)
    simp [hv i, hsub, Matrix.mulVec_smul]
  · exact hv i

theorem mcConvEnd_mem_mcInfty {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n)
    {v : Fin n → Fin r → E} (hv : v ∈ mcInftySubspace g μ) :
    mcConvEnd g μ k v ∈ mcInftySubspace g μ := by
  have hfix : mcConvEnd g μ k v = v := by
    rw [mcInftySubspace, Submodule.mem_iInf] at hv
    simpa [sub_eq_zero] using hv k
  rwa [hfix]

theorem mcConvEnd_mapsTo_mcReduced {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    mcReducedSubspace g μ ≤ (mcReducedSubspace g μ).comap (mcConvEnd g μ k) := by
  rw [mcReducedSubspace, sup_le_iff]
  exact ⟨fun _ hv ↦ Submodule.mem_sup_left (mcConvEnd_mem_mcKernel g μ k hv),
    fun _ hv ↦ Submodule.mem_sup_right (mcConvEnd_mem_mcInfty g μ k hv)⟩

theorem mcConvEndInv_mapsTo_mcReduced {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    mcReducedSubspace g μ ≤ (mcReducedSubspace g μ).comap (mcConvEndInv g μ k) := by
  rw [mcReducedSubspace, sup_le_iff]
  refine ⟨fun v hv ↦ Submodule.mem_sup_left ?_, fun v hv ↦ Submodule.mem_sup_right ?_⟩
  · intro i
    dsimp [mcConvEndInv]
    split_ifs with hik
    · subst hik
      have hsub : ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j = 0 :=
        fun j ↦ sub_eq_zero.mpr (hv j)
      simp only [hsub, smul_zero, sum_const_zero, sub_zero, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec]
      have hmul : (g i : Matrix (Fin r) (Fin r) E) *
          (((g i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) = 1 := Units.mul_inv (g i)
      rw [hmul, Matrix.one_mulVec]
      have hinv : (((g i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec (v i) = v i := by
        calc (((g i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec (v i)
            = (((g i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec
                ((g i : Matrix (Fin r) (Fin r) E).mulVec (v i)) := by rw [hv i]
          _ = ((((g i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *
                (g i : Matrix (Fin r) (Fin r) E)).mulVec (v i) := by
              rw [Matrix.mulVec_mulVec]
          _ = v i := by rw [Units.inv_mul (g i), Matrix.one_mulVec]
      rw [hinv]
    · exact hv i
  · have hfix : mcConvEnd g μ k v = v := by
      rw [mcInftySubspace, Submodule.mem_iInf] at hv
      simpa [sub_eq_zero] using hv k
    have hinv : mcConvEndInv g μ k v = v := by
      calc mcConvEndInv g μ k v = mcConvEndInv g μ k (mcConvEnd g μ k v) := by rw [hfix]
        _ = v := mcConvEnd_inv_comp g μ k v
    rwa [hinv]

/-- Quotient middle convolution endomorphism on $V^n / (\mathcal{K} \sqcup \mathcal{L})$. -/
@[expose]
def mcQuotientEnd {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) →ₗ[E]
      ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) :=
  Submodule.mapQ (mcReducedSubspace g μ) (mcReducedSubspace g μ) (mcConvEnd g μ k)
    (mcConvEnd_mapsTo_mcReduced g μ k)

/-- Action of `mcQuotientEnd` on a quotient class `Submodule.Quotient.mk v`. -/
@[simp]
theorem mcQuotientEnd_mk {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) (v : Fin n → Fin r → E) :
    mcQuotientEnd g μ k (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mcConvEnd g μ k v) := rfl

/-- `mcQuotientEnd g μ k` as an invertible linear equivalence. -/
def mcQuotientEquiv {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) ≃ₗ[E]
      ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) :=
  let invMap := Submodule.mapQ (mcReducedSubspace g μ) (mcReducedSubspace g μ)
    (mcConvEndInv g μ k) (mcConvEndInv_mapsTo_mcReduced g μ k)
  { toFun := mcQuotientEnd g μ k
    invFun := invMap
    map_add' := map_add (mcQuotientEnd g μ k)
    map_smul' := map_smul (mcQuotientEnd g μ k)
    left_inv := fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp [mcQuotientEnd, invMap, mcConvEnd_inv_comp]
    right_inv := fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp [mcQuotientEnd, invMap, mcConvEnd_comp_inv] }

@[simp]
theorem mcQuotientEquiv_apply {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n)
    (q : (Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) :
    mcQuotientEquiv g μ k q = mcQuotientEnd g μ k q := by rfl

/-! ### 2. Tail Products, Infinity Embedding, and Telescoping Product Formula -/

/-- Suffix product `g_m * g_{m+1} * ⋯ * g_{n-1}` in `GL (Fin r) E`. -/
def dropProd {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (m : ℕ) : GL (Fin r) E :=
  ((List.ofFn g).drop m).prod

@[simp]
theorem dropProd_zero {E : Type*} [Field E] {n r : ℕ} (g : Fin n → GL (Fin r) E) :
    dropProd g 0 = (List.ofFn g).prod := by
  simp [dropProd]

theorem dropProd_of_ge {E : Type*} [Field E] {n r : ℕ} (g : Fin n → GL (Fin r) E)
    {m : ℕ} (hm : n ≤ m) : dropProd g m = 1 := by
  have hnil : (List.ofFn g).drop m = [] := List.drop_eq_nil_of_le (by simp [hm])
  simp [dropProd, hnil]

theorem dropProd_eq_mul_succ {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (k : Fin n) :
    dropProd g k.1 = g k * dropProd g (k.1 + 1) := by
  have hlt : k.1 < (List.ofFn g).length := by simp
  have hcons : (List.ofFn g).drop k.1 =
      (List.ofFn g)[k.1] :: (List.ofFn g).drop (k.1 + 1) := List.drop_eq_getElem_cons hlt
  simp only [dropProd, hcons, List.prod_cons, List.getElem_ofFn, Fin.eta]

/-- Telescoping sum of `(g_j - 1) (dropProd (j+1) u)` over a range `a ≤ j < b`. -/
theorem sum_dropProd_sub_Ico {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (u : Fin r → E) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ∑ j ∈ (univ : Finset (Fin n)).filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b),
        ((g j : Matrix (Fin r) (Fin r) E).mulVec
            ((dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec u) -
          (dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec u) =
      (dropProd g a : Matrix (Fin r) (Fin r) E).mulVec u -
        (dropProd g b : Matrix (Fin r) (Fin r) E).mulVec u := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    have hemp : (univ : Finset (Fin n)).filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 < 0) = ∅ := by
      ext j; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hb_lt : b < n := by omega
      let jb : Fin n := ⟨b, hb_lt⟩
      have hsplit :
          (univ : Finset (Fin n)).filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b + 1) =
          insert jb ((univ : Finset (Fin n)).filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, jb]
        omega
      have hnotmem : jb ∉ (univ : Finset (Fin n)).filter (fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b) := by
        simp [jb]
      rw [hsplit, Finset.sum_insert hnotmem, ih hlt (by omega)]
      have hstep :
          (g jb : Matrix (Fin r) (Fin r) E).mulVec
            ((dropProd g (b + 1) : Matrix (Fin r) (Fin r) E).mulVec u) =
          (dropProd g b : Matrix (Fin r) (Fin r) E).mulVec u := by
        rw [Matrix.mulVec_mulVec]
        have hmul : (g jb : Matrix (Fin r) (Fin r) E) *
            (dropProd g (b + 1) : Matrix (Fin r) (Fin r) E) =
            (dropProd g b : Matrix (Fin r) (Fin r) E) := by
          have := dropProd_eq_mul_succ g jb
          simpa [jb] using congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
            this.symm
        rw [hmul]
      change ((g jb : Matrix (Fin r) (Fin r) E).mulVec
            ((dropProd g (b + 1) : Matrix (Fin r) (Fin r) E).mulVec u) -
          (dropProd g (b + 1) : Matrix (Fin r) (Fin r) E).mulVec u) +
        ((dropProd g a : Matrix (Fin r) (Fin r) E).mulVec u -
          (dropProd g b : Matrix (Fin r) (Fin r) E).mulVec u) =
        (dropProd g a : Matrix (Fin r) (Fin r) E).mulVec u -
          (dropProd g (b + 1) : Matrix (Fin r) (Fin r) E).mulVec u
      rw [hstep]
      abel
    · have ha : a = b + 1 := by omega
      subst ha
      have hemp : (univ : Finset (Fin n)).filter (fun j : Fin n ↦ b + 1 ≤ j.1 ∧ j.1 < b + 1) =
          ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, sub_self]

/-- The infinity embedding `ι_∞ : E^r →ₗ[E] (Fin n → E^r)` given by
`(ι_∞ u)_k = dropProd g (k + 1) *ᵥ u`. -/
def mcInftyEmbed {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) : (Fin r → E) →ₗ[E] (Fin n → Fin r → E) where
  toFun u k := (dropProd g (k.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec u
  map_add' u v := by ext k p; simp [Matrix.mulVec_add]
  map_smul' c u := by ext k p; simp [Matrix.mulVec_smul]

theorem mcInftyEmbed_injective {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (hn : 1 ≤ n) :
    Function.Injective (mcInftyEmbed g) := by
  intro u₁ u₂ h
  have hlast := congrFun h ⟨n - 1, by omega⟩
  have hge : n ≤ (n - 1) + 1 := by omega
  simpa [mcInftyEmbed, dropProd_of_ge g hge] using hlast

/-- The sum map `S(v) = ∑_j (g_j - 1) v_j : (Fin n → E^r) →ₗ[E] E^r`. -/
def mcSumMap {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) : (Fin n → Fin r → E) →ₗ[E] (Fin r → E) where
  toFun v := ∑ j : Fin n, ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)
  map_add' v w := by
    ext p
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  map_smul' c v := by
    ext p
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem mcInftyEmbed_apply {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (u : Fin r → E) (k : Fin n) :
    mcInftyEmbed g u k = (dropProd g (k.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec u := by rfl

theorem mcSumMap_apply {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (v : Fin n → Fin r → E) :
    mcSumMap g v = ∑ j : Fin n, ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j) := by rfl

theorem mcSumMap_mcInftyEmbed {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (u : Fin r → E) :
    mcSumMap g (mcInftyEmbed g u) =
      ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).mulVec u - u := by
  have hfilt : (univ : Finset (Fin n)).filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 < n) = univ := by
    ext j; simp
  have h := sum_dropProd_sub_Ico g u (Nat.zero_le n) le_rfl
  rw [hfilt, dropProd_zero, dropProd_of_ge g le_rfl] at h
  simpa [mcSumMap, mcInftyEmbed] using h

/-- Suffix product `G_m ∘ G_{m+1} ∘ ⋯ ∘ G_{n-1}` of the convolution endomorphisms. -/
def mcProdFrom {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (m : ℕ) :
    Module.End E (Fin n → Fin r → E) :=
  ((List.ofFn (mcConvEnd g μ)).drop m).prod

theorem mcProdFrom_of_ge {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) {m : ℕ} (hm : n ≤ m) :
    mcProdFrom g μ m = 1 := by
  have hnil : (List.ofFn (mcConvEnd g μ)).drop m = [] :=
    List.drop_eq_nil_of_le (by simp [hm])
  simp [mcProdFrom, hnil]

theorem mcProdFrom_eq_mul_succ {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (k : Fin n) :
    mcProdFrom g μ k.1 = mcConvEnd g μ k * mcProdFrom g μ (k.1 + 1) := by
  have hlt : k.1 < (List.ofFn (mcConvEnd g μ)).length := by simp
  have hcons : (List.ofFn (mcConvEnd g μ)).drop k.1 =
      (List.ofFn (mcConvEnd g μ))[k.1] :: (List.ofFn (mcConvEnd g μ)).drop (k.1 + 1) :=
    List.drop_eq_getElem_cons hlt
  simp only [mcProdFrom, hcons, List.prod_cons, List.getElem_ofFn, Fin.eta]

/-- **Telescoping Product Formula** for `mcProdFrom g μ m`: for all `m ≤ n`, `v : Fin n → E^r`,
and `i : Fin n`:
- if `i < m`, `(mcProdFrom g μ m v) i = v i`;
- if `m ≤ i`, `(mcProdFrom g μ m v) i = μ • v i + mcInftyEmbed g (μ • mcSumMap g v) i`. -/
theorem mcProdFrom_apply {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (v : Fin n → Fin r → E) :
    ∀ k : ℕ, k ≤ n →
      (∀ i : Fin n, i.1 < n - k → mcProdFrom g μ (n - k) v i = v i) ∧
      (∀ i : Fin n, n - k ≤ i.1 →
        mcProdFrom g μ (n - k) v i =
          (μ : E) • v i + mcInftyEmbed g ((μ : E) • mcSumMap g v) i)
  | 0, _ => by
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ absurd i.2 (by omega)⟩
    simp [mcProdFrom_of_ge g μ le_rfl]
  | k + 1, hk => by
    have ih := mcProdFrom_apply g μ v k (by omega)
    let m : Fin n := ⟨n - (k + 1), by omega⟩
    have hm_succ : m.1 + 1 = n - k := by simp only [m]; omega
    let w := mcProdFrom g μ (n - k) v
    have hstep : mcProdFrom g μ (n - (k + 1)) v = mcConvEnd g μ m w := by
      change mcProdFrom g μ m.1 v = mcConvEnd g μ m (mcProdFrom g μ (n - k) v)
      rw [mcProdFrom_eq_mul_succ g μ m, mul_apply_eq_comp, hm_succ]
    rw [hstep]
    constructor
    · intro i hi
      have hne : i ≠ m := fun h ↦ by simp only [m, Fin.ext_iff] at h; omega
      have hlt : i.1 < n - k := by omega
      simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, hne, ↓reduceIte]
      exact ih.1 i hlt
    · intro i hi
      by_cases him : i = m
      · subst him
        simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
        have hwm : w m = v m := ih.1 m (by simp only [m]; omega)
        have hw_lt : ∀ j ∈ univ.filter (· < m), w j = v j := fun j hj ↦ by
          have hjm : j < m := (mem_filter.mp hj).2
          exact ih.1 j (by change j.1 < m.1 at hjm; simp only [m] at hjm; omega)
        have hw_gt : ∀ j ∈ univ.filter (m < ·),
            w j = (μ : E) • v j + mcInftyEmbed g ((μ : E) • mcSumMap g v) j := fun j hj ↦ by
          have hmj : m < j := (mem_filter.mp hj).2
          exact ih.2 j (by change m.1 < j.1 at hmj; simp only [m] at hmj; omega)
        have hs_lt :
            ∑ j ∈ univ.filter (· < m),
              (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (w j) - w j) =
            ∑ j ∈ univ.filter (· < m),
              (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hw_lt j hj]
        have hs_gt :
            ∑ j ∈ univ.filter (m < ·),
              ((g j : Matrix (Fin r) (Fin r) E).mulVec (w j) - w j) =
            (∑ j ∈ univ.filter (m < ·),
              (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
            (mcInftyEmbed g ((μ : E) • mcSumMap g v) m - (μ : E) • mcSumMap g v) := by
          have hsplit :
              ∑ j ∈ univ.filter (m < ·),
                ((g j : Matrix (Fin r) (Fin r) E).mulVec (w j) - w j) =
              (∑ j ∈ univ.filter (m < ·),
                (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
              (∑ j ∈ univ.filter (m < ·),
                ((g j : Matrix (Fin r) (Fin r) E).mulVec
                    (mcInftyEmbed g ((μ : E) • mcSumMap g v) j) -
                  mcInftyEmbed g ((μ : E) • mcSumMap g v) j)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hw_gt j hj, Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
            abel
          rw [hsplit]
          congr 1
          have hfilt : univ.filter (m < ·) =
              (univ : Finset (Fin n)).filter (fun j : Fin n ↦ m.1 + 1 ≤ j.1 ∧ j.1 < n) := by
            ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; have := j.2; omega
          rw [hfilt]
          have htel := sum_dropProd_sub_Ico g ((μ : E) • mcSumMap g v)
            (a := m.1 + 1) (b := n) (by omega) le_rfl
          rw [dropProd_of_ge g le_rfl] at htel
          simpa [mcInftyEmbed, Matrix.mulVec_smul, Matrix.mulVec_mulVec] using htel
        rw [hwm, hs_lt, hs_gt]
        have hsum_all :
            (μ : E) • ((g m : Matrix (Fin r) (Fin r) E).mulVec (v m) - v m) +
              (∑ j ∈ univ.filter (· < m),
                (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
              (∑ j ∈ univ.filter (m < ·),
                (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) =
            (μ : E) • mcSumMap g v := by
          rw [mcSumMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
          have hpart : (univ : Finset (Fin n)) =
              insert m (univ.filter (· < m) ∪ univ.filter (m < ·)) := by
            ext j
            simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
            rcases lt_trichotomy j m with h | rfl | h <;> tauto
          have hnotmem : m ∉ univ.filter (· < m) ∪ univ.filter (m < ·) := by simp
          have hdisj : Disjoint (univ.filter (· < m)) (univ.filter (m < ·)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [mem_filter, mem_univ, true_and] at h1 h2
            exact lt_asymm h1 h2
          conv_rhs => rw [hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
          abel
        have hstep_m :
            (μ : E) • (g m : Matrix (Fin r) (Fin r) E).mulVec (v m) =
            (μ : E) • v m + (μ : E) • ((g m : Matrix (Fin r) (Fin r) E).mulVec (v m) - v m) := by
          rw [smul_sub]; abel
        rw [hstep_m]
        calc
          ((μ : E) • v m + (μ : E) • ((g m : Matrix (Fin r) (Fin r) E).mulVec (v m) - v m)) +
              (∑ j ∈ univ.filter (· < m),
                (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
              ((∑ j ∈ univ.filter (m < ·),
                (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
                (mcInftyEmbed g ((μ : E) • mcSumMap g v) m - (μ : E) • mcSumMap g v))
            = (μ : E) • v m +
                ((μ : E) • ((g m : Matrix (Fin r) (Fin r) E).mulVec (v m) - v m) +
                  (∑ j ∈ univ.filter (· < m),
                    (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j)) +
                  (∑ j ∈ univ.filter (m < ·),
                    (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j))) +
                (mcInftyEmbed g ((μ : E) • mcSumMap g v) m - (μ : E) • mcSumMap g v) := by abel
          _ = (μ : E) • v m + (μ : E) • mcSumMap g v +
                (mcInftyEmbed g ((μ : E) • mcSumMap g v) m - (μ : E) • mcSumMap g v) := by
              rw [hsum_all]
          _ = (μ : E) • v m + mcInftyEmbed g ((μ : E) • mcSumMap g v) m := by abel
      · have hgt : n - k ≤ i.1 := by
          have hne : i.1 ≠ n - (k + 1) := fun h ↦ him (Fin.ext h)
          omega
        simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, him, ↓reduceIte]
        exact ih.2 i hgt

/-- Global product formula: `(List.ofFn (mcConvEnd g μ)).prod v - μ • v = ι_∞ (μ • S(v))`. -/
theorem mcProdEnd_sub_smul {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (v : Fin n → Fin r → E) :
    (List.ofFn (mcConvEnd g μ)).prod v - (μ : E) • v =
      mcInftyEmbed g ((μ : E) • mcSumMap g v) := by
  have h := (mcProdFrom_apply g μ v n le_rfl).2
  simp only [Nat.sub_self, mcProdFrom, List.drop_zero] at h
  ext i p
  have hi := h i (Nat.zero_le _)
  simp only [Pi.sub_apply, Pi.smul_apply, hi, Pi.add_apply, add_sub_cancel_left]

/-- Action of the product `G_0 ⋯ G_{n-1}` on `mcInftyEmbed g u`:
`(List.ofFn (mcConvEnd g μ)).prod (ι_∞ u) = ι_∞ (μ • P_g *ᵥ u)`. -/
theorem mcProdEnd_mcInftyEmbed {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (μ : Eˣ) (u : Fin r → E) :
    (List.ofFn (mcConvEnd g μ)).prod (mcInftyEmbed g u) =
      mcInftyEmbed g ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).mulVec u) := by
  have h := mcProdEnd_sub_smul g μ (mcInftyEmbed g u)
  rw [mcSumMap_mcInftyEmbed, smul_sub, map_sub, map_smul, map_smul] at h
  have h1 := eq_add_of_sub_eq h
  rw [h1, map_smul]
  abel

/-- Explicit characterization of `mcInftySubspace g μ` for `μ ≠ 1` and `1 ≤ n`:
`v ∈ mcInftySubspace g μ ↔ ∃ u, μ • P_g *ᵥ u = u ∧ v = mcInftyEmbed g u`. -/
theorem mem_mcInftySubspace_iff_exists {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n)
    (v : Fin n → Fin r → E) :
    v ∈ mcInftySubspace g μ ↔
      ∃ u : Fin r → E,
        (μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).mulVec u = u ∧
        v = mcInftyEmbed g u := by
  constructor
  · intro hv
    have hfix : ∀ k : Fin n, mcConvEnd g μ k v = v := fun k ↦ by
      rw [mcInftySubspace, Submodule.mem_iInf] at hv
      simpa [sub_eq_zero] using hv k
    have hprod_fix : (List.ofFn (mcConvEnd g μ)).prod v = v := by
      have hgen : ∀ l : List (Module.End E (Fin n → Fin r → E)),
          (∀ T ∈ l, T v = v) → l.prod v = v := by
        intro l hl
        induction l with
        | nil => simp
        | cons T ts ih =>
          rw [List.prod_cons, mul_apply_eq_comp,
            ih (fun S hS ↦ hl S (List.mem_cons_of_mem _ hS)), hl T List.mem_cons_self]
      apply hgen
      intro T hT
      rw [List.mem_ofFn] at hT
      obtain ⟨k, rfl⟩ := hT
      exact hfix k
    have hsub := mcProdEnd_sub_smul g μ v
    rw [hprod_fix] at hsub
    have h1μ : (1 : E) - (μ : E) ≠ 0 := sub_ne_zero.mpr fun h ↦ hμ (Units.ext h.symm)
    let u : Fin r → E := ((1 - (μ : E))⁻¹ * (μ : E)) • mcSumMap g v
    have hv_eq : v = mcInftyEmbed g u := by
      have h1 : (1 - (μ : E)) • v = mcInftyEmbed g ((μ : E) • mcSumMap g v) := by
        rw [sub_smul, one_smul]; exact hsub
      calc v = (1 - (μ : E))⁻¹ • ((1 - (μ : E)) • v) := by
            rw [smul_smul, inv_mul_cancel₀ h1μ, one_smul]
        _ = (1 - (μ : E))⁻¹ • mcInftyEmbed g ((μ : E) • mcSumMap g v) := by rw [h1]
        _ = mcInftyEmbed g u := by simp only [u, ← map_smul, smul_smul]
    refine ⟨u, ?_, hv_eq⟩
    apply mcInftyEmbed_injective g hn
    rw [← mcProdEnd_mcInftyEmbed, ← hv_eq, hprod_fix, hv_eq]
  · rintro ⟨u, hu, rfl⟩
    rw [mcInftySubspace, Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    ext i p
    by_cases hik : i = k
    · subst hik
      simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      have hfilt_lt : univ.filter (· < i) =
          (univ : Finset (Fin n)).filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 < i.1) := by
        ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Nat.zero_le]
      have hfilt_gt : univ.filter (i < ·) =
          (univ : Finset (Fin n)).filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1 ∧ j.1 < n) := by
        ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; have := j.2; omega
      have hs1 :
          ∑ j ∈ univ.filter (· < i),
            (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u j) -
              mcInftyEmbed g u j) =
          (μ : E) • ((dropProd g 0 : Matrix (Fin r) (Fin r) E).mulVec u -
            (dropProd g i.1 : Matrix (Fin r) (Fin r) E).mulVec u) := by
        rw [← Finset.smul_sum, hfilt_lt]
        congr 1
        exact sum_dropProd_sub_Ico g u (a := 0) (b := i.1) (Nat.zero_le _) (le_of_lt i.2)
      have hs2 :
          ∑ j ∈ univ.filter (i < ·),
            ((g j : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u j) -
              mcInftyEmbed g u j) =
          (dropProd g (i.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec u - u := by
        rw [hfilt_gt]
        have htel := sum_dropProd_sub_Ico g u (a := i.1 + 1) (b := n) (by omega) le_rfl
        rw [dropProd_of_ge g le_rfl] at htel
        simpa [mcInftyEmbed] using htel
      have hgk :
          (g i : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u i) =
          (dropProd g i.1 : Matrix (Fin r) (Fin r) E).mulVec u := by
        simp only [mcInftyEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec]
        have hmul : (g i : Matrix (Fin r) (Fin r) E) *
            (dropProd g (i.1 + 1) : Matrix (Fin r) (Fin r) E) =
            (dropProd g i.1 : Matrix (Fin r) (Fin r) E) := by
          have := dropProd_eq_mul_succ g i
          exact congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E)) this.symm
        rw [hmul]
      rw [hs1, hs2, hgk, dropProd_zero, smul_sub]
      have htot :
          (μ : E) • (dropProd g i.1 : Matrix (Fin r) (Fin r) E).mulVec u +
            ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).mulVec u -
              (μ : E) • (dropProd g i.1 : Matrix (Fin r) (Fin r) E).mulVec u) +
            ((dropProd g (i.1 + 1) : Matrix (Fin r) (Fin r) E).mulVec u - u) =
          mcInftyEmbed g u i := by
        rw [hu]
        simp only [mcInftyEmbed, LinearMap.coe_mk, AddHom.coe_mk]
        abel
      exact congrFun htot p
    · simp [mcConvEnd, hik]

/-- Exact dimension of `mcInftySubspace g μ` for `μ ≠ 1` and `1 ≤ n`:
$\dim_E \mathcal{L} = \dim_E \ker(\mu P_g - I)$. -/
theorem finrank_mcInftySubspace {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n) :
    Module.finrank E (mcInftySubspace g μ) =
      kerPowDim ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 := by
  let K0 := LinearMap.ker
    (((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) ^ 1)
  let e : K0 ≃ₗ[E] mcInftySubspace g μ :=
    { toFun := fun u ↦ ⟨mcInftyEmbed g u.1,
        (mem_mcInftySubspace_iff_exists g hμ hn _).mpr ⟨u.1, by
          have hu := LinearMap.mem_ker.mp u.2
          simpa [pow_one, Matrix.toLin'_apply, sub_eq_zero] using hu, rfl⟩⟩
      invFun := fun v ↦
        ⟨Classical.choose ((mem_mcInftySubspace_iff_exists g hμ hn v.1).mp v.2), by
          rw [LinearMap.mem_ker, pow_one]
          have hspec := Classical.choose_spec
            ((mem_mcInftySubspace_iff_exists g hμ hn v.1).mp v.2)
          simp [Matrix.toLin'_apply, hspec.1]⟩
      map_add' := fun _ _ ↦ by ext k p; simp [map_add]
      map_smul' := fun _ _ ↦ by ext k p; simp [map_smul]
      left_inv := fun u ↦ by
        apply Subtype.ext
        have hspec := Classical.choose_spec
          ((mem_mcInftySubspace_iff_exists g hμ hn (mcInftyEmbed g u.1)).mp
            ((mem_mcInftySubspace_iff_exists g hμ hn _).mpr ⟨u.1, by
              have hu := LinearMap.mem_ker.mp u.2
              simpa [pow_one, Matrix.toLin'_apply, sub_eq_zero] using hu, rfl⟩))
        exact mcInftyEmbed_injective g hn hspec.2.symm
      right_inv := fun v ↦ by
        apply Subtype.ext
        have hspec := Classical.choose_spec
          ((mem_mcInftySubspace_iff_exists g hμ hn v.1).mp v.2)
        exact hspec.2.symm }
  exact e.finrank_eq.symm

/-! ### 3. Irreducibility Preservation under Middle Convolution -/

/-- **Irreducibility Preservation** (Dettweiler–Reiter 2000, Theorem 2.6): if `g` is an irreducible
tuple of rank `r ≥ 1` and `μ ≠ 1`, then every subspace `W` containing `mcReducedSubspace g μ` and
invariant under all `mcConvEnd g μ k` is either `mcReducedSubspace g μ` or `⊤`. -/
theorem mcQuotient_irreducible_submodule {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (hirr : IsIrreducibleGLTuple g)
    {μ : Eˣ} (hμ : μ ≠ 1)
    (W : Submodule E (Fin n → Fin r → E))
    (hKL : mcReducedSubspace g μ ≤ W)
    (hinv : ∀ k : Fin n, ∀ v ∈ W, mcConvEnd g μ k v ∈ W) :
    W = mcReducedSubspace g μ ∨ W = ⊤ := by
  let e_s : Fin n → (Fin r → E) →ₗ[E] (Fin n → Fin r → E) :=
    fun k ↦ LinearMap.single E (fun _ : Fin n ↦ Fin r → E) k
  let Uk : Fin n → Submodule E (Fin r → E) := fun k ↦ W.comap (e_s k)
  let U : Submodule E (Fin r → E) :=
    ⨆ k : Fin n, (Uk k).map ((g k : Matrix (Fin r) (Fin r) E).toLin' - LinearMap.id)
  have hsingle_diff_ne : ∀ (k j : Fin n) (u : Fin r → E), j ≠ k →
      mcConvEnd g μ j (e_s k u) - e_s k u =
        e_s j ((if k < j then (μ : E) else 1) •
          ((g k : Matrix (Fin r) (Fin r) E).mulVec u - u)) := by
    intro k j u hjk
    ext i p
    by_cases hij : i = j
    · subst hij
      simp only [Pi.sub_apply, mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, e_s,
        LinearMap.single_apply, Pi.single_eq_of_ne hjk, Matrix.mulVec_zero, smul_zero, zero_add,
        Pi.single_eq_same]
      split_ifs with hkj
      · have h1 :
            ∑ x ∈ univ.filter (· < i),
              (μ : E) • ((g x : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k u : Fin n → Fin r → E) x) -
                (Pi.single k u : Fin n → Fin r → E) x) =
            (μ : E) • ((g k : Matrix (Fin r) (Fin r) E).mulVec u - u) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
          · intro hk; exact absurd (mem_filter.mpr ⟨mem_univ k, hkj⟩) hk
        have h2 :
            ∑ x ∈ univ.filter (i < ·),
              ((g x : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k u : Fin n → Fin r → E) x) -
                (Pi.single k u : Fin n → Fin r → E) x) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxk : x ≠ k := ne_of_gt (lt_trans hkj (mem_filter.mp hx).2)
          simp [Pi.single_eq_of_ne hxk]
        rw [h1, h2, add_zero]
        simp
      · have hik : i < k := lt_of_le_of_ne (not_lt.mp hkj) hjk
        have h1 :
            ∑ x ∈ univ.filter (· < i),
              (μ : E) • ((g x : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k u : Fin n → Fin r → E) x) -
                (Pi.single k u : Fin n → Fin r → E) x) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxk : x ≠ k := ne_of_lt (lt_trans (mem_filter.mp hx).2 hik)
          simp [Pi.single_eq_of_ne hxk]
        have h2 :
            ∑ x ∈ univ.filter (i < ·),
              ((g x : Matrix (Fin r) (Fin r) E).mulVec
                ((Pi.single k u : Fin n → Fin r → E) x) -
                (Pi.single k u : Fin n → Fin r → E) x) =
            (g k : Matrix (Fin r) (Fin r) E).mulVec u - u := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
          · intro hk; exact absurd (mem_filter.mpr ⟨mem_univ k, hik⟩) hk
        rw [h1, h2, zero_add, one_smul]
        simp
    · simp [mcConvEnd, e_s, hij]
  have hsingle_self : ∀ (k : Fin n) (u : Fin r → E),
      mcConvEnd g μ k (e_s k u) = e_s k ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).mulVec u) := by
    intro k u
    ext i p
    by_cases hik : i = k
    · subst hik
      simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, e_s,
        LinearMap.single_apply, Pi.single_eq_same]
      have h1 :
          ∑ x ∈ univ.filter (· < i),
            (μ : E) • ((g x : Matrix (Fin r) (Fin r) E).mulVec
              ((Pi.single i u : Fin n → Fin r → E) x) -
              (Pi.single i u : Fin n → Fin r → E) x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxi : x ≠ i := ne_of_lt (mem_filter.mp hx).2
        simp [Pi.single_eq_of_ne hxi]
      have h2 :
          ∑ x ∈ univ.filter (i < ·),
            ((g x : Matrix (Fin r) (Fin r) E).mulVec
              ((Pi.single i u : Fin n → Fin r → E) x) -
              (Pi.single i u : Fin n → Fin r → E) x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxi : x ≠ i := ne_of_gt (mem_filter.mp hx).2
        simp [Pi.single_eq_of_ne hxi]
      rw [h1, h2, add_zero, add_zero]
    · simp [mcConvEnd, e_s, hik]
  have hU_le : ∀ j : Fin n, U ≤ Uk j := by
    intro j
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hjk : j = k
    · subst hjk
      have h1 : e_s j ((μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec u) ∈ W := by
        rw [← hsingle_self j u]; exact hinv j _ hu
      have h2 : (μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec u ∈ Uk j := h1
      have h3 : (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec u - u) ∈ Uk j := by
        have : (μ : E) • ((g j : Matrix (Fin r) (Fin r) E).mulVec u - u) =
            (μ : E) • (g j : Matrix (Fin r) (Fin r) E).mulVec u - (μ : E) • u := smul_sub _ _ _
        rw [this]
        exact Submodule.sub_mem _ h2 (Submodule.smul_mem _ _ hu)
      have h4 := Submodule.smul_mem (Uk j) ((μ⁻¹ : Eˣ) : E) h3
      simpa [smul_smul, Units.inv_mul, Matrix.toLin'_apply] using h4
    · have h1 : mcConvEnd g μ j (e_s k u) - e_s k u ∈ W :=
        Submodule.sub_mem _ (hinv j _ hu) hu
      rw [hsingle_diff_ne k j u hjk] at h1
      have h2 : (if k < j then (μ : E) else 1) •
          ((g k : Matrix (Fin r) (Fin r) E).mulVec u - u) ∈ Uk j := h1
      split_ifs at h2 with hkj
      · have h3 := Submodule.smul_mem (Uk j) ((μ⁻¹ : Eˣ) : E) h2
        simpa [smul_smul, Units.inv_mul, Matrix.toLin'_apply] using h3
      · simpa [one_smul, Matrix.toLin'_apply] using h2
  have hU_inv : ∀ j : Fin n, ∀ u ∈ U, (g j : Matrix (Fin r) (Fin r) E).mulVec u ∈ U := by
    intro j u hu
    have huj : u ∈ Uk j := hU_le j hu
    have hdiff : (g j : Matrix (Fin r) (Fin r) E).mulVec u - u ∈ U :=
      Submodule.mem_iSup_of_mem j ⟨u, huj, by simp [Matrix.toLin'_apply]⟩
    have hadd : (g j : Matrix (Fin r) (Fin r) E).mulVec u =
        u + ((g j : Matrix (Fin r) (Fin r) E).mulVec u - u) := by abel
    rw [hadd]
    exact Submodule.add_mem _ hu hdiff
  rcases hirr.2 U hU_inv with hbot | htop
  · left
    apply le_antisymm _ hKL
    intro v hv
    have hμ1 : (μ : E) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hμ (Units.ext h)
    let y : Fin n → Fin r → E := fun k ↦ ((μ : E) - 1)⁻¹ • ((mcConvEnd g μ k v - v) k)
    have hsingle_diff : ∀ k : Fin n,
        mcConvEnd g μ k v - v = e_s k ((mcConvEnd g μ k v - v) k) := by
      intro k; ext i p
      by_cases hik : i = k
      · subst hik; simp [e_s]
      · simp [mcConvEnd, e_s, hik]
    have hyK : y ∈ mcKernelSubspace g := by
      intro k
      have hkW : e_s k ((mcConvEnd g μ k v - v) k) ∈ W := by
        rw [← hsingle_diff k]; exact Submodule.sub_mem _ (hinv k v hv) hv
      have hyUk : y k ∈ Uk k := Submodule.smul_mem (Uk k) ((μ : E) - 1)⁻¹ hkW
      have hmemU : (g k : Matrix (Fin r) (Fin r) E).mulVec (y k) - y k ∈ U :=
        Submodule.mem_iSup_of_mem k ⟨y k, hyUk, by simp [Matrix.toLin'_apply]⟩
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmemU
      exact hmemU
    have hvyL : v - y ∈ mcInftySubspace g μ := by
      rw [mcInftySubspace, Submodule.mem_iInf]
      intro k
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
      have hGy : mcConvEnd g μ k y - y = mcConvEnd g μ k v - v := by
        rw [hsingle_diff k]
        ext i p
        by_cases hik : i = k
        · subst hik
          have hsub : ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec (y j) - y j = 0 :=
            fun j ↦ sub_eq_zero.mpr (hyK j)
          have hGyi : mcConvEnd g μ i y i = (μ : E) • y i := by
            simp only [mcConvEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
              hyK i, hsub, smul_zero, sum_const_zero, add_zero]
          rw [Pi.sub_apply, Pi.sub_apply, hGyi]
          simp only [e_s, LinearMap.single_apply, Pi.single_eq_same,
            y, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          have hmul : (μ : E) * (((μ : E) - 1)⁻¹ * (mcConvEnd g μ i v i p - v i p)) -
              ((μ : E) - 1)⁻¹ * (mcConvEnd g μ i v i p - v i p) =
              ((μ : E) - 1) * ((μ : E) - 1)⁻¹ * (mcConvEnd g μ i v i p - v i p) := by ring
          rw [hmul, mul_inv_cancel₀ hμ1, one_mul]
        · simp [mcConvEnd, e_s, hik]
      have : mcConvEnd g μ k v - mcConvEnd g μ k y - (v - y) =
          (mcConvEnd g μ k v - v) - (mcConvEnd g μ k y - y) := by abel
      rw [this, hGy, sub_self]
    have hv_eq : v = y + (v - y) := by abel
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hyK) (Submodule.mem_sup_right hvyL)
  · right
    rw [eq_top_iff]
    intro v _
    have hv_sum : v = ∑ k : Fin n, e_s k (v k) := by
      ext i p
      simp only [Finset.sum_apply, e_s, LinearMap.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
      · intro h; exact absurd (mem_univ _) h
    rw [hv_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hk : v k ∈ Uk k := hU_le k (htop.symm ▸ Submodule.mem_top)
    exact hk

end PaperLib.AlgebraicGeometry.PerverseSheaves
