module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticOseledets

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Symplectic Transvections and Zariski Density in `Sp(2g, ℝ)`

Under standard Lean axioms, symplectic linear algebra and elementary Zariski-closure theory for
the real symplectic
group `Sp(2g, ℝ)` supporting `Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum`.

## Main declarations

- `Dynamics.stdSympMat`, `Dynamics.stdSympForm`, `Dynamics.IsSympMat`: canonical `2g × 2g`
  symplectic matrix, bilinear form, and symplectic matrix predicate on `Fin (2 * g) → ℝ`.
- `Dynamics.sympTransvection`, `Dynamics.stdTransvectionMat`: symplectic transvections.
- `Dynamics.sympTransvection_generates_sp`: Dieudonné–Artin theorem that every symplectic
  automorphism is a finite product of symplectic transvections.
- `Dynamics.sp_generated_of_connected_transvections`: any subgroup of `Sp(V, Ω)` containing
  all `1`-parameter transvection subgroups along a spanning set with connected non-orthogonality
  graph equals all of `Sp(V, Ω)`.
- `Dynamics.IsZariskiDenseInSp`, `Dynamics.isZariskiDenseInSp_of_transvections`,
  `Dynamics.sp_zariski_irreducible`, `Dynamics.isZariskiDenseInSp_of_subsemigroup`:
  Zariski density, irreducibility of `Sp(2g, ℝ)`, and Hilbert-basis semigroup-to-group closure.
-/

@[expose] public section

open Filter Function Matrix Set
open scoped BigOperators

namespace Dynamics

/-! ### 1. Standard symplectic structure on `Fin (2 * g) → ℝ` -/

section StandardSymplectic

/-- Sign `±1` on `Fin (2 * g)`: `+1` on the first `g` coordinates and `-1` on the last `g`. -/
def stdSympSign (g : ℕ) (i : Fin (2 * g)) : ℝ :=
  if i.1 < g then 1 else -1

lemma stdSympSign_def (g : ℕ) (i : Fin (2 * g)) :
    stdSympSign g i = if i.1 < g then 1 else -1 := rfl

@[simp, grind =] lemma stdSympSign_rev (g : ℕ) (i : Fin (2 * g)) :
    stdSympSign g i.rev = -stdSympSign g i := by
  simp only [stdSympSign, Fin.val_rev]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

@[simp, grind =] lemma stdSympSign_mul_self (g : ℕ) (i : Fin (2 * g)) :
    stdSympSign g i * stdSympSign g i = 1 := by
  simp only [stdSympSign]
  split_ifs <;> ring

/-- Canonical `2g × 2g` symplectic matrix `J_g` paired by `Fin.rev`. -/
def stdSympMat (g : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  Matrix.of fun i j ↦ if j = i.rev then stdSympSign g i else 0

lemma stdSympMat_def (g : ℕ) :
    stdSympMat g = Matrix.of fun i j ↦ if j = i.rev then stdSympSign g i else 0 := rfl

@[simp, grind =] lemma stdSympMat_apply (g : ℕ) (i j : Fin (2 * g)) :
    stdSympMat g i j = if j = i.rev then stdSympSign g i else 0 := rfl

@[simp, grind =] lemma stdSympMat_transpose (g : ℕ) :
    (stdSympMat g)ᵀ = -stdSympMat g := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, stdSympMat_apply]
  by_cases h : j = i.rev
  · subst h
    simp [Fin.rev_rev, stdSympSign_rev]
  · have h' : i ≠ j.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
    simp [h, h']

@[simp, grind =] lemma stdSympMat_mul_self (g : ℕ) :
    stdSympMat g * stdSympMat g = -1 := by
  ext i j
  simp only [Matrix.mul_apply, stdSympMat_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp only [↓reduceIte, Fin.rev_rev, stdSympSign_rev]
    by_cases h : i = j
    · subst h; simp [stdSympSign_mul_self]
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  · intro k _ hk
    simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] lemma stdSympMat_mulVec_apply (g : ℕ) (v : Fin (2 * g) → ℝ) (i : Fin (2 * g)) :
    (stdSympMat g *ᵥ v) i = stdSympSign g i * v i.rev := by
  simp only [Matrix.mulVec, dotProduct, stdSympMat_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Canonical nondegenerate skew-symmetric bilinear form on `Fin (2 * g) → ℝ`. -/
def stdSympForm (g : ℕ) : LinearMap.BilinForm ℝ (Fin (2 * g) → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ dotProduct u (stdSympMat g *ᵥ v))
    (fun u₁ u₂ v ↦ add_dotProduct _ _ _)
    (fun c u v ↦ by simp [smul_dotProduct])
    (fun u v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul])

lemma stdSympForm_def (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSympForm g u v = dotProduct u (stdSympMat g *ᵥ v) := rfl

@[simp, grind =] lemma stdSympForm_apply (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSympForm g u v = dotProduct u (stdSympMat g *ᵥ v) := rfl

lemma stdSympForm_skew (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    stdSympForm g u v = -stdSympForm g v u := by
  simp only [stdSympForm_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose (stdSympMat g),
    Matrix.vecMul_transpose, Matrix.transpose_transpose, stdSympMat_transpose,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma stdSympForm_self (g : ℕ) (u : Fin (2 * g) → ℝ) :
    stdSympForm g u u = 0 := by
  linarith [stdSympForm_skew g u u]

lemma stdSympForm_nondegenerate (g : ℕ) : (stdSympForm g).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · ext i
    have h := hu (Pi.single i.rev (1 : ℝ))
    simp only [stdSympForm_apply, dotProduct, stdSympMat_mulVec_apply, Pi.single_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simp only [↓reduceIte, mul_one] at h
      have hsq : u i * (stdSympSign g i * stdSympSign g i) = 0 := by
        rw [← mul_assoc, h, zero_mul]
      rwa [stdSympSign_mul_self, mul_one] at hsq
    · intro k _ hk
      have hk' : k.rev ≠ i.rev := fun heq ↦ hk (Fin.rev_injective heq)
      simp [hk']
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · ext i
    have h := hv (Pi.single i.rev (1 : ℝ))
    simp only [stdSympForm_apply, dotProduct, stdSympMat_mulVec_apply, Pi.single_apply] at h
    rw [Finset.sum_eq_single i.rev] at h
    · simp only [↓reduceIte, one_mul, Fin.rev_rev] at h
      have hsq : (stdSympSign g i.rev * stdSympSign g i.rev) * v i = 0 := by
        rw [mul_assoc, h, mul_zero]
      rwa [stdSympSign_mul_self, one_mul] at hsq
    · intro k _ hk; simp [hk]
    · intro h'; exact (h' (Finset.mem_univ _)).elim

/-- Standard compatible Hodge star `J₀ = -J_g` on `Fin (2 * g) → ℝ`, whose Hodge inner product is
the Euclidean dot product. -/
def stdHodge (g : ℕ) : Module.End ℝ (Fin (2 * g) → ℝ) :=
  (-stdSympMat g).mulVecLin

lemma stdHodge_def (g : ℕ) :
    stdHodge g = (-stdSympMat g).mulVecLin := rfl

@[simp, grind =] lemma stdHodge_apply (g : ℕ) (v : Fin (2 * g) → ℝ) :
    stdHodge g v = (-stdSympMat g) *ᵥ v := rfl

theorem isCompatibleHodge_stdHodge (g : ℕ) :
    IsCompatibleHodge (stdSympForm g) (stdHodge g) := by
  rw [isCompatibleHodge_iff]
  refine ⟨stdSympForm_skew g, fun u ↦ ?_, fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [stdHodge_apply, stdHodge_apply, Matrix.mulVec_mulVec, neg_mul_neg, stdSympMat_mul_self,
      Matrix.neg_mulVec, Matrix.one_mulVec]
  · simp only [stdSympForm_apply, stdHodge_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_neg, stdSympMat_mul_self, neg_neg, Matrix.one_mulVec,
      ← Matrix.vecMul_transpose, Matrix.transpose_neg, stdSympMat_transpose, neg_neg,
      ← Matrix.dotProduct_mulVec]
  · simp only [stdSympForm_apply, stdHodge_apply, Matrix.mulVec_mulVec, Matrix.mul_neg,
      stdSympMat_mul_self, neg_neg, Matrix.one_mulVec, dotProduct]
    have hex : ∃ i, u i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

@[simp] lemma hodgeInner_stdHodge (g : ℕ) (u v : Fin (2 * g) → ℝ) :
    hodgeInner (stdSympForm g) (stdHodge g) u v = dotProduct u v := by
  simp only [hodgeInner_def, stdSympForm_apply, stdHodge_apply, Matrix.mulVec_mulVec,
    Matrix.mul_neg, stdSympMat_mul_self, neg_neg, Matrix.one_mulVec]

/-- Predicate asserting that `A` lies in the real symplectic group `Sp(2g, ℝ)`. -/
def IsSympMat (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) : Prop :=
  Aᵀ * stdSympMat g * A = stdSympMat g

lemma isSympMat_def (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    IsSympMat g A = (Aᵀ * stdSympMat g * A = stdSympMat g) := rfl

lemma isSympMat_one (g : ℕ) : IsSympMat g 1 := by
  simp [IsSympMat]

lemma isSympMat_mul {g : ℕ} {A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) (hB : IsSympMat g B) : IsSympMat g (A * B) := by
  unfold IsSympMat at hA hB ⊢
  calc (A * B)ᵀ * stdSympMat g * (A * B)
      = Bᵀ * (Aᵀ * stdSympMat g * A) * B := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * stdSympMat g * B := by rw [hA]
    _ = stdSympMat g := hB

/-- Explicit algebraic inverse `A⁻¹ = -J_g * Aᵀ * J_g` for any symplectic matrix `A`. -/
def sympMatInv {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  -(stdSympMat g * Aᵀ * stdSympMat g)

lemma sympMatInv_def {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    sympMatInv A = -(stdSympMat g * Aᵀ * stdSympMat g) := rfl

lemma sympMatInv_mul {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : sympMatInv A * A = 1 := by
  unfold sympMatInv IsSympMat at *
  calc -(stdSympMat g * Aᵀ * stdSympMat g) * A
      = -(stdSympMat g * (Aᵀ * stdSympMat g * A)) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(stdSympMat g * stdSympMat g) := by rw [hA]
    _ = 1 := by rw [stdSympMat_mul_self, neg_neg]

lemma mul_sympMatInv {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : A * sympMatInv A = 1 :=
  mul_eq_one_comm.mp (sympMatInv_mul hA)

lemma isSympMat_inv_eq {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : A⁻¹ = sympMatInv A :=
  Matrix.inv_eq_left_inv (sympMatInv_mul hA)

lemma isSympMat_transpose {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : IsSympMat g Aᵀ := by
  unfold IsSympMat
  rw [Matrix.transpose_transpose]
  have h1 := mul_sympMatInv hA
  unfold sympMatInv at h1
  calc A * stdSympMat g * Aᵀ
      = -(A * stdSympMat g * Aᵀ) * (stdSympMat g * stdSympMat g) := by
        rw [stdSympMat_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    _ = (A * -(stdSympMat g * Aᵀ * stdSympMat g)) * stdSympMat g := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 * stdSympMat g := by rw [h1]
    _ = stdSympMat g := Matrix.one_mul _

lemma isSympMat_sympMatInv {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : IsSympMat g (sympMatInv A) := by
  have hAt : IsSympMat g Aᵀ := isSympMat_transpose hA
  unfold IsSympMat at hAt ⊢
  unfold sympMatInv
  rw [Matrix.transpose_transpose] at hAt
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, stdSympMat_transpose,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  calc stdSympMat g * (A * (stdSympMat g * (stdSympMat g * (stdSympMat g * (Aᵀ * stdSympMat g)))))
      = stdSympMat g * (A * ((stdSympMat g * stdSympMat g) *
          (stdSympMat g * (Aᵀ * stdSympMat g)))) := by
        simp only [Matrix.mul_assoc]
    _ = -(stdSympMat g * ((A * stdSympMat g * Aᵀ) * stdSympMat g)) := by
        rw [stdSympMat_mul_self]
        simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(stdSympMat g * (stdSympMat g * stdSympMat g)) := by rw [hAt]
    _ = stdSympMat g := by rw [stdSympMat_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]

lemma isSympMat_inv {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) : IsSympMat g A⁻¹ := by
  rw [isSympMat_inv_eq hA]
  exact isSympMat_sympMatInv hA

lemma isSympMat_iff_preserves_stdSympForm {g : ℕ}
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    IsSympMat g A ↔
      ∀ u v : Fin (2 * g) → ℝ, stdSympForm g (A *ᵥ u) (A *ᵥ v) = stdSympForm g u v := by
  have hrew : ∀ u v : Fin (2 * g) → ℝ,
      dotProduct (A *ᵥ u) (stdSympMat g *ᵥ (A *ᵥ v)) =
        dotProduct u ((Aᵀ * stdSympMat g * A) *ᵥ v) := fun u v ↦ by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro hA u v
    rw [isSympMat_def] at hA
    simp only [stdSympForm_apply, hrew, hA]
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [stdSympForm_apply, hrew] at hij
    simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using hij

/-- Equivalence transferring any `2g`-dimensional nondegenerate symplectic space `(V, Ω)` onto
`(Fin (2 * g) → ℝ, stdSympForm g)` via a symplectic basis. -/
theorem exists_symplectic_equiv_std {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate) {g : ℕ}
    (hdim : Module.finrank ℝ V = 2 * g) :
    ∃ e : V ≃ₗ[ℝ] (Fin (2 * g) → ℝ),
      ∀ u v : V, stdSympForm g (e u) (e v) = Ω u v := by
  obtain ⟨b, horth, hpair⟩ := exists_symplecticBasis hskew hnd hdim
  refine ⟨b.equivFun, fun u v ↦ ?_⟩
  have hu : u = ∑ i : Fin (2 * g), b.equivFun u i • b i := (b.sum_equivFun u).symm
  have hv : v = ∑ j : Fin (2 * g), b.equivFun v j • b j := (b.sum_equivFun v).symm
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    stdSympForm_apply, dotProduct, stdSympMat_mulVec_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i.rev]
  · have hbij : Ω (b i) (b i.rev) = stdSympSign g i := by
      unfold stdSympSign
      split_ifs with hi
      · exact hpair ⟨i.1, hi⟩
      · have hri : i.rev.1 < g := by simp only [Fin.val_rev]; omega
        have hp := hpair ⟨i.rev.1, hri⟩
        have h1 : (⟨i.rev.1, by omega⟩ : Fin (2 * g)) = i.rev := Fin.ext rfl
        rw [h1, Fin.rev_rev] at hp
        rw [hskew (b i) (b i.rev), hp]
    rw [hbij]; ring
  · intro j _ hj
    rw [horth i j hj, mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end StandardSymplectic

/-! ### 2. Symplectic transvections and Dieudonné–Artin generation -/

section Transvections

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Symplectic transvection `T_{t, v}(u) = u + t * Ω(v, u) • v`. -/
def sympTransvection (Ω : LinearMap.BilinForm ℝ V) (t : ℝ) (v : V) : Module.End ℝ V where
  toFun u := u + (t * Ω v u) • v
  map_add' u₁ u₂ := by simp only [map_add, mul_add, add_smul]; abel
  map_smul' c u := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; congr 2; ring

lemma sympTransvection_def (Ω : LinearMap.BilinForm ℝ V) (t : ℝ) (v u : V) :
    sympTransvection Ω t v u = u + (t * Ω v u) • v := rfl

@[simp, grind =] lemma sympTransvection_apply (Ω : LinearMap.BilinForm ℝ V) (t : ℝ) (v u : V) :
    sympTransvection Ω t v u = u + (t * Ω v u) • v := rfl

@[simp] lemma sympTransvection_zero_scalar (Ω : LinearMap.BilinForm ℝ V) (v : V) :
    sympTransvection Ω 0 v = LinearMap.id := by ext u; simp

@[simp] lemma sympTransvection_zero_vec (Ω : LinearMap.BilinForm ℝ V) (t : ℝ) :
    sympTransvection Ω t 0 = LinearMap.id := by ext u; simp

lemma sympTransvection_smul_vec (Ω : LinearMap.BilinForm ℝ V) (t c : ℝ) (v : V) :
    sympTransvection Ω t (c • v) = sympTransvection Ω (t * c ^ 2) v := by
  ext u
  simp only [sympTransvection_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
  congr 2; ring

lemma sympTransvection_comp_same {Ω : LinearMap.BilinForm ℝ V} (hskew : ∀ u v, Ω u v = -Ω v u)
    (s t : ℝ) (v : V) :
    (sympTransvection Ω s v).comp (sympTransvection Ω t v) = sympTransvection Ω (s + t) v := by
  have hself : Ω v v = 0 := by linarith [hskew v v]
  ext u
  simp only [LinearMap.comp_apply, sympTransvection_apply]
  have hΩ : Ω v (u + (t * Ω v u) • v) = Ω v u := by
    rw [map_add, map_smul, smul_eq_mul, hself, mul_zero, add_zero]
  rw [hΩ, add_assoc, ← add_smul]
  congr 2; ring

lemma sympTransvection_preserves {Ω : LinearMap.BilinForm ℝ V} (hskew : ∀ u v, Ω u v = -Ω v u)
    (t : ℝ) (v u₁ u₂ : V) :
    Ω (sympTransvection Ω t v u₁) (sympTransvection Ω t v u₂) = Ω u₁ u₂ := by
  have hself : Ω v v = 0 := by linarith [hskew v v]
  simp only [sympTransvection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hself, mul_zero, add_zero, hskew u₁ v]
  ring

lemma sympTransvection_conj {Ω : LinearMap.BilinForm ℝ V} (g : V ≃ₗ[ℝ] V)
    (hg : ∀ u₁ u₂, Ω (g u₁) (g u₂) = Ω u₁ u₂) (t : ℝ) (v : V) :
    g.toLinearMap.comp ((sympTransvection Ω t v).comp g.symm.toLinearMap) =
      sympTransvection Ω t (g v) := by
  ext u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sympTransvection_apply, map_add,
    map_smul, LinearEquiv.apply_symm_apply]
  have hΩ : Ω v (g.symm u) = Ω (g v) u := by rw [← hg v (g.symm u), g.apply_symm_apply]
  rw [hΩ]

/-- Symplectic transvection matrix on `Fin (2 * g) → ℝ`. -/
def stdTransvectionMat (g : ℕ) (t : ℝ) (v : Fin (2 * g) → ℝ) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  1 + Matrix.of fun i j ↦ t * v i * (-(stdSympMat g *ᵥ v) j)

lemma stdTransvectionMat_def (g : ℕ) (t : ℝ) (v : Fin (2 * g) → ℝ) :
    stdTransvectionMat g t v =
      1 + Matrix.of fun i j ↦ t * v i * (-(stdSympMat g *ᵥ v) j) := rfl

lemma stdTransvectionMat_mulVec (g : ℕ) (t : ℝ) (v u : Fin (2 * g) → ℝ) :
    stdTransvectionMat g t v *ᵥ u = sympTransvection (stdSympForm g) t v u := by
  rw [stdTransvectionMat, Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [sympTransvection_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stdSympForm_apply]
  congr 1
  have hskew : dotProduct v (stdSympMat g *ᵥ u) = -dotProduct (stdSympMat g *ᵥ v) u := by
    have h := stdSympForm_skew g v u
    simp only [stdSympForm_apply] at h
    rw [h, dotProduct_comm]
  rw [hskew]
  change ∑ j, (t * v i * -(stdSympMat g *ᵥ v) j) * u j =
    t * -(∑ j, (stdSympMat g *ᵥ v) j * u j) * v i
  simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp] lemma stdTransvectionMat_zero (g : ℕ) (v : Fin (2 * g) → ℝ) :
    stdTransvectionMat g 0 v = 1 := by
  ext i j; simp [stdTransvectionMat]

lemma isSympMat_stdTransvectionMat (g : ℕ) (t : ℝ) (v : Fin (2 * g) → ℝ) :
    IsSympMat g (stdTransvectionMat g t v) := by
  rw [isSympMat_iff_preserves_stdSympForm]
  intro u₁ u₂
  rw [stdTransvectionMat_mulVec, stdTransvectionMat_mulVec]
  exact sympTransvection_preserves (stdSympForm_skew g) t v u₁ u₂

lemma stdTransvectionMat_mul_same (g : ℕ) (s t : ℝ) (v : Fin (2 * g) → ℝ) :
    stdTransvectionMat g s v * stdTransvectionMat g t v = stdTransvectionMat g (s + t) v := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, stdTransvectionMat_mulVec, stdTransvectionMat_mulVec,
    stdTransvectionMat_mulVec]
  exact congrFun (congrArg DFunLike.coe
    (sympTransvection_comp_same (stdSympForm_skew g) s t v)) (Pi.single j 1)

/-- Product of a list of symplectic transvections on `(V, Ω)`. -/
def transvectionProd (Ω : LinearMap.BilinForm ℝ V) : List (ℝ × V) → Module.End ℝ V
  | [] => LinearMap.id
  | p :: ps => (sympTransvection Ω p.1 p.2).comp (transvectionProd Ω ps)

lemma transvectionProd_nil (Ω : LinearMap.BilinForm ℝ V) :
    transvectionProd Ω [] = LinearMap.id := rfl

lemma transvectionProd_cons (Ω : LinearMap.BilinForm ℝ V) (p : ℝ × V) (ps : List (ℝ × V)) :
    transvectionProd Ω (p :: ps) = (sympTransvection Ω p.1 p.2).comp (transvectionProd Ω ps) := rfl

lemma transvectionProd_append (Ω : LinearMap.BilinForm ℝ V) (ps qs : List (ℝ × V)) :
    transvectionProd Ω (ps ++ qs) = (transvectionProd Ω ps).comp (transvectionProd Ω qs) := by
  induction ps with
  | nil => simp [transvectionProd]
  | cons p ps ih =>
    simp only [List.cons_append, transvectionProd, ih, LinearMap.comp_assoc]

/-- Two nonzero vectors in a nondegenerate symplectic space can be mapped to one another by at most
two symplectic transvections. -/
private lemma exists_transvectionProd_map_vec {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate) {x y : V}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ ps : List (ℝ × V), transvectionProd Ω ps x = y := by
  have hself : ∀ u : V, Ω u u = 0 := fun u ↦ by linarith [hskew u u]
  by_cases hxy : x = y
  · exact ⟨[], by simp [transvectionProd, hxy]⟩
  by_cases hΩ : Ω y x ≠ 0
  · refine ⟨[(1 / Ω y x, y - x)], ?_⟩
    simp only [transvectionProd, LinearMap.comp_apply, LinearMap.id_apply,
      sympTransvection_apply, map_sub, LinearMap.sub_apply, hself x, sub_zero]
    rw [one_div_mul_cancel hΩ, one_smul]
    abel
  · push Not at hΩ
    have hex1 : ∃ u₁ : V, Ω u₁ x ≠ 0 := by
      by_contra h; push Not at h; exact hx (hnd.2 x h)
    have hex2 : ∃ u₂ : V, Ω u₂ y ≠ 0 := by
      by_contra h; push Not at h; exact hy (hnd.2 y h)
    obtain ⟨u₁, hu₁⟩ := hex1
    obtain ⟨u₂, hu₂⟩ := hex2
    have hexz : ∃ z : V, Ω z x ≠ 0 ∧ Ω z y ≠ 0 := by
      by_cases h1 : Ω u₁ y ≠ 0
      · exact ⟨u₁, hu₁, h1⟩
      by_cases h2 : Ω u₂ x ≠ 0
      · exact ⟨u₂, h2, hu₂⟩
      push Not at h1 h2
      exact ⟨u₁ + u₂, by simp [map_add, LinearMap.add_apply, h2, hu₁],
        by simp [map_add, LinearMap.add_apply, h1, hu₂]⟩
    obtain ⟨z, hzx, hzy⟩ := hexz
    have hzxy : Ω y z ≠ 0 := fun h0 ↦ hzy (by rw [hskew z y, h0, neg_zero])
    refine ⟨[(1 / Ω y z, y - z), (1 / Ω z x, z - x)], ?_⟩
    simp only [transvectionProd, LinearMap.comp_apply, LinearMap.id_apply,
      sympTransvection_apply, map_sub, LinearMap.sub_apply, hself x, sub_zero]
    rw [one_div_mul_cancel hzx, one_smul]
    have hzx_add : x + (z - x) = z := by abel
    rw [hzx_add, hself z, sub_zero, one_div_mul_cancel hzxy, one_smul]
    abel

/-- **Dieudonné–Artin Theorem**: every symplectic endomorphism of a finite-dimensional
nondegenerate symplectic space `(V, Ω)` is a finite product of symplectic transvections. -/
theorem sympTransvection_generates_sp [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate)
    {g : ℕ} (hdim : Module.finrank ℝ V = 2 * g)
    {T : Module.End ℝ V} (hT : ∀ u v, Ω (T u) (T v) = Ω u v) :
    ∃ ps : List (ℝ × V), transvectionProd Ω ps = T := by
  induction g generalizing V with
  | zero =>
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    exact ⟨[], LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  | succ g ih =>
    have hself : ∀ u : V, Ω u u = 0 := fun u ↦ by linarith [hskew u u]
    obtain ⟨b, _, hpair⟩ := exists_symplecticBasis hskew hnd hdim
    let e : V := b ⟨0, by omega⟩
    let f : V := b (⟨0, by omega⟩ : Fin (2 * (g + 1))).rev
    have hef : Ω e f = 1 := hpair ⟨0, by omega⟩
    have hfe : Ω f e = -1 := by rw [hskew f e, hef]
    have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, map_zero, LinearMap.zero_apply] at hef; norm_num at hef
    have hTe0 : T e ≠ 0 := fun h0 ↦ by
      have h1 := hT e f; rw [h0, map_zero, LinearMap.zero_apply] at h1; linarith
    obtain ⟨ps₁, hps₁⟩ := exists_transvectionProd_map_vec hskew hnd hTe0 he0
    have hps₁_symp : ∀ u v, Ω (transvectionProd Ω ps₁ u) (transvectionProd Ω ps₁ v) = Ω u v := by
      clear hps₁
      induction ps₁ with
      | nil => intro _ _; rfl
      | cons p ps ihp =>
        intro u v; simp only [transvectionProd_cons, LinearMap.comp_apply]
        rw [sympTransvection_preserves hskew, ihp]
    let T₁ : Module.End ℝ V := (transvectionProd Ω ps₁).comp T
    have hT₁_symp : ∀ u v, Ω (T₁ u) (T₁ v) = Ω u v := fun u v ↦ by
      simp only [T₁, LinearMap.comp_apply, hps₁_symp, hT]
    have hT₁e : T₁ e = e := hps₁
    let f' : V := T₁ f
    have hef' : Ω e f' = 1 := by rw [← hT₁e]; exact (hT₁_symp e f).trans hef
    let c : ℝ := Ω f' f
    let u : V := f' - f - c • e
    have hue : Ω u e = 0 := by
      simp only [u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hself e, hskew f' e, hef', hfe]; ring
    have huf : Ω u f = 0 := by
      simp only [u, c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hself f, hef]; ring
    have huf' : Ω u f' = 0 := by
      have hf'eq : f' = f + c • e + u := by simp only [u]; abel
      conv_lhs => rw [hf'eq]
      simp only [map_add, map_smul, smul_eq_mul, hself u, huf, hue]; ring
    let q₁ : ℝ × V := (-1, e + u)
    let q₂ : ℝ × V := (1 - c, e)
    let T₂ : Module.End ℝ V :=
      (sympTransvection Ω q₂.1 q₂.2).comp ((sympTransvection Ω q₁.1 q₁.2).comp T₁)
    have hT₂_symp : ∀ x y, Ω (T₂ x) (T₂ y) = Ω x y := fun x y ↦ by
      simp only [T₂, LinearMap.comp_apply]
      rw [sympTransvection_preserves hskew, sympTransvection_preserves hskew, hT₁_symp]
    have hT₂e : T₂ e = e := by
      simp only [T₂, q₁, q₂, LinearMap.comp_apply, hT₁e, sympTransvection_apply, map_add,
        LinearMap.add_apply, hself e, hue, add_zero, mul_zero, zero_smul]
    have hT₂f : T₂ f = f := by
      have h1 : Ω (e + u) f' = 1 := by
        simp only [map_add, LinearMap.add_apply, hef', huf', add_zero]
      have hmid : sympTransvection Ω q₁.1 q₁.2 f' = f + (c - 1) • e := by
        simp only [q₁, sympTransvection_apply, h1, mul_one, neg_one_smul, u]; module
      have h2 : Ω e (f + (c - 1) • e) = 1 := by
        simp only [map_add, map_smul, smul_eq_mul, hef, hself e, mul_zero, add_zero]
      simp only [T₂, LinearMap.comp_apply]
      change sympTransvection Ω q₂.1 q₂.2 (sympTransvection Ω q₁.1 q₁.2 f') = f
      rw [hmid]; simp only [q₂, sympTransvection_apply, h2, mul_one]; module
    let W : Submodule ℝ V := LinearMap.ker (Ω e) ⊓ LinearMap.ker (Ω f)
    have hW_mem : ∀ w : V, w ∈ W ↔ Ω e w = 0 ∧ Ω f w = 0 := fun _ ↦ Iff.rfl
    have hprojW : ∀ v : V, v + Ω f v • e - Ω e v • f ∈ W := fun v ↦ by
      rw [hW_mem]; exact ⟨by simp [hself e, hef], by simp [hself f, hfe]⟩
    have hT₂W : ∀ w ∈ W, T₂ w ∈ W := fun w hw ↦ by
      rw [hW_mem] at hw ⊢
      exact ⟨by rw [← hT₂e, hT₂_symp, hw.1], by rw [← hT₂f, hT₂_symp, hw.2]⟩
    have hW_skew : ∀ x y : W, Ω.restrict W x y = -Ω.restrict W y x := fun x y ↦ hskew x.1 y.1
    have hW_nd : (Ω.restrict W).Nondegenerate := by
      refine ⟨fun x hx ↦ Subtype.ext (hnd.1 x.1 fun v ↦ ?_),
        fun y hy ↦ Subtype.ext (hnd.2 y.1 fun v ↦ ?_)⟩
      · have hx1 : Ω x.1 e = 0 := by rw [hskew x.1 e, ((hW_mem x.1).mp x.2).1, neg_zero]
        have hx2 : Ω x.1 f = 0 := by rw [hskew x.1 f, ((hW_mem x.1).mp x.2).2, neg_zero]
        have h0 : Ω x.1 (v + Ω f v • e - Ω e v • f) = 0 := hx ⟨_, hprojW v⟩
        simpa only [map_sub, map_add, map_smul, smul_eq_mul, hx1, hx2, mul_zero,
          add_zero, sub_zero] using h0
      · have hy1 : Ω e y.1 = 0 := ((hW_mem y.1).mp y.2).1
        have hy2 : Ω f y.1 = 0 := ((hW_mem y.1).mp y.2).2
        have h0 : Ω (v + Ω f v • e - Ω e v • f) y.1 = 0 := hy ⟨_, hprojW v⟩
        simpa only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, hy1, hy2, mul_zero, add_zero, sub_zero] using h0
    have hW_dim : Module.finrank ℝ W = 2 * g := by
      let P : Submodule ℝ V := Submodule.span ℝ ({e, f} : Set V)
      have hdisj : Disjoint W P := by
        rw [Submodule.disjoint_def]
        intro x hxW hxP
        rcases Submodule.mem_span_pair.mp hxP with ⟨a, d, rfl⟩
        have h1 := ((hW_mem _).mp hxW).1
        have h2 := ((hW_mem _).mp hxW).2
        simp only [map_add, map_smul, smul_eq_mul, hself e, hself f, hef, hfe] at h1 h2
        have hd : d = 0 := by linarith
        have ha : a = 0 := by linarith
        simp [ha, hd]
      have hsup : W ⊔ P = ⊤ := eq_top_iff.mpr fun v _ ↦ by
        have hp : (-Ω f v) • e + Ω e v • f ∈ P :=
          Submodule.mem_span_pair.mpr ⟨-Ω f v, Ω e v, rfl⟩
        have hv : v = (v + Ω f v • e - Ω e v • f) + ((-Ω f v) • e + Ω e v • f) := by
          simp only [neg_smul]; abel
        rw [hv]; exact Submodule.add_mem_sup (hprojW v) hp
      have hli : LinearIndependent ℝ ![e, f] := Fintype.linearIndependent_iff.mpr fun d hd i ↦ by
        have h1 : Ω e (∑ j : Fin 2, d j • ![e, f] j) = 0 := by rw [hd, map_zero]
        have h2 : Ω f (∑ j : Fin 2, d j • ![e, f] j) = 0 := by rw [hd, map_zero]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
          map_smul, smul_eq_mul, hself e, hself f, hef, hfe] at h1 h2
        fin_cases i
        · change d 0 = 0; linarith
        · change d 1 = 0; linarith
      have hPdim : Module.finrank ℝ P = 2 := by
        have hr : Submodule.span ℝ (Set.range ![e, f]) = P := by congr 1; ext x; simp [or_comm]
        rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq W P
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_top, hPdim, hdim] at hadd
      omega
    let T₂W : Module.End ℝ W := LinearMap.restrict T₂ hT₂W
    obtain ⟨psW, hpsW⟩ := ih hW_skew hW_nd hW_dim (T := T₂W) (fun x y : W ↦ hT₂_symp x.1 y.1)
    let liftW : List (ℝ × W) → List (ℝ × V) := fun l ↦ l.map fun p ↦ (p.1, p.2.1)
    have hlift : ∀ l : List (ℝ × W),
        (∀ x : W, transvectionProd Ω (liftW l) x.1 = (transvectionProd (Ω.restrict W) l x).1) ∧
        transvectionProd Ω (liftW l) e = e ∧ transvectionProd Ω (liftW l) f = f := by
      intro l
      induction l with
      | nil => exact ⟨fun _ ↦ rfl, rfl, rfl⟩
      | cons p ps ihp =>
        refine ⟨fun x ↦ ?_, ?_, ?_⟩
        · simp only [liftW, List.map_cons, transvectionProd_cons, LinearMap.comp_apply]
          rw [ihp.1 x]; rfl
        · simp only [liftW, List.map_cons, transvectionProd_cons, LinearMap.comp_apply]
          rw [ihp.2.1, sympTransvection_apply]
          have hpe : Ω p.2.1 e = 0 := by rw [hskew p.2.1 e, ((hW_mem p.2.1).mp p.2.2).1, neg_zero]
          simp [hpe]
        · simp only [liftW, List.map_cons, transvectionProd_cons, LinearMap.comp_apply]
          rw [ihp.2.2, sympTransvection_apply]
          have hpf : Ω p.2.1 f = 0 := by rw [hskew p.2.1 f, ((hW_mem p.2.1).mp p.2.2).2, neg_zero]
          simp [hpf]
    let psW_lift : List (ℝ × V) := liftW psW
    have hle : transvectionProd Ω psW_lift e = e := (hlift psW).2.1
    have hlf : transvectionProd Ω psW_lift f = f := (hlift psW).2.2
    have hT₂_eq : transvectionProd Ω psW_lift = T₂ := by
      ext v
      have hv : v = (v + Ω f v • e - Ω e v • f) + (-Ω f v) • e + Ω e v • f := by
        simp only [neg_smul]; abel
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_add, map_smul, hle, hlf, hT₂e, hT₂f]
      congr 2
      rw [(hlift psW).1 ⟨_, hprojW v⟩, hpsW]; rfl
    let invList : List (ℝ × V) → List (ℝ × V) := fun l ↦ l.reverse.map fun p ↦ (-p.1, p.2)
    have hinv_cancel : ∀ l : List (ℝ × V),
        (transvectionProd Ω (invList l)).comp (transvectionProd Ω l) = LinearMap.id := by
      intro l
      induction l with
      | nil => rfl
      | cons p ps ihp =>
        simp only [invList, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          transvectionProd_append, transvectionProd_cons, transvectionProd_nil, LinearMap.comp_id]
        have hstep : ((transvectionProd Ω (invList ps)).comp
            (sympTransvection Ω (-p.1) p.2)).comp
            ((sympTransvection Ω p.1 p.2).comp (transvectionProd Ω ps)) =
            (transvectionProd Ω (invList ps)).comp
              (((sympTransvection Ω (-p.1) p.2).comp (sympTransvection Ω p.1 p.2)).comp
                (transvectionProd Ω ps)) := by
          simp only [LinearMap.comp_assoc]
        rw [hstep, sympTransvection_comp_same hskew, neg_add_cancel, sympTransvection_zero_scalar,
          LinearMap.id_comp]
        exact ihp
    refine ⟨invList ps₁ ++ [(-q₁.1, q₁.2), (-q₂.1, q₂.2)] ++ psW_lift, ?_⟩
    rw [transvectionProd_append, transvectionProd_append, hT₂_eq]
    have hmid : (transvectionProd Ω [(-q₁.1, q₁.2), (-q₂.1, q₂.2)]).comp T₂ = T₁ := by
      ext v
      simp only [T₂, transvectionProd_cons, transvectionProd_nil, LinearMap.comp_apply,
        LinearMap.id_apply]
      have h2 : sympTransvection Ω (-q₂.1) q₂.2 (sympTransvection Ω q₂.1 q₂.2
          (sympTransvection Ω q₁.1 q₁.2 (T₁ v))) = sympTransvection Ω q₁.1 q₁.2 (T₁ v) := by
        rw [← LinearMap.comp_apply, sympTransvection_comp_same hskew, neg_add_cancel,
          sympTransvection_zero_scalar, LinearMap.id_apply]
      rw [h2, ← LinearMap.comp_apply, sympTransvection_comp_same hskew, neg_add_cancel,
        sympTransvection_zero_scalar, LinearMap.id_apply]
    rw [LinearMap.comp_assoc, hmid]
    change (transvectionProd Ω (invList ps₁)).comp ((transvectionProd Ω ps₁).comp T) = T
    rw [← LinearMap.comp_assoc, hinv_cancel ps₁, LinearMap.id_comp]

/-- Matrix form of the Dieudonné–Artin theorem on `Sp(2g, ℝ)`. -/
theorem exists_stdTransvectionMat_prod {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) :
    ∃ ps : List (ℝ × (Fin (2 * g) → ℝ)),
      (ps.map fun p ↦ stdTransvectionMat g p.1 p.2).prod = A := by
  have hpres := (isSympMat_iff_preserves_stdSympForm A).mp hA
  have hdim : Module.finrank ℝ (Fin (2 * g) → ℝ) = 2 * g := by simp
  obtain ⟨ps, hps⟩ := sympTransvection_generates_sp (stdSympForm_skew g)
    (stdSympForm_nondegenerate g) hdim (T := A.mulVecLin) hpres
  refine ⟨ps, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  have hmul : ∀ (l : List (ℝ × (Fin (2 * g) → ℝ))) (u : Fin (2 * g) → ℝ),
      (l.map fun p ↦ stdTransvectionMat g p.1 p.2).prod *ᵥ u =
        transvectionProd (stdSympForm g) l u := by
    intro l
    induction l with
    | nil => intro u; simp [transvectionProd]
    | cons p l ihl =>
      intro u
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ihl,
        stdTransvectionMat_mulVec, transvectionProd_cons, LinearMap.comp_apply]
  rw [hmul ps, hps]
  rfl

end Transvections

/-! ### 3. Subgroup generation from a connected spanning set of transvections -/

section ConnectedGeneration

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Predicate asserting that the non-orthogonality graph on `X ⊆ V` is connected. -/
def IsSympConnected (Ω : LinearMap.BilinForm ℝ V) (X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ l : List V,
    (∀ z ∈ l, z ∈ X) ∧
    (∀ i (hi : i + 1 < l.length), Ω l[i] l[i + 1] ≠ 0) ∧
    l.head? = some x ∧ l.getLast? = some y

/-- One-step affine avoidance: given `u, v ∈ W` with `Ω u v ≠ 0`, a finite set `S`, and `z` with
`Ω u s ≠ 0` (`s ∈ S`) and `Ω v z ≠ 0`, there is `t : ℝ` such that `w = T_{t, v}(u)` satisfies
`Ω w s ≠ 0` (`s ∈ S`) and `Ω w z ≠ 0`. -/
private lemma step_avoid_transvection {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) {u v : V} (huv : Ω u v ≠ 0)
    (S : Finset V) (huS : ∀ s ∈ S, Ω u s ≠ 0) {z : V} (hvz : Ω v z ≠ 0) :
    ∃ t : ℝ, (∀ s ∈ S, Ω (sympTransvection Ω t v u) s ≠ 0) ∧
      Ω (sympTransvection Ω t v u) z ≠ 0 := by
  have hvu : Ω v u ≠ 0 := fun h0 ↦ huv (by rw [hskew u v, h0, neg_zero])
  let bad : Finset ℝ :=
    (S.image fun s ↦ -(Ω u s) / (Ω v u * Ω v s)) ∪ {-(Ω u z) / (Ω v u * Ω v z)}
  obtain ⟨t, -, ht⟩ := (Set.infinite_univ.sdiff bad.finite_toSet).nonempty
  refine ⟨t, fun s hs ↦ ?_, ?_⟩
  · intro h0
    simp only [sympTransvection_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at h0
    by_cases hvs : Ω v s = 0
    · rw [hvs, mul_zero, add_zero] at h0; exact huS s hs h0
    · have hteq : t = -(Ω u s) / (Ω v u * Ω v s) := by
        rw [eq_div_iff (mul_ne_zero hvu hvs)]; linarith
      exact ht (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨s, hs, hteq.symm⟩)))
  · intro h0
    simp only [sympTransvection_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at h0
    have hteq : t = -(Ω u z) / (Ω v u * Ω v z) := by
      rw [eq_div_iff (mul_ne_zero hvu hvz)]; linarith
    exact ht (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton.mpr hteq)))

/-- Chain-shortening along a non-orthogonal path in a transvection-invariant set `W`. -/
private lemma shorten_chain_transvection {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (W : Set V)
    (hconj : ∀ u ∈ W, ∀ v ∈ W, ∀ t : ℝ, sympTransvection Ω t v u ∈ W)
    {S : Finset V} {z : V}
    (l : List V) (hl_ne : l ≠ [])
    (hl_mem : ∀ v ∈ l, v ∈ W)
    (hl_chain : ∀ i (hi : i + 1 < l.length), Ω l[i] l[i + 1] ≠ 0)
    (hhead : ∀ s ∈ S, Ω (l.head hl_ne) s ≠ 0)
    (hlast : Ω (l.getLast hl_ne) z ≠ 0) :
    ∃ w ∈ W, (∀ s ∈ S, Ω w s ≠ 0) ∧ Ω w z ≠ 0 := by
  suffices h : ∀ n (l : List V) (hl_ne : l ≠ []), l.length = n →
      (∀ v ∈ l, v ∈ W) →
      (∀ i (hi : i + 1 < l.length), Ω l[i] l[i + 1] ≠ 0) →
      (∀ s ∈ S, Ω (l.head hl_ne) s ≠ 0) →
      Ω (l.getLast hl_ne) z ≠ 0 →
      ∃ w ∈ W, (∀ s ∈ S, Ω w s ≠ 0) ∧ Ω w z ≠ 0 by
    exact h l.length l hl_ne rfl hl_mem hl_chain hhead hlast
  intro n
  induction n with
  | zero => intro l hl_ne hlen; exact (hl_ne (List.eq_nil_of_length_eq_zero hlen)).elim
  | succ m ih =>
    intro l hl_ne hlen hl_mem hl_chain hhead hlast
    cases l with
    | nil => exact (hl_ne rfl).elim
    | cons v₀ tl =>
      cases tl with
      | nil => exact ⟨v₀, hl_mem v₀ (by simp), hhead, hlast⟩
      | cons v₁ rest =>
        have hv₀ : v₀ ∈ W := hl_mem v₀ (by simp)
        have hv₁ : v₁ ∈ W := hl_mem v₁ (by simp)
        have h01 : Ω v₀ v₁ ≠ 0 := hl_chain 0 (by simp)
        cases rest with
        | nil =>
          obtain ⟨t, htS, htz⟩ := step_avoid_transvection hskew h01 S hhead hlast
          exact ⟨sympTransvection Ω t v₁ v₀, hconj v₀ hv₀ v₁ hv₁ t, htS, htz⟩
        | cons v₂ rest' =>
          have h12 : Ω v₁ v₂ ≠ 0 := hl_chain 1 (by simp)
          obtain ⟨t, htS, ht2⟩ := step_avoid_transvection hskew h01 S hhead h12
          let w₀ : V := sympTransvection Ω t v₁ v₀
          have hw₀ : w₀ ∈ W := hconj v₀ hv₀ v₁ hv₁ t
          let l' : List V := w₀ :: v₂ :: rest'
          have hl'_ne : l' ≠ [] := by simp [l']
          have hl'_len : l'.length = m := by simp [l'] at hlen ⊢; omega
          have hl'_mem : ∀ v ∈ l', v ∈ W := by
            intro v hv
            simp only [l', List.mem_cons] at hv
            rcases hv with rfl | hv2 | hrest
            · exact hw₀
            · rw [hv2]; exact hl_mem v₂ (by simp)
            · exact hl_mem v (by simp [hrest])
          have hl'_chain : ∀ i (hi : i + 1 < l'.length), Ω l'[i] l'[i + 1] ≠ 0 := by
            intro i hi
            cases i with
            | zero => exact ht2
            | succ j =>
              have hj : j + 3 < (v₀ :: v₁ :: v₂ :: rest').length := by
                simp only [l', List.length_cons] at hi ⊢; omega
              exact hl_chain (j + 2) hj
          have hl'_last : Ω (l'.getLast hl'_ne) z ≠ 0 := by simpa [l'] using hlast
          exact ih l' hl'_ne hl'_len hl'_mem hl'_chain htS hl'_last

/-- **Connected Transvection Generation**: if a subgroup `H` of `Sp(V, Ω)` contains all
`1`-parameter transvection subgroups `{T_{t, x} | t ∈ ℝ}` for `x` in a spanning set `X` with
connected non-orthogonality graph, then `H` contains EVERY symplectic automorphism of `(V, Ω)`. -/
theorem sp_generated_of_connected_transvections [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate)
    {g : ℕ} (hdim : Module.finrank ℝ V = 2 * g)
    {X : Set V} (hX_span : Submodule.span ℝ X = ⊤) (hX_conn : IsSympConnected Ω X)
    (H : Set (Module.End ℝ V))
    (hH_id : LinearMap.id ∈ H)
    (hH_comp : ∀ A ∈ H, ∀ B ∈ H, A.comp B ∈ H)
    (hH_inv : ∀ A ∈ H, ∀ B : Module.End ℝ V,
      A.comp B = LinearMap.id → B.comp A = LinearMap.id → B ∈ H)
    (hH_symp : ∀ A ∈ H, ∀ u v, Ω (A u) (A v) = Ω u v)
    (hH_trans : ∀ x ∈ X, ∀ t : ℝ, sympTransvection Ω t x ∈ H) :
    ∀ T : Module.End ℝ V, (∀ u v, Ω (T u) (T v) = Ω u v) → T ∈ H := by
  let W : Set V := {w : V | ∀ t : ℝ, sympTransvection Ω t w ∈ H}
  have hX_sub : X ⊆ W := fun x hx t ↦ hH_trans x hx t
  have hW_zero : (0 : V) ∈ W := fun t ↦ by simpa using hH_id
  have hW_smul : ∀ (c : ℝ) {w : V}, w ∈ W → c • w ∈ W := fun c w hw t ↦ by
    rw [sympTransvection_smul_vec]; exact hw (t * c ^ 2)
  have hW_H : ∀ A ∈ H, ∀ w ∈ W, A w ∈ W := by
    intro A hA w hw t
    let e : V ≃ₗ[ℝ] V := symplecticEquiv hnd (hH_symp A hA)
    have hinv_mem : e.symm.toLinearMap ∈ H :=
      hH_inv A hA e.symm.toLinearMap (LinearMap.ext e.apply_symm_apply)
        (LinearMap.ext e.symm_apply_apply)
    change sympTransvection Ω t (e w) ∈ H
    rw [← sympTransvection_conj e (hH_symp A hA) t w]
    exact hH_comp A hA _ (hH_comp _ (hw t) _ hinv_mem)
  have hW_conj : ∀ u ∈ W, ∀ v ∈ W, ∀ t : ℝ, sympTransvection Ω t v u ∈ W :=
    fun u hu v hv t ↦ hW_H _ (hv t) u hu
  have hW_add_nonorth : ∀ {u v : V}, u ∈ W → v ∈ W → Ω u v ≠ 0 → u + v ∈ W := by
    intro u v hu hv huv
    have hvu : Ω v u ≠ 0 := fun h0 ↦ huv (by rw [hskew u v, h0, neg_zero])
    have heq : sympTransvection Ω (1 / Ω v u) v u = u + v := by
      simp only [sympTransvection_apply, one_div_mul_cancel hvu, one_smul]
    rw [← heq]; exact hW_conj u hu v hv (1 / Ω v u)
  have hex_X_nonorth : ∀ z : V, z ≠ 0 → ∃ x ∈ X, Ω x z ≠ 0 := by
    intro z hz
    by_contra hall
    push Not at hall
    have hker : ∀ v : V, Ω v z = 0 := fun v ↦
      Submodule.span_induction (fun x hx ↦ hall x hx) (by simp)
        (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb])
        (fun _ _ _ ha ↦ by simp [map_smul, ha])
        (hX_span ▸ Submodule.mem_top : v ∈ Submodule.span ℝ X)
    exact hz (hnd.2 z hker)
  have hex_W_avoid : ∀ S : Finset V, (∀ z ∈ S, z ≠ 0) → ∃ w ∈ W, ∀ z ∈ S, Ω w z ≠ 0 := by
    classical
    intro S
    induction S using Finset.induction with
    | empty => intro _; exact ⟨0, hW_zero, fun z hz ↦ (Finset.notMem_empty z hz).elim⟩
    | @insert z S hzS ih =>
      intro hne
      have hz0 : z ≠ 0 := hne z (Finset.mem_insert_self z S)
      obtain ⟨w, hwW, hwS⟩ := ih (fun s hs ↦ hne s (Finset.mem_insert_of_mem hs))
      by_cases hwz : Ω w z ≠ 0
      · refine ⟨w, hwW, fun s hs ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hwz
        · exact hwS s hs'
      · push Not at hwz
        obtain ⟨y, hyX, hyz⟩ := hex_X_nonorth z hz0
        by_cases hSemp : S = ∅
        · subst hSemp
          exact ⟨y, hX_sub hyX, fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hyz⟩
        · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
          have hw0 : w ≠ 0 := fun h0 ↦ hwS s₀ hs₀ (by simp [h0])
          obtain ⟨x₀, hx₀X, hx₀w⟩ := hex_X_nonorth w hw0
          have hwx₀ : Ω w x₀ ≠ 0 := fun h0 ↦ hx₀w (by rw [hskew x₀ w, h0, neg_zero])
          obtain ⟨l, hlX, hl_chain, hl_head, hl_last⟩ := hX_conn x₀ hx₀X y hyX
          have hl_ne : l ≠ [] := fun h0 ↦ by simp [h0] at hl_head
          have hl_h0 : l.head hl_ne = x₀ :=
            Option.some.inj ((List.head?_eq_some_head hl_ne).symm.trans hl_head)
          have hl_last_eq : l.getLast hl_ne = y :=
            Option.some.inj ((List.getLast?_eq_some_getLast hl_ne).symm.trans hl_last)
          let l' : List V := w :: l
          have hl'_ne : l' ≠ [] := by simp [l']
          have hl'_mem : ∀ v ∈ l', v ∈ W := fun v hv ↦ by
            rcases List.mem_cons.mp hv with rfl | hvl
            · exact hwW
            · exact hX_sub (hlX v hvl)
          have hl'_chain : ∀ i (hi : i + 1 < l'.length), Ω l'[i] l'[i + 1] ≠ 0 := by
            intro i hi
            cases i with
            | zero =>
              have h0eq : l[0]'(by simp [l'] at hi; omega) = x₀ := by
                rw [← List.head_eq_getElem_zero hl_ne]; exact hl_h0
              simpa [l', h0eq] using hwx₀
            | succ j => exact hl_chain j (by simp [l'] at hi; omega)
          have hl'_last : Ω (l'.getLast hl'_ne) z ≠ 0 := by
            rw [show l'.getLast hl'_ne = l.getLast hl_ne from List.getLast_cons hl_ne, hl_last_eq]
            exact hyz
          obtain ⟨w', hw'W, hw'S, hw'z⟩ :=
            shorten_chain_transvection hskew W hW_conj l' hl'_ne hl'_mem hl'_chain hwS hl'_last
          refine ⟨w', hw'W, fun s hs ↦ ?_⟩
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact hw'z
          · exact hw'S s hs'
  have hW_add : ∀ {u y : V}, u ∈ W → y ∈ W → u + y ∈ W := by
    classical
    intro u y hu hy
    by_cases hu0 : u = 0
    · simpa [hu0] using hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hu
    by_cases huy0 : u + y = 0
    · simpa [huy0] using hW_zero
    by_cases huy : Ω u y ≠ 0
    · exact hW_add_nonorth hu hy huy
    push Not at huy
    obtain ⟨w, hwW, hw_av⟩ := hex_W_avoid ({u, y, u + y} : Finset V) (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
    have hwu : Ω w u ≠ 0 := hw_av u (by simp)
    have hwy : Ω w y ≠ 0 := hw_av y (by simp)
    have hwuy : Ω w (u + y) ≠ 0 := hw_av (u + y) (by simp)
    let u₁ : V := u + (Ω w (u + y)) • w
    have hu₁W : u₁ ∈ W := by
      have hsc : (Ω w (u + y)) • w ∈ W := hW_smul _ hwW
      have hpair : Ω u ((Ω w (u + y)) • w) ≠ 0 := by
        rw [map_smul, smul_eq_mul]
        exact mul_ne_zero hwuy (fun h0 ↦ hwu (by rw [hskew w u, h0, neg_zero]))
      exact hW_add_nonorth hu hsc hpair
    have hu₁y : Ω u₁ y ≠ 0 := by
      have h1 : Ω u₁ y = Ω u y + Ω w (u + y) * Ω w y := by
        simp only [u₁, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [h1, huy, zero_add]
      exact mul_ne_zero hwuy hwy
    have hsumW : u₁ + y ∈ W := hW_add_nonorth hu₁W hy hu₁y
    have hT1 : sympTransvection Ω 1 w (u + y) = u₁ + y := by
      simp only [sympTransvection_apply, one_mul, u₁]; abel
    have hback : sympTransvection Ω (-1) w (u₁ + y) = u + y := by
      rw [← hT1, ← LinearMap.comp_apply, sympTransvection_comp_same hskew]; simp
    rw [← hback]
    exact hW_conj (u₁ + y) hsumW w hwW (-1)
  have hW_all : ∀ v : V, v ∈ W := fun v ↦
    Submodule.span_induction (fun x hx ↦ hX_sub hx) hW_zero
      (fun _ _ _ _ ha hb ↦ hW_add ha hb) (fun c _ _ ha ↦ hW_smul c ha)
      (hX_span ▸ Submodule.mem_top : v ∈ Submodule.span ℝ X)
  intro T hT
  obtain ⟨ps, rfl⟩ := sympTransvection_generates_sp hskew hnd hdim hT
  clear hT
  induction ps with
  | nil => exact hH_id
  | cons p ps ih =>
    rw [transvectionProd_cons]
    exact hH_comp _ (hW_all p.2 p.1) _ ih

end ConnectedGeneration

/-! ### 4. Zariski closure, irreducibility, and semigroup density in `Sp(2g, ℝ)` -/

section ZariskiClosure

/-- Ring of polynomial functions on `2g × 2g` real matrices. -/
abbrev SympPoly (g : ℕ) : Type :=
  MvPolynomial (Fin (2 * g) × Fin (2 * g)) ℝ

/-- Evaluation of a matrix polynomial at a real matrix `A`. -/
noncomputable def evalMat {g : ℕ} (P : SympPoly g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) : ℝ :=
  MvPolynomial.eval (fun p : Fin (2 * g) × Fin (2 * g) ↦ A p.1 p.2) P

lemma evalMat_def {g : ℕ} (P : SympPoly g) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat P A = MvPolynomial.eval (fun p ↦ A p.1 p.2) P := rfl

@[simp] lemma evalMat_zero {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (0 : SympPoly g) A = 0 := by simp [evalMat]

@[simp] lemma evalMat_add {g : ℕ} (P Q : SympPoly g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (P + Q) A = evalMat P A + evalMat Q A := by simp [evalMat]

@[simp] lemma evalMat_mul {g : ℕ} (P Q : SympPoly g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (P * Q) A = evalMat P A * evalMat Q A := by simp [evalMat]

@[simp] lemma evalMat_X {g : ℕ} (i j : Fin (2 * g))
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (MvPolynomial.X (i, j) : SympPoly g) A = A i j := by simp [evalMat]

/-- Polynomial substitution of a matrix of polynomials `M` into a matrix polynomial `P`. -/
noncomputable def substMat {g : ℕ} {σ : Type*}
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) (MvPolynomial σ ℝ)) :
    SympPoly g →ₐ[ℝ] MvPolynomial σ ℝ :=
  MvPolynomial.aeval fun p : Fin (2 * g) × Fin (2 * g) ↦ M p.1 p.2

lemma eval_substMat {g : ℕ} {σ : Type*}
    (M : Matrix (Fin (2 * g)) (Fin (2 * g)) (MvPolynomial σ ℝ))
    (P : SympPoly g) (t : σ → ℝ) :
    MvPolynomial.eval t (substMat M P) = evalMat P (M.map (MvPolynomial.eval t)) := by
  change (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] ℝ) (substMat M P) =
    (MvPolynomial.aeval (fun p : Fin (2 * g) × Fin (2 * g) ↦ MvPolynomial.eval t (M p.1 p.2)) :
      SympPoly g →ₐ[ℝ] ℝ) P
  have hcomp :
      (MvPolynomial.aeval t).comp (substMat M) =
        MvPolynomial.aeval
          (fun p : Fin (2 * g) × Fin (2 * g) ↦ MvPolynomial.eval t (M p.1 p.2)) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [substMat]
  exact congrArg (fun f : SympPoly g →ₐ[ℝ] ℝ ↦ f P) hcomp

/-- The generic matrix of coordinate indeterminates `X_{i,j}`. -/
noncomputable def genericMat (g : ℕ) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) (SympPoly g) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

private lemma map_eval_genericMat {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    (genericMat g).map (MvPolynomial.eval fun p ↦ A p.1 p.2) = A := by
  ext i j; simp [genericMat]

private lemma map_eval_constMat {g : ℕ} {σ : Type*}
    (B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (t : σ → ℝ) :
    (B.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ)).map (MvPolynomial.eval t) = B := by
  ext i j; simp

private lemma map_ringHom_mul {n : Type*} [Fintype n] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix n n R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- The Zariski closure of a subset `S ⊆ Sp(2g, ℝ)` inside `Sp(2g, ℝ)`. -/
def spZariskiClosure (g : ℕ) (S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) :
    Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :=
  {A | IsSympMat g A ∧ ∀ P : SympPoly g, (∀ M ∈ S, evalMat P M = 0) → evalMat P A = 0}

/-- Predicate asserting that `S ⊆ Sp(2g, ℝ)` is Zariski-dense in `Sp(2g, ℝ)`. -/
def IsZariskiDenseInSp (g : ℕ) (S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) : Prop :=
  (∀ A ∈ S, IsSympMat g A) ∧
    ∀ P : SympPoly g, (∀ A ∈ S, evalMat P A = 0) → ∀ A, IsSympMat g A → evalMat P A = 0

lemma isZariskiDenseInSp_iff (g : ℕ) (S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) :
    IsZariskiDenseInSp g S ↔
      (∀ A ∈ S, IsSympMat g A) ∧ ∀ A, IsSympMat g A → A ∈ spZariskiClosure g S := by
  constructor
  · rintro ⟨hS, hd⟩
    exact ⟨hS, fun A hA ↦ ⟨hA, fun P hP ↦ hd P hP A hA⟩⟩
  · rintro ⟨hS, hc⟩
    exact ⟨hS, fun P hP A hA ↦ (hc A hA).2 P hP⟩

private lemma evalMat_leftMul_poly {g : ℕ}
    (B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (P : SympPoly g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (substMat (B.map MvPolynomial.C * genericMat g) P) A = evalMat P (B * A) := by
  rw [evalMat_def, eval_substMat]
  congr 1
  change (B.map (MvPolynomial.C : ℝ →+* SympPoly g) * genericMat g).map
      (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun p ↦ A p.1 p.2)) = B * A
  rw [map_ringHom_mul]
  congr 1
  · exact map_eval_constMat B _
  · exact map_eval_genericMat A

private lemma evalMat_rightMul_poly {g : ℕ}
    (B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (P : SympPoly g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (substMat (genericMat g * B.map MvPolynomial.C) P) A = evalMat P (A * B) := by
  rw [evalMat_def, eval_substMat]
  congr 1
  change (genericMat g * B.map (MvPolynomial.C : ℝ →+* SympPoly g)).map
      (MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun p ↦ A p.1 p.2)) = A * B
  rw [map_ringHom_mul]
  congr 1
  · exact map_eval_genericMat A
  · exact map_eval_constMat B _

private lemma evalMat_sympMatInv_poly {g : ℕ} (P : SympPoly g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) :
    evalMat (substMat
      (-((stdSympMat g).map MvPolynomial.C * (genericMat g)ᵀ *
        (stdSympMat g).map MvPolynomial.C)) P) A = evalMat P (sympMatInv A) := by
  rw [evalMat_def, eval_substMat]
  congr 1
  let e : SympPoly g →+* ℝ := MvPolynomial.eval₂Hom (RingHom.id ℝ) (fun p ↦ A p.1 p.2)
  change (-((stdSympMat g).map (MvPolynomial.C : ℝ →+* SympPoly g) * (genericMat g)ᵀ *
    (stdSympMat g).map (MvPolynomial.C : ℝ →+* SympPoly g))).map e =
    -(stdSympMat g * Aᵀ * stdSympMat g)
  have hneg : ∀ M : Matrix (Fin (2 * g)) (Fin (2 * g)) (SympPoly g), (-M).map e = -(M.map e) :=
    fun M ↦ by ext i j; simp
  have htr : ((genericMat g)ᵀ).map e = Aᵀ := by ext i j; simp [genericMat, e]
  rw [hneg, map_ringHom_mul, map_ringHom_mul, htr]
  congr 1; congr 1
  · congr 1; exact map_eval_constMat (stdSympMat g) _
  · exact map_eval_constMat (stdSympMat g) _

/-- The Zariski closure of any subsemigroup of `Sp(2g, ℝ)` is closed under matrix multiplication. -/
lemma spZariskiClosure_mul {g : ℕ} {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : A ∈ spZariskiClosure g S) (hB : B ∈ spZariskiClosure g S) :
    A * B ∈ spZariskiClosure g S := by
  refine ⟨isSympMat_mul hA.1 hB.1, fun P hP ↦ ?_⟩
  rw [← evalMat_leftMul_poly A P B]
  refine hB.2 _ fun M hM ↦ ?_
  rw [evalMat_leftMul_poly, ← evalMat_rightMul_poly M P A]
  exact hA.2 _ fun N hN ↦ by rw [evalMat_rightMul_poly]; exact hP (N * M) (hS_mul N hN M hM)

/-- If a subgroup `G ⊆ Sp(2g, ℝ)` contains `T_{±1, v}`, then its Zariski closure contains the
full `1`-parameter subgroup `{T_{t, v} | t ∈ ℝ}`. -/
lemma stdTransvectionMat_mem_spZariskiClosure {g : ℕ}
    {G : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hG_one : 1 ∈ G)
    (hG_mul : ∀ A ∈ G, ∀ B ∈ G, A * B ∈ G)
    (hG_inv : ∀ A ∈ G, sympMatInv A ∈ G)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {v : Fin (2 * g) → ℝ}
    (hv : stdTransvectionMat g s v ∈ G) (t : ℝ) :
    stdTransvectionMat g t v ∈ spZariskiClosure g G := by
  have hpos : stdTransvectionMat g 1 v ∈ G := by
    rcases hs with rfl | rfl
    · exact hv
    · have hinv : sympMatInv (stdTransvectionMat g (-1) v) = stdTransvectionMat g 1 v := by
        rw [← isSympMat_inv_eq (isSympMat_stdTransvectionMat g (-1) v)]
        exact Matrix.inv_eq_left_inv (by rw [stdTransvectionMat_mul_same]; simp)
      rw [← hinv]; exact hG_inv _ hv
  have hnat : ∀ n : ℕ, stdTransvectionMat g (n : ℝ) v ∈ G := by
    intro n
    induction n with
    | zero => simpa using hG_one
    | succ k ih =>
      rw [Nat.cast_succ, ← stdTransvectionMat_mul_same]
      exact hG_mul _ ih _ hpos
  refine ⟨isSympMat_stdTransvectionMat g t v, fun P hP ↦ ?_⟩
  let M : Matrix (Fin (2 * g)) (Fin (2 * g)) (MvPolynomial (Fin 1) ℝ) :=
    1 + Matrix.of fun i j ↦
      MvPolynomial.X (0 : Fin 1) * MvPolynomial.C (v i * (-(stdSympMat g *ᵥ v) j))
  have hM_eval : ∀ r : ℝ,
      M.map (MvPolynomial.eval (fun _ : Fin 1 ↦ r)) = stdTransvectionMat g r v := by
    intro r; ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      stdTransvectionMat, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    split_ifs <;> simp [mul_assoc]
  let Q : MvPolynomial (Fin 1) ℝ := substMat M P
  have hQ0 : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ : Fin 1 ↦ Set.range ((↑) : ℕ → ℝ))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    rw [map_zero]
    obtain ⟨n, hn⟩ := hx 0 (Set.mem_univ 0)
    have hxeq : x = fun _ : Fin 1 ↦ (n : ℝ) := funext fun i ↦ by fin_cases i; exact hn.symm
    rw [hxeq, eval_substMat, hM_eval (n : ℝ)]
    exact hP _ (hnat n)
  have ht0 : MvPolynomial.eval (fun _ : Fin 1 ↦ t) Q = 0 := by rw [hQ0, map_zero]
  rw [eval_substMat, hM_eval t] at ht0
  exact ht0

/-- **Transvection Zariski Density Criterion**: a subgroup `G ⊆ Sp(2g, ℝ)` containing `T_{±1, v}`
for every `v` in a spanning set `X` with connected non-orthogonality graph is Zariski-dense in
`Sp(2g, ℝ)`. -/
theorem isZariskiDenseInSp_of_transvections {g : ℕ}
    {G : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hG_symp : ∀ A ∈ G, IsSympMat g A)
    (hG_one : 1 ∈ G)
    (hG_mul : ∀ A ∈ G, ∀ B ∈ G, A * B ∈ G)
    (hG_inv : ∀ A ∈ G, sympMatInv A ∈ G)
    {X : Set (Fin (2 * g) → ℝ)}
    (hX_span : Submodule.span ℝ X = ⊤)
    (hX_conn : IsSympConnected (stdSympForm g) X)
    (hG_trans : ∀ x ∈ X, stdTransvectionMat g 1 x ∈ G ∨ stdTransvectionMat g (-1) x ∈ G) :
    IsZariskiDenseInSp g G := by
  rw [isZariskiDenseInSp_iff]
  refine ⟨hG_symp, fun A hA ↦ ?_⟩
  let Z := spZariskiClosure g G
  have hZ_one : (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) ∈ Z :=
    ⟨isSympMat_one g, fun P hP ↦ hP 1 hG_one⟩
  have hZ_mul : ∀ B ∈ Z, ∀ C ∈ Z, B * C ∈ Z := fun _ hB _ hC ↦ spZariskiClosure_mul hG_mul hB hC
  have hZ_inv : ∀ B ∈ Z, sympMatInv B ∈ Z := by
    intro B hB
    refine ⟨isSympMat_sympMatInv hB.1, fun P hP ↦ ?_⟩
    rw [← evalMat_sympMatInv_poly P B]
    exact hB.2 _ fun M hM ↦ by rw [evalMat_sympMatInv_poly]; exact hP _ (hG_inv M hM)
  let H : Set (Module.End ℝ (Fin (2 * g) → ℝ)) := {T | ∃ B ∈ Z, T = B.mulVecLin}
  have hdim : Module.finrank ℝ (Fin (2 * g) → ℝ) = 2 * g := by simp
  have hA_in_H : A.mulVecLin ∈ H :=
    sp_generated_of_connected_transvections (stdSympForm_skew g) (stdSympForm_nondegenerate g)
      hdim hX_span hX_conn H
      ⟨1, hZ_one, LinearMap.ext fun u ↦ by simp⟩
      (by
        rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩
        exact ⟨B * C, hZ_mul B hB C hC, LinearMap.ext fun u ↦ by simp⟩)
      (by
        rintro _ ⟨B, hB, rfl⟩ T hBT _
        refine ⟨sympMatInv B, hZ_inv B hB, LinearMap.ext fun u ↦ ?_⟩
        have h1 : B *ᵥ (T u) = u := by
          have := congrArg (fun f : Module.End ℝ (Fin (2 * g) → ℝ) ↦ f u) hBT
          simpa using this
        have h2 : (sympMatInv B) *ᵥ (B *ᵥ (T u)) = (sympMatInv B) *ᵥ u := congrArg _ h1
        rw [Matrix.mulVec_mulVec, sympMatInv_mul hB.1, Matrix.one_mulVec] at h2
        exact h2)
      (by rintro _ ⟨B, hB, rfl⟩ u v; exact (isSympMat_iff_preserves_stdSympForm B).mp hB.1 u v)
      (by
        intro x hx t
        have hmem : stdTransvectionMat g t x ∈ Z := by
          rcases hG_trans x hx with h1 | h2
          · exact stdTransvectionMat_mem_spZariskiClosure hG_one hG_mul hG_inv (Or.inl rfl) h1 t
          · exact stdTransvectionMat_mem_spZariskiClosure hG_one hG_mul hG_inv (Or.inr rfl) h2 t
        exact ⟨stdTransvectionMat g t x, hmem,
          LinearMap.ext fun u ↦ (stdTransvectionMat_mulVec g t x u).symm⟩)
      A.mulVecLin ((isSympMat_iff_preserves_stdSympForm A).mp hA)
  rcases hA_in_H with ⟨B, hBZ, hBA⟩
  have hBeq : B = A := by
    apply Matrix.ext_of_mulVec_single
    intro j
    exact (congrFun (congrArg DFunLike.coe hBA) (Pi.single j 1)).symm
  rwa [← hBeq]

/-- Polynomial parametrization of a finite product of transvections along fixed vectors `vs`. -/
private noncomputable def transvectionPolyMat {g n : ℕ} (vs : Fin n → (Fin (2 * g) → ℝ)) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) (MvPolynomial (Fin n) ℝ) :=
  (List.ofFn fun k : Fin n ↦
    (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) (MvPolynomial (Fin n) ℝ)) +
      Matrix.of fun i j ↦
        MvPolynomial.X k * MvPolynomial.C (vs k i * (-(stdSympMat g *ᵥ vs k) j))).prod

private lemma map_eval_transvectionPolyMat {g n : ℕ} (vs : Fin n → (Fin (2 * g) → ℝ))
    (t : Fin n → ℝ) :
    (transvectionPolyMat vs).map (MvPolynomial.eval t) =
      (List.ofFn fun k : Fin n ↦ stdTransvectionMat g (t k) (vs k)).prod := by
  let e : MvPolynomial (Fin n) ℝ →+* ℝ := MvPolynomial.eval₂Hom (RingHom.id ℝ) t
  have hprod : ∀ l : List (Matrix (Fin (2 * g)) (Fin (2 * g)) (MvPolynomial (Fin n) ℝ)),
      l.prod.map e = (l.map fun M ↦ M.map e).prod := by
    intro l
    induction l with
    | nil => ext i j; simp [Matrix.one_apply]
    | cons M l ihl => rw [List.prod_cons, map_ringHom_mul, ihl, List.map_cons, List.prod_cons]
  change (transvectionPolyMat vs).map e = _
  rw [transvectionPolyMat, hprod, List.map_ofFn]
  congr 1; apply congrArg List.ofFn; funext k; ext i j
  simp only [Function.comp_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, stdTransvectionMat, e]
  change MvPolynomial.eval t ((if i = j then (1 : MvPolynomial (Fin n) ℝ) else 0) +
      MvPolynomial.X k * MvPolynomial.C (vs k i * -(stdSympMat g *ᵥ vs k) j)) = _
  split_ifs <;> simp [mul_assoc]

private lemma isSympMat_prod_transvections {g n : ℕ} (vs : Fin n → (Fin (2 * g) → ℝ))
    (t : Fin n → ℝ) :
    IsSympMat g (List.ofFn fun k : Fin n ↦ stdTransvectionMat g (t k) (vs k)).prod := by
  suffices h : ∀ l : List (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ),
      (∀ M ∈ l, IsSympMat g M) → IsSympMat g l.prod by
    apply h; intro M hM; rcases List.mem_ofFn.mp hM with ⟨k, rfl⟩
    exact isSympMat_stdTransvectionMat g (t k) (vs k)
  intro l hl
  induction l with
  | nil => exact isSympMat_one g
  | cons M l ihl =>
    rw [List.prod_cons]
    exact isSympMat_mul (hl M (by simp)) (ihl fun N hN ↦ hl N (by simp [hN]))

/-- **Zariski Irreducibility of `Sp(2g, ℝ)`**: if a product `P₁ * P₂` of matrix polynomials
vanishes identically on `Sp(2g, ℝ)`, then either `P₁` or `P₂` vanishes identically on
`Sp(2g, ℝ)`. -/
theorem sp_zariski_irreducible {g : ℕ} (P₁ P₂ : SympPoly g)
    (hvan : ∀ A, IsSympMat g A → evalMat (P₁ * P₂) A = 0) :
    (∀ A, IsSympMat g A → evalMat P₁ A = 0) ∨ (∀ A, IsSympMat g A → evalMat P₂ A = 0) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨A₁, hA₁, hP₁⟩, ⟨A₂, hA₂, hP₂⟩⟩
  obtain ⟨ps₁, hps₁⟩ := exists_stdTransvectionMat_prod hA₁
  obtain ⟨ps₂, hps₂⟩ := exists_stdTransvectionMat_prod hA₂
  let m₁ := ps₁.length
  let m₂ := ps₂.length
  let vs : Fin (m₁ + m₂) → (Fin (2 * g) → ℝ) := fun k ↦
    if hk : k.1 < m₁ then (ps₁[k.1]'hk).2 else (ps₂[k.1 - m₁]'(by omega)).2
  let t₁ : Fin (m₁ + m₂) → ℝ := fun k ↦
    if hk : k.1 < m₁ then (ps₁[k.1]'hk).1 else 0
  let t₂ : Fin (m₁ + m₂) → ℝ := fun k ↦
    if hk : k.1 < m₁ then 0 else (ps₂[k.1 - m₁]'(by omega)).1
  have hsplit : ∀ t : Fin (m₁ + m₂) → ℝ,
      (List.ofFn fun k : Fin (m₁ + m₂) ↦ stdTransvectionMat g (t k) (vs k)).prod =
        (List.ofFn fun k : Fin m₁ ↦
          stdTransvectionMat g (t ⟨k.1, by omega⟩) (vs ⟨k.1, by omega⟩)).prod *
        (List.ofFn fun k : Fin m₂ ↦
          stdTransvectionMat g (t ⟨m₁ + k.1, by omega⟩) (vs ⟨m₁ + k.1, by omega⟩)).prod := by
    intro t
    rw [← List.prod_append]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with h
    · rfl
    · have hsub : m₁ + (i - m₁) = i := by omega
      simp only [hsub]
  have hprod_t₁ :
      (List.ofFn fun k : Fin (m₁ + m₂) ↦ stdTransvectionMat g (t₁ k) (vs k)).prod = A₁ := by
    rw [hsplit t₁]
    have hright : (List.ofFn fun k : Fin m₂ ↦
        stdTransvectionMat g (t₁ ⟨m₁ + k.1, by omega⟩) (vs ⟨m₁ + k.1, by omega⟩)).prod = 1 := by
      have hall1 : (List.ofFn fun k : Fin m₂ ↦
          stdTransvectionMat g (t₁ ⟨m₁ + k.1, by omega⟩) (vs ⟨m₁ + k.1, by omega⟩)) =
          List.replicate m₂ (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) := by
        apply List.ext_getElem (by simp)
        intro i hi1 _; simp [t₁]
      rw [hall1, List.prod_replicate, one_pow]
    have hleft : (List.ofFn fun k : Fin m₁ ↦
        stdTransvectionMat g (t₁ ⟨k.1, by omega⟩) (vs ⟨k.1, by omega⟩)) =
        ps₁.map fun p ↦ stdTransvectionMat g p.1 p.2 := by
      apply List.ext_getElem (by simp [m₁])
      intro i _ _
      simp [t₁, vs]
    rw [hright, Matrix.mul_one, hleft, hps₁]
  have hprod_t₂ :
      (List.ofFn fun k : Fin (m₁ + m₂) ↦ stdTransvectionMat g (t₂ k) (vs k)).prod = A₂ := by
    rw [hsplit t₂]
    have hleft : (List.ofFn fun k : Fin m₁ ↦
        stdTransvectionMat g (t₂ ⟨k.1, by omega⟩) (vs ⟨k.1, by omega⟩)).prod = 1 := by
      have hall1 : (List.ofFn fun k : Fin m₁ ↦
          stdTransvectionMat g (t₂ ⟨k.1, by omega⟩) (vs ⟨k.1, by omega⟩)) =
          List.replicate m₁ (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) := by
        apply List.ext_getElem (by simp)
        intro i _ _
        simp [t₂]
      rw [hall1, List.prod_replicate, one_pow]
    have hright : (List.ofFn fun k : Fin m₂ ↦
        stdTransvectionMat g (t₂ ⟨m₁ + k.1, by omega⟩) (vs ⟨m₁ + k.1, by omega⟩)) =
        ps₂.map fun p ↦ stdTransvectionMat g p.1 p.2 := by
      apply List.ext_getElem (by simp [m₂])
      intro i _ _
      simp [t₂, vs]
    rw [hleft, Matrix.one_mul, hright, hps₂]
  let Q₁ : MvPolynomial (Fin (m₁ + m₂)) ℝ := substMat (transvectionPolyMat vs) P₁
  let Q₂ : MvPolynomial (Fin (m₁ + m₂)) ℝ := substMat (transvectionPolyMat vs) P₂
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval t₁) h0
    rw [map_zero, eval_substMat, map_eval_transvectionPolyMat, hprod_t₁] at hev
    exact hP₁ hev
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval t₂) h0
    rw [map_zero, eval_substMat, map_eval_transvectionPolyMat, hprod_t₂] at hev
    exact hP₂ hev
  have hQ_prod : Q₁ * Q₂ = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_zero, ← map_mul, eval_substMat, map_eval_transvectionPolyMat]
    exact hvan _ (isSympMat_prod_transvections vs t)
  exact mul_ne_zero hQ₁_ne hQ₂_ne hQ_prod

/-- Finite-product version of Zariski irreducibility of `Sp(2g, ℝ)`. -/
theorem sp_zariski_irreducible_finset {g : ℕ} {ι : Type*} (s : Finset ι) (P : ι → SympPoly g)
    (hs : s.Nonempty)
    (hvan : ∀ A, IsSympMat g A → evalMat (∏ i ∈ s, P i) A = 0) :
    ∃ i ∈ s, ∀ A, IsSympMat g A → evalMat (P i) A = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.prod_insert hat] at hvan
      rcases sp_zariski_irreducible (P a) (∏ i ∈ t, P i) hvan with ha | ht0
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · obtain ⟨i, hi, hPi⟩ := ih ht ht0
        exact ⟨i, Finset.mem_insert_of_mem hi, hPi⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht] at hvan ⊢
      refine ⟨a, Finset.mem_singleton_self a, fun A hA ↦ ?_⟩
      simpa using hvan A hA

/-- **Hilbert-Basis Semigroup-to-Group Zariski Closure**: if `S ⊆ Sp(2g, ℝ)` is a nonempty
subsemigroup whose generated subgroup `G` is Zariski-dense in `Sp(2g, ℝ)`, then `S` itself is
Zariski-dense in `Sp(2g, ℝ)`. -/
theorem isZariskiDenseInSp_of_subsemigroup {g : ℕ}
    {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hS_ne : S.Nonempty)
    (hS_symp : ∀ A ∈ S, IsSympMat g A)
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    {G : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)}
    (hG_dense : IsZariskiDenseInSp g G)
    (hG_gen : ∀ Z : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ),
      S ⊆ Z → 1 ∈ Z → (∀ A ∈ Z, ∀ B ∈ Z, A * B ∈ Z) →
      (∀ A ∈ S, sympMatInv A ∈ Z) → G ⊆ Z) :
    IsZariskiDenseInSp g S := by
  let Z := spZariskiClosure g S
  have hS_sub : S ⊆ Z := fun A hA ↦ ⟨hS_symp A hA, fun P hP ↦ hP A hA⟩
  have hZ_mul : ∀ A ∈ Z, ∀ B ∈ Z, A * B ∈ Z := fun _ hA _ hB ↦ spZariskiClosure_mul hS_mul hA hB
  have hZ_leftInv : ∀ s ∈ S, ∀ A ∈ Z, sympMatInv s * A ∈ Z := by
    intro s hs
    have hs_symp : IsSympMat g s := hS_symp s hs
    have hs_inv_pow : ∀ n : ℕ, sympMatInv s ^ n * s ^ n = 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ, Matrix.mul_assoc, ← Matrix.mul_assoc (sympMatInv s ^ k), ih,
          Matrix.one_mul, sympMatInv_mul hs_symp]
    let I : ℕ → Ideal (SympPoly g) := fun n ↦
      { carrier := {P | ∀ A ∈ Z, evalMat P (s ^ n * A) = 0}
        add_mem' := fun ha hb A hA ↦ by simp [ha A hA, hb A hA]
        zero_mem' := fun A _ ↦ by simp
        smul_mem' := fun c P hP A hA ↦ by
          change evalMat (c * P) (s ^ n * A) = 0
          simp [hP A hA] }
    have hI_mono : Monotone I := by
      intro m n hmn P hP A hA
      have hdiff : s ^ n * A = s ^ m * (s ^ (n - m) * A) := by
        rw [← Matrix.mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]
      rw [hdiff]
      apply hP
      have hpowZ : ∀ k : ℕ, s ^ k * A ∈ Z := fun k ↦ by
        induction k with
        | zero => simpa using hA
        | succ r ihr => rw [pow_succ', Matrix.mul_assoc]; exact hZ_mul s (hS_sub hs) _ ihr
      exact hpowZ (n - m)
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨I, hI_mono⟩
    have hN_eq : I (N + 1) = I N := (hN (N + 1) (Nat.le_succ N)).symm
    intro A hA
    refine ⟨isSympMat_mul (isSympMat_sympMatInv hs_symp) hA.1, fun P hP ↦ ?_⟩
    let Q : SympPoly g :=
      substMat ((sympMatInv s ^ (N + 1)).map MvPolynomial.C * genericMat g) P
    have hQ_mem : Q ∈ I (N + 1) := by
      intro B hB
      rw [evalMat_leftMul_poly, ← Matrix.mul_assoc, hs_inv_pow (N + 1), Matrix.one_mul]
      exact hB.2 P hP
    rw [hN_eq] at hQ_mem
    have hQN := hQ_mem A hA
    change evalMat Q (s ^ N * A) = 0 at hQN
    rw [evalMat_leftMul_poly] at hQN
    have hcancel : sympMatInv s ^ (N + 1) * (s ^ N * A) = sympMatInv s * A := by
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (sympMatInv s ^ N),
        hs_inv_pow N, Matrix.one_mul]
    rwa [hcancel] at hQN
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hZ_one : (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) ∈ Z := by
    have h1 := hZ_leftInv s₀ hs₀ s₀ (hS_sub hs₀)
    rwa [sympMatInv_mul (hS_symp s₀ hs₀)] at h1
  have hZ_invS : ∀ s ∈ S, sympMatInv s ∈ Z := by
    intro s hs
    have h1 := hZ_leftInv s hs 1 hZ_one
    rwa [Matrix.mul_one] at h1
  have hG_sub : G ⊆ Z := hG_gen Z hS_sub hZ_one hZ_mul hZ_invS
  refine ⟨hS_symp, fun P hP A hA ↦ ?_⟩
  exact hG_dense.2 P (fun M hM ↦ (hG_sub hM).2 P hP) A hA

end ZariskiClosure

end Dynamics

