module

public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RingTheory.LaurentSeries.HahnModuleDerivative
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Finset.SMulAntidiagonal

/-!
# Formal Meromorphic Connections, Iwasawa Factorization, and Diagonal Shearing

Formal theory of meromorphic connections on free `ℂ((z))`-modules `Fin r → LaurentSeries ℂ`
(canonically isomorphic to `HahnModule ℤ ℂ (Fin r → ℂ)`):

1. **Connections & gauge transformations**: `FormalConnection r`, `nabla K := d + K dz`, Leibniz
   rule (`nabla_smul`), characterization (`eq_nabla_of_leibniz`), `hahnModuleEquivFun`, and right
   gauge action `gaugeAct K G = G⁻¹ * K * G + G⁻¹ * matDeriv G` (`gaugeAct_mul`, `nabla_gaugeAct`).
2. **Pole orders & regular singularity**: `IsIntegralSeries` (`ℂ⟦z⟧`, `mem_powerSeries_iff`),
   `IsLaurentPoly` (`ℂ[z, z⁻¹]`), `polarPart` (`polarCutoffProj ℂ 0`), `PoleOrderLe`,
   `HasPoleOrderLe`, and `FormalRegularSingular` (`formalRegularSingular_iff_lattice`).
3. **Triangular lattice reduction & Iwasawa factorization**: `diagSingle`,
   `triangularLatticeReduction`, `triangularLatticeReduction_unique`, and `iwasawa_factorization`.
4. **Diagonal polynomial shearing**: `shearingMatrix r N = diag(z^{N i})`
   (`hasPoleOrderLe_one_gaugeAct_shearingMatrix`, `formalRegularSingular_of_upperTriangular`).

## Main declarations

- `LaurentSeries.FormalConnection`, `LaurentSeries.nabla`, `LaurentSeries.gaugeAct`
- `LaurentSeries.IsIntegralSeries`, `LaurentSeries.IsLaurentPoly`, `LaurentSeries.polarPart`,
  `LaurentSeries.PoleOrderLe`, `LaurentSeries.HasPoleOrderLe`, `LaurentSeries.FormalRegularSingular`
- `LaurentSeries.diagSingle`, `LaurentSeries.triangularLatticeReduction`,
  `LaurentSeries.triangularLatticeReduction_unique`, `LaurentSeries.iwasawa_factorization`
- `LaurentSeries.shearingMatrix`, `LaurentSeries.hasPoleOrderLe_one_gaugeAct_shearingMatrix`,
  `LaurentSeries.formalRegularSingular_of_upperTriangular`

## Source correspondence

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in
  Mathematics 163, Springer, 1970 (`\label{thm:mh-mero-conn-lattice}`,
  `\label{thm:mh-mero-conn-shearing}`).
* C. Sabbah, *Isomonodromic Deformations and Frobenius Manifolds*, Springer, 2007.
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries Matrix

namespace LaurentSeries

noncomputable section

private lemma derivative_one_eq_zero : LaurentSeries.derivative ℂ (1 : ℂ⸨X⸩) = 0 := by
  ext n; rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_one]
  split_ifs with h
  · rw [show n = -1 by omega]; norm_num
  · simp

private lemma hasseDeriv_one_eq_zero : hasseDeriv ℂ 1 (1 : ℂ⸨X⸩) = 0 := derivative_one_eq_zero

section Connections

/-- Entrywise formal derivative `d/dz` on `(Fin r → ℂ⸨X⸩)`. -/
def vecDeriv {r : ℕ} : (Fin r → ℂ⸨X⸩) →ₗ[ℂ] (Fin r → ℂ⸨X⸩) where
  toFun f i := LaurentSeries.derivative ℂ (f i)
  map_add' f g := funext fun i ↦ map_add _ (f i) (g i)
  map_smul' c f := funext fun i ↦ map_smul _ c (f i)

@[simp, grind =] theorem vecDeriv_apply {r : ℕ} (f : Fin r → ℂ⸨X⸩) (i : Fin r) :
    vecDeriv f i = LaurentSeries.derivative ℂ (f i) := rfl

theorem vecDeriv_smul {r : ℕ} (g : ℂ⸨X⸩) (f : Fin r → ℂ⸨X⸩) :
    vecDeriv (g • f) = LaurentSeries.derivative ℂ g • f + g • vecDeriv f :=
  funext fun i ↦ LaurentSeries.derivative_mul g (f i)

/-- A formal meromorphic connection `d + K dz` on `ℂ((z))^r`, represented by `K`. -/
@[ext] structure FormalConnection (r : ℕ) where
  /-- Connection matrix `K` for `∇ = d + K dz` in the standard basis. -/
  matrix : Matrix (Fin r) (Fin r) ℂ⸨X⸩

/-- The `ℂ`-linear connection operator `∇ = d + K dz` on `Fin r → ℂ⸨X⸩`. -/
def nabla {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    (Fin r → ℂ⸨X⸩) →ₗ[ℂ] (Fin r → ℂ⸨X⸩) where
  toFun f := vecDeriv f + K *ᵥ f
  map_add' f g := funext fun i ↦ by
    simp only [Pi.add_apply, vecDeriv_apply, map_add, Matrix.mulVec_add]; abel
  map_smul' c f := funext fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, vecDeriv_apply, map_smul, Matrix.mulVec, dotProduct,
      RingHom.id_apply, smul_add, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_smul_comm c (K i j) (f j)

@[simp, grind =] theorem nabla_apply {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (f : Fin r → ℂ⸨X⸩) (i : Fin r) :
    nabla K f i = LaurentSeries.derivative ℂ (f i) + ∑ j, K i j * f j := rfl

/-- The `ℂ`-linear connection operator associated with `conn : FormalConnection r`. -/
def FormalConnection.nabla {r : ℕ} (conn : FormalConnection r) :
    (Fin r → ℂ⸨X⸩) →ₗ[ℂ] (Fin r → ℂ⸨X⸩) := LaurentSeries.nabla conn.matrix

lemma FormalConnection.nabla_def {r : ℕ} (conn : FormalConnection r) :
    conn.nabla = LaurentSeries.nabla conn.matrix := rfl

/-- **Leibniz rule** for `nabla K`: `∇(g • f) = (dg/dz) • f + g • ∇(f)`. -/
theorem nabla_smul {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (g : ℂ⸨X⸩) (f : Fin r → ℂ⸨X⸩) :
    nabla K (g • f) = LaurentSeries.derivative ℂ g • f + g • nabla K f := funext fun i ↦ by
  simp only [nabla_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LaurentSeries.derivative_mul]
  rw [show ∑ j : Fin r, K i j * (g * f j) = g * ∑ j : Fin r, K i j * f j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring

/-- Any `ℂ`-linear operator on `Fin r → ℂ⸨X⸩` satisfying the Leibniz rule is `nabla K`. -/
theorem eq_nabla_of_leibniz {r : ℕ} (D : (Fin r → ℂ⸨X⸩) →ₗ[ℂ] (Fin r → ℂ⸨X⸩))
    (hleib : ∀ (g : ℂ⸨X⸩) (f : Fin r → ℂ⸨X⸩),
      D (g • f) = LaurentSeries.derivative ℂ g • f + g • D f) :
    ∃! K : Matrix (Fin r) (Fin r) ℂ⸨X⸩, D = nabla K := by
  refine ⟨Matrix.of fun i j ↦ D (Pi.single j 1) i, ?_, ?_⟩
  · refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
    have hf : f = ∑ j : Fin r, f j • (Pi.single j (1 : ℂ⸨X⸩)) :=
      funext fun k ↦ by simp [Pi.single_apply, smul_eq_mul]
    conv_lhs => rw [hf, map_sum]
    simp only [Finset.sum_apply, hleib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, nabla_apply, Matrix.of_apply]
    congr 1
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro K hK; refine Matrix.ext fun i j ↦ ?_
    have h0 := congrArg (fun T ↦ T (Pi.single j (1 : ℂ⸨X⸩)) i) hK
    have hderiv : LaurentSeries.derivative ℂ ((Pi.single j (1 : ℂ⸨X⸩) : Fin r → ℂ⸨X⸩) i) = 0 := by
      by_cases hij : i = j
      · subst hij; simpa using derivative_one_eq_zero
      · simp [Pi.single_eq_of_ne hij]
    have hsum : ∑ k : Fin r, K i k * (Pi.single j (1 : ℂ⸨X⸩) : Fin r → ℂ⸨X⸩) k = K i j := by
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp
    simp only [Matrix.of_apply]; rw [h0, nabla_apply, hderiv, zero_add, hsum]

/-- Canonical `ℂ⸨X⸩`-linear equivalence `HahnModule ℤ ℂ (Fin r → ℂ) ≃ₗ[ℂ⸨X⸩] (Fin r → ℂ⸨X⸩)`. -/
def hahnModuleEquivFun (r : ℕ) :
    HahnModule ℤ ℂ (Fin r → ℂ) ≃ₗ[ℂ⸨X⸩] (Fin r → ℂ⸨X⸩) where
  toFun x i := ((HahnModule.of ℂ).symm x).map (LinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i)
  invFun f := HahnModule.of ℂ
    { coeff := fun n i ↦ (f i).coeff n
      isPWO_support' := by
        classical
        have hsub : Function.support (fun n i ↦ (f i).coeff n) ⊆
            ⋃ i ∈ (Finset.univ : Finset (Fin r)), (f i).support := fun n hn ↦ by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hn; exact Set.mem_biUnion (Finset.mem_univ i) hi
        refine Set.IsPWO.mono ?_ hsub
        have key : ∀ s : Finset (Fin r), (⋃ i ∈ s, (f i).support).IsPWO := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp
          | @insert a s _ ih => rw [Finset.set_biUnion_insert]; exact (f a).isPWO_support.union ih
        exact key Finset.univ }
  left_inv x := (HahnModule.of ℂ).symm.injective
    (HahnSeries.ext (funext fun _ ↦ funext fun _ ↦ rfl))
  right_inv _ := funext fun _ ↦ HahnSeries.ext rfl
  map_add' _ _ := funext fun _ ↦ HahnSeries.ext rfl
  map_smul' g x := by
    classical
    refine funext fun i ↦ ?_
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ext n
    simp only [HahnSeries.map_coeff, LinearMap.proj_apply, HahnModule.coeff_smul,
      Finset.sum_apply, HahnSeries.coeff_mul]
    refine Eq.symm (Finset.sum_subset (fun pq hpq ↦ ?_) (fun pq hpq hnot ↦ ?_))
    · simp only [Finset.mem_vaddAntidiagonal, Finset.mem_antidiagonal,
        HahnSeries.mem_support, HahnSeries.map_coeff,
        LinearMap.proj_apply, vadd_eq_add] at hpq ⊢
      exact ⟨hpq.1, fun h0 ↦ hpq.2.1 (by simp [h0]), hpq.2.2⟩
    · simp only [Finset.mem_vaddAntidiagonal, Finset.mem_antidiagonal,
        HahnSeries.mem_support, HahnSeries.map_coeff,
        LinearMap.proj_apply, vadd_eq_add] at hpq hnot
      have h0 : ((HahnModule.of ℂ).symm x).coeff pq.2 i = 0 := by
        by_contra hne
        exact hnot ⟨hpq.1, hne, hpq.2.2⟩
      simp [h0]

theorem hahnModuleEquivFun_derivative {r : ℕ} (x : HahnModule ℤ ℂ (Fin r → ℂ)) :
    hahnModuleEquivFun r (HahnModule.derivative ℂ x) = vecDeriv (hahnModuleEquivFun r x) := by
  refine funext fun i ↦ ?_
  change (((HahnModule.of ℂ).symm (HahnModule.derivative ℂ x)).map
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i) : ℂ⸨X⸩) =
    LaurentSeries.derivative ℂ
      (((HahnModule.of ℂ).symm x).map (LinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i))
  ext n
  simp

theorem mem_hahnModule_lattice_iff {r : ℕ} {a : ℤ} {x : HahnModule ℤ ℂ (Fin r → ℂ)} :
    x ∈ TauCeti.HahnModule.lattice ℂ (Fin r → ℂ) a ↔
      ∀ i : Fin r, ∀ n < a, (hahnModuleEquivFun r x i).coeff n = 0 := by
  rw [TauCeti.HahnModule.mem_lattice_iff]
  exact ⟨fun h i n hn ↦ by
      simpa [hahnModuleEquivFun] using congrFun (h n hn) i,
    fun h n hn ↦ funext fun i ↦ by
      simpa [hahnModuleEquivFun] using h i n hn⟩

/-- Entrywise formal derivative `d/dz` of a matrix over `ℂ⸨X⸩`. -/
def matDeriv {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : Matrix (Fin r) (Fin r) ℂ⸨X⸩ :=
  G.map (LaurentSeries.derivative ℂ)

@[simp, grind =] theorem matDeriv_apply {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (i j : Fin r) :
    matDeriv G i j = LaurentSeries.derivative ℂ (G i j) := rfl

@[simp] theorem matDeriv_zero {r : ℕ} : matDeriv (0 : Matrix (Fin r) (Fin r) ℂ⸨X⸩) = 0 :=
  Matrix.ext fun _ _ ↦ by simp

@[simp] theorem matDeriv_one {r : ℕ} : matDeriv (1 : Matrix (Fin r) (Fin r) ℂ⸨X⸩) = 0 :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [matDeriv] using derivative_one_eq_zero
    · simp [Matrix.one_apply_ne hij]

theorem matDeriv_add {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    matDeriv (A + B) = matDeriv A + matDeriv B := Matrix.ext fun _ _ ↦ by simp

theorem matDeriv_neg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    matDeriv (-A) = -matDeriv A := Matrix.ext fun _ _ ↦ by simp

theorem matDeriv_sub {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    matDeriv (A - B) = matDeriv A - matDeriv B := Matrix.ext fun _ _ ↦ by simp

theorem matDeriv_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    matDeriv (A * B) = matDeriv A * B + A * matDeriv B := Matrix.ext fun _ _ ↦ by
  simp only [matDeriv_apply, Matrix.mul_apply, map_sum, Matrix.add_apply,
    LaurentSeries.derivative_mul, Finset.sum_add_distrib]

theorem vecDeriv_mulVec {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (f : Fin r → ℂ⸨X⸩) :
    vecDeriv (G *ᵥ f) = matDeriv G *ᵥ f + G *ᵥ vecDeriv f := funext fun _ ↦ by
  simp only [vecDeriv_apply, Matrix.mulVec, dotProduct, map_sum, Pi.add_apply, matDeriv_apply,
    LaurentSeries.derivative_mul, Finset.sum_add_distrib]

/-- Formal gauge action `(d + K dz) · G = d + (G⁻¹ K G + G⁻¹ dG) dz`. -/
def gaugeAct {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : Matrix (Fin r) (Fin r) ℂ⸨X⸩ :=
  G⁻¹ * K * G + G⁻¹ * matDeriv G

lemma gaugeAct_def {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    gaugeAct K G = G⁻¹ * K * G + G⁻¹ * matDeriv G := rfl

/-- Right gauge action of `G` on `conn : FormalConnection r`. -/
def FormalConnection.gaugeAct {r : ℕ} (conn : FormalConnection r)
    (G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : FormalConnection r :=
  ⟨LaurentSeries.gaugeAct conn.matrix G⟩

@[simp] theorem gaugeAct_one {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : gaugeAct K 1 = K := by
  simp [gaugeAct]

/-- Right-action law `(K · G₁) · G₂ = K · (G₁ * G₂)` for invertible gauge matrices. -/
theorem gaugeAct_mul {r : ℕ} (K G₁ G₂ : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (h₁ : IsUnit G₁) (h₂ : IsUnit G₂) : gaugeAct (gaugeAct K G₁) G₂ = gaugeAct K (G₁ * G₂) := by
  have hd₁ := (Matrix.isUnit_iff_isUnit_det G₁).mp h₁
  have hd₂ := (Matrix.isUnit_iff_isUnit_det G₂).mp h₂
  have hinv : (G₁ * G₂)⁻¹ = G₂⁻¹ * G₁⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G₂, Matrix.mul_nonsing_inv G₂ hd₂,
      Matrix.one_mul, Matrix.mul_nonsing_inv G₁ hd₁]
  simp only [gaugeAct_def, matDeriv_mul, hinv]
  have hcancel : G₂⁻¹ * (G₁⁻¹ * matDeriv G₁) * G₂ + G₂⁻¹ * matDeriv G₂ =
      G₂⁻¹ * G₁⁻¹ * (matDeriv G₁ * G₂ + G₁ * matDeriv G₂) := by
    calc G₂⁻¹ * (G₁⁻¹ * matDeriv G₁) * G₂ + G₂⁻¹ * matDeriv G₂
        = G₂⁻¹ * G₁⁻¹ * (matDeriv G₁ * G₂) + G₂⁻¹ * (G₁⁻¹ * G₁) * matDeriv G₂ := by
          rw [Matrix.nonsing_inv_mul G₁ hd₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G₂⁻¹ * G₁⁻¹ * (matDeriv G₁ * G₂ + G₁ * matDeriv G₂) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
  calc G₂⁻¹ * (G₁⁻¹ * K * G₁ + G₁⁻¹ * matDeriv G₁) * G₂ + G₂⁻¹ * matDeriv G₂
      = G₂⁻¹ * G₁⁻¹ * K * (G₁ * G₂) +
          (G₂⁻¹ * (G₁⁻¹ * matDeriv G₁) * G₂ + G₂⁻¹ * matDeriv G₂) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
    _ = G₂⁻¹ * G₁⁻¹ * K * (G₁ * G₂) +
        G₂⁻¹ * G₁⁻¹ * (matDeriv G₁ * G₂ + G₁ * matDeriv G₂) := by rw [hcancel]

theorem gaugeAct_inv {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (hG : IsUnit G) :
    gaugeAct (gaugeAct K G) G⁻¹ = K := by
  rw [gaugeAct_mul K G G⁻¹ hG (Matrix.isUnit_nonsing_inv_iff.mpr hG),
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG), gaugeAct_one]

theorem mul_gaugeAct {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (hG : IsUnit G) :
    G * gaugeAct K G = K * G + matDeriv G := by
  have hd := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [gaugeAct_def, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv G hd, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hd,
    Matrix.one_mul]

/-- Change-of-basis intertwining for `nabla`: `G *ᵥ ∇_{K · G}(f) = ∇_K(G *ᵥ f)`. -/
theorem nabla_gaugeAct {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (hG : IsUnit G) (f : Fin r → ℂ⸨X⸩) : G *ᵥ nabla (gaugeAct K G) f = nabla K (G *ᵥ f) := by
  change G *ᵥ (vecDeriv f + gaugeAct K G *ᵥ f) = vecDeriv (G *ᵥ f) + K *ᵥ (G *ᵥ f)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_gaugeAct K G hG, vecDeriv_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel

end Connections

section PoleOrderAndRegularity

/-- Predicate asserting that `f : ℂ⸨X⸩` belongs to `ℂ⟦z⟧` (`∀ n < 0, f.coeff n = 0`). -/
def IsIntegralSeries (f : ℂ⸨X⸩) : Prop := ∀ n < 0, f.coeff n = 0

@[simp, grind =] theorem isIntegralSeries_iff {f : ℂ⸨X⸩} :
    IsIntegralSeries f ↔ ∀ n < 0, f.coeff n = 0 := Iff.rfl

theorem mem_powerSeries_iff {f : ℂ⸨X⸩} :
    (∃ p : ℂ⟦X⟧, (p : ℂ⸨X⸩) = f) ↔ ∀ n < 0, f.coeff n = 0 := by
  rw [← TauCeti.LaurentSeries.mem_lattice_zero_iff (R := ℂ), TauCeti.LaurentSeries.mem_lattice_iff]

theorem isIntegralSeries_iff_exists_powerSeries {f : ℂ⸨X⸩} :
    IsIntegralSeries f ↔ ∃ p : ℂ⟦X⟧, (p : ℂ⸨X⸩) = f := mem_powerSeries_iff.symm

theorem isIntegralSeries_iff_mem_lattice {f : ℂ⸨X⸩} :
    IsIntegralSeries f ↔ f ∈ TauCeti.LaurentSeries.lattice ℂ ℂ 0 :=
  (TauCeti.LaurentSeries.mem_lattice_iff (R := ℂ) (V := ℂ)).symm

theorem isIntegralSeries_iff_valuation_le_one {f : ℂ⸨X⸩} :
    IsIntegralSeries f ↔ Valued.v f ≤ 1 := (LaurentSeries.valuation_le_one_iff (K := ℂ)).symm

/-- Predicate `PoleOrderLe N f`: `f` has pole order at most `N` (`f.coeff n = 0` for `n < -N`). -/
def PoleOrderLe (N : ℤ) (f : ℂ⸨X⸩) : Prop := ∀ n < -N, f.coeff n = 0

@[simp, grind =] theorem poleOrderLe_iff {N : ℤ} {f : ℂ⸨X⸩} :
    PoleOrderLe N f ↔ ∀ n < -N, f.coeff n = 0 := Iff.rfl

theorem poleOrderLe_zero_iff {f : ℂ⸨X⸩} : PoleOrderLe 0 f ↔ IsIntegralSeries f := by simp

theorem poleOrderLe_mono {M N : ℤ} (hMN : M ≤ N) {f : ℂ⸨X⸩} (hf : PoleOrderLe M f) :
    PoleOrderLe N f := fun n hn ↦ hf n (by omega)

theorem poleOrderLe_zero_series (N : ℤ) : PoleOrderLe N 0 := fun _ _ ↦ by simp

theorem poleOrderLe_add {N : ℤ} {f g : ℂ⸨X⸩} (hf : PoleOrderLe N f) (hg : PoleOrderLe N g) :
    PoleOrderLe N (f + g) := fun n hn ↦ by rw [coeff_add, hf n hn, hg n hn, add_zero]

theorem poleOrderLe_neg {N : ℤ} {f : ℂ⸨X⸩} (hf : PoleOrderLe N f) : PoleOrderLe N (-f) :=
  fun n hn ↦ by rw [coeff_neg, hf n hn, neg_zero]

theorem poleOrderLe_sub {N : ℤ} {f g : ℂ⸨X⸩} (hf : PoleOrderLe N f) (hg : PoleOrderLe N g) :
    PoleOrderLe N (f - g) := poleOrderLe_add hf (poleOrderLe_neg hg)

theorem poleOrderLe_smul {N : ℤ} (c : ℂ) {f : ℂ⸨X⸩} (hf : PoleOrderLe N f) :
    PoleOrderLe N (c • f) := fun n hn ↦ by rw [coeff_smul, hf n hn, smul_zero]

theorem poleOrderLe_sum {ι : Type*} {N : ℤ} (s : Finset ι) {f : ι → ℂ⸨X⸩}
    (hf : ∀ i ∈ s, PoleOrderLe N (f i)) : PoleOrderLe N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact poleOrderLe_zero_series N
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact poleOrderLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem poleOrderLe_mul {M N : ℤ} {f g : ℂ⸨X⸩} (hf : PoleOrderLe M f) (hg : PoleOrderLe N g) :
    PoleOrderLe (M + N) (f * g) := by
  have hmul := TauCeti.LaurentSeries.mul_mem_lattice (R := ℂ) (a := -M) (b := -N)
    (TauCeti.LaurentSeries.mem_lattice_iff.mpr hf) (TauCeti.LaurentSeries.mem_lattice_iff.mpr hg)
  exact fun n hn ↦ TauCeti.LaurentSeries.mem_lattice_iff.mp hmul n (by omega)

theorem poleOrderLe_single {N k : ℤ} (hk : -N ≤ k) (c : ℂ) : PoleOrderLe N (single k c) :=
  fun _ _ ↦ coeff_single_of_ne (by omega)

theorem poleOrderLe_single_mul {k N : ℤ} {f : ℂ⸨X⸩} (hf : PoleOrderLe N f) :
    PoleOrderLe (N - k) (single k (1 : ℂ) * f) :=
  fun n hn ↦ by rw [coeff_single_mul, one_mul]; exact hf (n - k) (by omega)

theorem poleOrderLe_single_mul_iff {k N : ℤ} {f : ℂ⸨X⸩} :
    PoleOrderLe (N - k) (single k (1 : ℂ) * f) ↔ PoleOrderLe N f :=
  ⟨fun h n hn ↦ by simpa [coeff_single_mul] using h (n + k) (by omega), poleOrderLe_single_mul⟩

theorem poleOrderLe_derivative {N : ℤ} {f : ℂ⸨X⸩} (hf : PoleOrderLe N f) :
    PoleOrderLe (N + 1) (LaurentSeries.derivative ℂ f) :=
  fun n hn ↦ by rw [LaurentSeries.coeff_derivative, hf (n + 1) (by omega), smul_zero]

theorem isIntegralSeries_zero : IsIntegralSeries 0 := poleOrderLe_zero_series 0

theorem isIntegralSeries_one : IsIntegralSeries 1 :=
  fun _ hn ↦ by simp [HahnSeries.coeff_one, hn.ne]

theorem isIntegralSeries_C (c : ℂ) : IsIntegralSeries (HahnSeries.C c) :=
  fun _ hn ↦ by simp [HahnSeries.C_apply, coeff_single_of_ne hn.ne]

theorem isIntegralSeries_single {n : ℤ} (hn : 0 ≤ n) (c : ℂ) : IsIntegralSeries (single n c) :=
  poleOrderLe_zero_iff.mp (poleOrderLe_single (by omega) c)

theorem isIntegralSeries_add {f g : ℂ⸨X⸩} (hf : IsIntegralSeries f) (hg : IsIntegralSeries g) :
    IsIntegralSeries (f + g) := poleOrderLe_add (N := 0) hf hg

theorem isIntegralSeries_neg {f : ℂ⸨X⸩} (hf : IsIntegralSeries f) : IsIntegralSeries (-f) :=
  poleOrderLe_neg (N := 0) hf

theorem isIntegralSeries_sub {f g : ℂ⸨X⸩} (hf : IsIntegralSeries f) (hg : IsIntegralSeries g) :
    IsIntegralSeries (f - g) := poleOrderLe_sub (N := 0) hf hg

theorem isIntegralSeries_smul {f : ℂ⸨X⸩} (c : ℂ) (hf : IsIntegralSeries f) :
    IsIntegralSeries (c • f) := poleOrderLe_smul (N := 0) c hf

theorem isIntegralSeries_mul {f g : ℂ⸨X⸩} (hf : IsIntegralSeries f) (hg : IsIntegralSeries g) :
    IsIntegralSeries (f * g) := by simpa using poleOrderLe_mul (M := 0) (N := 0) hf hg

theorem isIntegralSeries_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ⸨X⸩}
    (hf : ∀ i ∈ s, IsIntegralSeries (f i)) : IsIntegralSeries (∑ i ∈ s, f i) :=
  poleOrderLe_sum (N := 0) s hf

theorem isIntegralSeries_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ⸨X⸩}
    (hf : ∀ i ∈ s, IsIntegralSeries (f i)) : IsIntegralSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact isIntegralSeries_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; exact isIntegralSeries_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isIntegralSeries_derivative {f : ℂ⸨X⸩} (hf : IsIntegralSeries f) :
    IsIntegralSeries (LaurentSeries.derivative ℂ f) := fun n hn ↦ by
  rw [LaurentSeries.coeff_derivative]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with hlt | heq
  · rw [hf (n + 1) hlt, smul_zero]
  · rw [heq, zero_smul]

theorem isIntegralSeries_det {r : ℕ} {W : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hW : ∀ i j, IsIntegralSeries (W i j)) : IsIntegralSeries W.det := by
  rw [Matrix.det_apply]; refine isIntegralSeries_sum Finset.univ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine isIntegralSeries_mul ?_ (isIntegralSeries_prod Finset.univ fun i _ ↦ hW (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, Units.val_one, Int.cast_one]; exact isIntegralSeries_one
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isIntegralSeries_neg isIntegralSeries_one

theorem isIntegralSeries_inv_of_coeff_zero_ne_zero {f : ℂ⸨X⸩}
    (hf : IsIntegralSeries f) (hf0 : f.coeff 0 ≠ 0) : IsIntegralSeries f⁻¹ := by
  obtain ⟨p, rfl⟩ := isIntegralSeries_iff_exists_powerSeries.mp hf
  have hp0 : PowerSeries.constantCoeff p ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_coe_powerSeries]
  obtain ⟨q, hq⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr hp0)).exists_left_inv
  have hinv : (p : ℂ⸨X⸩)⁻¹ = (q : ℂ⸨X⸩) := inv_eq_of_mul_eq_one_left <| by
    rw [← PowerSeries.coe_mul, hq, PowerSeries.coe_one]
  exact hinv ▸ isIntegralSeries_iff_exists_powerSeries.mpr ⟨q, rfl⟩

/-- A `ℂ⸨X⸩` series is a Laurent polynomial (`ℂ[z, z⁻¹]`) when its support is finite. -/
def IsLaurentPoly (f : ℂ⸨X⸩) : Prop := f.support.Finite

@[simp, grind =] theorem isLaurentPoly_iff_support_finite {f : ℂ⸨X⸩} :
    IsLaurentPoly f ↔ f.support.Finite := Iff.rfl

theorem isLaurentPoly_iff_mem_range_toLaurentSeries {f : ℂ⸨X⸩} :
    IsLaurentPoly f ↔ f ∈ Set.range (LaurentPolynomial.toLaurentSeries (R := ℂ)) :=
  (LaurentPolynomial.mem_range_toLaurentSeries_iff f).symm

theorem isLaurentPoly_zero : IsLaurentPoly 0 := by simp

theorem isLaurentPoly_one : IsLaurentPoly 1 := by
  simp only [IsLaurentPoly, ← single_zero_one]
  exact (Set.finite_singleton 0).subset support_single_subset

theorem isLaurentPoly_single (n : ℤ) (c : ℂ) : IsLaurentPoly (single n c) :=
  (Set.finite_singleton n).subset support_single_subset

theorem isLaurentPoly_add {f g : ℂ⸨X⸩} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (f + g) := (hf.union hg).subset (HahnSeries.support_add_subset (x := f) (y := g))

theorem isLaurentPoly_neg {f : ℂ⸨X⸩} (hf : IsLaurentPoly f) : IsLaurentPoly (-f) := by
  simpa using hf

theorem isLaurentPoly_sub {f g : ℂ⸨X⸩} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (f - g) := isLaurentPoly_add hf (isLaurentPoly_neg hg)

theorem isLaurentPoly_mul {f g : ℂ⸨X⸩} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (f * g) := (hf.add hg).subset support_mul_subset

theorem isLaurentPoly_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ⸨X⸩}
    (hf : ∀ i ∈ s, IsLaurentPoly (f i)) : IsLaurentPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact isLaurentPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isLaurentPoly_of_forall_nonneg_coeff_eq_zero {f : ℂ⸨X⸩} (hf : ∀ n ≥ 0, f.coeff n = 0) :
    IsLaurentPoly f := support_finite_of_mem_polarCutoffSubmodule (R := ℂ) (a := 0) hf

/-- Polar (principal-part) projection `π_{< 0}` on `ℂ⸨X⸩`, reusing `polarCutoffProj ℂ 0`. -/
def polarPart : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ := polarCutoffProj ℂ (V := ℂ) 0

lemma polarPart_def : polarPart = polarCutoffProj ℂ (V := ℂ) 0 := rfl

@[simp, grind =] theorem coeff_polarPart (f : ℂ⸨X⸩) (n : ℤ) :
    (polarPart f).coeff n = if n < 0 then f.coeff n else 0 := rfl

theorem isLaurentPoly_polarPart (f : ℂ⸨X⸩) : IsLaurentPoly (polarPart f) :=
  support_finite_of_mem_polarCutoffSubmodule (R := ℂ)
    (polarCutoffProj_mem_polarCutoffSubmodule ℂ 0 f)

theorem isIntegralSeries_sub_polarPart (f : ℂ⸨X⸩) : IsIntegralSeries (f - polarPart f) :=
  fun n hn ↦ by rw [coeff_sub, coeff_polarPart, ite_eq_left hn, sub_self]

theorem eq_zero_of_isIntegralSeries_of_polar {f : ℂ⸨X⸩} (hpol : ∀ n ≥ 0, f.coeff n = 0)
    (hint : IsIntegralSeries f) : f = 0 := by
  ext n; rcases lt_or_ge n 0 with hn | hn <;> [exact hint n hn; exact hpol n hn]

/-- Matrix pole-order bound `HasPoleOrderLe N K`: every entry of `K` has pole order `≤ N`. -/
def HasPoleOrderLe {r : ℕ} (N : ℤ) (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : Prop :=
  ∀ i j, ∀ n < -N, (K i j).coeff n = 0

@[simp, grind =] theorem hasPoleOrderLe_iff {r : ℕ} {N : ℤ} {K : Matrix (Fin r) (Fin r) ℂ⸨X⸩} :
    HasPoleOrderLe N K ↔ ∀ i j, PoleOrderLe N (K i j) := Iff.rfl

theorem hasPoleOrderLe_mono {r : ℕ} {M N : ℤ} (hMN : M ≤ N) {K : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hK : HasPoleOrderLe M K) : HasPoleOrderLe N K := fun i j ↦ poleOrderLe_mono hMN (hK i j)

theorem hasPoleOrderLe_add {r : ℕ} {N : ℤ} {A B : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hA : HasPoleOrderLe N A) (hB : HasPoleOrderLe N B) : HasPoleOrderLe N (A + B) :=
  fun i j ↦ poleOrderLe_add (hA i j) (hB i j)

theorem hasPoleOrderLe_mul {r : ℕ} {M N : ℤ} {A B : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hA : HasPoleOrderLe M A) (hB : HasPoleOrderLe N B) : HasPoleOrderLe (M + N) (A * B) :=
  fun i j ↦ by rw [Matrix.mul_apply]; exact poleOrderLe_sum Finset.univ fun k _ ↦
    poleOrderLe_mul (hA i k) (hB k j)

/-- A connection matrix `K` has a **formal regular singularity** at `z = 0` when it is gauge
equivalent over `GL_r(ℂ((z)))` to a connection matrix with at most simple poles. -/
def FormalRegularSingular {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : Prop :=
  ∃ G : Matrix (Fin r) (Fin r) ℂ⸨X⸩, IsUnit G ∧ HasPoleOrderLe 1 (gaugeAct K G)

lemma formalRegularSingular_def {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    FormalRegularSingular K ↔
      ∃ G : Matrix (Fin r) (Fin r) ℂ⸨X⸩, IsUnit G ∧ HasPoleOrderLe 1 (gaugeAct K G) := Iff.rfl

theorem formalRegularSingular_gaugeAct {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (hG : IsUnit G) : FormalRegularSingular (gaugeAct K G) ↔ FormalRegularSingular K := by
  constructor
  · rintro ⟨H, hH, hpole⟩; exact ⟨G * H, hG.mul hH, by rwa [← gaugeAct_mul K G H hG hH]⟩
  · rintro ⟨H, hH, hpole⟩
    have hinv : IsUnit (G⁻¹ * H) := (Matrix.isUnit_nonsing_inv_iff.mpr hG).mul hH
    refine ⟨G⁻¹ * H, hinv, ?_⟩
    rwa [gaugeAct_mul K G (G⁻¹ * H) hG hinv, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.one_mul]

/-- The `ℂ⟦z⟧`-lattice spanned by the columns of `G : Matrix (Fin r) (Fin r) ℂ⸨X⸩`. -/
def latticeOfMatrix {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : Set (Fin r → ℂ⸨X⸩) :=
  {v | ∃ u : Fin r → ℂ⸨X⸩, (∀ i, IsIntegralSeries (u i)) ∧ v = G *ᵥ u}

/-- A connection `∇_K` has at most simple poles on `latticeOfMatrix G` when `z • ∇_K` preserves it.
-/
def HasSimplePoleOnLattice {r : ℕ} (K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) : Prop :=
  ∀ v ∈ latticeOfMatrix G, (single (1 : ℤ) (1 : ℂ) • nabla K v) ∈ latticeOfMatrix G

theorem hasSimplePoleOnLattice_iff_hasPoleOrderLe_one {r : ℕ}
    {K G : Matrix (Fin r) (Fin r) ℂ⸨X⸩} (hG : IsUnit G) :
    HasSimplePoleOnLattice K G ↔ HasPoleOrderLe 1 (gaugeAct K G) := by
  have hd := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hinj : Function.Injective G.mulVec := fun u₁ u₂ h ↦ by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hd] using congrArg G⁻¹.mulVec h
  have hsmul : ∀ (c : ℂ⸨X⸩) (v : Fin r → ℂ⸨X⸩), c • (G *ᵥ v) = G *ᵥ (c • v) := fun c v ↦
    funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  constructor
  · intro hlat i j
    have hij := hlat (G *ᵥ Pi.single j (1 : ℂ⸨X⸩)) ⟨Pi.single j 1, fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa using isIntegralSeries_one
      · rw [Pi.single_eq_of_ne hk]; exact isIntegralSeries_zero, rfl⟩
    obtain ⟨w, hw, hweq⟩ := hij; rw [← nabla_gaugeAct K G hG, hsmul] at hweq
    have hi := congrFun (hinj hweq) i; simp only [Pi.smul_apply, smul_eq_mul, nabla_apply] at hi
    have hder : LaurentSeries.derivative ℂ ((Pi.single j (1 : ℂ⸨X⸩) : Fin r → ℂ⸨X⸩) i) = 0 := by
      by_cases hij' : i = j
      · subst hij'; simpa using derivative_one_eq_zero
      · simp [Pi.single_eq_of_ne hij']
    have hsum : ∑ k : Fin r, gaugeAct K G i k * (Pi.single j (1 : ℂ⸨X⸩) : Fin r → ℂ⸨X⸩) k =
        gaugeAct K G i j := by
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp
    rw [hder, zero_add, hsum] at hi
    exact (poleOrderLe_single_mul_iff (k := 1) (N := 1) (f := gaugeAct K G i j)).mp
      (by simpa [hi] using hw i)
  · rintro hpole v ⟨u, hu, rfl⟩
    refine ⟨single (1 : ℤ) (1 : ℂ) • nabla (gaugeAct K G) u, fun i ↦ ?_,
      by rw [← nabla_gaugeAct K G hG, hsmul]⟩
    simp only [Pi.smul_apply, smul_eq_mul, nabla_apply, mul_add, Finset.mul_sum]
    exact isIntegralSeries_add (isIntegralSeries_mul (isIntegralSeries_single (by omega) 1)
      (isIntegralSeries_derivative (hu i))) (isIntegralSeries_sum Finset.univ fun j _ ↦ by
      rw [← mul_assoc]
      exact isIntegralSeries_mul
        (by simpa using poleOrderLe_single_mul (k := 1) (N := 1) (hpole i j)) (hu j))

theorem formalRegularSingular_iff_lattice {r : ℕ} (K : Matrix (Fin r) (Fin r) ℂ⸨X⸩) :
    FormalRegularSingular K ↔
      ∃ G : Matrix (Fin r) (Fin r) ℂ⸨X⸩, IsUnit G ∧ HasSimplePoleOnLattice K G :=
  ⟨fun ⟨G, hG, h⟩ ↦ ⟨G, hG, (hasSimplePoleOnLattice_iff_hasPoleOrderLe_one hG).mpr h⟩,
   fun ⟨G, hG, h⟩ ↦ ⟨G, hG, (hasSimplePoleOnLattice_iff_hasPoleOrderLe_one hG).mp h⟩⟩

end PoleOrderAndRegularity

section LatticeReductionAndIwasawa

private lemma exists_least_int {P : ℤ → Prop} {M : ℤ} (hbdd : ∀ n, P n → M ≤ n) (hne : ∃ n, P n) :
    ∃ n₀ : ℤ, P n₀ ∧ ∀ n, P n → n₀ ≤ n := by
  classical
  obtain ⟨n₁, hn₁⟩ := hne; have hm : M ≤ n₁ := hbdd n₁ hn₁
  have hex : ∃ k : ℕ, P (M + k) := ⟨(n₁ - M).toNat, by convert hn₁ using 1; omega⟩
  refine ⟨M + Nat.find hex, Nat.find_spec hex, fun n hn ↦ ?_⟩
  have hMn : M ≤ n := hbdd n hn
  have hle : Nat.find hex ≤ (n - M).toNat := Nat.find_min' hex (by convert hn using 1; omega)
  omega

/-- Diagonal Laurent-monomial matrix `diag(z^{n_0}, …, z^{n_{r-1}})` over `ℂ⸨X⸩`. -/
def diagSingle {r : ℕ} (n : Fin r → ℤ) : Matrix (Fin r) (Fin r) ℂ⸨X⸩ :=
  Matrix.diagonal fun i ↦ single (n i) (1 : ℂ)

lemma diagSingle_def {r : ℕ} (n : Fin r → ℤ) :
    diagSingle n = Matrix.diagonal fun i ↦ single (n i) (1 : ℂ) := rfl

theorem diagSingle_mul_neg {r : ℕ} (n : Fin r → ℤ) :
    diagSingle n * diagSingle (fun i ↦ -n i) = 1 := Matrix.ext fun i j ↦ by
  by_cases hij : i = j
  · subst hij; simp [diagSingle, single_mul_single]
  · simp [diagSingle, hij]

theorem isUnit_diagSingle {r : ℕ} (n : Fin r → ℤ) : IsUnit (diagSingle n) :=
  isUnit_iff_exists_inv.mpr ⟨diagSingle (fun i ↦ -n i), diagSingle_mul_neg n⟩

theorem inv_diagSingle {r : ℕ} (n : Fin r → ℤ) :
    (diagSingle n)⁻¹ = diagSingle (fun i ↦ -n i) := Matrix.inv_eq_right_inv (diagSingle_mul_neg n)

theorem isLaurentPoly_diagSingle {r : ℕ} (n : Fin r → ℤ) (i j : Fin r) :
    IsLaurentPoly (diagSingle n i j) := by
  by_cases hij : i = j
  · subst hij; rw [diagSingle, Matrix.diagonal_apply_eq]; exact isLaurentPoly_single (n i) 1
  · simp [diagSingle, hij]

theorem diagSingle_inv_mul_matDeriv {r : ℕ} (n : Fin r → ℤ) (i j : Fin r) :
    ((diagSingle n)⁻¹ * matDeriv (diagSingle n)) i j =
      if i = j then single (-1 : ℤ) ((n i : ℂ)) else 0 := by
  rw [inv_diagSingle, diagSingle, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [matDeriv_apply, diagSingle, Matrix.diagonal_apply_eq, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single, Ring.choose_one_right, Nat.cast_one, single_mul_single]
    simp [show -(n i) + (n i - 1) = -1 by ring]
  · simp [matDeriv_apply, diagSingle, hij]

private lemma strictlyUpper_pow_eq_zero {r : ℕ} {N : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hN : ∀ j i : Fin r, ¬ j < i → N j i = 0) :
    ∀ k : ℕ, ∀ j i : Fin r, i.1 < j.1 + k → (N ^ k) j i = 0 := fun k ↦ by
  induction k with
  | zero => intro j i hij; simp [Matrix.one_apply_ne (show j ≠ i from fun h ↦ by subst h; omega)]
  | succ k ih =>
    intro j i hij; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m < i
    · have hm' : m.1 < i.1 := hm; rw [ih j m (by omega), zero_mul]
    · rw [hN m i hm, mul_zero]

private lemma unitriangular_inv_eq_geom_sum {r : ℕ} {B N : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hB : B = 1 - N) (hN : ∀ j i : Fin r, ¬ j < i → N j i = 0) :
    IsUnit B ∧ B⁻¹ = ∑ k ∈ Finset.range r, N ^ k := by
  have hNr : N ^ r = 0 := Matrix.ext fun j i ↦ strictlyUpper_pow_eq_zero hN r j i (by omega)
  let S : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := ∑ k ∈ Finset.range r, N ^ k
  have hmul : (1 - N) * S = 1 := calc
    (1 - N) * S = S - N * S := by rw [sub_mul, one_mul]
    _ = (∑ k ∈ Finset.range r, N ^ k) - (∑ k ∈ Finset.range r, N ^ (k + 1)) := by
          simp only [S, Finset.mul_sum, pow_succ']
    _ = 1 - N ^ r := by
          rcases r with _ | r'
          · exact Subsingleton.elim _ _
          · rw [Finset.sum_range_succ' (fun k ↦ N ^ k), Finset.sum_range_succ (fun k ↦ N ^ (k + 1))]
            simp only [pow_zero]; abel
    _ = 1 := by rw [hNr, sub_zero]
  rw [← hB] at hmul
  exact ⟨(Matrix.isUnit_iff_isUnit_det B).mpr (Matrix.isUnit_det_of_right_inverse hmul),
    Matrix.inv_eq_right_inv hmul⟩

private lemma isLaurentPoly_unitriangular_inv {r : ℕ} {B N : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hB : B = 1 - N) (hN : ∀ j i : Fin r, ¬ j < i → N j i = 0)
    (hpoly : ∀ j i : Fin r, IsLaurentPoly (N j i)) :
    ∀ j i : Fin r, IsLaurentPoly (B⁻¹ j i) := by
  have hinv := (unitriangular_inv_eq_geom_sum hB hN).2
  have hpow : ∀ k : ℕ, ∀ j i : Fin r, IsLaurentPoly ((N ^ k) j i) := fun k ↦ by
    induction k with
    | zero =>
      intro j i; by_cases hij : j = i
      · subst hij; simp
      · rw [pow_zero, Matrix.one_apply_ne hij]; exact isLaurentPoly_zero
    | succ k ih =>
      intro j i; rw [pow_succ, Matrix.mul_apply]
      exact isLaurentPoly_sum Finset.univ fun m _ ↦ isLaurentPoly_mul (ih j m) (hpoly m i)
  intro j i; rw [hinv]; simp only [Matrix.sum_apply]
  exact isLaurentPoly_sum (Finset.range r) fun k _ ↦ hpow k j i

private lemma colRel_to_mul {r : ℕ} {V' W : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    {n : Fin r → ℤ} {b : ∀ j i : Fin r, j < i → ℂ⸨X⸩}
    (heq : ∀ i : Fin r, single (n i) (1 : ℂ) • V'.col i =
      W.col i - ∑ j : Fin r, if h : j < i then b j i h • W.col j else 0) :
    V' * diagSingle n = W * (1 - Matrix.of fun j i ↦ if h : j < i then b j i h else 0) := by
  refine Matrix.ext fun k i ↦ ?_; have hki := congrFun (heq i) k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply, Matrix.col_apply] at hki
  rw [diagSingle, Matrix.mul_diagonal, mul_comm, hki, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, sub_right_inj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hji : j < i <;> simp [hji, mul_comm]

private lemma frame_step {r : ℕ} (V' : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (hV' : IsUnit V')
    (m : ℕ) (hm : m ≤ r) :
    ∃ (n : Fin m → ℤ) (b : ∀ j i : Fin m, j < i → ℂ⸨X⸩) (w : Fin m → (Fin r → ℂ⸨X⸩)),
      (∀ j i (h : j < i), ∀ k ≥ 0, (b j i h).coeff k = 0) ∧ (∀ i t, IsIntegralSeries (w i t)) ∧
      (∀ i : Fin m, single (n i) (1 : ℂ) • V'.col ⟨i.1, by omega⟩ =
        w i - ∑ j : Fin m, if h : j < i then b j i h • w j else 0) ∧
      (∀ i : Fin m, ∀ k ≤ i, w k ∈ Submodule.span ℂ⸨X⸩
        (Set.range fun j : {j : Fin m // j ≤ i} ↦ V'.col ⟨j.1.1, by omega⟩)) ∧
      (∀ i : Fin m, ∀ n' : ℤ, ∀ u : Fin r → ℂ⸨X⸩, (∀ t, IsIntegralSeries (u t)) →
        ∀ c : Fin m → ℂ⸨X⸩, (∀ j, ¬ j < i → c j = 0) →
        single n' (1 : ℂ) • V'.col ⟨i.1, by omega⟩ = u - ∑ j : Fin m, c j • w j → n i ≤ n') := by
  induction m with
  | zero => exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0,
      fun j ↦ j.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨n₀, b₀, w₀, hb₀, hw₀, heq₀, hspan₀, hmin₀⟩ := ih (Nat.le_of_succ_le hm)
    let im : Fin r := ⟨m, hm⟩
    have hspan_mem : ∀ j : Fin m, w₀ j ∈ Submodule.span ℂ⸨X⸩
        (Set.range fun k : Fin m ↦ V'.col ⟨k.1, by omega⟩) := fun j ↦
      Submodule.span_mono (by rintro _ ⟨⟨k, _⟩, rfl⟩; exact ⟨k, rfl⟩) (hspan₀ j j le_rfl)
    let S : Set ℤ := {n : ℤ | ∃ u : Fin r → ℂ⸨X⸩, (∀ t, IsIntegralSeries (u t)) ∧
      ∃ c : Fin m → ℂ⸨X⸩, single n (1 : ℂ) • V'.col im = u - ∑ j : Fin m, c j • w₀ j}
    have hSne : S.Nonempty := by
      let N : ℤ := ∑ t : Fin r, (-(V' t im).order).toNat
      refine ⟨N, single N (1 : ℂ) • V'.col im, fun t k hk ↦ ?_, 0, by simp⟩
      simp only [Pi.smul_apply, smul_eq_mul, coeff_single_mul, one_mul, Matrix.col_apply]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      have hNt := Finset.single_le_sum (f := fun t : Fin r ↦ (-(V' t im).order).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
      have : ((-(V' t im).order).toNat : ℤ) ≤ N := by dsimp only [N]; exact_mod_cast hNt
      omega
    have hSbdd : ∀ n ∈ S, -(∑ t : Fin r, (-((V'⁻¹ im t).order)).toNat : ℤ) ≤ n := by
      intro n ⟨u, hu, c, hrel⟩
      let M : ℤ := -(∑ t : Fin r, (-((V'⁻¹ im t).order)).toNat : ℤ)
      have hrow_col : ∀ k : Fin r, ∑ t : Fin r, V'⁻¹ im t * V' t k = if im = k then 1 else 0 :=
        fun k ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
          (Matrix.nonsing_inv_mul V' ((Matrix.isUnit_iff_isUnit_det V').mp hV')) im) k
      have hvanish_w : ∀ j : Fin m, ∑ t : Fin r, V'⁻¹ im t * w₀ j t = 0 := fun j ↦ by
        let φ : (Fin r → ℂ⸨X⸩) →ₗ[ℂ⸨X⸩] ℂ⸨X⸩ :=
          { toFun := fun v ↦ ∑ t : Fin r, V'⁻¹ im t * v t
            map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun s x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring }
        refine (LinearMap.mem_ker (f := φ)).mp ((Submodule.span_le.mpr ?_) (hspan_mem j))
        rintro _ ⟨k, rfl⟩; change φ (V'.col ⟨k.1, by omega⟩) = 0
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply]
        rw [hrow_col ⟨k.1, by omega⟩, ite_eq_right]
        intro h; have := k.isLt; have := congrArg Fin.val h; simp [im] at this; omega
      have hdot := congrArg (fun v : Fin r → ℂ⸨X⸩ ↦ ∑ t : Fin r, V'⁻¹ im t * v t) hrel
      have hLHS : ∑ t : Fin r, V'⁻¹ im t * (single n (1 : ℂ) • V'.col im) t = single n (1 : ℂ) := by
        rw [show ∑ t : Fin r, V'⁻¹ im t * (single n (1 : ℂ) • V'.col im) t =
          single n (1 : ℂ) * ∑ t : Fin r, V'⁻¹ im t * V' t im by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]; ring]
        rw [hrow_col im, ite_eq_left rfl, mul_one]
      have hRHS : ∑ t : Fin r, V'⁻¹ im t * (u - ∑ j : Fin m, c j • w₀ j) t =
          ∑ t : Fin r, V'⁻¹ im t * u t := by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, sub_eq_self]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [show ∑ t : Fin r, V'⁻¹ im t * (c j * w₀ j t) = c j * ∑ t : Fin r, V'⁻¹ im t * w₀ j t by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring, hvanish_w j, mul_zero]
      rw [hLHS, hRHS] at hdot; by_contra hlt; have hnM : n < M := not_le.mp hlt
      have hcoeff := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff n) hdot
      have hzero : (∑ t : Fin r, V'⁻¹ im t * u t).coeff n = 0 := by
        refine (poleOrderLe_sum Finset.univ fun t _ ↦ ?_) n (by omega)
        have hAt : PoleOrderLe (-M) (V'⁻¹ im t) := fun k hk ↦ by
          apply HahnSeries.coeff_eq_zero_of_lt_order
          have hMt := Finset.single_le_sum (f := fun s : Fin r ↦ (-((V'⁻¹ im s).order)).toNat)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
          have hle : M ≤ -((-((V'⁻¹ im t).order)).toNat : ℤ) := by
            dsimp only [M]; linarith [Int.ofNat_le.mpr hMt]
          omega
        intro k hk; exact (poleOrderLe_mul hAt (poleOrderLe_zero_iff.mpr (hu t))) k (by omega)
      rw [hzero, coeff_single_same] at hcoeff; exact one_ne_zero hcoeff
    obtain ⟨n_m, hnm_mem, hnm_min⟩ := exists_least_int hSbdd hSne
    obtain ⟨u_m, hu_m, c_m, hc_m⟩ := hnm_mem
    let b_col : Fin m → ℂ⸨X⸩ := fun j ↦ polarPart (c_m j)
    let r_col : Fin m → ℂ⸨X⸩ := fun j ↦ integralProj ℂ (c_m j)
    let w_m : Fin r → ℂ⸨X⸩ := u_m - ∑ j : Fin m, r_col j • w₀ j
    have hw_m_int : ∀ t, IsIntegralSeries (w_m t) := fun t ↦ by
      refine isIntegralSeries_sub (hu_m t) ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact isIntegralSeries_sum Finset.univ fun j _ ↦ isIntegralSeries_mul
        (fun k hk ↦ by rw [coeff_integralProj, ite_eq_right (not_le.mpr hk)]) (hw₀ j t)
    have hc_split : ∀ j : Fin m, c_m j = b_col j + r_col j := fun j ↦
      (polarProj_add_integralProj_apply ℂ (c_m j)).symm
    have heq_m : single n_m (1 : ℂ) • V'.col im = w_m - ∑ j : Fin m, b_col j • w₀ j := by
      rw [hc_m]; refine funext fun t ↦ ?_; simp only [w_m, Pi.sub_apply]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc_split, add_mul,
        Finset.sum_add_distrib]; ring
    let n' : Fin (m + 1) → ℤ := Fin.snoc n₀ n_m
    let w' : Fin (m + 1) → (Fin r → ℂ⸨X⸩) := Fin.snoc w₀ w_m
    let b' : ∀ j i : Fin (m + 1), j < i → ℂ⸨X⸩ := fun j i hij ↦
      if hi : i.1 < m then b₀ ⟨j.1, lt_of_lt_of_le hij (Nat.le_of_lt hi)⟩ ⟨i.1, hi⟩ hij
      else b_col ⟨j.1, by have := i.isLt; have : j.1 < i.1 := hij; omega⟩
    refine ⟨n', b', w', ?_, ?_, ?_, ?_, ?_⟩
    · intro j i hij k hk; simp only [b']; split_ifs with hi
      · exact hb₀ _ _ hij k hk
      · rw [coeff_polarPart, ite_eq_right (not_lt.mpr hk)]
    · intro i t; induction i using Fin.lastCases with
      | last => simpa [w'] using hw_m_int t
      | cast j => simpa [w'] using hw₀ j t
    · intro i; induction i using Fin.lastCases with
      | last =>
        have hcol : V'.col ⟨(Fin.last m).1, by omega⟩ = V'.col im := rfl
        simp only [n', w', Fin.snoc_last]; rw [hcol, heq_m]; congr 1
        rw [Fin.sum_univ_castSucc, dite_eq_right (lt_irrefl _), add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [dite_eq_left (Fin.castSucc_lt_last j), Fin.snoc_castSucc]; simp [b']
      | cast j =>
        have hcol : V'.col ⟨j.castSucc.1, by omega⟩ = V'.col ⟨j.1, by omega⟩ := rfl
        simp only [n', w', Fin.snoc_castSucc]; rw [hcol, heq₀ j]; congr 1
        rw [Fin.sum_univ_castSucc, dite_eq_right (not_lt.mpr (Fin.castSucc_lt_last j).le), add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkj : k < j
        · rw [dite_eq_left hkj, dite_eq_left (Fin.castSucc_lt_castSucc_iff.mpr hkj),
            Fin.snoc_castSucc]; simp [b', j.isLt]
        · rw [dite_eq_right hkj, dite_eq_right (fun h ↦ hkj (Fin.castSucc_lt_castSucc_iff.mp h))]
    · intro i; induction i using Fin.lastCases with
      | last =>
        intro k _; by_cases hk_last : k = Fin.last m
        · subst hk_last; simp only [w', Fin.snoc_last]
          rw [show w_m = single n_m (1 : ℂ) • V'.col im + ∑ j : Fin m, b_col j • w₀ j by
            rw [heq_m]; abel]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨Fin.last m, le_rfl⟩, rfl⟩))
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.span_mono
              (by rintro _ ⟨l, rfl⟩; exact ⟨⟨l.castSucc, Fin.le_last _⟩, rfl⟩) (hspan_mem j)))
        · obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_last; simp only [w', Fin.snoc_castSucc]
          exact Submodule.span_mono
            (by rintro _ ⟨l, rfl⟩; exact ⟨⟨l.castSucc, Fin.le_last _⟩, rfl⟩) (hspan_mem k₀)
      | cast i =>
        intro k hk
        have hkne : k ≠ Fin.last m := fun h ↦ by
          have hk' : k.1 ≤ i.1 := by simpa [Fin.le_def] using hk
          have heqv : k.1 = m := by simpa [Fin.val_last] using congrArg Fin.val h
          have := i.isLt; omega
        obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hkne; simp only [w', Fin.snoc_castSucc]
        refine Submodule.span_mono ?_ (hspan₀ i k₀ (Fin.castSucc_le_castSucc_iff.mp hk))
        rintro _ ⟨⟨l, hl⟩, rfl⟩; exact ⟨⟨l.castSucc, Fin.castSucc_le_castSucc_iff.mpr hl⟩, rfl⟩
    · intro i n'' u'' hu'' c'' hc'' hrel''
      induction i using Fin.lastCases with
      | last =>
        have hcol : V'.col ⟨(Fin.last m).1, by omega⟩ = V'.col im := rfl
        rw [hcol] at hrel''; dsimp only [n']; rw [Fin.snoc_last]
        refine hnm_min n'' ⟨u'', hu'', fun j ↦ c'' j.castSucc, ?_⟩
        rw [hrel'']; congr 1
        rw [Fin.sum_univ_castSucc, hc'' (Fin.last m) (lt_irrefl _), zero_smul, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [w']
      | cast j =>
        have hcol : V'.col ⟨j.castSucc.1, by omega⟩ = V'.col ⟨j.1, by omega⟩ := rfl
        rw [hcol] at hrel''; dsimp only [n']; rw [Fin.snoc_castSucc]
        refine hmin₀ j n'' u'' hu'' (fun k ↦ c'' k.castSucc)
          (fun k hk ↦ hc'' k.castSucc (fun h ↦ hk (Fin.castSucc_lt_castSucc_iff.mp h))) ?_
        rw [hrel'']; congr 1
        rw [Fin.sum_univ_castSucc,
          hc'' (Fin.last m) (not_lt.mpr (Fin.castSucc_lt_last j).le), zero_smul, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [w']

/-- **Triangular lattice reduction over `ℂ((z))`**: given `V' ∈ GL_r(ℂ((z)))`, construct
`n : Fin r → ℤ`, strictly upper-triangular `b_{ji} ∈ z⁻¹ ℂ[z⁻¹]`, and `W ∈ GL_r(ℂ⟦z⟧)`
such that `z^{n_i} v'_i = w_i - ∑_{j < i} b_{ji} w_j`. -/
theorem triangularLatticeReduction {r : ℕ} (V' : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (hV' : IsUnit V') :
    ∃ (n : Fin r → ℤ) (b : ∀ j i : Fin r, j < i → ℂ⸨X⸩) (W : Matrix (Fin r) (Fin r) ℂ⸨X⸩),
      IsUnit W ∧ (∀ j i (h : j < i), ∀ m ≥ 0, (b j i h).coeff m = 0) ∧
      (∀ i j, IsIntegralSeries (W i j)) ∧ (∀ i j, IsIntegralSeries (W⁻¹ i j)) ∧
      (∀ i : Fin r, single (n i) (1 : ℂ) • V'.col i =
        W.col i - ∑ j : Fin r, if h : j < i then b j i h • W.col j else 0) := by
  obtain ⟨n, b, w, hb, hw_int, heq, _, hmin⟩ := frame_step V' hV' r le_rfl
  let W : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := Matrix.of fun k i ↦ w i k
  have heqW : ∀ i : Fin r, single (n i) (1 : ℂ) • V'.col i =
      W.col i - ∑ j : Fin r, if h : j < i then b j i h • W.col j else 0 :=
    fun i ↦ by simpa [show ∀ j, W.col j = w j from fun _ ↦ funext fun _ ↦ rfl] using heq i
  let N : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := Matrix.of fun j i ↦ if h : j < i then b j i h else 0
  let B : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := 1 - N
  have hV'D : V' * diagSingle n = W * B := colRel_to_mul heqW
  have hB : IsUnit B := (unitriangular_inv_eq_geom_sum rfl fun _ _ h ↦ dite_eq_right h).1
  have hW : IsUnit W := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hV'D ▸ hV'.mul (isUnit_diagSingle n))
    rw [Matrix.det_mul] at hd
    exact (Matrix.isUnit_iff_isUnit_det W).mpr (isUnit_of_mul_isUnit_left hd)
  have hWinv_int : ∀ i j, IsIntegralSeries (W⁻¹ i j) := by
    classical
    intro i₀ k; by_contra hnot
    let bad : Finset (Fin r) := Finset.univ.filter fun j ↦ ¬ IsIntegralSeries (W⁻¹ j k)
    have hbad_ne : bad.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
    let iMax : Fin r := bad.max' hbad_ne
    have hiMax_not : ¬ IsIntegralSeries (W⁻¹ iMax k) :=
      (Finset.mem_filter.mp (Finset.max'_mem bad hbad_ne)).2
    have hiMax_gt : ∀ j : Fin r, iMax < j → IsIntegralSeries (W⁻¹ j k) := fun j hj ↦ by
      by_contra hjnot
      exact (not_le.mpr hj)
        (Finset.le_max' bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjnot⟩))
    let e : Fin r → ℂ⸨X⸩ := fun j ↦ W⁻¹ j k
    have hWe : ∑ j : Fin r, e j • w j = Pi.single k (1 : ℂ⸨X⸩) := funext fun t ↦ by
      have hWW := congrFun (congrFun (Matrix.mul_nonsing_inv W
        ((Matrix.isUnit_iff_isUnit_det W).mp hW)) t) k
      simp only [Matrix.mul_apply, Matrix.one_apply, W, Matrix.of_apply] at hWW
      simpa [e, Pi.single_apply, mul_comm, eq_comm] using hWW.symm
    have he_ne : e iMax ≠ 0 := fun h0 ↦
      hiMax_not (by have h0' : W⁻¹ iMax k = 0 := h0; rw [h0']; exact isIntegralSeries_zero)
    have hord_neg : (e iMax).order < 0 := by
      by_contra hge
      exact hiMax_not fun m hm ↦ HahnSeries.coeff_eq_zero_of_lt_order
        (lt_of_lt_of_le hm (not_lt.mp hge))
    let p : ℂ⟦X⟧ := (e iMax).powerSeriesPart
    have hp0 : PowerSeries.constantCoeff p ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
        Nat.cast_zero, add_zero]; exact HahnSeries.coeff_order_eq_zero.not.mpr he_ne
    obtain ⟨q, hq⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr hp0)).exists_left_inv
    have hq_int : IsIntegralSeries (q : ℂ⸨X⸩) :=
      isIntegralSeries_iff_exists_powerSeries.mpr ⟨q, rfl⟩
    have hqp : (q : ℂ⸨X⸩) * e iMax = single (e iMax).order (1 : ℂ) := calc
      (q : ℂ⸨X⸩) * e iMax = (q : ℂ⸨X⸩) * (single (e iMax).order (1 : ℂ) * (p : ℂ⸨X⸩)) := by
            rw [LaurentSeries.single_order_mul_powerSeriesPart]
      _ = single (e iMax).order (1 : ℂ) * ((q * p : ℂ⟦X⟧) : ℂ⸨X⸩) := by
            rw [PowerSeries.coe_mul]; ring
      _ = single (e iMax).order (1 : ℂ) := by rw [hq, PowerSeries.coe_one, mul_one]
    have hsum_le_int : ∀ t, IsIntegralSeries ((∑ j ∈ Finset.univ.filter (· ≤ iMax),
        e j • w j) t) := fun t ↦ by
      have hsplit : ∑ j ∈ Finset.univ.filter (· ≤ iMax), e j • w j =
          Pi.single k (1 : ℂ⸨X⸩) - ∑ j ∈ Finset.univ.filter (iMax < ·), e j • w j := by
        rw [← hWe]; refine eq_sub_of_add_eq ?_
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ (not_le.mpr h2) h1)]
        refine Finset.sum_congr (by ext j; simp [le_or_gt]) fun _ _ ↦ rfl
      rw [hsplit]; refine isIntegralSeries_sub ?_ (by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact isIntegralSeries_sum _ fun j hj ↦
          isIntegralSeries_mul (hiMax_gt j (Finset.mem_filter.mp hj).2) (hw_int j t))
      by_cases htk : t = k
      · subst htk; simpa using isIntegralSeries_one
      · rw [Pi.single_eq_of_ne htk]; exact isIntegralSeries_zero
    let u₀ : Fin r → ℂ⸨X⸩ := (q : ℂ⸨X⸩) • ∑ j ∈ Finset.univ.filter (· ≤ iMax), e j • w j
    have hu₀_int : ∀ t, IsIntegralSeries (u₀ t) :=
      fun t ↦ isIntegralSeries_mul hq_int (hsum_le_int t)
    have hsplit_iMax : ∑ j ∈ Finset.univ.filter (· ≤ iMax), e j • w j =
        e iMax • w iMax + ∑ j ∈ Finset.univ.filter (· < iMax), e j • w j := by
      have hmem : iMax ∈ Finset.univ.filter (· ≤ iMax) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ iMax, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1; refine Finset.sum_congr (by
        ext j
        simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.ne, hlt.le⟩⟩) fun _ _ ↦ rfl
    have hrel_S : single (n iMax + (e iMax).order) (1 : ℂ) • V'.col ⟨iMax.1, iMax.isLt⟩ =
        u₀ - ∑ j : Fin r, (if h : j < iMax then
          (q : ℂ⸨X⸩) * (e j + e iMax * b j iMax h) else 0) • w j := funext fun t ↦ by
      have h1 : (single (n iMax + (e iMax).order) (1 : ℂ) • V'.col ⟨iMax.1, iMax.isLt⟩) t =
          (q : ℂ⸨X⸩) * (e iMax * (single (n iMax) (1 : ℂ) * V' t iMax)) := by
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
        calc single (n iMax + (e iMax).order) (1 : ℂ) * V' t iMax
            = single (e iMax).order (1 : ℂ) * single (n iMax) (1 : ℂ) * V' t iMax := by
              rw [single_mul_single, one_mul, add_comm]
          _ = (q : ℂ⸨X⸩) * (e iMax * (single (n iMax) (1 : ℂ) * V' t iMax)) := by rw [← hqp]; ring
      have h2 : single (n iMax) (1 : ℂ) * V' t iMax =
          w iMax t - ∑ j : Fin r, if h : j < iMax then b j iMax h * w j t else 0 := by
        have ht := congrFun (heq iMax) t
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.sub_apply,
          Finset.sum_apply] at ht
        rw [ht]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j < iMax <;> simp [hj]
      rw [h1, h2]
      simp only [u₀, hsplit_iMax, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
        smul_eq_mul, Finset.sum_filter]
      simp_rw [apply_ite (fun v : Fin r → ℂ⸨X⸩ ↦ v t), Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hLHS_Dist : (q : ℂ⸨X⸩) * (e iMax *
            (w iMax t - ∑ j : Fin r, if h : j < iMax then b j iMax h * w j t else 0)) =
          (q : ℂ⸨X⸩) * (e iMax * w iMax t) -
            ∑ x : Fin r, (q : ℂ⸨X⸩) *
              (e iMax * (if h : x < iMax then b x iMax h * w x t else 0)) := by
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      have hRHS_Dist : (q : ℂ⸨X⸩) * (e iMax * w iMax t +
            ∑ x : Fin r, if x < iMax then e x * w x t else 0) =
          (q : ℂ⸨X⸩) * (e iMax * w iMax t) +
            ∑ x : Fin r, (q : ℂ⸨X⸩) * (if x < iMax then e x * w x t else 0) := by
        rw [mul_add, Finset.mul_sum]
      have htail : ∑ x : Fin r, (q : ℂ⸨X⸩) * (if x < iMax then e x * w x t else 0) +
          ∑ x : Fin r, (q : ℂ⸨X⸩) * (e iMax * (if h : x < iMax then b x iMax h * w x t else 0)) =
          ∑ x : Fin r, (if h : x < iMax then (q : ℂ⸨X⸩) * (e x + e iMax * b x iMax h) else 0) *
            w x t := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j < iMax
        · simp only [hj, ↓reduceIte, ↓reduceDIte]; ring
        · simp only [hj, ↓reduceIte, ↓reduceDIte, mul_zero, add_zero, zero_mul]
      rw [hLHS_Dist, hRHS_Dist, ← htail]; ring
    have hle_min := hmin iMax (n iMax + (e iMax).order) u₀ hu₀_int
      (fun j ↦ if h : j < iMax then (q : ℂ⸨X⸩) * (e j + e iMax * b j iMax h) else 0)
      (fun j hj ↦ dite_eq_right hj) hrel_S
    omega
  exact ⟨n, b, W, hW, hb, fun i j ↦ hw_int j i, hWinv_int, heqW⟩

private lemma diag_mul_upper_diag {r : ℕ} {B₁ B₂ : Matrix (Fin r) (Fin r) ℂ⸨X⸩}
    (hB₁_diag : ∀ i : Fin r, B₁ i i = 1) (hB₁_low : ∀ i j : Fin r, j < i → B₁ i j = 0)
    (hB₂_diag : ∀ i : Fin r, B₂ i i = 1) (hB₂_low : ∀ i j : Fin r, j < i → B₂ i j = 0)
    (d : Fin r → ℤ) (i : Fin r) : (B₁ * diagSingle d * B₂) i i = single (d i) (1 : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hB₁_diag i, hB₂_diag i, diagSingle]
    · intro k _ hki; by_cases hlt : i < k
      · simp [diagSingle, hki]
      · rw [hB₁_low i k (lt_of_le_of_ne (not_lt.mp hlt) hki), zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro k _ hki; by_cases hlt : i < k
    · rw [hB₂_low k i hlt, mul_zero]
    · have hleft : (B₁ * diagSingle d) i k = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hlk : l = k
        · subst hlk; rw [hB₁_low i l (lt_of_le_of_ne (not_lt.mp hlt) hki), zero_mul]
        · simp [diagSingle, hlk]
      rw [hleft, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma unitriangular_inv_polar {r : ℕ} (hr : 0 < r) {b : ∀ j i : Fin r, j < i → ℂ⸨X⸩}
    (hb : ∀ j i (h : j < i), ∀ m ≥ 0, (b j i h).coeff m = 0) :
    let N : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := Matrix.of fun j i ↦ if h : j < i then b j i h else 0
    let B : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := 1 - N
    let Ninv : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := ∑ k ∈ Finset.Ico 1 r, N ^ k
    IsUnit B ∧ B⁻¹ = 1 + Ninv ∧ (∀ j i, ∀ m ≥ 0, (N j i).coeff m = 0) ∧
      (∀ j i, ∀ m ≥ 0, (Ninv j i).coeff m = 0) ∧
      (∀ j i : Fin r, ¬ j < i → N j i = 0) ∧ (∀ j i : Fin r, ¬ j < i → Ninv j i = 0) := by
  intro N B Ninv
  have hN_strict : ∀ j i : Fin r, ¬ j < i → N j i = 0 := fun _ _ h ↦ dite_eq_right h
  obtain ⟨hB, hBinv⟩ := unitriangular_inv_eq_geom_sum rfl hN_strict
  have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hBinv_split : B⁻¹ = 1 + Ninv := by rw [hBinv, hrange, Finset.sum_insert (by simp), pow_zero]
  have hN_pol : ∀ j i, ∀ m ≥ 0, (N j i).coeff m = 0 := fun j i m hm ↦ by
    by_cases hij : j < i <;> simp [N, hij, hb, hm]
  have hpow_pol : ∀ k ≥ 1, ∀ j i, ∀ m ≥ 0, ((N ^ k) j i).coeff m = 0 := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · simpa using hN_pol
      · intro j i m hm; rw [pow_succ, Matrix.mul_apply, coeff_sum]
        exact Finset.sum_eq_zero fun l _ ↦ mul_mem_polarSubmodule (ih hkpos j l) (hN_pol l i) m hm
  have hNinv_pol : ∀ j i, ∀ m ≥ 0, (Ninv j i).coeff m = 0 := fun j i m hm ↦ by
    simp only [Ninv, Matrix.sum_apply, coeff_sum]
    exact Finset.sum_eq_zero fun k hk ↦ hpow_pol k (Finset.mem_Ico.mp hk).1 j i m hm
  have hNinv_strict : ∀ j i : Fin r, ¬ j < i → Ninv j i = 0 := fun j i _ ↦ by
    simp only [Ninv, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k hk ↦
      strictlyUpper_pow_eq_zero hN_strict k j i (by have := (Finset.mem_Ico.mp hk).1; omega)
  exact ⟨hB, hBinv_split, hN_pol, hNinv_pol, hN_strict, hNinv_strict⟩

/-- Uniqueness of the triangular lattice reduction over `ℂ((z))`. -/
theorem triangularLatticeReduction_unique {r : ℕ} (V' : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (_hV' : IsUnit V') {n n' : Fin r → ℤ}
    {b : ∀ j i : Fin r, j < i → ℂ⸨X⸩} {b' : ∀ j i : Fin r, j < i → ℂ⸨X⸩}
    {W W' : Matrix (Fin r) (Fin r) ℂ⸨X⸩} (hW : IsUnit W) (hW' : IsUnit W')
    (hb : ∀ j i (h : j < i), ∀ m ≥ 0, (b j i h).coeff m = 0)
    (hb' : ∀ j i (h : j < i), ∀ m ≥ 0, (b' j i h).coeff m = 0)
    (hW_int : ∀ i j, IsIntegralSeries (W i j)) (hWinv_int : ∀ i j, IsIntegralSeries (W⁻¹ i j))
    (hW'_int : ∀ i j, IsIntegralSeries (W' i j)) (hW'inv_int : ∀ i j, IsIntegralSeries (W'⁻¹ i j))
    (heq : ∀ i : Fin r, single (n i) (1 : ℂ) • V'.col i =
      W.col i - ∑ j : Fin r, if h : j < i then b j i h • W.col j else 0)
    (heq' : ∀ i : Fin r, single (n' i) (1 : ℂ) • V'.col i =
      W'.col i - ∑ j : Fin r, if h : j < i then b' j i h • W'.col j else 0) :
    n = n' ∧ (∀ j i (h : j < i), b j i h = b' j i h) ∧ W = W' := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨funext fun i ↦ i.elim0, fun j ↦ j.elim0, Subsingleton.elim _ _⟩
  let N : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := Matrix.of fun j i ↦ if h : j < i then b j i h else 0
  let N' : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := Matrix.of fun j i ↦ if h : j < i then b' j i h else 0
  let B : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := 1 - N
  let B' : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := 1 - N'
  let Ninv : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := ∑ k ∈ Finset.Ico 1 r, N ^ k
  let N'inv : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := ∑ k ∈ Finset.Ico 1 r, N' ^ k
  obtain ⟨hB, hBinv_split, _, hNinv_pol, hN_strict, hNinv_strict⟩ := unitriangular_inv_polar hr hb
  obtain ⟨hB', hB'inv_split, hN'_pol, _, hN'_strict, hN'inv_strict⟩ :=
    unitriangular_inv_polar hr hb'
  have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdW' := (Matrix.isUnit_iff_isUnit_det W').mp hW'
  have hVD : V' * diagSingle n = W * B := colRel_to_mul heq
  have hVD' : V' * diagSingle n' = W' * B' := colRel_to_mul heq'
  let M : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := W'⁻¹ * W
  let Minv : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := W⁻¹ * W'
  have hM_int : ∀ i j, IsIntegralSeries (M i j) := fun i j ↦ by
    dsimp only [M]; rw [Matrix.mul_apply]; exact isIntegralSeries_sum Finset.univ fun k _ ↦
      isIntegralSeries_mul (hW'inv_int i k) (hW_int k j)
  have hMinv_int : ∀ i j, IsIntegralSeries (Minv i j) := fun i j ↦ by
    dsimp only [Minv]; rw [Matrix.mul_apply]; exact isIntegralSeries_sum Finset.univ fun k _ ↦
      isIntegralSeries_mul (hWinv_int i k) (hW'_int k j)
  have hrel_gen : ∀ {W₁ W₂ B₁ B₂ : Matrix (Fin r) (Fin r) ℂ⸨X⸩} {d₁ d₂ : Fin r → ℤ},
      IsUnit W₂.det → IsUnit B₁.det → V' * diagSingle d₁ = W₁ * B₁ →
      V' * diagSingle d₂ = W₂ * B₂ → W₂⁻¹ * W₁ = B₂ * diagSingle (fun i ↦ d₁ i - d₂ i) * B₁⁻¹ :=
    fun {W₁ W₂ B₁ B₂ d₁ d₂} hd₂ hdB₁ h1 h2 ↦ by
      have hd_mul : diagSingle (fun i ↦ -d₂ i) * diagSingle d₁ =
          diagSingle (fun i ↦ d₁ i - d₂ i) := Matrix.ext fun i j ↦ by
        by_cases hij : i = j <;> simp [diagSingle, hij, single_mul_single, sub_eq_add_neg, add_comm]
      have hV2 : V' = W₂ * B₂ * diagSingle (fun i ↦ -d₂ i) := calc
        V' = V' * (diagSingle d₂ * diagSingle (fun i ↦ -d₂ i)) := by
              rw [diagSingle_mul_neg, Matrix.mul_one]
        _ = (V' * diagSingle d₂) * diagSingle (fun i ↦ -d₂ i) := by rw [Matrix.mul_assoc]
        _ = W₂ * B₂ * diagSingle (fun i ↦ -d₂ i) := by rw [h2]
      calc W₂⁻¹ * W₁ = W₂⁻¹ * (W₁ * (B₁ * B₁⁻¹)) := by
              rw [Matrix.mul_nonsing_inv B₁ hdB₁, Matrix.mul_one]
        _ = W₂⁻¹ * (V' * diagSingle d₁ * B₁⁻¹) := by rw [← Matrix.mul_assoc W₁, ← h1]
        _ = (W₂⁻¹ * W₂) * B₂ * (diagSingle (fun i ↦ -d₂ i) * diagSingle d₁) * B₁⁻¹ := by
              nth_rw 1 [hV2]; simp only [Matrix.mul_assoc]
        _ = B₂ * diagSingle (fun i ↦ d₁ i - d₂ i) * B₁⁻¹ := by
              rw [Matrix.nonsing_inv_mul W₂ hd₂, Matrix.one_mul, hd_mul]
  have hM_eq := hrel_gen hdW' hdB hVD hVD'
  have hMinv_eq := hrel_gen ((Matrix.isUnit_iff_isUnit_det W).mp hW)
    ((Matrix.isUnit_iff_isUnit_det B').mp hB') hVD' hVD
  have hdiag_aux : ∀ {A₁ A₂ C₁ C₂ : Matrix (Fin r) (Fin r) ℂ⸨X⸩} {d : Fin r → ℤ} (i : Fin r),
      A₁ = 1 - C₁ → A₂⁻¹ = 1 + C₂ → (∀ j k, ¬ j < k → C₁ j k = 0) →
      (∀ j k, ¬ j < k → C₂ j k = 0) → (A₁ * diagSingle d * A₂⁻¹) i i = single (d i) (1 : ℂ) :=
    fun {A₁ A₂ C₁ C₂ d} i h1 h2 hC1 hC2 ↦ diag_mul_upper_diag
      (fun j ↦ by simp [h1, hC1 j j (lt_irrefl _)])
      (fun j k hkj ↦ by simp [h1, Matrix.one_apply_ne hkj.ne', hC1 j k (not_lt.mpr hkj.le)])
      (fun j ↦ by simp [h2, hC2 j j (lt_irrefl _)])
      (fun j k hkj ↦ by simp [h2, Matrix.one_apply_ne hkj.ne', hC2 j k (not_lt.mpr hkj.le)]) d i
  have hn_eq : n = n' := funext fun i ↦ by
    have h1 := hM_int i i; rw [show M i i = single (n i - n' i) (1 : ℂ) from by
      change (W'⁻¹ * W) i i = _; rw [hM_eq]
      exact hdiag_aux i rfl hBinv_split hN'_strict hNinv_strict] at h1
    have h2 := hMinv_int i i; rw [show Minv i i = single (n' i - n i) (1 : ℂ) from by
      change (W⁻¹ * W') i i = _; rw [hMinv_eq]
      exact hdiag_aux i rfl hB'inv_split hN_strict hN'inv_strict] at h2
    have hge1 : 0 ≤ n i - n' i := by
      by_contra hlt; exact one_ne_zero (α := ℂ)
        (by simpa [coeff_single_same] using h1 (n i - n' i) (not_le.mp hlt))
    have hge2 : 0 ≤ n' i - n i := by
      by_contra hlt; exact one_ne_zero (α := ℂ)
        (by simpa [coeff_single_same] using h2 (n' i - n i) (not_le.mp hlt))
    omega
  have hdiag_zero : diagSingle (fun i ↦ n i - n' i) = 1 := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [diagSingle, hn_eq]
    · simp [diagSingle, hij]
  change M = B' * diagSingle (fun i ↦ n i - n' i) * B⁻¹ at hM_eq
  rw [hdiag_zero, Matrix.mul_one] at hM_eq
  have hM_one : M = 1 := by
    have hM_expand : M = 1 + (Ninv - N' - N' * Ninv) := by
      rw [hM_eq, show B' = 1 - N' from rfl]
      dsimp only [B, N] at hBinv_split ⊢; rw [hBinv_split]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    have hdiff_zero : Ninv - N' - N' * Ninv = 0 := Matrix.ext fun i j ↦
      eq_zero_of_isIntegralSeries_of_polar (fun m hm ↦ by
        simp only [Matrix.sub_apply, Matrix.mul_apply, coeff_sub, coeff_sum]
        rw [hNinv_pol i j m hm, hN'_pol i j m hm, sub_zero, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun k _ ↦
          mul_mem_polarSubmodule (hN'_pol i k) (hNinv_pol k j) m hm)
        (by
          have : Ninv - N' - N' * Ninv = M - 1 := by rw [hM_expand]; abel
          rw [this]; by_cases hij : i = j
          · subst hij; simpa using isIntegralSeries_sub (hM_int i i) isIntegralSeries_one
          · simpa [Matrix.one_apply_ne hij] using isIntegralSeries_sub (hM_int i j)
              isIntegralSeries_zero)
    rw [hM_expand, hdiff_zero, add_zero]
  have hW_eq : W = W' := calc
    W = (W' * W'⁻¹) * W := by rw [Matrix.mul_nonsing_inv W' hdW', Matrix.one_mul]
    _ = W' * M := by rw [Matrix.mul_assoc]
    _ = W' := by rw [hM_one, Matrix.mul_one]
  have hB_eq : B = B' := calc
    B = (B' * B⁻¹) * B := by rw [← hM_eq, hM_one, Matrix.one_mul]
    _ = B' * (B⁻¹ * B) := by rw [Matrix.mul_assoc]
    _ = B' := by rw [Matrix.nonsing_inv_mul B hdB, Matrix.mul_one]
  have hb_eq : ∀ j i (h : j < i), b j i h = b' j i h := fun j i h ↦ by
    have hij := congrFun (congrFun hB_eq j) i; dsimp only [B, B', N, N'] at hij
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt h), Matrix.of_apply,
      Matrix.of_apply, dite_eq_left h, dite_eq_left h] at hij
    exact neg_inj.mp (by simpa only [zero_sub] using hij)
  exact ⟨hn_eq, hb_eq, hW_eq⟩

/-- **Iwasawa / Birkhoff factorization** over `ℂ((z))`:
`GL_r(ℂ((z))) = GL_r(ℂ[z, z⁻¹]) · GL_r(ℂ⟦z⟧)`. -/
theorem iwasawa_factorization {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (hG : IsUnit G) :
    ∃ U W : Matrix (Fin r) (Fin r) ℂ⸨X⸩,
      IsUnit U ∧ IsUnit W ∧ (∀ i j, IsLaurentPoly (U i j)) ∧
      (∀ i j, IsLaurentPoly (U⁻¹ i j)) ∧ (∀ i j, IsIntegralSeries (W i j)) ∧
      (∀ i j, IsIntegralSeries (W⁻¹ i j)) ∧ G = U * W := by
  have hGinv : IsUnit G⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hG
  obtain ⟨n, b, W', hW', hb, hW'_int, hW'inv_int, heq⟩ := triangularLatticeReduction G⁻¹ hGinv
  let D : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := diagSingle n
  let Dinv : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := diagSingle (fun i ↦ -n i)
  let N : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := Matrix.of fun j i ↦ if h : j < i then b j i h else 0
  let B : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := 1 - N
  have hGD : G⁻¹ * D = W' * B := colRel_to_mul heq
  have hD : IsUnit D := isUnit_diagSingle n
  have hD_inv : D⁻¹ = Dinv := inv_diagSingle n
  have hN_strict : ∀ j i : Fin r, ¬ j < i → N j i = 0 := fun _ _ h ↦ dite_eq_right h
  have hB : IsUnit B := (unitriangular_inv_eq_geom_sum rfl hN_strict).1
  have hN_poly : ∀ j i : Fin r, IsLaurentPoly (N j i) := fun j i ↦ by
    by_cases hij : j < i
    · simp only [N, Matrix.of_apply, dite_eq_left hij]
      exact isLaurentPoly_of_forall_nonneg_coeff_eq_zero (hb j i hij)
    · rw [show N j i = 0 by simp [N, hij]]; exact isLaurentPoly_zero
  have hB_poly : ∀ j i : Fin r, IsLaurentPoly (B j i) := fun j i ↦ by
    by_cases hij : j = i
    · subst hij; simpa [B] using isLaurentPoly_sub isLaurentPoly_one (hN_poly j j)
    · simpa [B, Matrix.one_apply_ne hij] using isLaurentPoly_neg (hN_poly j i)
  have hBinv_poly : ∀ j i : Fin r, IsLaurentPoly (B⁻¹ j i) :=
    isLaurentPoly_unitriangular_inv rfl hN_strict hN_poly
  let U : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := D * B⁻¹
  let W : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := W'⁻¹
  have hU_inv : U⁻¹ = B * Dinv := by
    rw [← hD_inv]; simp only [U, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv B
      ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
  have hW_inv : W⁻¹ = W' :=
    Matrix.nonsing_inv_nonsing_inv W' ((Matrix.isUnit_iff_isUnit_det W').mp hW')
  refine ⟨U, W, hD.mul (Matrix.isUnit_nonsing_inv_iff.mpr hB),
    Matrix.isUnit_nonsing_inv_iff.mpr hW', ?_, ?_, hW'inv_int, fun i j ↦ hW_inv ▸ hW'_int i j, ?_⟩
  · intro i j; dsimp only [U]; rw [Matrix.mul_apply]
    exact isLaurentPoly_sum Finset.univ fun k _ ↦
      isLaurentPoly_mul (isLaurentPoly_diagSingle n i k) (hBinv_poly k j)
  · intro i j; rw [hU_inv, Matrix.mul_apply]
    exact isLaurentPoly_sum Finset.univ fun k _ ↦
      isLaurentPoly_mul (hB_poly i k) (isLaurentPoly_diagSingle (fun i ↦ -n i) k j)
  · have hdG := (Matrix.isUnit_iff_isUnit_det G).mp hG
    have hDinv_inv : Dinv⁻¹ = D := by
      rw [← hD_inv, Matrix.nonsing_inv_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD)]
    calc G = G⁻¹⁻¹ := (Matrix.nonsing_inv_nonsing_inv G hdG).symm
      _ = (G⁻¹ * (D * Dinv))⁻¹ := by rw [diagSingle_mul_neg n, Matrix.mul_one]
      _ = (W' * (B * Dinv))⁻¹ := by rw [← Matrix.mul_assoc, hGD, Matrix.mul_assoc]
      _ = (B * Dinv)⁻¹ * W'⁻¹ := Matrix.mul_inv_rev _ _
      _ = (Dinv⁻¹ * B⁻¹) * W := by rw [Matrix.mul_inv_rev]
      _ = U * W := by rw [hDinv_inv]

end LatticeReductionAndIwasawa

section DiagonalShearing

/-- Diagonal Laurent-polynomial shearing matrix `diag(z^{N i})` for `N : ℤ` and `i : Fin r`. -/
def shearingMatrix (r : ℕ) (N : ℤ) : Matrix (Fin r) (Fin r) ℂ⸨X⸩ :=
  Matrix.diagonal fun i : Fin r ↦ single (N * (i : ℤ)) (1 : ℂ)

theorem shearingMatrix_def (r : ℕ) (N : ℤ) :
    shearingMatrix r N = Matrix.diagonal fun i : Fin r ↦ single (N * (i : ℤ)) (1 : ℂ) := rfl

theorem inv_shearingMatrix (r : ℕ) (N : ℤ) :
    (shearingMatrix r N)⁻¹ = Matrix.diagonal fun i : Fin r ↦ single (-(N * (i : ℤ))) (1 : ℂ) :=
  inv_diagSingle (fun i : Fin r ↦ N * (i : ℤ))

theorem isUnit_shearingMatrix (r : ℕ) (N : ℤ) : IsUnit (shearingMatrix r N) :=
  isUnit_diagSingle (fun i : Fin r ↦ N * (i : ℤ))

theorem isLaurentPoly_shearingMatrix (r : ℕ) (N : ℤ) (i j : Fin r) :
    IsLaurentPoly (shearingMatrix r N i j) :=
  isLaurentPoly_diagSingle (fun i : Fin r ↦ N * (i : ℤ)) i j

theorem isLaurentPoly_inv_shearingMatrix (r : ℕ) (N : ℤ) (i j : Fin r) :
    IsLaurentPoly ((shearingMatrix r N)⁻¹ i j) := by
  rw [inv_shearingMatrix]; exact isLaurentPoly_diagSingle (fun i : Fin r ↦ -(N * (i : ℤ))) i j

/-- **Diagonal polynomial shearing**: an upper-triangular connection
of pole order at most `N ≥ 1` whose diagonal has pole order at most `1` is transformed into a
simple-pole connection by `shearingMatrix r N = diag(z^{N i})`. -/
theorem hasPoleOrderLe_one_gaugeAct_shearingMatrix {r : ℕ} {N : ℤ} (hN : 1 ≤ N)
    {K : Matrix (Fin r) (Fin r) ℂ⸨X⸩} (hK : HasPoleOrderLe N K)
    (hupper : ∀ i j : Fin r, j < i → K i j = 0) (hdiag : ∀ i : Fin r, PoleOrderLe 1 (K i i)) :
    HasPoleOrderLe 1 (gaugeAct K (shearingMatrix r N)) := by
  have hs : shearingMatrix r N = diagSingle (fun i : Fin r ↦ N * (i : ℤ)) := rfl
  intro i j; rw [gaugeAct_def, Matrix.add_apply]; refine poleOrderLe_add ?_ ?_
  · have hmul : ((shearingMatrix r N)⁻¹ * K * shearingMatrix r N) i j =
        single (N * (j : ℤ) - N * (i : ℤ)) (1 : ℂ) * K i j := by
      rw [inv_shearingMatrix, shearingMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
        mul_comm (single (-(N * (i : ℤ))) (1 : ℂ)) (K i j), mul_assoc, single_mul_single, one_mul,
        mul_comm (K i j), show -(N * (i : ℤ)) + N * (j : ℤ) = N * (j : ℤ) - N * (i : ℤ) by ring]
    rw [hmul]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hsub : N ≤ N * (j : ℤ) - N * (i : ℤ) := by
        have : (1 : ℤ) ≤ (j : ℤ) - (i : ℤ) := by have : i.1 < j.1 := hij; omega
        nlinarith
      exact poleOrderLe_mono (by omega)
        (poleOrderLe_single_mul (k := N * (j : ℤ) - N * (i : ℤ)) (N := N) (hK i j))
    · simp only [sub_self, single_zero_one, one_mul]; exact hdiag i
    · rw [hupper i j hij, mul_zero]; exact poleOrderLe_zero_series 1
  · rw [hs, diagSingle_inv_mul_matDeriv]; split_ifs
    · exact poleOrderLe_single (N := 1) (k := -1) le_rfl _
    · exact poleOrderLe_zero_series 1

theorem formalRegularSingular_of_upperTriangular {r : ℕ} {N : ℤ} (hN : 1 ≤ N)
    {K : Matrix (Fin r) (Fin r) ℂ⸨X⸩} (hK : HasPoleOrderLe N K)
    (hupper : ∀ i j : Fin r, j < i → K i j = 0) (hdiag : ∀ i : Fin r, PoleOrderLe 1 (K i i)) :
    FormalRegularSingular K :=
  ⟨shearingMatrix r N, isUnit_shearingMatrix r N,
    hasPoleOrderLe_one_gaugeAct_shearingMatrix hN hK hupper hdiag⟩

end DiagonalShearing

end

end LaurentSeries
