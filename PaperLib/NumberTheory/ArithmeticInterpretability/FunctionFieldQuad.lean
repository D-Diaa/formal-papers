module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldClosure
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quadratic Extensions and Infinity-Place Coefficients in Function Fields

Given a finite extension $K / \mathbb{F}_p(t)$ ($p$ prime), this module constructs the quadratic
extension $L = K(\theta)$ defined by $X^2 + a X + b$ with involution $\sigma(\theta) = -a - \theta$
and the $\mathcal{O}_K$-order $\mathcal{O}_K[\theta]$, and selects coefficients
$a, b \in \mathcal{O}_K = \mathrm{integralClosure}(\mathbb{F}_p[t], K)$ together with a chosen
place $v_1 \mid \infty$ of $K$ such that $v_1(b / a^2) < 1$ while $v(a)^2 < v(b)$ with odd
valuation $v(b)$ at every other place $v \mid \infty$ of $K$.

## Main declarations

- `FirstOrder.Ring.quadPoly`, `FirstOrder.Ring.quadInvolution`
- `FirstOrder.Ring.quadSubring`, `FirstOrder.Ring.quadSubring_basis_bijective`
- `FirstOrder.Ring.exists_inf_place`, `FirstOrder.Ring.exists_quad_coeffs`
-/

@[expose] public section

namespace FirstOrder.Ring

open Polynomial IsDedekindDomain

/-! ### Quadratic polynomial and involution -/

/-- The monic quadratic polynomial `X ^ 2 + a * X + b`. -/
noncomputable def quadPoly {K : Type*} [CommRing K] (a b : K) : Polynomial K :=
  Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b

theorem quadPoly_monic {K : Type*} [CommRing K] (a b : K) : (quadPoly a b).Monic := by
  nontriviality K
  unfold quadPoly
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) ?_
      decide
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 2).add_of_left h1

theorem quadPoly_natDegree {K : Type*} [CommRing K] [Nontrivial K] (a b : K) :
    (quadPoly a b).natDegree = 2 := by
  unfold quadPoly
  have h1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt h1, Polynomial.natDegree_X_pow]

theorem quadPoly_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (a b : K) :
    quadPoly a b ≠ 0 :=
  (quadPoly_monic a b).ne_zero

theorem quadPoly_irreducible_of_no_root {K : Type*} [Field K] {a b : K}
    (hno : ∀ x : K, x ^ 2 + a * x + b ≠ 0) : Irreducible (quadPoly a b) := by
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [quadPoly_natDegree] at hdeg
    omega
  · have hg0 : g ≠ 0 := fun h0 ↦ quadPoly_ne_zero a b (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 ↦ quadPoly_ne_zero a b (by rw [hgh, h0, mul_zero])
    have hdeg : g.natDegree + h.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, quadPoly_natDegree]
    by_cases hg1 : g.natDegree = 0
    · left
      have hge := Polynomial.eq_C_of_natDegree_eq_zero hg1
      have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg0 (by rw [hge, h0, map_zero])
      rw [hge]
      exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
    · by_cases hh1 : h.natDegree = 0
      · right
        have hhe := Polynomial.eq_C_of_natDegree_eq_zero hh1
        have hc0 : h.coeff 0 ≠ 0 := fun h0 ↦ hh0 (by rw [hhe, h0, map_zero])
        rw [hhe]
        exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
      · exfalso
        have hg_eq1 : g.natDegree = 1 := by omega
        let c1 : K := g.coeff 1
        let c0 : K := g.coeff 0
        have hc1_ne : c1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hg0
          rwa [Polynomial.leadingCoeff, hg_eq1] at this
        have hg_lin : g = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
          ext m
          cases m with
          | zero => simp [c0]
          | succ k =>
            cases k with
            | zero => simp [c1]
            | succ j =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                Polynomial.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                add_zero]
              have hne : 1 ≠ j + 1 + 1 := by omega
              simp only [hne, ↓reduceIte, mul_zero]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := g) (n := j + 2) (by omega)
        let r : K := -c0 / c1
        have hgr : g.eval r = 0 := by
          rw [hg_lin]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
          field_simp [hc1_ne]
          ring
        have hfr : (quadPoly a b).eval r = 0 := by
          rw [hgh, Polynomial.eval_mul, hgr, zero_mul]
        simp only [quadPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X] at hfr
        exact hno r hfr

theorem root_sq_eq {K : Type*} [Field K] (a b : K) :
    (AdjoinRoot.root (quadPoly a b)) ^ 2 +
      algebraMap K (AdjoinRoot (quadPoly a b)) a * AdjoinRoot.root (quadPoly a b) +
      algebraMap K (AdjoinRoot (quadPoly a b)) b = 0 := by
  have h := AdjoinRoot.eval₂_root (quadPoly a b)
  rw [← AdjoinRoot.algebraMap_eq] at h
  change (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).eval₂
    (algebraMap K (AdjoinRoot (quadPoly a b))) (AdjoinRoot.root (quadPoly a b)) = 0 at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  exact h

/-- The `K`-algebra involution on `AdjoinRoot (quadPoly a b)` sending `θ ↦ -a - θ`. -/
noncomputable def quadInvolutionHom {K : Type*} [Field K] (a b : K) :
    AdjoinRoot (quadPoly a b) →ₐ[K] AdjoinRoot (quadPoly a b) :=
  AdjoinRoot.liftAlgHom (quadPoly a b) (Algebra.ofId K (AdjoinRoot (quadPoly a b)))
    (-(algebraMap K (AdjoinRoot (quadPoly a b)) a) - AdjoinRoot.root (quadPoly a b)) <| by
    change (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).eval₂
      (Algebra.ofId K (AdjoinRoot (quadPoly a b)) : K →+* AdjoinRoot (quadPoly a b))
      (-(algebraMap K (AdjoinRoot (quadPoly a b)) a) - AdjoinRoot.root (quadPoly a b)) = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change (-(algebraMap K _ a) - AdjoinRoot.root (quadPoly a b)) ^ 2 +
        algebraMap K _ a * (-(algebraMap K _ a) - AdjoinRoot.root (quadPoly a b)) +
        algebraMap K _ b = 0
    linear_combination root_sq_eq a b

@[simp]
theorem quadInvolutionHom_root {K : Type*} [Field K] (a b : K) :
    quadInvolutionHom a b (AdjoinRoot.root (quadPoly a b)) =
      -(algebraMap K (AdjoinRoot (quadPoly a b)) a) - AdjoinRoot.root (quadPoly a b) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem quadInvolutionHom_comp_self {K : Type*} [Field K] (a b : K) :
    (quadInvolutionHom a b).comp (quadInvolutionHom a b) = AlgHom.id K _ := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply, quadInvolutionHom_root, map_sub, map_neg,
    AlgHom.commutes]
  ring

/-- The `K`-algebra automorphism `σ : AdjoinRoot (quadPoly a b) ≃ₐ[K] AdjoinRoot (quadPoly a b)`
sending `θ ↦ -a - θ`. -/
noncomputable def quadInvolution {K : Type*} [Field K] (a b : K) :
    AdjoinRoot (quadPoly a b) ≃ₐ[K] AdjoinRoot (quadPoly a b) :=
  AlgEquiv.ofAlgHom (quadInvolutionHom a b) (quadInvolutionHom a b)
    (quadInvolutionHom_comp_self a b) (quadInvolutionHom_comp_self a b)

@[simp]
theorem quadInvolution_root {K : Type*} [Field K] (a b : K) :
    quadInvolution a b (AdjoinRoot.root (quadPoly a b)) =
      -(algebraMap K (AdjoinRoot (quadPoly a b)) a) - AdjoinRoot.root (quadPoly a b) :=
  quadInvolutionHom_root a b

@[simp]
theorem quadInvolution_invol {K : Type*} [Field K] (a b : K) (x : AdjoinRoot (quadPoly a b)) :
    quadInvolution a b (quadInvolution a b x) = x :=
  AlgHom.congr_fun (quadInvolutionHom_comp_self a b) x

theorem root_mul_quadInvolution_root {K : Type*} [Field K] (a b : K) :
    AdjoinRoot.root (quadPoly a b) * quadInvolution a b (AdjoinRoot.root (quadPoly a b)) =
      algebraMap K (AdjoinRoot (quadPoly a b)) b := by
  rw [quadInvolution_root]
  linear_combination -root_sq_eq a b

theorem quadExt_finrank {K : Type*} [Field K] (a b : K) :
    Module.finrank K (AdjoinRoot (quadPoly a b)) = 2 := by
  let pb := AdjoinRoot.powerBasis (quadPoly_ne_zero a b)
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

theorem quadExt_finiteDimensional {K : Type*} [Field K] (a b : K) :
    FiniteDimensional K (AdjoinRoot (quadPoly a b)) :=
  (AdjoinRoot.powerBasis (quadPoly_ne_zero a b)).finite

/-! ### The quadratic order `D[θ]` inside `AdjoinRoot (quadPoly a b)` -/

/-- The `D`-subalgebra `D[θ]` inside `L = AdjoinRoot (quadPoly (a : K) (b : K))`. -/
noncomputable def quadSubring {D K : Type*} [CommRing D] [Field K] [Algebra D K] (a b : D) :
    Subalgebra D (AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))) :=
  Algebra.adjoin D {AdjoinRoot.root (quadPoly (algebraMap D K a) (algebraMap D K b))}

theorem quadSubring_root_mem {D K : Type*} [CommRing D] [Field K] [Algebra D K] (a b : D) :
    AdjoinRoot.root (quadPoly (algebraMap D K a) (algebraMap D K b)) ∈ quadSubring (K := K) a b :=
  Algebra.subset_adjoin (Set.mem_singleton _)

theorem quadSubring_basis_bijective {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    (hinj : Function.Injective (algebraMap D K)) (a b : D) :
    let B := quadSubring (K := K) a b
    let θB : B := ⟨AdjoinRoot.root _, quadSubring_root_mem (K := K) a b⟩
    Function.Bijective (fun q : D × D ↦ algebraMap D B q.1 + algebraMap D B q.2 * θB) := by
  intro B θB
  let L := AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))
  have hθ_sq : (θB : L) ^ 2 =
      -(algebraMap D L a) * (θB : L) - algebraMap D L b := by
    have h := root_sq_eq (algebraMap D K a) (algebraMap D K b)
    change (θB : L) ^ 2 + algebraMap K L (algebraMap D K a) * (θB : L) +
      algebraMap K L (algebraMap D K b) = 0 at h
    rw [← IsScalarTower.algebraMap_apply D K L, ← IsScalarTower.algebraMap_apply D K L] at h
    linear_combination h
  constructor
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    have hL : algebraMap K L (algebraMap D K (u₁ - u₂)) +
        algebraMap K L (algebraMap D K (v₁ - v₂)) * (θB : L) = 0 := by
      have hval : algebraMap D L u₁ + algebraMap D L v₁ * (θB : L) =
          algebraMap D L u₂ + algebraMap D L v₂ * (θB : L) := congrArg Subtype.val h
      rw [IsScalarTower.algebraMap_apply D K L, IsScalarTower.algebraMap_apply D K L,
        IsScalarTower.algebraMap_apply D K L, IsScalarTower.algebraMap_apply D K L] at hval
      simp only [map_sub]
      linear_combination hval
    let pb := AdjoinRoot.powerBasis (quadPoly_ne_zero (algebraMap D K a) (algebraMap D K b))
    have hdim : pb.dim = 2 := by
      rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    have hsum : (algebraMap D K (u₁ - u₂)) • pb.basis i0 +
        (algebraMap D K (v₁ - v₂)) • pb.basis i1 = 0 := by
      dsimp only [pb, i0, i1, L] at hL ⊢
      simp only [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
        Algebra.smul_def, mul_one]
      exact hL
    have hlin := pb.basis.linearIndependent
    have hcomb : ∑ i : Fin pb.dim,
        (if i = i0 then algebraMap D K (u₁ - u₂) else algebraMap D K (v₁ - v₂)) • pb.basis i =
        0 := by
      have huniv : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1,
          true_iff]
        omega
      rw [huniv, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)]
      simpa [show i1 ≠ i0 by intro h; have := congrArg Fin.val h; simp [i0, i1] at this] using hsum
    have hcoeff := Fintype.linearIndependent_iff.mp hlin _ hcomb
    have hu0 : algebraMap D K (u₁ - u₂) = 0 := by simpa using hcoeff i0
    have hv0 : algebraMap D K (v₁ - v₂) = 0 := by
      simpa [show i1 ≠ i0 by intro h; have := congrArg Fin.val h; simp [i0, i1] at this] using
        hcoeff i1
    have hu : u₁ = u₂ := sub_eq_zero.mp (hinj (hu0.trans (map_zero _).symm))
    have hv : v₁ = v₂ := sub_eq_zero.mp (hinj (hv0.trans (map_zero _).symm))
    exact Prod.ext hu hv
  · intro x
    let S : Subalgebra D L :=
      { carrier := {y : L | ∃ u v : D, algebraMap D L u + algebraMap D L v * (θB : L) = y}
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨u₁ * u₂ - b * (v₁ * v₂), u₁ * v₂ + v₁ * u₂ - a * (v₁ * v₂), ?_⟩
          simp only [map_sub, map_add, map_mul]
          linear_combination -(algebraMap D L v₁ * algebraMap D L v₂) * hθ_sq
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
          simp only [map_add]
          ring
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun u ↦ ⟨u, 0, by simp⟩ }
    have hle : B ≤ S := Algebra.adjoin_le (by
      rintro y rfl
      exact ⟨0, 1, by simp [θB]⟩)
    obtain ⟨u, v, huv⟩ := hle x.2
    refine ⟨⟨u, v⟩, Subtype.ext ?_⟩
    simpa [Subalgebra.coe_algebraMap] using huv

theorem quadInvolution_mem_quadSubring {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    (a b : D) {x : AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))}
    (hx : x ∈ quadSubring a b) :
    quadInvolution (algebraMap D K a) (algebraMap D K b) x ∈ quadSubring a b := by
  let L := AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))
  let σ := quadInvolution (algebraMap D K a) (algebraMap D K b)
  let T : Subalgebra D L := (quadSubring a b).comap
    ((σ.toAlgHom).restrictScalars D)
  have hle : quadSubring a b ≤ T := Algebra.adjoin_le <| by
    rintro y rfl
    change σ (AdjoinRoot.root _) ∈ quadSubring (K := K) a b
    rw [quadInvolution_root, ← IsScalarTower.algebraMap_apply D K L]
    exact Subalgebra.sub_mem _ (Subalgebra.neg_mem _ (Subalgebra.algebraMap_mem _ a))
      (quadSubring_root_mem a b)
  exact hle hx

theorem quadSubring_norm_eq {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    (a b u v : D) :
    let L := AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))
    let θ := AdjoinRoot.root (quadPoly (algebraMap D K a) (algebraMap D K b))
    let σ := quadInvolution (algebraMap D K a) (algebraMap D K b)
    (algebraMap D L u + algebraMap D L v * θ) * σ (algebraMap D L u + algebraMap D L v * θ) =
      algebraMap D L (u * u - a * (u * v) + b * (v * v)) := by
  intro L θ σ
  have hθ_sq : θ ^ 2 + algebraMap D L a * θ + algebraMap D L b = 0 := by
    have h := root_sq_eq (algebraMap D K a) (algebraMap D K b)
    rwa [← IsScalarTower.algebraMap_apply D K L, ← IsScalarTower.algebraMap_apply D K L] at h
  have hσu : σ (algebraMap D L u) = algebraMap D L u := by
    rw [IsScalarTower.algebraMap_apply D K L, AlgEquiv.commutes]
  have hσv : σ (algebraMap D L v) = algebraMap D L v := by
    rw [IsScalarTower.algebraMap_apply D K L, AlgEquiv.commutes]
  have hσθ : σ θ = -(algebraMap D L a) - θ := by
    rw [quadInvolution_root, ← IsScalarTower.algebraMap_apply D K L]
  rw [map_add, map_mul, hσu, hσv, hσθ]
  simp only [map_add, map_sub, map_mul]
  linear_combination -(algebraMap D L v ^ 2) * hθ_sq

theorem quadSubring_isFractionRing {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (a b : D)
    [Fact (Irreducible (quadPoly (algebraMap D K a) (algebraMap D K b)))] :
    IsFractionRing (quadSubring (K := K) a b)
      (AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))) := by
  let L := AdjoinRoot (quadPoly (algebraMap D K a) (algebraMap D K b))
  let B := quadSubring (K := K) a b
  let θ := AdjoinRoot.root (quadPoly (algebraMap D K a) (algebraMap D K b))
  refine
    { map_units := fun y ↦ isUnit_iff_ne_zero.mpr (by
        intro h0
        exact nonZeroDivisors.coe_ne_zero y (Subtype.ext h0))
      surj := fun z ↦ ?_
      exists_of_eq := fun {x y} h ↦ ⟨1, by simpa using Subtype.ext h⟩ }
  let pb := AdjoinRoot.powerBasis (quadPoly_ne_zero (algebraMap D K a) (algebraMap D K b))
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, quadPoly_natDegree]
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have hz_eq : z = algebraMap K L (pb.basis.repr z i0) +
      algebraMap K L (pb.basis.repr z i1) * θ := by
    have hsum := (pb.basis.sum_repr z).symm
    have huniv : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1,
        true_iff]
      omega
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    rw [huniv, Finset.sum_pair hne] at hsum
    dsimp only [pb, i0, i1, L, θ] at hsum ⊢
    simp only [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen, pow_zero, pow_one,
      Algebra.smul_def, mul_one] at hsum
    exact hsum
  obtain ⟨n0, d0, hd0, h0⟩ := IsFractionRing.div_surjective (A := D) (pb.basis.repr z i0)
  obtain ⟨n1, d1, hd1, h1⟩ := IsFractionRing.div_surjective (A := D) (pb.basis.repr z i1)
  have hd0' : d0 ≠ 0 := nonZeroDivisors.ne_zero hd0
  have hd1' : d1 ≠ 0 := nonZeroDivisors.ne_zero hd1
  let d : D := d0 * d1
  have hd_ne : d ≠ 0 := mul_ne_zero hd0' hd1'
  let dB : B := algebraMap D B d
  have hdB_ne : dB ≠ 0 := by
    intro h0
    have hL0 : algebraMap D L d = 0 := congrArg Subtype.val h0
    rw [IsScalarTower.algebraMap_apply D K L] at hL0
    have hK0 : algebraMap D K d = 0 := (algebraMap K L).injective (hL0.trans (map_zero _).symm)
    exact hd_ne (IsFractionRing.injective D K (hK0.trans (map_zero _).symm))
  let numB : B := algebraMap D B (n0 * d1) +
    algebraMap D B (n1 * d0) * ⟨θ, quadSubring_root_mem a b⟩
  refine ⟨⟨numB, ⟨dB, mem_nonZeroDivisors_of_ne_zero hdB_ne⟩⟩, ?_⟩
  change z * algebraMap D L d = algebraMap D L (n0 * d1) + algebraMap D L (n1 * d0) * θ
  rw [hz_eq, ← h0, ← h1]
  have hd0K : algebraMap D K d0 ≠ 0 :=
    fun h ↦ hd0' (IsFractionRing.injective D K (h.trans (map_zero _).symm))
  have hd1K : algebraMap D K d1 ≠ 0 :=
    fun h ↦ hd1' (IsFractionRing.injective D K (h.trans (map_zero _).symm))
  have hd0L : algebraMap K L (algebraMap D K d0) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hd0K
  have hd1L : algebraMap K L (algebraMap D K d1) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hd1K
  simp only [d, IsScalarTower.algebraMap_apply D K L, map_div₀, map_mul]
  field_simp [hd0L, hd1L]

theorem quadSubring_le_integralClosure (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (Polynomial (ZMod p)) K]
    (a b : integralClosure (Polynomial (ZMod p)) K) :
    ∀ x : quadSubring (K := K) a b,
      x.1 ∈
        integralClosure (Polynomial (ZMod p)) (AdjoinRoot (quadPoly (a : K) (b : K))) := by
  let A := Polynomial (ZMod p)
  let D := integralClosure A K
  let L := AdjoinRoot (quadPoly (a : K) (b : K))
  let θ : L := AdjoinRoot.root (quadPoly (a : K) (b : K))
  have hD_int : Algebra.IsIntegral A D := IsIntegralClosure.isIntegral_algebra A K
  have hθ_intD : IsIntegral D θ := by
    refine ⟨quadPoly a b, quadPoly_monic a b, ?_⟩
    have h := root_sq_eq (a : K) (b : K)
    change θ ^ 2 + algebraMap K L (algebraMap D K a) * θ +
      algebraMap K L (algebraMap D K b) = 0 at h
    rw [← IsScalarTower.algebraMap_apply D K L, ← IsScalarTower.algebraMap_apply D K L] at h
    change (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b).eval₂
      (algebraMap D L) θ = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact h
  have : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply D K L]; rfl
  have hθ_intA : IsIntegral A θ := isIntegral_trans (R := A) (A := D) (B := L) θ hθ_intD
  let Osub : Subalgebra D L :=
    { carrier := integralClosure A L
      mul_mem' := Subalgebra.mul_mem _
      one_mem' := Subalgebra.one_mem _
      add_mem' := Subalgebra.add_mem _
      zero_mem' := Subalgebra.zero_mem _
      algebraMap_mem' := fun d ↦ by
        rw [IsScalarTower.algebraMap_apply D K L]
        exact d.2.map (IsScalarTower.toAlgHom A K L) }
  have hle : quadSubring (K := K) a b ≤ Osub := by
    refine Algebra.adjoin_le ?_
    rintro y rfl
    exact hθ_intA
  intro x
  exact hle x.2

/-! ### Valuations at infinity and construction of uniform quadratic coefficients -/

lemma valuation_add_eq_of_lt {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} (h : v x < v y) :
    v (x + y) = v y := by
  apply le_antisymm
  · exact (v.map_add_le_max' x y).trans (max_le h.le le_rfl)
  · by_contra hlt
    push Not at hlt
    have hy : y = (x + y) + (-x) := by ring
    have hle : v y ≤ max (v (x + y)) (v (-x)) := by
      conv_lhs => rw [hy]
      exact v.map_add_le_max' _ _
    rw [Valuation.map_neg] at hle
    exact not_lt_of_ge hle (max_lt hlt h)

/-- For any nonzero polynomial `f ∈ 𝔽_p[X]` and any place `v` of `D_∞` lying over `u_∞`,
`v(f) = v(u_∞)⁻¹ ^ f.natDegree`. -/
theorem valuation_poly_at_inf (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    [IsDedekindDomain (integralClosure (infPolySubring p) K)]
    [IsFractionRing (integralClosure (infPolySubring p) K) K]
    (v : HeightOneSpectrum (integralClosure (infPolySubring p) K))
    (hv : algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
      v.asIdeal)
    {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    v.valuation K (algebraMap (Polynomial (ZMod p)) K f) =
      (v.valuation K (algebraMap (infPolySubring p) K (infPolyUInf p)))⁻¹ ^ f.natDegree := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Cinf := integralClosure Ainf K
  have ht : polyVar p ≠ 0 := polyVar_ne_zero p
  have hmem_tinv : ∀ n : ℕ, ((polyVar p)⁻¹) ^ n ∈ Ainf := fun n ↦ ⟨Polynomial.X ^ n, by simp⟩
  let d := f.natDegree
  have hdecomp : (polyVar p)⁻¹ ^ d * algebraMap A F f =
      algebraMap A F (Polynomial.C f.leadingCoeff) +
        (polyVar p)⁻¹ *
          (∑ k ∈ Finset.range d,
            algebraMap A F (Polynomial.C (f.coeff k)) * (polyVar p)⁻¹ ^ (d - 1 - k)) := by
    have hsum : (polyVar p)⁻¹ ^ d * algebraMap A F f =
        ∑ k ∈ Finset.range (d + 1),
          (polyVar p)⁻¹ ^ d * algebraMap A F (Polynomial.monomial k (f.coeff k)) := by
      conv_lhs =>
        arg 2
        rw [f.as_sum_range]
      rw [map_sum, Finset.mul_sum]
    rw [hsum, Finset.sum_range_succ, add_comm, Finset.mul_sum]
    have hlead : (polyVar p)⁻¹ ^ d * algebraMap A F (Polynomial.monomial d (f.coeff d)) =
        algebraMap A F (Polynomial.C f.leadingCoeff) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change (polyVar p)⁻¹ ^ d * (algebraMap A F (Polynomial.C f.leadingCoeff) * (polyVar p) ^ d) =
        _
      rw [← mul_assoc, mul_comm ((polyVar p)⁻¹ ^ d), mul_assoc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero d ht), mul_one]
    rw [hlead]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < d := Finset.mem_range.mp hk
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change (polyVar p)⁻¹ ^ d * (algebraMap A F (Polynomial.C (f.coeff k)) * (polyVar p) ^ k) =
      (polyVar p)⁻¹ * (algebraMap A F (Polynomial.C (f.coeff k)) * (polyVar p)⁻¹ ^ (d - 1 - k))
    have hpow : (polyVar p)⁻¹ ^ d * (polyVar p) ^ k =
        (polyVar p)⁻¹ * (polyVar p)⁻¹ ^ (d - 1 - k) := by
      have hadd : d = (1 + (d - 1 - k)) + k := by omega
      conv_lhs => rw [hadd, pow_add, pow_add, pow_one, inv_pow, inv_pow]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ht), mul_one, ← inv_pow]
    rw [← mul_assoc, mul_comm ((polyVar p)⁻¹ ^ d), mul_assoc, hpow]
    ring
  have htail_mem : (∑ k ∈ Finset.range d,
      algebraMap A F (Polynomial.C (f.coeff k)) * (polyVar p)⁻¹ ^ (d - 1 - k)) ∈ Ainf := by
    refine Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _
      ⟨Polynomial.C (f.coeff k), infPolyHom_C p (f.coeff k)⟩ (hmem_tinv _)
  let tail : Ainf := ⟨_, htail_mem⟩
  have hlead_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hval_lead : v.valuation K (algebraMap F K (algebraMap A F (Polynomial.C f.leadingCoeff))) =
      1 := by
    let cA : Ainf := ⟨algebraMap A F (Polynomial.C f.leadingCoeff),
      ⟨Polynomial.C f.leadingCoeff, infPolyHom_C p _⟩⟩
    let cinvA : Ainf := ⟨algebraMap A F (Polynomial.C f.leadingCoeff⁻¹),
      ⟨Polynomial.C f.leadingCoeff⁻¹, infPolyHom_C p _⟩⟩
    have hprod : cA * cinvA = 1 := by
      apply Subtype.ext
      change algebraMap A F (Polynomial.C f.leadingCoeff) *
        algebraMap A F (Polynomial.C f.leadingCoeff⁻¹) = 1
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hlead_ne, map_one, map_one]
    have hnot : algebraMap Ainf Cinf cA ∉ v.asIdeal := by
      intro hmem
      have h1 : (1 : Cinf) ∈ v.asIdeal := by
        rw [← map_one (algebraMap Ainf Cinf), ← hprod, map_mul]
        exact v.asIdeal.mul_mem_right _ hmem
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hcast : algebraMap F K (algebraMap A F (Polynomial.C f.leadingCoeff)) =
        algebraMap Cinf K (algebraMap Ainf Cinf cA) := by
      rw [← IsScalarTower.algebraMap_apply Ainf Cinf K, IsScalarTower.algebraMap_apply Ainf F K]
      rfl
    rw [hcast, v.valuation_eq_one_iff_notMem]
    exact hnot
  have hval_u_lt : v.valuation K (algebraMap Ainf K (infPolyUInf p)) < 1 := by
    rw [IsScalarTower.algebraMap_apply Ainf Cinf K, v.valuation_lt_one_iff_mem]
    exact hv
  have hval_tail : v.valuation K (algebraMap Ainf K tail) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply Ainf Cinf K]
    exact v.valuation_le_one _
  have hval_prod : v.valuation K (algebraMap F K ((polyVar p)⁻¹ ^ d * algebraMap A F f)) = 1 := by
    rw [hdecomp, map_add, map_mul]
    have hlt : v.valuation K (algebraMap F K (polyVar p)⁻¹ * algebraMap F K tail.1) <
        v.valuation K (algebraMap F K (algebraMap A F (Polynomial.C f.leadingCoeff))) := by
      rw [hval_lead, map_mul]
      have hu_eq : algebraMap F K (polyVar p)⁻¹ = algebraMap Ainf K (infPolyUInf p) := by
        rw [IsScalarTower.algebraMap_apply Ainf F K]
        exact congrArg (algebraMap F K) (infPolyUInf_val p).symm
      have ht_eq : algebraMap F K tail.1 = algebraMap Ainf K tail :=
        (IsScalarTower.algebraMap_apply Ainf F K tail).symm
      rw [hu_eq, ht_eq]
      calc v.valuation K (algebraMap Ainf K (infPolyUInf p)) *
              v.valuation K (algebraMap Ainf K tail)
          ≤ v.valuation K (algebraMap Ainf K (infPolyUInf p)) * 1 :=
            mul_le_mul_right hval_tail _
        _ = v.valuation K (algebraMap Ainf K (infPolyUInf p)) := mul_one _
        _ < 1 := hval_u_lt
    rw [add_comm, valuation_add_eq_of_lt (v.valuation K) hlt, hval_lead]
  have hu_ne0 : v.valuation K (algebraMap Ainf K (infPolyUInf p)) ≠ 0 := by
    rw [Valuation.ne_zero_iff, IsScalarTower.algebraMap_apply Ainf F K]
    have huF : (algebraMap Ainf F (infPolyUInf p)) ≠ 0 := by
      change (infPolyUInf p : F) ≠ 0
      rw [infPolyUInf_val]
      exact inv_ne_zero ht
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr huF
  have hmul1 : v.valuation K (algebraMap Ainf K (infPolyUInf p)) ^ d *
      v.valuation K (algebraMap A K f) = 1 := by
    have hu_eq : algebraMap F K (polyVar p)⁻¹ = algebraMap Ainf K (infPolyUInf p) := by
      rw [IsScalarTower.algebraMap_apply Ainf F K]
      exact congrArg (algebraMap F K) (infPolyUInf_val p).symm
    have hmap : algebraMap F K ((polyVar p)⁻¹ ^ d * algebraMap A F f) =
        (algebraMap Ainf K (infPolyUInf p)) ^ d * algebraMap A K f := by
      rw [map_mul, map_pow, hu_eq, ← IsScalarTower.algebraMap_apply A F K]
    rwa [hmap, map_mul, map_pow] at hval_prod
  have hpow_ne0 : v.valuation K (algebraMap Ainf K (infPolyUInf p)) ^ d ≠ 0 :=
    pow_ne_zero d hu_ne0
  rw [inv_pow]
  apply mul_left_cancel₀ hpow_ne0
  rw [hmul1, mul_inv_cancel₀ hpow_ne0]

private lemma exists_clear_denom_integralClosure (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    (x : K) :
    ∃ f : Polynomial (ZMod p), f ≠ 0 ∧
      algebraMap (Polynomial (ZMod p)) K f * x ∈ integralClosure (Polynomial (ZMod p)) K := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let D := integralClosure A K
  have : IsFractionRing D K :=
    isFractionRing_integralClosure_of_ringEquiv_polyZMod p F (RingEquiv.refl A)
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := D) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hd_int : IsIntegral A d := (IsIntegralClosure.isIntegral_algebra A K).isIntegral d
  let P : Polynomial A := minpoly A d
  have hP_eval : Polynomial.aeval d P = 0 := minpoly.aeval A d
  have hP_ne0 : P ≠ 0 := minpoly.ne_zero hd_int
  have hAD_inj : Function.Injective (algebraMap A D) := by
    intro r₁ r₂ h
    have hK : algebraMap A K r₁ = algebraMap A K r₂ := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_apply A F K, IsScalarTower.algebraMap_apply A F K] at hK
    exact IsFractionRing.injective A F ((algebraMap F K).injective hK)
  have hP_c0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hQ_eval : d * Polynomial.aeval d Q = 0 := by
      have h := congrArg (Polynomial.aeval d) hQ
      simp only [hP_eval, map_mul, Polynomial.aeval_X] at h
      exact h.symm
    have hQd : Polynomial.aeval d Q = 0 := (mul_eq_zero.mp hQ_eval).resolve_left hd0
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hQ, h0, mul_zero])
    have : Module.IsTorsionFree A D := Module.IsTorsionFree.of_smul_eq_zero fun r c h ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr ↦ hAD_inj (hr.trans (map_zero _).symm)) id
    have hle : P.degree ≤ Q.degree := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hQ_ne0 hQd
    have hdeg_lt : Q.degree < P.degree := by
      rw [hQ, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hQ_ne0]
      exact_mod_cast (show Q.natDegree < 1 + Q.natDegree by omega)
    exact not_lt_of_ge hle hdeg_lt
  have hsplit : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
    ext k
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
  have hev := congrArg (Polynomial.aeval d) hsplit
  rw [hP_eval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
  have hc0_eq : algebraMap A D (P.coeff 0) = -(d * Polynomial.aeval d P.divX) := by
    linear_combination -hev
  refine ⟨P.coeff 0, hP_c0_ne, ?_⟩
  have hmul : algebraMap A K (P.coeff 0) * x =
      (-(Polynomial.aeval d P.divX : D) * n : D) := by
    have hdK : (d : K) ≠ 0 := fun h ↦ hd0 (Subtype.ext h)
    have hc0K : algebraMap A K (P.coeff 0) = -((d : K) * (Polynomial.aeval d P.divX : K)) := by
      have := congrArg Subtype.val hc0_eq
      simpa [Subalgebra.coe_algebraMap] using this
    rw [← hnd, hc0K]
    change -((d : K) * (Polynomial.aeval d P.divX : K)) * ((n : K) / (d : K)) =
      -(Polynomial.aeval d P.divX : K) * (n : K)
    field_simp [hdK]
  rw [hmul]
  exact (-(Polynomial.aeval d P.divX : D) * n).2

/-- There exists at least one height-one prime of `integralClosure (infPolySubring p) K`
containing `infPolyUInf p`. -/
theorem exists_inf_place (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    [IsDedekindDomain (integralClosure (infPolySubring p) K)]
    [IsFractionRing (integralClosure (infPolySubring p) K) K] :
    ∃ v : HeightOneSpectrum (integralClosure (infPolySubring p) K),
      algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
        v.asIdeal := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Cinf := integralClosure Ainf K
  have : IsFractionRing Ainf F := infPolySubring_isFractionRing p
  by_contra hnone
  push Not at hnone
  have hall : ∀ v : HeightOneSpectrum Cinf, v.valuation K (algebraMap F K (polyVar p)) ≤ 1 := by
    intro v
    have hwu : v.valuation K (algebraMap F K (polyVar p)⁻¹) = 1 := by
      have hmap : algebraMap Cinf K (algebraMap Ainf Cinf (infPolyUInf p)) =
          algebraMap F K (polyVar p)⁻¹ := by
        rw [← IsScalarTower.algebraMap_apply Ainf Cinf K,
          IsScalarTower.algebraMap_apply Ainf F K]
        exact congrArg (algebraMap F K) (infPolyUInf_val p)
      rw [← hmap, v.valuation_eq_one_iff_notMem]
      exact hnone v
    have h1 : v.valuation K (algebraMap F K (polyVar p)) *
        v.valuation K (algebraMap F K (polyVar p)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ (polyVar_ne_zero p), map_one, map_one]
    rw [hwu, mul_one] at h1
    exact h1.le
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Cinf) (K := K)
    (algebraMap F K (polyVar p)) hall
  have hintK : IsIntegral Ainf (algebraMap F K (polyVar p)) := hy ▸ y.2
  have hintF : IsIntegral Ainf (polyVar p) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom Ainf F K) (algebraMap F K).injective).mp hintK
  have : IsPrincipalIdealRing Ainf := by
    let e := infPolyEquiv p
    refine ⟨fun I ↦ ?_⟩
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (Ideal.comap e.toRingHom I)).principal
    refine ⟨⟨e a, le_antisymm ?_ ?_⟩⟩
    · intro x hx
      have hmem : e.symm x ∈ Ideal.comap e.toRingHom I := by
        change e (e.symm x) ∈ I; simpa using hx
      rw [ha, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [Submodule.mem_span_singleton]
      exact ⟨e c, by simpa [smul_eq_mul, map_mul] using congrArg e hc⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      have ha' : a ∈ Ideal.comap e.toRingHom I := ha.symm ▸ Ideal.subset_span (Set.mem_singleton a)
      exact ha'
  have : IsIntegrallyClosed Ainf := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff F).mp inferInstance hintF
  exact polyVar_notMem_infPolySubring p (hz ▸ z.2)

private lemma exists_quad_coeffs_two_places (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    [IsDedekindDomain (integralClosure (infPolySubring p) K)]
    [IsFractionRing (integralClosure (infPolySubring p) K) K]
    (v₁ v₂ : HeightOneSpectrum (integralClosure (infPolySubring p) K))
    (Sinf : Finset (HeightOneSpectrum (integralClosure (infPolySubring p) K)))
    (hmemS : ∀ v, v ∈ Sinf ↔
      algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
        v.asIdeal)
    (hv₁S : v₁ ∈ Sinf) (hv₂S : v₂ ∈ Sinf) (hv₂_ne : v₂ ≠ v₁)
    (hexp_u : ∀ v ∈ Sinf, ∃ e : ℕ, 0 < e ∧
      v.valuation K (algebraMap (infPolySubring p) K (infPolyUInf p)) =
        WithZero.exp (-(e : ℤ))) :
    ∃ (a b : integralClosure (Polynomial (ZMod p)) K),
      a ≠ 0 ∧ b ≠ 0 ∧ Irreducible (quadPoly (a : K) (b : K)) ∧
      v₁.valuation K ((b : K) / (a : K) ^ 2) < 1 ∧
      ∀ v : HeightOneSpectrum (integralClosure (infPolySubring p) K),
        algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
          v.asIdeal →
        v ≠ v₁ →
        v.valuation K (a : K) ^ 2 < v.valuation K (b : K) ∧
          ∃ k : ℤ, v.valuation K (b : K) = WithZero.exp (2 * k + 1) := by
  classical
  let A := Polynomial (ZMod p)
  let Ainf := infPolySubring p
  let D := integralClosure A K
  let Dinf := integralClosure Ainf K
  let unif : HeightOneSpectrum Dinf → Dinf := fun v ↦
    Classical.choose v.intValuation_exists_uniformizer
  have hunif : ∀ v : HeightOneSpectrum Dinf, v.intValuation (unif v) = WithZero.exp (-1 : ℤ) :=
    fun v ↦ Classical.choose_spec v.intValuation_exists_uniformizer
  have hcop : Pairwise (Function.onFun IsCoprime (fun v : Sinf ↦ v.1.asIdeal ^ 2)) := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    exact (HeightOneSpectrum.isCoprime_of_ne x.1 y.1 hne).pow
  let crt := Ideal.quotientInfRingEquivPiQuotient (fun v : Sinf ↦ v.1.asIdeal ^ 2) hcop
  obtain ⟨q₁, hq₁⟩ := crt.surjective (fun v : Sinf ↦
    Ideal.Quotient.mk (v.1.asIdeal ^ 2) (if v.1 = v₁ then (1 : Dinf) else unif v.1))
  obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨q₂, hq₂⟩ := crt.surjective (fun v : Sinf ↦
    Ideal.Quotient.mk (v.1.asIdeal ^ 2) (unif v.1))
  obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  have hg₁_v₁ : v₁.valuation K (g₁ : K) = 1 := by
    have hmod : g₁ - 1 ∈ v₁.asIdeal ^ 2 := by
      have h := congrFun hq₁ ⟨v₁, hv₁S⟩
      simp only [crt, Ideal.quotientInfRingEquivPiQuotient_mk_apply, ↓reduceIte] at h
      exact Ideal.Quotient.eq.mp h
    have hlt : v₁.intValuation (g₁ - 1) < v₁.intValuation 1 := by
      have hle : v₁.intValuation (g₁ - 1) ≤ WithZero.exp (-2 : ℤ) :=
        (v₁.intValuation_le_pow_iff_mem (g₁ - 1) 2).mpr hmod
      rw [map_one]
      exact lt_of_le_of_lt hle (by
        change WithZero.exp (-2 : ℤ) < WithZero.exp (0 : ℤ)
        exact WithZero.exp_lt_exp.mpr (by omega))
    have hltK : v₁.valuation K (algebraMap Dinf K (g₁ - 1)) <
        v₁.valuation K (algebraMap Dinf K 1) := by
      rw [v₁.valuation_of_algebraMap, v₁.valuation_of_algebraMap]
      exact hlt
    have heq := valuation_add_eq_of_lt (v₁.valuation K) hltK
    rw [← map_add, show (g₁ - 1) + 1 = g₁ by ring, map_one, map_one] at heq
    exact heq
  have hg₁_other : ∀ v ∈ Sinf, v ≠ v₁ →
      v.valuation K (g₁ : K) = WithZero.exp (-1 : ℤ) := by
    intro v hv hne
    have hmod : g₁ - unif v ∈ v.asIdeal ^ 2 := by
      have h := congrFun hq₁ ⟨v, hv⟩
      simp only [crt, Ideal.quotientInfRingEquivPiQuotient_mk_apply, hne, ↓reduceIte] at h
      exact Ideal.Quotient.eq.mp h
    have hlt : v.valuation K (algebraMap Dinf K (g₁ - unif v)) <
        v.valuation K (algebraMap Dinf K (unif v)) := by
      rw [v.valuation_of_algebraMap, v.valuation_of_algebraMap, hunif v]
      exact lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem (g₁ - unif v) 2).mpr hmod)
        (WithZero.exp_lt_exp.mpr (by omega))
    have hadd : (g₁ : K) = algebraMap Dinf K (g₁ - unif v) + algebraMap Dinf K (unif v) := by
      change algebraMap Dinf K g₁ = _
      rw [← map_add]; congr 1; ring
    rw [hadd, valuation_add_eq_of_lt (v.valuation K) hlt, v.valuation_of_algebraMap, hunif v]
  have hg₂_all : ∀ v ∈ Sinf, v.valuation K (g₂ : K) = WithZero.exp (-1 : ℤ) := by
    intro v hv
    have hmod : g₂ - unif v ∈ v.asIdeal ^ 2 := by
      have h := congrFun hq₂ ⟨v, hv⟩
      simp only [crt, Ideal.quotientInfRingEquivPiQuotient_mk_apply] at h
      exact Ideal.Quotient.eq.mp h
    have hlt : v.valuation K (algebraMap Dinf K (g₂ - unif v)) <
        v.valuation K (algebraMap Dinf K (unif v)) := by
      rw [v.valuation_of_algebraMap, v.valuation_of_algebraMap, hunif v]
      exact lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem (g₂ - unif v) 2).mpr hmod)
        (WithZero.exp_lt_exp.mpr (by omega))
    have hadd : (g₂ : K) = algebraMap Dinf K (g₂ - unif v) + algebraMap Dinf K (unif v) := by
      change algebraMap Dinf K g₂ = _
      rw [← map_add]; congr 1; ring
    rw [hadd, valuation_add_eq_of_lt (v.valuation K) hlt, v.valuation_of_algebraMap, hunif v]
  obtain ⟨f₁₀, hf₁₀_ne, hf₁₀_mem⟩ := exists_clear_denom_integralClosure p (K := K) (g₁ : K)
  obtain ⟨f₂, hf₂_ne, hf₂_mem⟩ := exists_clear_denom_integralClosure p (K := K) (g₂ : K)
  let f₁ : A := Polynomial.X * f₁₀
  have hf₁_ne : f₁ ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hf₁₀_ne
  have hδ₁_pos : 1 ≤ f₁.natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hf₁₀_ne, Polynomial.natDegree_X]
    omega
  have hf₁_mem : algebraMap A K f₁ * (g₁ : K) ∈ D := by
    rw [show algebraMap A K f₁ * (g₁ : K) =
      algebraMap A K Polynomial.X * (algebraMap A K f₁₀ * (g₁ : K)) by
        simp [f₁, map_mul, mul_assoc]]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem D Polynomial.X) hf₁₀_mem
  let a₀ : D := ⟨algebraMap A K f₁ * (algebraMap A K f₁ * (g₁ : K)),
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem D f₁) hf₁_mem⟩
  let b₀ : D := ⟨algebraMap A K f₂ * (algebraMap A K f₂ * (g₂ : K)),
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem D f₂) hf₂_mem⟩
  let δ₁ : ℕ := f₁.natDegree
  let δ₂ : ℕ := f₂.natDegree
  let M : ℕ := δ₂ + 1
  let N : ℕ := 2 * M * δ₁ - δ₂
  have hN_add : N + δ₂ = 2 * M * δ₁ := by
    have hδ1 : 1 ≤ δ₁ := hδ₁_pos
    have hM1 : M = δ₂ + 1 := rfl
    have : δ₂ ≤ 2 * M * δ₁ := by nlinarith
    omega
  let a : D := a₀ ^ M
  let b : D := (algebraMap A D Polynomial.X) ^ (2 * N) * b₀
  have hval_poly_exp : ∀ (v : HeightOneSpectrum Dinf) (hv : v ∈ Sinf) (e : ℕ),
      v.valuation K (algebraMap Ainf K (infPolyUInf p)) = WithZero.exp (-(e : ℤ)) →
      ∀ h : A, h ≠ 0 →
      v.valuation K (algebraMap A K h) = WithZero.exp ((h.natDegree * e : ℕ) : ℤ) := by
    intro v hv e he h hh
    rw [valuation_poly_at_inf p v ((hmemS v).mp hv) hh, he, ← WithZero.exp_neg, neg_neg,
      ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_mul]
  have hval_a_v₁ : ∀ e : ℕ,
      v₁.valuation K (algebraMap Ainf K (infPolyUInf p)) = WithZero.exp (-(e : ℤ)) →
      v₁.valuation K (a : K) = WithZero.exp (2 * (M : ℤ) * (δ₁ : ℤ) * (e : ℤ)) := by
    intro e he
    have hf₁_v := hval_poly_exp v₁ hv₁S e he f₁ hf₁_ne
    change v₁.valuation K ((a₀ : K) ^ M) = _
    rw [map_pow]
    have ha₀_v : v₁.valuation K (a₀ : K) = WithZero.exp (2 * (δ₁ : ℤ) * (e : ℤ)) := by
      change v₁.valuation K (algebraMap A K f₁ * (algebraMap A K f₁ * (g₁ : K))) = _
      rw [Valuation.map_mul, Valuation.map_mul, hf₁_v, hg₁_v₁, mul_one, ← WithZero.exp_add]
      congr 1; push_cast [δ₁]; ring
    rw [ha₀_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hval_a_other : ∀ v ∈ Sinf, v ≠ v₁ → ∀ e : ℕ,
      v.valuation K (algebraMap Ainf K (infPolyUInf p)) = WithZero.exp (-(e : ℤ)) →
      v.valuation K (a : K) = WithZero.exp (2 * (M : ℤ) * (δ₁ : ℤ) * (e : ℤ) - (M : ℤ)) := by
    intro v hv hne e he
    have hf₁_v := hval_poly_exp v hv e he f₁ hf₁_ne
    change v.valuation K ((a₀ : K) ^ M) = _
    rw [map_pow]
    have ha₀_v : v.valuation K (a₀ : K) = WithZero.exp (2 * (δ₁ : ℤ) * (e : ℤ) - 1) := by
      change v.valuation K (algebraMap A K f₁ * (algebraMap A K f₁ * (g₁ : K))) = _
      rw [Valuation.map_mul, Valuation.map_mul, hf₁_v, hg₁_other v hv hne,
        ← WithZero.exp_add, ← WithZero.exp_add]
      congr 1; push_cast [δ₁]; ring
    rw [ha₀_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hval_b_all : ∀ v ∈ Sinf, ∀ e : ℕ,
      v.valuation K (algebraMap Ainf K (infPolyUInf p)) = WithZero.exp (-(e : ℤ)) →
      v.valuation K (b : K) = WithZero.exp (4 * (M : ℤ) * (δ₁ : ℤ) * (e : ℤ) - 1) := by
    intro v hv e he
    have hf₂_v := hval_poly_exp v hv e he f₂ hf₂_ne
    have hX_v := hval_poly_exp v hv e he Polynomial.X Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X, one_mul] at hX_v
    change v.valuation K ((algebraMap A K Polynomial.X) ^ (2 * N) *
      (algebraMap A K f₂ * (algebraMap A K f₂ * (g₂ : K)))) = _
    rw [Valuation.map_mul, map_pow, Valuation.map_mul, Valuation.map_mul, hX_v, hf₂_v,
      hg₂_all v hv, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_add,
      ← WithZero.exp_add]
    congr 1
    have hN_int : (N : ℤ) + (f₂.natDegree : ℤ) = 2 * (M : ℤ) * (δ₁ : ℤ) := by
      exact_mod_cast hN_add
    push_cast
    linear_combination (2 * (e : ℤ)) * hN_int
  obtain ⟨e₁, _, he₁⟩ := hexp_u v₁ hv₁S
  have ha_ne : a ≠ 0 := by
    intro h0
    have hv0 := hval_a_v₁ e₁ he₁
    rw [h0, ZeroMemClass.coe_zero, map_zero] at hv0
    exact WithZero.zero_ne_coe hv0
  have hb_ne : b ≠ 0 := by
    intro h0
    have hv0 := hval_b_all v₁ hv₁S e₁ he₁
    rw [h0, ZeroMemClass.coe_zero, map_zero] at hv0
    exact WithZero.zero_ne_coe hv0
  have hv₁_lt : v₁.valuation K ((b : K) / (a : K) ^ 2) < 1 := by
    rw [map_div₀, map_pow, hval_b_all v₁ hv₁S e₁ he₁, hval_a_v₁ e₁ he₁,
      ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_sub]
    change WithZero.exp _ < WithZero.exp (0 : ℤ)
    exact WithZero.exp_lt_exp.mpr (by push_cast; linarith)
  have hram : ∀ v : HeightOneSpectrum Dinf,
      algebraMap Ainf Dinf (infPolyUInf p) ∈ v.asIdeal → v ≠ v₁ →
      v.valuation K (a : K) ^ 2 < v.valuation K (b : K) ∧
        ∃ k : ℤ, v.valuation K (b : K) = WithZero.exp (2 * k + 1) := by
    intro v hv hne
    have hvS : v ∈ Sinf := (hmemS v).mpr hv
    obtain ⟨e, _, he⟩ := hexp_u v hvS
    rw [hval_a_other v hvS hne e he, hval_b_all v hvS e he, ← WithZero.exp_nsmul, nsmul_eq_mul]
    refine ⟨WithZero.exp_lt_exp.mpr (by
      have hM : 1 ≤ (M : ℤ) := by omega
      push_cast; linarith), 2 * (M : ℤ) * (δ₁ : ℤ) * (e : ℤ) - 1, by congr 1; ring⟩
  have hirr : Irreducible (quadPoly (a : K) (b : K)) := by
    apply quadPoly_irreducible_of_no_root
    intro x hx
    obtain ⟨hlt, k, hodd⟩ := hram v₂ ((hmemS v₂).mp hv₂S) hv₂_ne
    have hx_eq : -(b : K) = x ^ 2 + (a : K) * x := by linear_combination -hx
    have hgt : v₂.valuation K (a : K) < v₂.valuation K x := by
      by_contra hle
      push Not at hle
      have h1 : v₂.valuation K (x ^ 2) ≤ v₂.valuation K (a : K) ^ 2 := by
        rw [map_pow, sq, sq]; exact mul_le_mul' hle hle
      have h2 : v₂.valuation K ((a : K) * x) ≤ v₂.valuation K (a : K) ^ 2 := by
        rw [Valuation.map_mul, sq]; exact mul_le_mul_right hle _
      have h3 : v₂.valuation K (b : K) ≤ v₂.valuation K (a : K) ^ 2 := by
        rw [← Valuation.map_neg, hx_eq]
        exact ((v₂.valuation K).map_add_le_max' _ _).trans (max_le h1 h2)
      exact not_lt_of_ge h3 hlt
    have hterm : v₂.valuation K ((a : K) * x) < v₂.valuation K (x ^ 2) := by
      rw [Valuation.map_mul, map_pow, sq]
      have hxpos : (0 : WithZero (Multiplicative ℤ)) < v₂.valuation K x :=
        lt_of_le_of_lt zero_le hgt
      exact mul_lt_mul_of_pos_right hgt hxpos
    have hbeq : v₂.valuation K (b : K) = v₂.valuation K x ^ 2 := by
      rw [← Valuation.map_neg, hx_eq, add_comm, valuation_add_eq_of_lt (v₂.valuation K) hterm,
        map_pow]
    have hx_ne : v₂.valuation K x ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hbeq
      exact WithZero.zero_ne_coe (hbeq.symm.trans hodd)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx_ne
    have heven : v₂.valuation K (b : K) = WithZero.exp (2 * Multiplicative.toAdd m) := by
      rw [hbeq, ← hm]
      change WithZero.exp (Multiplicative.toAdd m) ^ 2 = _
      rw [← WithZero.exp_nsmul, nsmul_eq_mul]
      rfl
    have hpar : 2 * Multiplicative.toAdd m = 2 * k + 1 :=
      WithZero.exp_injective (heven.symm.trans hodd)
    omega
  exact ⟨a, b, ha_ne, hb_ne, hirr, hv₁_lt, hram⟩

private lemma exists_quad_coeffs_one_place (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    [IsDedekindDomain (integralClosure (infPolySubring p) K)]
    [IsFractionRing (integralClosure (infPolySubring p) K) K]
    (v₁ : HeightOneSpectrum (integralClosure (infPolySubring p) K))
    (hv₁ : algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
      v₁.asIdeal)
    (honly : ∀ v : HeightOneSpectrum (integralClosure (infPolySubring p) K),
      algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
        v.asIdeal → v = v₁)
    (e₁ : ℕ) (he₁_pos : 0 < e₁)
    (he₁ : v₁.valuation K (algebraMap (infPolySubring p) K (infPolyUInf p)) =
      WithZero.exp (-(e₁ : ℤ))) :
    ∃ (a b : integralClosure (Polynomial (ZMod p)) K),
      a ≠ 0 ∧ b ≠ 0 ∧ Irreducible (quadPoly (a : K) (b : K)) ∧
      v₁.valuation K ((b : K) / (a : K) ^ 2) < 1 := by
  let A := Polynomial (ZMod p)
  let Ainf := infPolySubring p
  let D := integralClosure A K
  let Dinf := integralClosure Ainf K
  let a : D := algebraMap A D Polynomial.X
  let b : D := 1
  have hval_X : v₁.valuation K (a : K) = WithZero.exp (e₁ : ℤ) := by
    have h := valuation_poly_at_inf p v₁ hv₁ Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X, pow_one, he₁, ← WithZero.exp_neg, neg_neg] at h
    exact h
  have ha_ne : a ≠ 0 := by
    intro h0
    have hv0 := hval_X
    rw [h0, ZeroMemClass.coe_zero, map_zero] at hv0
    exact WithZero.zero_ne_coe hv0
  have hv₁_lt : v₁.valuation K ((b : K) / (a : K) ^ 2) < 1 := by
    have hb1 : (b : K) = 1 := rfl
    rw [hb1, map_div₀, map_one, map_pow, hval_X,
      ← WithZero.exp_nsmul, nsmul_eq_mul, one_div, ← WithZero.exp_neg]
    change WithZero.exp _ < WithZero.exp (0 : ℤ)
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hirr : Irreducible (quadPoly (a : K) (b : K)) := by
    apply quadPoly_irreducible_of_no_root
    intro θ hθ
    have hθ_int : θ ∈ D := by
      refine ⟨quadPoly Polynomial.X 1, quadPoly_monic Polynomial.X 1, ?_⟩
      change (Polynomial.X ^ 2 + Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C 1).eval₂
        (algebraMap A K) θ = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C, map_one]
      exact hθ
    let θ' : K := -(a : K) - θ
    have hθ'_int : θ' ∈ D := Subalgebra.sub_mem _ (Subalgebra.neg_mem _ a.2) hθ_int
    have hθ'_eq : θ' ^ 2 + (a : K) * θ' + (b : K) = 0 := by
      dsimp only [θ']; linear_combination hθ
    have hprod : θ * θ' = 1 := by
      have hb1 : (b : K) = 1 := rfl
      dsimp only [θ']; linear_combination -hθ + hb1
    have hne1 : v₁.valuation K θ ≠ 1 := by
      intro h1
      have hle : v₁.valuation K ((a : K) * θ) ≤ 1 := by
        have heq : (a : K) * θ = -(θ ^ 2 + 1) := by
          have hb1 : (b : K) = 1 := rfl; linear_combination hθ - hb1
        rw [heq, Valuation.map_neg]
        refine ((v₁.valuation K).map_add_le_max' _ _).trans (max_le ?_ (by simp))
        change v₁.valuation K (θ ^ 2) ≤ 1
        rw [map_pow, h1, one_pow]
      rw [Valuation.map_mul, h1, mul_one, hval_X] at hle
      have hle0 : (e₁ : ℤ) ≤ 0 := WithZero.exp_le_exp.mp hle
      omega
    have hex_lt : ∃ z : K, z ∈ D ∧ z ^ 2 + (a : K) * z + (b : K) = 0 ∧ v₁.valuation K z < 1 := by
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact ⟨θ, hθ_int, hθ, hlt⟩
      · refine ⟨θ', hθ'_int, hθ'_eq, ?_⟩
        have hmul1 : v₁.valuation K θ * v₁.valuation K θ' = 1 := by
          rw [← Valuation.map_mul, hprod, map_one]
        have hpos : (0 : WithZero (Multiplicative ℤ)) < v₁.valuation K θ :=
          lt_trans (by simp) hgt
        have hinv : v₁.valuation K θ' = (v₁.valuation K θ)⁻¹ := by
          apply mul_left_cancel₀ hpos.ne'
          rw [hmul1, mul_inv_cancel₀ hpos.ne']
        rw [hinv]
        exact inv_lt_one_of_one_lt₀ hgt
    obtain ⟨z, hzD, hz_eq, hzv₁⟩ := hex_lt
    have hz_inf : z ∈ Dinf := by
      have hall : ∀ v : HeightOneSpectrum Dinf, v.valuation K z ≤ 1 := by
        intro v
        by_cases hv : v = v₁
        · rw [hv]; exact hzv₁.le
        · have hnot : algebraMap Ainf Dinf (infPolyUInf p) ∉ v.asIdeal :=
            fun hm ↦ hv (honly v hm)
          exact valuation_le_one_of_mem_polyClosure_of_notMem_uInf p inferInstance inferInstance
            v hnot hzD
      obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Dinf) (K := K)
        z hall
      exact hy ▸ y.2
    have hz0 : z = 0 := eq_zero_of_mem_both_closures_of_valuation_lt_one p inferInstance
      inferInstance v₁ hzD hz_inf hzv₁
    rw [hz0] at hz_eq
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, zero_add] at hz_eq
    exact one_ne_zero hz_eq
  exact ⟨a, b, ha_ne, one_ne_zero, hirr, hv₁_lt⟩

/-- Construction of coefficients `a, b ∈ integralClosure (Polynomial (ZMod p)) K` whose monic
quadratic `X^2 + a X + b` is irreducible over `K`, splits at a chosen infinity place `v₁`, and
ramifies at all other infinity places of `K`. -/
theorem exists_quad_coeffs (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    [IsDedekindDomain (integralClosure (infPolySubring p) K)]
    [IsFractionRing (integralClosure (infPolySubring p) K) K] :
    ∃ (v₁ : HeightOneSpectrum (integralClosure (infPolySubring p) K))
      (a b : integralClosure (Polynomial (ZMod p)) K),
      a ≠ 0 ∧ b ≠ 0 ∧ Irreducible (quadPoly (a : K) (b : K)) ∧
      algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
        v₁.asIdeal ∧
      v₁.valuation K ((b : K) / (a : K) ^ 2) < 1 ∧
      ∀ v : HeightOneSpectrum (integralClosure (infPolySubring p) K),
        algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∈
          v.asIdeal →
        v ≠ v₁ →
        v.valuation K (a : K) ^ 2 < v.valuation K (b : K) ∧
          ∃ k : ℤ, v.valuation K (b : K) = WithZero.exp (2 * k + 1) := by
  classical
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Dinf := integralClosure Ainf K
  let uInfD : Dinf := algebraMap Ainf Dinf (infPolyUInf p)
  have huInfD_ne : uInfD ≠ 0 := by
    intro h0
    have hK : algebraMap F K (infPolyUInf p : F) = 0 := by
      have hval : algebraMap Ainf K (infPolyUInf p) = 0 := congrArg Subtype.val h0
      rwa [IsScalarTower.algebraMap_apply Ainf F K] at hval
    exact infPolyUInf_ne_zero p (Subtype.ext ((algebraMap F K).injective
      (hK.trans (map_zero _).symm)))
  obtain ⟨v₁, hv₁⟩ := exists_inf_place p (K := K)
  have hSfin : {v : HeightOneSpectrum Dinf | uInfD ∈ v.asIdeal}.Finite :=
    finite_heightOneSpectrum_containing huInfD_ne
  let Sinf : Finset (HeightOneSpectrum Dinf) := hSfin.toFinset
  have hmemS : ∀ v : HeightOneSpectrum Dinf, v ∈ Sinf ↔ uInfD ∈ v.asIdeal := fun v ↦ by
    simp [Sinf]
  have hv₁S : v₁ ∈ Sinf := (hmemS v₁).mpr hv₁
  have hexp_u : ∀ v ∈ Sinf, ∃ e : ℕ, 0 < e ∧
      v.valuation K (algebraMap Ainf K (infPolyUInf p)) = WithZero.exp (-(e : ℤ)) := by
    intro v hv
    have hv_lt : v.valuation K (algebraMap Ainf K (infPolyUInf p)) < 1 := by
      rw [IsScalarTower.algebraMap_apply Ainf Dinf K, v.valuation_lt_one_iff_mem]
      exact (hmemS v).mp hv
    have hv_ne : v.valuation K (algebraMap Ainf K (infPolyUInf p)) ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply Ainf Dinf K, Valuation.ne_zero_iff]
      exact fun h ↦ huInfD_ne (Subtype.ext h)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
    have hm_neg : Multiplicative.toAdd m < 0 := by
      have hlt' : WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (0 : ℤ) := by
        change (m : WithZero (Multiplicative ℤ)) < 1
        rwa [hm]
      exact WithZero.exp_lt_exp.mp hlt'
    refine ⟨(-Multiplicative.toAdd m).toNat, by omega, ?_⟩
    rw [← hm]
    have hcast : -(((-Multiplicative.toAdd m).toNat : ℤ)) = Multiplicative.toAdd m := by omega
    rw [hcast]
    rfl
  by_cases hother : ∃ v₂ ∈ Sinf, v₂ ≠ v₁
  · obtain ⟨v₂, hv₂S, hv₂_ne⟩ := hother
    obtain ⟨a, b, ha, hb, hirr, hv₁_lt, hram⟩ :=
      exists_quad_coeffs_two_places p K v₁ v₂ Sinf hmemS hv₁S hv₂S hv₂_ne hexp_u
    exact ⟨v₁, a, b, ha, hb, hirr, hv₁, hv₁_lt, hram⟩
  · push Not at hother
    have honly : ∀ v : HeightOneSpectrum Dinf, uInfD ∈ v.asIdeal → v = v₁ := fun v hv ↦
      hother v ((hmemS v).mpr hv)
    obtain ⟨e₁, he₁_pos, he₁⟩ := hexp_u v₁ hv₁S
    obtain ⟨a, b, ha, hb, hirr, hv₁_lt⟩ :=
      exists_quad_coeffs_one_place p K v₁ hv₁ honly e₁ he₁_pos he₁
    exact ⟨v₁, a, b, ha, hb, hirr, hv₁, hv₁_lt, fun v hv hne ↦ absurd (honly v hv) hne⟩

end FirstOrder.Ring
