module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.KatzMiddleConvolution.MiddleConvInversion

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Katz's Middle-Convolution Rank-Reduction and Physical Rigidity Theorem

This module completes the Dettweiler–Reiter–Völklein linear-algebraic proof of Katz's
rank-reduction existence theorem and physical rigidity theorem for irreducible rigid tame
monodromy tuples over an algebraically closed field `E`:

* Scott's inequality (`scott_inequality`): for an irreducible tuple $g : \mathrm{Fin}\,n \to
  \mathrm{GL}_r(E)$ with $r \ge 2$, $\sum_{k=0}^{n-1} \dim \ker(g_k - 1) + \dim \ker(P_g - 1)
  \le (n - 1) r$;
* Existence of a rank-reducing scalar twist $(\delta, \mu)$ with $\mu \neq 1$ and $1 \le r' < r$
  whenever $\mathrm{rig}(A) = 2$ and $r \ge 2$ (`exists_rank_reducing_twist`);
* Preservation of product $1$, irreducibility, tame rigidity index $\mathrm{rig}(A') =
  \mathrm{rig}(A)$, and pairwise local conjugacy under middle convolution (`mc_step_invariants`);
* Physical rigidity by strong induction on the rank $r$ via exact middle-convolution inversion
  $\mathrm{MC}_{\mu^{-1}}(\mathrm{MC}_\mu(g)) \simeq g$ (`katz_rank_reduction_and_rigidity`).

All theorems in this module are proved unconditionally under standard Lean axioms.

## References

* N. M. Katz (1996), *Rigid Local Systems*, Annals of Mathematics Studies 139, Princeton
  University Press, Theorem 1.1.2 & Main Theorem 5.2.1.
* M. Dettweiler and S. Reiter (2000), *An algorithm of Katz and its application to the inverse
  Galois problem*, J. Symbolic Comput. 30 (6), 761–798, Theorem 3.5 & Corollary 3.6,
  DOI `10.1006/jsco.2000.0382`.
* H. Völklein (2001), *The braid group and linear rigidity*, Geom. Dedicata 84, 135–150,
  DOI `10.1023/A:1010394025558`.
-/

public noncomputable section

open Finset Matrix

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Matrix / GL Helpers, Centralizer Bridge, and Rigidity Index -/

/-- Tame rigidity index of a tuple `A : Fin m → GL (Fin r) E`, expressed via `endCentralizer`. -/
@[expose]
def rigIndexGL {E : Type*} [Field E] {m r : ℕ} (A : Fin m → GL (Fin r) E) : ℤ :=
  (2 - (m : ℤ)) * (r : ℤ) ^ 2 +
    ∑ i : Fin m, (Module.finrank E (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin') : ℤ)

/-- Unfolding identity for `rigIndexGL`. -/
theorem rigIndexGL_eq {E : Type*} [Field E] {m r : ℕ} (A : Fin m → GL (Fin r) E) :
    rigIndexGL A = (2 - (m : ℤ)) * (r : ℤ) ^ 2 +
      ∑ i : Fin m,
        (Module.finrank E (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin') : ℤ) := rfl

/-- Convert a linear equivalence `e : (Fin r → E) ≃ₗ[E] (Fin r → E)` into `GL (Fin r) E`. -/
def glOfLinearEquiv {E : Type*} [Field E] {r : ℕ}
    (e : (Fin r → E) ≃ₗ[E] (Fin r → E)) : GL (Fin r) E where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [h, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [h, LinearMap.toMatrix'_id]

@[simp]
theorem glOfLinearEquiv_mulVec {E : Type*} [Field E] {r : ℕ}
    (e : (Fin r → E) ≃ₗ[E] (Fin r → E)) (v : Fin r → E) :
    (glOfLinearEquiv e : Matrix (Fin r) (Fin r) E).mulVec v = e v := by
  change (LinearMap.toMatrix' e.toLinearMap).toLin' v = e v
  rw [Matrix.toLin'_toMatrix']
  rfl

/-- Convert `Q : GL (Fin r) E` to a linear equivalence `(Fin r → E) ≃ₗ[E] (Fin r → E)`. -/
def linearEquivOfGL {E : Type*} [Field E] {r : ℕ} (Q : GL (Fin r) E) :
    (Fin r → E) ≃ₗ[E] (Fin r → E) where
  toFun := (Q : Matrix (Fin r) (Fin r) E).toLin'
  invFun := ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).toLin'
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv v := by
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [Units.inv_mul Q, Matrix.one_mulVec]
  right_inv v := by
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [Units.mul_inv Q, Matrix.one_mulVec]

@[simp]
theorem linearEquivOfGL_apply {E : Type*} [Field E] {r : ℕ} (Q : GL (Fin r) E) (v : Fin r → E) :
    linearEquivOfGL Q v = (Q : Matrix (Fin r) (Fin r) E).mulVec v := by rfl

@[simp]
theorem linearEquivOfGL_symm_apply {E : Type*} [Field E] {r : ℕ} (Q : GL (Fin r) E)
    (v : Fin r → E) :
    (linearEquivOfGL Q).symm v = ((Q⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec v := by
  rfl

/-- Conjugacy in `GL (Fin r) E` is equivalent to `EndConjugate` of the associated linear maps. -/
theorem isConj_gl_iff_endConjugate {E : Type*} [Field E] {r : ℕ}
    (g₁ g₂ : GL (Fin r) E) :
    IsConj g₁ g₂ ↔
      EndConjugate (g₁ : Matrix (Fin r) (Fin r) E).toLin'
        (g₂ : Matrix (Fin r) (Fin r) E).toLin' := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := isConj_iff.mp h
    refine ⟨linearEquivOfGL Q, ?_⟩
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, linearEquivOfGL_apply,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    have hmul : (Q : Matrix (Fin r) (Fin r) E) * (g₁ : Matrix (Fin r) (Fin r) E) =
        (g₂ : Matrix (Fin r) (Fin r) E) * (Q : Matrix (Fin r) (Fin r) E) := by
      have h1 : Q * g₁ = g₂ * Q := by rw [← hQ]; group
      exact congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E)) h1
    rw [hmul]
  · rintro ⟨e, he⟩
    rw [isConj_iff]
    refine ⟨glOfLinearEquiv e, ?_⟩
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h1 := congrArg (fun T ↦ T (e.symm v)) he
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
      e.apply_symm_apply] at h1
    have hinv : (((glOfLinearEquiv e)⁻¹ : GL (Fin r) E) :
        Matrix (Fin r) (Fin r) E).mulVec v = e.symm v := by
      change (LinearMap.toMatrix' e.symm.toLinearMap).toLin' v = e.symm v
      rw [Matrix.toLin'_toMatrix']; rfl
    change ((glOfLinearEquiv e : Matrix (Fin r) (Fin r) E) * (g₁ : Matrix (Fin r) (Fin r) E) *
      (((glOfLinearEquiv e)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)).mulVec v =
      (g₂ : Matrix (Fin r) (Fin r) E).mulVec v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, glOfLinearEquiv_mulVec, h1]

/-- Any equivariant linear equivalence between two tuples in `GL (Fin r) E` yields a simultaneous
conjugator `Q : GL (Fin r) E`. -/
theorem exists_conj_of_equiv {E : Type*} [Field E] {m r : ℕ}
    {A B : Fin m → GL (Fin r) E} (e : (Fin r → E) ≃ₗ[E] (Fin r → E))
    (he : ∀ i : Fin m, ∀ v : Fin r → E,
      e ((A i : Matrix (Fin r) (Fin r) E).mulVec v) =
        (B i : Matrix (Fin r) (Fin r) E).mulVec (e v)) :
    ∃ Q : GL (Fin r) E, ∀ i : Fin m, B i = Q * A i * Q⁻¹ := by
  refine ⟨glOfLinearEquiv e, fun i ↦ ?_⟩
  apply Units.ext
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hinv : (((glOfLinearEquiv e)⁻¹ : GL (Fin r) E) :
      Matrix (Fin r) (Fin r) E).mulVec v = e.symm v := by
    change (LinearMap.toMatrix' e.symm.toLinearMap).toLin' v = e.symm v
    rw [Matrix.toLin'_toMatrix']; rfl
  change (B i : Matrix (Fin r) (Fin r) E).mulVec v =
    ((glOfLinearEquiv e : Matrix (Fin r) (Fin r) E) * (A i : Matrix (Fin r) (Fin r) E) *
      (((glOfLinearEquiv e)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)).mulVec v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, glOfLinearEquiv_mulVec, he i,
    e.apply_symm_apply]

private lemma list_ofFn_prod_split {G : Type*} [Monoid G] {n : ℕ} (A : Fin (n + 1) → G) :
    (List.ofFn A).prod = (List.ofFn (fun k : Fin n ↦ A k.castSucc)).prod * A (Fin.last n) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

/-- If `(List.ofFn A).prod = 1` in a group `G`, then `A (Fin.last n)` is the inverse of the
product of the first `n` entries. -/
theorem last_eq_prod_init_inv {G : Type*} [Group G] {n : ℕ} {A : Fin (n + 1) → G}
    (hprod : (List.ofFn A).prod = 1) :
    A (Fin.last n) = ((List.ofFn (fun k : Fin n ↦ A k.castSucc)).prod)⁻¹ := by
  rw [list_ofFn_prod_split] at hprod
  exact eq_inv_of_mul_eq_one_right hprod

/-- If a finite-dimensional subspace `W` is invariant under an invertible matrix `M : GL (Fin r) E`,
it is also invariant under `M⁻¹`. -/
theorem inv_mapsTo_of_mapsTo {E : Type*} [Field E] {r : ℕ}
    (M : GL (Fin r) E) (W : Submodule E (Fin r → E))
    (hW : ∀ v ∈ W, (M : Matrix (Fin r) (Fin r) E).mulVec v ∈ W) :
    ∀ v ∈ W, ((M⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec v ∈ W := by
  let fW : Module.End E W := (M : Matrix (Fin r) (Fin r) E).toLin'.restrict hW
  have hinj : Function.Injective fW := by
    intro x y hxy
    apply Subtype.ext
    have h1 : (M : Matrix (Fin r) (Fin r) E).mulVec x.1 =
        (M : Matrix (Fin r) (Fin r) E).mulVec y.1 :=
      congrArg Subtype.val hxy
    have h2 := congrArg (((M⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec) h1
    simpa [Matrix.mulVec_mulVec, Units.inv_mul] using h2
  have hsurj : Function.Surjective fW := LinearMap.injective_iff_surjective.mp hinj
  intro v hv
  obtain ⟨⟨u, hu⟩, hfu⟩ := hsurj ⟨v, hv⟩
  have hMu : (M : Matrix (Fin r) (Fin r) E).mulVec u = v := congrArg Subtype.val hfu
  have hinv : ((M⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec v = u := by
    rw [← hMu, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rwa [hinv]

/-- For a tuple `A : Fin (n + 1) → GL (Fin r) E` with `(List.ofFn A).prod = 1`, irreducibility of
`A` is equivalent to irreducibility of any scalar twist `k ↦ δ k • A k.castSucc` on `Fin n`. -/
theorem isIrreducibleGLTuple_iff_init_twist {E : Type*} [Field E] {n r : ℕ}
    (A : Fin (n + 1) → GL (Fin r) E) (hprod : (List.ofFn A).prod = 1) (δ : Fin n → Eˣ) :
    IsIrreducibleGLTuple A ↔ IsIrreducibleGLTuple (fun k : Fin n ↦ δ k • A k.castSucc) := by
  have hinv_iff : ∀ W : Submodule E (Fin r → E),
      (∀ i : Fin (n + 1), ∀ v ∈ W, (A i : Matrix (Fin r) (Fin r) E).mulVec v ∈ W) ↔
      (∀ k : Fin n, ∀ v ∈ W,
        ((δ k • A k.castSucc : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec v ∈ W) := by
    intro W
    constructor
    · intro hW k v hv
      change ((δ k : E) • (A k.castSucc : Matrix (Fin r) (Fin r) E)).mulVec v ∈ W
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hW k.castSucc v hv)
    · intro hW
      have hW_init : ∀ k : Fin n, ∀ v ∈ W,
          (A k.castSucc : Matrix (Fin r) (Fin r) E).mulVec v ∈ W := by
        intro k v hv
        have h1 := hW k v hv
        change ((δ k : E) • (A k.castSucc : Matrix (Fin r) (Fin r) E)).mulVec v ∈ W at h1
        rw [Matrix.smul_mulVec] at h1
        have h2 := Submodule.smul_mem W ((δ k)⁻¹ : Eˣ) h1
        simpa [smul_smul, Units.inv_mul] using h2
      have hW_prod : ∀ l : List (GL (Fin r) E),
          (∀ M ∈ l, ∀ v ∈ W, (M : Matrix (Fin r) (Fin r) E).mulVec v ∈ W) →
          ∀ v ∈ W, (l.prod : Matrix (Fin r) (Fin r) E).mulVec v ∈ W := by
        intro l hl
        induction l with
        | nil => intro v hv; simpa using hv
        | cons M ms ih =>
          intro v hv
          rw [List.prod_cons]
          change ((M : Matrix (Fin r) (Fin r) E) *
            (ms.prod : Matrix (Fin r) (Fin r) E)).mulVec v ∈ W
          rw [← Matrix.mulVec_mulVec]
          exact hl M List.mem_cons_self _ (ih (fun N hN ↦ hl N (List.mem_cons_of_mem _ hN)) v hv)
      intro i
      refine Fin.lastCases ?_ hW_init i
      rw [last_eq_prod_init_inv hprod]
      refine inv_mapsTo_of_mapsTo _ W (hW_prod _ fun M hM ↦ ?_)
      rw [List.mem_ofFn] at hM
      obtain ⟨k, rfl⟩ := hM
      exact hW_init k
  constructor
  · rintro ⟨hr, h⟩; exact ⟨hr, fun W hW ↦ h W ((hinv_iff W).mpr hW)⟩
  · rintro ⟨hr, h⟩; exact ⟨hr, fun W hW ↦ h W ((hinv_iff W).mp hW)⟩

/-- Scalar twist of a list product of `GL` elements. -/
theorem list_ofFn_prod_smul {E : Type*} [Field E] {n r : ℕ}
    (δ : Fin n → Eˣ) (B : Fin n → GL (Fin r) E) :
    (List.ofFn (fun k : Fin n ↦ δ k • B k)).prod =
      (List.ofFn δ).prod • (List.ofFn B).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih (fun k ↦ δ k.succ) (fun k ↦ B k.succ)]
    apply Units.ext
    change ((δ 0 : E) • (B 0 : Matrix (Fin r) (Fin r) E)) *
        (((List.ofFn (fun k : Fin n ↦ δ k.succ)).prod : Eˣ) •
          ((List.ofFn (fun k : Fin n ↦ B k.succ)).prod : Matrix (Fin r) (Fin r) E)) =
      (((δ 0 * (List.ofFn (fun k : Fin n ↦ δ k.succ)).prod : Eˣ) : E) •
        ((B 0 : Matrix (Fin r) (Fin r) E) *
          ((List.ofFn (fun k : Fin n ↦ B k.succ)).prod : Matrix (Fin r) (Fin r) E)))
    simp [Units.smul_def, smul_smul, mul_comm]

/-- An irreducible tuple `A : Fin (n + 1) → GL (Fin r) E` with product `1` and `2 ≤ r` over an
algebraically closed field necessarily has `2 ≤ n`. -/
theorem two_le_of_irreducible_of_two_le_rank {E : Type*} [Field E] [IsAlgClosed E] {n r : ℕ}
    {A : Fin (n + 1) → GL (Fin r) E} (hprod : (List.ofFn A).prod = 1)
    (hirr : IsIrreducibleGLTuple A) (hr : 2 ≤ r) :
    2 ≤ n := by
  by_contra hlt
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · -- `n = 0`: `A 0 = 1`, contradicting irreducibility for `2 ≤ r`
    have hA0 : A 0 = 1 := by simpa using hprod
    let e0 : Fin r → E := Pi.single ⟨0, by omega⟩ 1
    have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h ⟨0, by omega⟩; simp [e0] at this
    have h0 : e0 = 0 := eq_zero_of_all_smul_of_irreducible hirr hr (c := fun _ ↦ 1) (fun i ↦ by
      fin_cases i; simp [hA0])
    exact he0_ne h0
  · -- `n = 1`: `A 1 = (A 0)⁻¹`, any eigenvector of `A 0` is a common eigenvector
    have hA1 : A 1 = (A 0)⁻¹ := by
      have h := last_eq_prod_init_inv hprod
      simpa using h
    have hnt : Nontrivial (Fin r → E) :=
      Module.nontrivial_of_finrank_pos (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (A 0 : Matrix (Fin r) (Fin r) E).toLin'
    obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv_eig.right
    have hv0 : (A 0 : Matrix (Fin r) (Fin r) E).mulVec v = μ • v := by
      simpa [Matrix.toLin'_apply] using hv_eig.apply_eq_smul
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv0
      have h1 := congrArg ((((A 0)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec) hv0
      simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hv_ne h1
    have hv1 : (A 1 : Matrix (Fin r) (Fin r) E).mulVec v = μ⁻¹ • v := by
      rw [hA1]
      have h1 := congrArg ((((A 0)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec) hv0
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      have h2 := congrArg (μ⁻¹ • ·) h1.symm
      simpa [smul_smul, inv_mul_cancel₀ hμ0] using h2
    have h0 : v = 0 := eq_zero_of_all_smul_of_irreducible hirr hr
      (c := fun i ↦ if i = 0 then μ else μ⁻¹) (fun i ↦ by
        fin_cases i
        · simpa using hv0
        · simpa using hv1)
    exact hv_ne h0

/-! ### 2. Scott's Inequality and Existence of a Rank-Reducing Twist -/

/-- **Scott's Inequality** (Scott 1977; Dettweiler–Reiter 2000): for an irreducible tuple
`g : Fin n → GL (Fin r) E` with `2 ≤ r` and `1 ≤ n`,
$$\sum_{k = 0}^{n - 1} \dim_E \ker(g_k - 1) + \dim_E \ker(P_g - 1) \le (n - 1) r.$$ -/
theorem scott_inequality {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) (hirr : IsIrreducibleGLTuple g) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1) +
      kerPowDim (((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 ≤
      (n - 1) * r := by
  let S := mcSumMap g
  have hS_surj : Function.Surjective S := by
    rw [← LinearMap.range_eq_top]
    let R := LinearMap.range S
    have hR_inv : ∀ j : Fin n, ∀ x ∈ R, (g j : Matrix (Fin r) (Fin r) E).mulVec x ∈ R := by
      intro j x hx
      have hdiff : (g j : Matrix (Fin r) (Fin r) E).mulVec x - x ∈ R := by
        refine ⟨LinearMap.single E _ j x, ?_⟩
        simp only [S, mcSumMap_apply, LinearMap.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact absurd (mem_univ _) h
      have : (g j : Matrix (Fin r) (Fin r) E).mulVec x =
          x + ((g j : Matrix (Fin r) (Fin r) E).mulVec x - x) := by abel
      rw [this]; exact Submodule.add_mem _ hx hdiff
    rcases hirr.2 R hR_inv with hbot | htop
    · exfalso
      let e0 : Fin r → E := Pi.single ⟨0, by omega⟩ 1
      have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h ⟨0, by omega⟩; simp [e0] at this
      have h0 : e0 = 0 := eq_zero_of_all_smul_of_irreducible hirr hr (c := fun _ ↦ 1) (fun j ↦ by
        have hm : (g j : Matrix (Fin r) (Fin r) E).mulVec e0 - e0 ∈ (⊥ : Submodule E _) := by
          rw [← hbot]
          refine ⟨LinearMap.single E _ j e0, ?_⟩
          simp only [S, mcSumMap_apply, LinearMap.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro h; exact absurd (mem_univ _) h
        simpa [one_smul, sub_eq_zero] using (Submodule.mem_bot E).mp hm)
      exact he0_ne h0
    · exact htop
  let K := mcKernelSubspace g
  let L0 : Submodule E (Fin n → Fin r → E) :=
    (LinearMap.ker (((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1)).map
      (mcInftyEmbed g)
  have hK_le : K ≤ LinearMap.ker S := by
    intro v hv
    rw [LinearMap.mem_ker, mcSumMap_apply]
    exact Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (hv j)
  have hL0_le : L0 ≤ LinearMap.ker S := by
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, mcSumMap_mcInftyEmbed]
    simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hu
  have hKL_disj : K ⊓ L0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvK, u, hu, rfl⟩
    have hdrop : ∀ d : ℕ, d ≤ n → (dropProd g d : Matrix (Fin r) (Fin r) E).mulVec u = u := by
      intro d hd
      induction hd_rem : n - d generalizing d with
      | zero =>
        have hdn : d = n := by omega
        subst hdn; rw [dropProd_of_ge g le_rfl]; simp
      | succ t ih =>
        have hd_lt : d < n := by omega
        let jd : Fin n := ⟨d, hd_lt⟩
        have hgj : (g jd : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u jd) =
            mcInftyEmbed g u jd := hvK jd
        have hmul : (g jd : Matrix (Fin r) (Fin r) E).mulVec (mcInftyEmbed g u jd) =
            (dropProd g d : Matrix (Fin r) (Fin r) E).mulVec u := by
          rw [mcInftyEmbed_apply, Matrix.mulVec_mulVec]
          have h1 : (g jd : Matrix (Fin r) (Fin r) E) *
              (dropProd g (d + 1) : Matrix (Fin r) (Fin r) E) =
              (dropProd g d : Matrix (Fin r) (Fin r) E) :=
            congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
              (dropProd_eq_mul_succ g jd).symm
          rw [h1]
        rw [← hmul, hgj, mcInftyEmbed_apply]
        exact ih (d + 1) (by omega) (by omega)
    have hu_eig : ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec u = (1 : E) • u := by
      intro j
      rw [one_smul]
      conv_lhs => rw [← hdrop (j.1 + 1) (by omega)]
      rw [Matrix.mulVec_mulVec]
      have h1 : (g j : Matrix (Fin r) (Fin r) E) *
          (dropProd g (j.1 + 1) : Matrix (Fin r) (Fin r) E) =
          (dropProd g j.1 : Matrix (Fin r) (Fin r) E) :=
        congrArg (fun M : GL (Fin r) E ↦ (M : Matrix (Fin r) (Fin r) E))
          (dropProd_eq_mul_succ g j).symm
      rw [h1, hdrop j.1 (le_of_lt j.2)]
    have hu0 : u = 0 := eq_zero_of_all_smul_of_irreducible hirr hr hu_eig
    simp [hu0]
  have hdimK : Module.finrank E K =
      ∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 := by
    let eK : K ≃ₗ[E]
        ∀ k : Fin n, LinearMap.ker (((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) ^ 1) :=
      { toFun := fun v k ↦ ⟨v.1 k, by
          simp [LinearMap.mem_ker, pow_one, Matrix.toLin'_apply, v.2 k]⟩
        invFun := fun w ↦ ⟨fun k ↦ (w k).1, fun k ↦ by
          simpa [LinearMap.mem_ker, pow_one, Matrix.toLin'_apply, sub_eq_zero] using (w k).2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eK.finrank_eq, Module.finrank_pi_fintype]
    rfl
  have hdimL0 : Module.finrank E L0 =
      kerPowDim (((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 := by
    have h1 := (Submodule.equivMapOfInjective (mcInftyEmbed g) (mcInftyEmbed_injective g hn)
      (LinearMap.ker (((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1))).finrank_eq.symm
    rw [h1, kerPowDim_eq_finrank_ker, pow_one]
  have hsup : Module.finrank E (K ⊔ L0 : Submodule E (Fin n → Fin r → E)) =
      Module.finrank E K + Module.finrank E L0 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K L0
    rw [hKL_disj, finrank_bot, add_zero] at h
    exact h
  have hle_ker : Module.finrank E (K ⊔ L0 : Submodule E (Fin n → Fin r → E)) ≤
      Module.finrank E (LinearMap.ker S) :=
    Submodule.finrank_mono (sup_le hK_le hL0_le)
  have hrn := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hS_surj, finrank_top] at hrn
  have hdom : Module.finrank E (Fin n → Fin r → E) = n * r := by
    simp [Module.finrank_pi_fintype]
  have hcod : Module.finrank E (Fin r → E) = r := by simp
  rw [hdom, hcod] at hrn
  have hnr : (n - 1) * r + r = n * r := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.add_mul]
  omega

/-- Codimension subadditivity for a finite intersection of subspaces. -/
private lemma codim_iInf_le_sum {E V ι : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (s : Finset ι) (W : ι → Submodule E V) :
    Module.finrank E V - Module.finrank E (⨅ i ∈ s, W i : Submodule E V) ≤
      ∑ i ∈ s, (Module.finrank E V - Module.finrank E (W i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), W i : Submodule E V) = ⊤ := by simp
    rw [htop, finrank_top]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iInf_insert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨅ i ∈ s, W i)
    have hle_top : Module.finrank E (W a ⊔ ⨅ i ∈ s, W i : Submodule E V) ≤
        Module.finrank E V := Submodule.finrank_le _
    have hle1 : Module.finrank E (W a) ≤ Module.finrank E V := Submodule.finrank_le _
    have hle2 : Module.finrank E (⨅ i ∈ s, W i : Submodule E V) ≤ Module.finrank E V :=
      Submodule.finrank_le _
    omega

/-- Dimension of `mcKernelSubspace g` equals `∑ k, kerPowDim (g k - 1) 1`. -/
theorem finrank_mcKernelSubspace {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) :
    Module.finrank E (mcKernelSubspace g) =
      ∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 := by
  let eK : mcKernelSubspace g ≃ₗ[E]
      ∀ k : Fin n, LinearMap.ker (((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) ^ 1) :=
    { toFun := fun v k ↦ ⟨v.1 k, by
        simp [LinearMap.mem_ker, pow_one, Matrix.toLin'_apply, v.2 k]⟩
      invFun := fun w ↦ ⟨fun k ↦ (w k).1, fun k ↦ by
        simpa [LinearMap.mem_ker, pow_one, Matrix.toLin'_apply, sub_eq_zero] using (w k).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eK.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- Disjointness `mcKernelSubspace g ⊓ mcInftySubspace g μ = ⊥` for `μ ≠ 1`. -/
theorem mcKernel_inf_mcInfty_eq_bot {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) {μ : Eˣ} (hμ : μ ≠ 1) :
    mcKernelSubspace g ⊓ mcInftySubspace g μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hvK, hvL⟩
  ext k p
  have hfix : (mcConvEnd g μ k v) k = v k := by
    exact congrFun (mem_mcInftySubspace_iff.mp hvL k) k
  rw [mcConvEnd_apply] at hfix
  rw [ite_eq_left rfl] at hfix
  have hsub : ∀ j : Fin n, (g j : Matrix (Fin r) (Fin r) E).mulVec (v j) - v j = 0 :=
    fun j ↦ sub_eq_zero.mpr (hvK j)
  simp only [hvK k, hsub, smul_zero, sum_const_zero, add_zero] at hfix
  have hμ_ne : (μ : E) - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hμ (Units.ext h1)
  have hp : ((μ : E) - 1) * v k p = 0 := by
    have hfp := congrFun hfix p
    simp only [Pi.smul_apply, smul_eq_mul] at hfp
    linear_combination hfp
  exact (mul_eq_zero.mp hp).resolve_left hμ_ne

/-- Exact quotient dimension formula for `mcReducedSubspace g μ` when `μ ≠ 1` and `1 ≤ n`. -/
theorem finrank_quotient_mcReduced {E : Type*} [Field E] {n r : ℕ}
    (g : Fin n → GL (Fin r) E) {μ : Eˣ} (hμ : μ ≠ 1) (hn : 1 ≤ n) :
    Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) +
        (∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1) +
        kerPowDim ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
      n * r := by
  have htot := Submodule.finrank_quotient_add_finrank (mcReducedSubspace g μ)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (mcKernelSubspace g) (mcInftySubspace g μ)
  rw [mcKernel_inf_mcInfty_eq_bot g hμ, finrank_bot, add_zero] at hsup
  have hdim : Module.finrank E (Fin n → Fin r → E) = n * r := by
    simp [Module.finrank_pi_fintype]
  rw [← finrank_mcKernelSubspace g, ← finrank_mcInftySubspace g hμ hn]
  have hsum : Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) +
      (Module.finrank E (mcKernelSubspace g) + Module.finrank E (mcInftySubspace g μ)) = n * r := by
    rw [← hsup]
    exact htot.trans hdim
  omega

/-- **Existence of a Rank-Reducing Scalar Twist** (Katz 1996, §5.2; Dettweiler–Reiter 2000,
Theorem 3.5): for an irreducible tuple `A : Fin (n + 1) → GL (Fin r) E` with product `1`,
`rigIndexGL A = 2`, and `2 ≤ r`, there exist `δ : Fin n → Eˣ` and `μ : Eˣ` with `μ ≠ 1` such
that the Dettweiler–Reiter quotient dimension `r'` satisfies `1 ≤ r' < r`. -/
theorem exists_rank_reducing_twist {E : Type*} [Field E] [IsAlgClosed E] {n r : ℕ}
    (A : Fin (n + 1) → GL (Fin r) E)
    (hprod : (List.ofFn A).prod = 1)
    (hirr : IsIrreducibleGLTuple A)
    (hrig : rigIndexGL A = 2)
    (hr : 2 ≤ r) :
    ∃ (δ : Fin n → Eˣ) (μ : Eˣ), μ ≠ 1 ∧
      let r' := Module.finrank E
        ((Fin n → Fin r → E) ⧸ mcReducedSubspace (fun k ↦ δ k • A k.castSucc) μ)
      1 ≤ r' ∧ r' < r := by
  classical
  have hn2 : 2 ≤ n := two_le_of_irreducible_of_two_le_rank hprod hirr hr
  have hn1 : 1 ≤ n := by omega
  -- For each `i : Fin (n + 1)`, pick an eigenvalue `λ i : Eˣ` maximizing `dim ker(A i - c • 1)`
  have hmax_eig : ∀ i : Fin (n + 1), ∃ c : Eˣ, ∀ x : E,
      kerPowDim ((A i : Matrix (Fin r) (Fin r) E).toLin' - x • 1) 1 ≤
        kerPowDim ((A i : Matrix (Fin r) (Fin r) E).toLin' - (c : E) • 1) 1 := by
    intro i
    let f : Module.End E (Fin r → E) := (A i : Matrix (Fin r) (Fin r) E).toLin'
    have hnt : Nontrivial (Fin r → E) :=
      Module.nontrivial_of_finrank_pos (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨c0, hc0⟩ := Module.End.exists_eigenvalue f
    have hc0_mem : c0 ∈ eigenvalueFinset f := by
      by_contra hnot
      have hbot := maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset f hnot
      have hle : f.eigenspace c0 ≤ f.maxGenEigenspace c0 := by
        rw [Module.End.maxGenEigenspace]
        exact (f.genEigenspace c0).monotone le_top
      rw [hbot, le_bot_iff] at hle
      exact hc0 hle
    have hne : (eigenvalueFinset f).Nonempty := ⟨c0, hc0_mem⟩
    obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image (eigenvalueFinset f)
      (fun x ↦ kerPowDim (f - x • 1) 1) hne
    have hc_ne0 : c ≠ 0 := by
      intro h0
      subst h0
      -- `0` cannot be an eigenvalue of an invertible matrix `A i`
      have hge1 : 1 ≤ kerPowDim (f - (0 : E) • 1) 1 := by
        have hle := hc_max c0 hc0_mem
        have hc0_pos : 0 < kerPowDim (f - c0 • 1) 1 := by
          obtain ⟨v, hv_eig⟩ := hc0.exists_hasEigenvector
          have hv_ne : v ≠ 0 := hv_eig.right
          have hmem : v ∈ LinearMap.ker ((f - c0 • 1) ^ 1) := by
            rw [LinearMap.mem_ker, pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
              one_apply_eq_self, hv_eig.apply_eq_smul, sub_self]
          by_contra h0
          push Not at h0
          have hbot : LinearMap.ker ((f - c0 • 1) ^ 1) = ⊥ :=
            Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)
          exact hv_ne ((Submodule.mem_bot E).mp (hbot ▸ hmem))
        omega
      have h0ker : kerPowDim (f - (0 : E) • 1) 1 = 0 := by
        rw [kerPowDim_eq_finrank_ker, pow_one, zero_smul, sub_zero]
        have hbot : LinearMap.ker f = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          rw [LinearMap.mem_ker] at hv
          have h1 := congrArg ((((A i)⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec) hv
          simpa [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Units.inv_mul] using h1
        rw [hbot, finrank_bot]
      omega
    refine ⟨Units.mk0 c hc_ne0, fun x ↦ ?_⟩
    by_cases hx : x ∈ eigenvalueFinset f
    · exact hc_max x hx
    · have hbot := maxGenEigenspace_eq_bot_of_notMem_eigenvalueFinset f hx
      have hker0 : kerPowDim (f - x • 1) 1 = 0 := by
        rw [kerPowDim_eq_finrank_ker, pow_one]
        have hle : LinearMap.ker (f - x • 1) ≤ f.maxGenEigenspace x := by
          intro v hv
          rw [Module.End.mem_maxGenEigenspace]
          exact ⟨1, by simpa [pow_one] using LinearMap.mem_ker.mp hv⟩
        rw [hbot, le_bot_iff] at hle
        rw [hle, finrank_bot]
      change kerPowDim (f - x • 1) 1 ≤ _
      omega
  choose lam hlam using hmax_eig
  let d : Fin (n + 1) → ℕ := fun i ↦
    kerPowDim ((A i : Matrix (Fin r) (Fin r) E).toLin' - (lam i : E) • 1) 1
  have hsum_d_gt : (n - 1) * r < ∑ i : Fin (n + 1), d i := by
    have hZ_le : ∀ i : Fin (n + 1),
        Module.finrank E (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin') ≤ r * d i := by
      intro i
      have h := finrank_endCentralizer_le_finrank_mul (A i : Matrix (Fin r) (Fin r) E).toLin'
        (hlam i)
      simpa [Module.finrank_fin_fun] using h
    have hsumZ :
        (∑ i : Fin (n + 1),
          (Module.finrank E (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin') : ℤ)) =
        ((n : ℤ) - 1) * (r : ℤ) ^ 2 + 2 := by
      rw [rigIndexGL] at hrig
      push_cast at hrig
      linarith
    have hsum_le : ∑ i : Fin (n + 1),
        Module.finrank E (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin') ≤
        r * ∑ i : Fin (n + 1), d i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hZ_le i
    have hsumZ_nat : (∑ i : Fin (n + 1),
        Module.finrank E (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin')) =
        (n - 1) * r ^ 2 + 2 := by
      zify [hn1]
      exact hsumZ
    have hmul : (n - 1) * r ^ 2 + 2 ≤ r * ∑ i : Fin (n + 1), d i := hsumZ_nat ▸ hsum_le
    nlinarith
  let δ : Fin n → Eˣ := fun k ↦ (lam k.castSucc)⁻¹
  let g : Fin n → GL (Fin r) E := fun k ↦ δ k • A k.castSucc
  let μ : Eˣ := lam (Fin.last n) * (List.ofFn (fun k : Fin n ↦ lam k.castSucc)).prod
  have hdk_eq : ∀ k : Fin n,
      kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 = d k.castSucc := by
    intro k
    have hker : LinearMap.ker (((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) ^ 1) =
        LinearMap.ker (((A k.castSucc : Matrix (Fin r) (Fin r) E).toLin' -
          (lam k.castSucc : E) • 1) ^ 1) := by
      ext v
      simp only [LinearMap.mem_ker, pow_one, LinearMap.sub_apply, Matrix.toLin'_apply,
        one_apply_eq_self, LinearMap.smul_apply, sub_eq_zero]
      change ((δ k : E) • (A k.castSucc : Matrix (Fin r) (Fin r) E)).mulVec v = v ↔ _
      rw [Matrix.smul_mulVec]
      constructor
      · intro h
        have h1 := congrArg ((lam k.castSucc : E) • ·) h
        simpa [δ, smul_smul, Units.mul_inv] using h1
      · intro h
        rw [h, smul_smul]; simp [δ]
    dsimp only [d]; rw [kerPowDim_eq_finrank_ker, kerPowDim_eq_finrank_ker, hker]
  have hPg_eq : (μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E) =
      (lam (Fin.last n) : E) •
        (((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) := by
    have h1 := list_ofFn_prod_smul δ (fun k : Fin n ↦ A k.castSucc)
    have hδ_prod : (List.ofFn δ).prod =
        ((List.ofFn (fun k : Fin n ↦ lam k.castSucc)).prod)⁻¹ := by
      have hinv : ∀ l : List Eˣ, (l.map Inv.inv).prod * l.prod = 1 := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.map_cons, List.prod_cons, List.prod_cons]
          calc a⁻¹ * (as.map Inv.inv).prod * (a * as.prod)
              = (a⁻¹ * a) * ((as.map Inv.inv).prod * as.prod) := mul_mul_mul_comm _ _ _ _
            _ = 1 := by rw [inv_mul_cancel, ih, mul_one]
      have hmap : List.ofFn δ = (List.ofFn (fun k : Fin n ↦ lam k.castSucc)).map Inv.inv := by
        rw [List.map_ofFn]; rfl
      rw [hmap]
      exact eq_inv_of_mul_eq_one_left (hinv _)
    have hA_prod : (List.ofFn (fun k : Fin n ↦ A k.castSucc)).prod = (A (Fin.last n))⁻¹ := by
      rw [last_eq_prod_init_inv hprod, inv_inv]
    have hprod_g : (List.ofFn g).prod =
        ((List.ofFn (fun k : Fin n ↦ lam k.castSucc)).prod)⁻¹ • (A (Fin.last n))⁻¹ := by
      change (List.ofFn (fun k : Fin n ↦ δ k • A k.castSucc)).prod = _
      rw [h1, hδ_prod, hA_prod]
    rw [hprod_g]
    change (μ : E) •
        ((((List.ofFn (fun k : Fin n ↦ lam k.castSucc)).prod)⁻¹ : Eˣ) •
          (((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) = _
    rw [Units.smul_def, smul_smul]
    congr 1
    simp [μ]
  have hdn_eq :
      kerPowDim ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
        d (Fin.last n) := by
    have hker :
        LinearMap.ker (((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) ^ 1) =
        LinearMap.ker
          (((A (Fin.last n) : Matrix (Fin r) (Fin r) E).toLin' -
            (lam (Fin.last n) : E) • 1) ^ 1) := by
      ext v
      simp only [LinearMap.mem_ker, pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.toLin'_apply, one_apply_eq_self, sub_eq_zero]
      have hmul : (μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).mulVec v =
          (lam (Fin.last n) : E) •
            (((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec v := by
        rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec, hPg_eq]
      rw [hmul]
      constructor
      · intro h
        have h1 := congrArg ((A (Fin.last n) : Matrix (Fin r) (Fin r) E).mulVec) h
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h1
        exact h1.symm
      · intro h
        have h1 := congrArg
          ((((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).mulVec) h
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        exact h1.symm
    dsimp only [d]; rw [kerPowDim_eq_finrank_ker, kerPowDim_eq_finrank_ker, hker]
  have hirr_g : IsIrreducibleGLTuple g := (isIrreducibleGLTuple_iff_init_twist A hprod δ).mp hirr
  have hμ_ne : μ ≠ 1 := by
    intro hμ1
    have hsc := scott_inequality g hirr_g hr hn1
    have hsum_split : ∑ i : Fin (n + 1), d i = (∑ k : Fin n, d k.castSucc) + d (Fin.last n) :=
      Fin.sum_univ_castSucc d
    have hdn1 : kerPowDim (((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
        d (Fin.last n) := by
      simpa [hμ1] using hdn_eq
    have hsumk : ∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
        ∑ k : Fin n, d k.castSucc := Finset.sum_congr rfl fun k _ ↦ hdk_eq k
    rw [hsumk, hdn1, ← hsum_split] at hsc
    omega
  refine ⟨δ, μ, hμ_ne, ?_, ?_⟩
  · -- Prove `1 ≤ r'`
    by_contra hlt1
    have hr'0 : Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) = 0 := by
      change ¬ 1 ≤ Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) at hlt1
      omega
    have hdim_eq := finrank_quotient_mcReduced g hμ_ne hn1
    have hsumk : ∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
        ∑ k : Fin n, d k.castSucc := Finset.sum_congr rfl fun k _ ↦ hdk_eq k
    have hsum_split : ∑ i : Fin (n + 1), d i = (∑ k : Fin n, d k.castSucc) + d (Fin.last n) :=
      Fin.sum_univ_castSucc d
    have hsum_d : ∑ i : Fin (n + 1), d i = n * r := by
      rw [hr'0, zero_add, hsumk, hdn_eq] at hdim_eq
      omega
    -- Not all `A i` can be scalar `lam i • 1`
    have hex_nonscalar : ∃ j : Fin (n + 1), d j < r := by
      by_contra hall
      push Not at hall
      let e0 : Fin r → E := Pi.single ⟨0, by omega⟩ 1
      have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h ⟨0, by omega⟩; simp [e0] at this
      have h0 : e0 = 0 := eq_zero_of_all_smul_of_irreducible hirr hr (c := fun i ↦ (lam i : E))
        (fun i ↦ by
          have htop : LinearMap.ker ((A i : Matrix (Fin r) (Fin r) E).toLin' -
              (lam i : E) • 1) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have hle : Module.finrank E (LinearMap.ker
                ((A i : Matrix (Fin r) (Fin r) E).toLin' - (lam i : E) • 1)) ≤ r := by
              have := Submodule.finrank_le (LinearMap.ker
                ((A i : Matrix (Fin r) (Fin r) E).toLin' - (lam i : E) • 1))
              simpa [Module.finrank_fin_fun] using this
            have hge : r ≤ Module.finrank E (LinearMap.ker
                ((A i : Matrix (Fin r) (Fin r) E).toLin' - (lam i : E) • 1)) := by
              have hhi := hall i
              dsimp only [d] at hhi
              rw [kerPowDim_eq_finrank_ker, pow_one] at hhi
              exact hhi
            rw [Module.finrank_fin_fun]; omega
          have hm : e0 ∈ LinearMap.ker ((A i : Matrix (Fin r) (Fin r) E).toLin' -
              (lam i : E) • 1) :=
            htop.symm ▸ Submodule.mem_top
          simpa [LinearMap.mem_ker, Matrix.toLin'_apply, sub_eq_zero] using hm)
      exact he0_ne h0
    obtain ⟨j, hj⟩ := hex_nonscalar
    let W_eig : Fin (n + 1) → Submodule E (Fin r → E) :=
      fun i ↦ LinearMap.ker ((A i : Matrix (Fin r) (Fin r) E).toLin' - (lam i : E) • 1)
    have hdimW : ∀ i : Fin (n + 1), Module.finrank E (W_eig i) = d i := fun i ↦ by
      dsimp only [W_eig, d]; rw [kerPowDim_eq_finrank_ker, pow_one]
    have hle_r : ∀ i : Fin (n + 1), d i ≤ r := fun i ↦ by
      rw [← hdimW i]
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (W_eig i)
    let W_int : Submodule E (Fin r → E) := ⨅ i ∈ (univ.erase j), W_eig i
    have hcod := codim_iInf_le_sum (univ.erase j) W_eig
    have hsum_cod : ∑ i ∈ univ.erase j, (r - d i) < r := by
      have hadd : (r - d j) + ∑ i ∈ univ.erase j, (r - d i) = ∑ i : Fin (n + 1), (r - d i) :=
        Finset.add_sum_erase univ (fun i ↦ r - d i) (mem_univ j)
      have htot_sub : (∑ i : Fin (n + 1), (r - d i)) + (∑ i : Fin (n + 1), d i) =
          (n + 1) * r := by
        rw [← Finset.sum_add_distrib]
        have : ∑ i : Fin (n + 1), ((r - d i) + d i) = ∑ _i : Fin (n + 1), r :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle_r i)
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hnr : (n + 1) * r = n * r + r := by ring
      omega
    have hW_pos : 0 < Module.finrank E W_int := by
      rw [Module.finrank_fin_fun] at hcod
      have hsum_eq :
          ∑ i ∈ univ.erase j, (r - Module.finrank E (W_eig i)) =
          ∑ i ∈ univ.erase j, (r - d i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hdimW i]
      rw [hsum_eq] at hcod
      change r - Module.finrank E W_int ≤ _ at hcod
      omega
    have hex_v : ∃ v ∈ W_int, v ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : W_int = ⊥ := (Submodule.eq_bot_iff W_int).mpr h
      rw [hbot, finrank_bot] at hW_pos
      exact Nat.lt_irrefl 0 hW_pos
    obtain ⟨v, hvW, hv_ne0⟩ := hex_v
    have hv_other : ∀ i : Fin (n + 1), i ≠ j →
        (A i : Matrix (Fin r) (Fin r) E).mulVec v = (lam i : E) • v := by
      intro i hij
      have hmi : v ∈ W_eig i := by
        dsimp only [W_int] at hvW
        rw [Submodule.mem_iInf] at hvW
        have h1 := hvW i
        rw [Submodule.mem_iInf] at h1
        exact h1 (mem_erase.mpr ⟨hij, mem_univ i⟩)
      simpa [W_eig, LinearMap.mem_ker, Matrix.toLin'_apply, sub_eq_zero] using hmi
    -- Show `v` is also an eigenvector of `A j` via `(List.ofFn A).prod = 1`
    have hprod_split :
        ((List.ofFn A).take j.1).prod * A j * ((List.ofFn A).drop (j.1 + 1)).prod = 1 := by
      have hlen : j.1 < (List.ofFn A).length := by simp [j.2]
      have hsplit : List.ofFn A =
          (List.ofFn A).take j.1 ++ [A j] ++ (List.ofFn A).drop (j.1 + 1) := by
        have h1 := List.take_append_drop j.1 (List.ofFn A)
        have h2 := List.drop_eq_getElem_cons hlen
        rw [h2, List.getElem_ofFn, Fin.eta] at h1
        simpa [List.append_assoc] using h1.symm
      calc ((List.ofFn A).take j.1).prod * A j * ((List.ofFn A).drop (j.1 + 1)).prod
          = ((List.ofFn A).take j.1 ++ [A j] ++ (List.ofFn A).drop (j.1 + 1)).prod := by
            simp [List.prod_append, mul_assoc]
        _ = (List.ofFn A).prod := by rw [← hsplit]
        _ = 1 := hprod
    have hlist_eig : ∀ (l : List (Fin (n + 1))), (∀ i ∈ l, i ≠ j) →
        ∃ c : Eˣ, ((l.map A).prod : Matrix (Fin r) (Fin r) E).mulVec v = (c : E) • v := by
      intro l hl
      induction l with
      | nil => exact ⟨1, by simp⟩
      | cons i is ih =>
        obtain ⟨c, hc⟩ := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
        refine ⟨lam i * c, ?_⟩
        rw [List.map_cons, List.prod_cons]
        change ((A i : Matrix (Fin r) (Fin r) E) *
          ((is.map A).prod : Matrix (Fin r) (Fin r) E)).mulVec v = _
        rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hv_other i (hl i List.mem_cons_self),
          smul_smul]
        simp [mul_comm]
    have htake_eq : (List.ofFn A).take j.1 = ((List.finRange (n + 1)).take j.1).map A := by
      rw [List.ofFn_eq_map, List.map_take]
    have hdrop_eq : (List.ofFn A).drop (j.1 + 1) =
        ((List.finRange (n + 1)).drop (j.1 + 1)).map A := by
      rw [List.ofFn_eq_map, List.map_drop]
    have htake_ne : ∀ i ∈ (List.finRange (n + 1)).take j.1, i ≠ j := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
      simp only [List.length_take, List.length_finRange] at hk
      rw [List.getElem_take, List.getElem_finRange]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this; omega
    have hdrop_ne : ∀ i ∈ (List.finRange (n + 1)).drop (j.1 + 1), i ≠ j := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
      simp only [List.length_drop, List.length_finRange] at hk
      rw [List.getElem_drop, List.getElem_finRange]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this; omega
    obtain ⟨c1, hc1⟩ := hlist_eig _ htake_ne
    obtain ⟨c2, hc2⟩ := hlist_eig _ hdrop_ne
    rw [← htake_eq] at hc1
    rw [← hdrop_eq] at hc2
    have hv_j : (A j : Matrix (Fin r) (Fin r) E).mulVec v = ((c1⁻¹ * c2⁻¹ : Eˣ) : E) • v := by
      have hAj : A j = ((List.ofFn A).take j.1).prod⁻¹ * ((List.ofFn A).drop (j.1 + 1)).prod⁻¹ := by
        calc A j = ((List.ofFn A).take j.1).prod⁻¹ *
              (((List.ofFn A).take j.1).prod * A j * ((List.ofFn A).drop (j.1 + 1)).prod) *
              ((List.ofFn A).drop (j.1 + 1)).prod⁻¹ := by group
          _ = ((List.ofFn A).take j.1).prod⁻¹ * ((List.ofFn A).drop (j.1 + 1)).prod⁻¹ := by
              rw [hprod_split, mul_one]
      have hinv1 : ((((List.ofFn A).take j.1).prod⁻¹ : GL (Fin r) E) :
          Matrix (Fin r) (Fin r) E).mulVec v = ((c1⁻¹ : Eˣ) : E) • v := by
        have h := congrArg (((((List.ofFn A).take j.1).prod⁻¹ : GL (Fin r) E) :
            Matrix (Fin r) (Fin r) E).mulVec) hc1
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
        have h2 := congrArg (((c1⁻¹ : Eˣ) : E) • ·) h.symm
        simpa [smul_smul, Units.inv_mul] using h2
      have hinv2 :
          ((((List.ofFn A).drop (j.1 + 1)).prod⁻¹ : GL (Fin r) E) :
            Matrix (Fin r) (Fin r) E).mulVec v = ((c2⁻¹ : Eˣ) : E) • v := by
        have h := congrArg (((((List.ofFn A).drop (j.1 + 1)).prod⁻¹ : GL (Fin r) E) :
            Matrix (Fin r) (Fin r) E).mulVec) hc2
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
        have h2 := congrArg (((c2⁻¹ : Eˣ) : E) • ·) h.symm
        simpa [smul_smul, Units.inv_mul] using h2
      rw [hAj]
      change (((((List.ofFn A).take j.1).prod⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *
        ((((List.ofFn A).drop (j.1 + 1)).prod⁻¹ : GL (Fin r) E) :
          Matrix (Fin r) (Fin r) E)).mulVec v = _
      rw [← Matrix.mulVec_mulVec, hinv2, Matrix.mulVec_smul, hinv1, smul_smul]
      simp [mul_comm]
    have h0 : v = 0 := eq_zero_of_all_smul_of_irreducible hirr hr
      (c := fun i ↦ if i = j then ((c1⁻¹ * c2⁻¹ : Eˣ) : E) else (lam i : E))
      (fun i ↦ by
        split_ifs with hij
        · subst hij; exact hv_j
        · exact hv_other i hij)
    exact hv_ne0 h0
  · -- Prove `r' < r`
    have hdim_eq := finrank_quotient_mcReduced g hμ_ne hn1
    have hsumk : ∑ k : Fin n, kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1 =
        ∑ k : Fin n, d k.castSucc := Finset.sum_congr rfl fun k _ ↦ hdk_eq k
    have hsum_split : ∑ i : Fin (n + 1), d i = (∑ k : Fin n, d k.castSucc) + d (Fin.last n) :=
      Fin.sum_univ_castSucc d
    rw [hsumk, hdn_eq] at hdim_eq
    have hnr : (n - 1) * r + r = n * r := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.add_mul]
    change Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) < r
    omega

/-! ### 3. Construction and Invariants of the Reduced Tuple `A'` -/

/-- Equal `jordanBlockCount` for all `m` implies equal `kerPowDim` for all `m`. -/
theorem kerPowDim_eq_of_jordanBlockCount_eq {E V₁ V₂ : Type*} [Field E]
    [AddCommGroup V₁] [Module E V₁] [FiniteDimensional E V₁]
    [AddCommGroup V₂] [Module E V₂] [FiniteDimensional E V₂]
    {f₁ : Module.End E V₁} {f₂ : Module.End E V₂}
    (hb : ∀ m : ℕ, jordanBlockCount f₁ m = jordanBlockCount f₂ m) (m : ℕ) :
    kerPowDim f₁ m = kerPowDim f₂ m := by
  induction m with
  | zero => rw [kerPowDim_zero, kerPowDim_zero]
  | succ m ih =>
    have h1 := kerPowDim_mono f₁ (Nat.le_succ m)
    have h2 := kerPowDim_mono f₂ (Nat.le_succ m)
    have hbm := hb m
    simp only [jordanBlockCount_eq_sub] at hbm
    rw [Nat.succ_eq_add_one] at h1 h2
    omega

/-- **Middle Convolution Step Construction**: given an irreducible tuple
`A : Fin (n + 1) → GL (Fin r) E` with product `1`, `2 ≤ r`, and a twist `(δ, μ)` with `μ ≠ 1` and
positive quotient rank `r' ≥ 1`, let `g k := δ k • A k.castSucc`. Any linear equivalence
`Φ : ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) ≃ₗ[E] (Fin r' → E)` produces a reduced tuple
`A' : Fin (n + 1) → GL (Fin r') E` satisfying:
1. `(List.ofFn A').prod = 1`;
2. `IsIrreducibleGLTuple A'`;
3. `rigIndexGL A' = rigIndexGL A`;
4. `Φ` intertwines `mcQuotientEnd g μ k` with `A' k.castSucc`;
5. Every Jordan block count of `A' k.castSucc` and `(A' (Fin.last n))⁻¹` is explicitly determined
   by `A`, `δ`, `μ`, `r`, `r'`. -/
theorem mc_step_construct {E : Type*} [Field E] [IsAlgClosed E] {n r r' : ℕ}
    (A : Fin (n + 1) → GL (Fin r) E)
    (hprod : (List.ofFn A).prod = 1)
    (hirr : IsIrreducibleGLTuple A)
    (hr : 2 ≤ r)
    (δ : Fin n → Eˣ) {μ : Eˣ} (hμ : μ ≠ 1)
    (hr' : 1 ≤ r')
    (Φ : ((Fin n → Fin r → E) ⧸ mcReducedSubspace (fun k ↦ δ k • A k.castSucc) μ) ≃ₗ[E]
      (Fin r' → E)) :
    ∃ A' : Fin (n + 1) → GL (Fin r') E,
      (List.ofFn A').prod = 1 ∧
      IsIrreducibleGLTuple A' ∧
      rigIndexGL A' = rigIndexGL A ∧
      (∀ k : Fin n, ∀ q,
        Φ (mcQuotientEnd (fun j ↦ δ j • A j.castSucc) μ k q) =
          (A' k.castSucc : Matrix (Fin r') (Fin r') E).mulVec (Φ q)) ∧
      (∀ k : Fin n, EndConjugate
        ((A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin'.restrict
          (mapsTo_range_sub_smul (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' 1))
        ((((μ : E) • ((δ k • A k.castSucc : GL (Fin r) E) :
            Matrix (Fin r) (Fin r) E).toLin').restrict
          (mapsTo_range_sub_smul
            ((μ : E) • ((δ k • A k.castSucc : GL (Fin r) E) :
              Matrix (Fin r) (Fin r) E).toLin') (μ : E))))) ∧
      EndConjugate
        ((((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin'.restrict
          (mapsTo_range_sub_smul
            (((A' (Fin.last n))⁻¹ : GL (Fin r') E) :
              Matrix (Fin r') (Fin r') E).toLin' (μ : E)))
        (((μ : E) • ((List.ofFn (fun k ↦ δ k • A k.castSucc)).prod :
            Matrix (Fin r) (Fin r) E).toLin').restrict
          (mapsTo_range_sub_smul
            ((μ : E) •
              ((List.ofFn (fun k ↦ δ k • A k.castSucc)).prod :
                Matrix (Fin r) (Fin r) E).toLin') 1)) := by
  let g : Fin n → GL (Fin r) E := fun k ↦ δ k • A k.castSucc
  have hn2 : 2 ≤ n := two_le_of_irreducible_of_two_le_rank hprod hirr hr
  have hn1 : 1 ≤ n := by omega
  have hirr_g : IsIrreducibleGLTuple g := (isIrreducibleGLTuple_iff_init_twist A hprod δ).mp hirr
  let g' : Fin n → GL (Fin r') E := fun k ↦
    glOfLinearEquiv (Φ.symm.trans ((mcQuotientEquiv g μ k).trans Φ))
  let A' : Fin (n + 1) → GL (Fin r') E := Fin.snoc g' ((List.ofFn g').prod)⁻¹
  have hA'_cast : ∀ k : Fin n, A' k.castSucc = g' k := fun k ↦ by simp [A']
  have hA'_last : A' (Fin.last n) = ((List.ofFn g').prod)⁻¹ := by simp [A']
  have hprod' : (List.ofFn A').prod = 1 := by
    rw [list_ofFn_prod_split]
    have hinit : (fun k : Fin n ↦ A' k.castSucc) = g' := funext hA'_cast
    rw [hinit, hA'_last, mul_inv_cancel]
  have hΦ : ∀ (k : Fin n) (q : (Fin n → Fin r → E) ⧸ mcReducedSubspace g μ),
      Φ (mcQuotientEnd g μ k q) = (A' k.castSucc : Matrix (Fin r') (Fin r') E).mulVec (Φ q) := by
    intro k q
    rw [hA'_cast k, glOfLinearEquiv_mulVec]
    simp [mcQuotientEquiv_apply]
  have hirr' : IsIrreducibleGLTuple A' := by
    rw [isIrreducibleGLTuple_iff_init_twist A' hprod' (fun _ ↦ 1)]
    refine ⟨by omega, fun W hW ↦ ?_⟩
    let W_big : Submodule E (Fin n → Fin r → E) :=
      W.comap (Φ.toLinearMap.comp (mcReducedSubspace g μ).mkQ)
    have hKL : mcReducedSubspace g μ ≤ W_big := by
      intro v hv
      change Φ (Submodule.Quotient.mk v) ∈ W
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero]
      exact Submodule.zero_mem W
    have hinv_big : ∀ k : Fin n, ∀ v ∈ W_big, mcConvEnd g μ k v ∈ W_big := by
      intro k v hv
      change Φ (Submodule.Quotient.mk (mcConvEnd g μ k v)) ∈ W
      have h1 : Φ (Submodule.Quotient.mk (mcConvEnd g μ k v)) =
          (A' k.castSucc : Matrix (Fin r') (Fin r') E).mulVec (Φ (Submodule.Quotient.mk v)) := by
        simpa [mcQuotientEnd_mk] using hΦ k (Submodule.Quotient.mk v)
      rw [h1]
      simpa using hW k _ hv
    rcases mcQuotient_irreducible_submodule g hirr_g hμ W_big hKL hinv_big with hEq | hTop
    · left
      rw [Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨q, rfl⟩ := Φ.surjective y
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hv : v ∈ W_big := hy
      rw [hEq] at hv
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero]
    · right
      rw [eq_top_iff]
      intro y _
      obtain ⟨q, rfl⟩ := Φ.surjective y
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hv : v ∈ W_big := hTop.symm ▸ Submodule.mem_top
      exact hv
  -- Conjugacy of `A' k.castSucc` with `mcQuotientEnd g μ k` via `Φ`
  have hconj_k : ∀ k : Fin n,
      EndConjugate ((A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin')
        (mcQuotientEnd g μ k) := by
    intro k
    refine ⟨Φ.symm, ?_⟩
    apply LinearMap.ext; intro y
    obtain ⟨q, rfl⟩ := Φ.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
      Φ.symm_apply_apply, ← hΦ k q]
  -- Range-restriction conjugacy at finite punctures `k < n`
  have hrange_k : ∀ k : Fin n,
      EndConjugate
        ((A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin'.restrict
          (mapsTo_range_sub_smul (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' 1))
        ((((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin').restrict
          (mapsTo_range_sub_smul
            ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin') (μ : E)))) := by
    intro k
    have hstep1 : EndConjugate
        ((A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin'.restrict
          (mapsTo_range_sub_smul (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' 1))
        ((mcQuotientEnd g μ k).restrict (mapsTo_range_sub_smul (mcQuotientEnd g μ k) 1)) := by
      have hcomm : Φ.symm.toLinearMap.comp (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' =
          (mcQuotientEnd g μ k).comp Φ.symm.toLinearMap := by
        apply LinearMap.ext; intro y; obtain ⟨q, rfl⟩ := Φ.surjective y
        simp [Matrix.toLin'_apply, ← hΦ k q]
      let eR : LinearMap.range
          ((A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin' - (1 : E) • 1) ≃ₗ[E]
          LinearMap.range (mcQuotientEnd g μ k - (1 : E) • 1) :=
        { toFun := fun x ↦ ⟨Φ.symm x.1, by
            obtain ⟨y, hy⟩ := x.2
            refine ⟨Φ.symm y, ?_⟩
            have h1 := congrArg (fun T ↦ T y) hcomm
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
            rw [← hy]
            simp only [LinearMap.sub_apply, one_smul, one_apply_eq_self, map_sub, h1]⟩
          invFun := fun z ↦ ⟨Φ z.1, by
            obtain ⟨q, hq⟩ := z.2
            refine ⟨Φ q, ?_⟩
            rw [← hq]
            simp only [LinearMap.sub_apply, one_smul, one_apply_eq_self, map_sub,
              Matrix.toLin'_apply, hΦ k q]⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp
          left_inv := fun _ ↦ by ext; simp
          right_inv := fun _ ↦ by ext; simp }
      refine ⟨eR, ?_⟩
      apply LinearMap.ext; intro ⟨x, hx⟩
      ext
      have h1 := congrArg (fun T ↦ T x) hcomm
      simpa [eR] using h1
    exact hstep1.trans (mcQuotient_range_sub_one_conj g hirr_g hr hμ hn1 k)
  -- Conjugacy of `(A' (Fin.last n))⁻¹ = (List.ofFn g').prod`
  -- with `(List.ofFn (mcQuotientEnd g μ)).prod`
  have hΦ_prod : ∀ q : (Fin n → Fin r → E) ⧸ mcReducedSubspace g μ,
      Φ ((List.ofFn (mcQuotientEnd g μ)).prod q) =
        (((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).mulVec (Φ q) := by
    rw [hA'_last, inv_inv]
    have hgen : ∀ (m : ℕ)
        (f₁ : Fin m → Module.End E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ))
        (f₂ : Fin m → GL (Fin r') E),
        (∀ i, ∀ q, Φ (f₁ i q) = (f₂ i : Matrix (Fin r') (Fin r') E).mulVec (Φ q)) →
        ∀ q, Φ ((List.ofFn f₁).prod q) =
          ((List.ofFn f₂).prod : Matrix (Fin r') (Fin r') E).mulVec (Φ q) := by
      intro m
      induction m with
      | zero => intro _ _ _ q; simp
      | succ m ih =>
        intro f₁ f₂ hf q
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
          hf 0, ih (fun i ↦ f₁ i.succ) (fun i ↦ f₂ i.succ) (fun i ↦ hf i.succ) q]
        change ((f₂ 0 : Matrix (Fin r') (Fin r') E).mulVec _) =
          ((f₂ 0 : Matrix (Fin r') (Fin r') E) *
            ((List.ofFn (fun i ↦ f₂ i.succ)).prod : Matrix (Fin r') (Fin r') E)).mulVec _
        rw [Matrix.mulVec_mulVec]
    exact hgen n (mcQuotientEnd g μ) g' (fun k q ↦ by rw [← hA'_cast k]; exact hΦ k q)
  have hrange_last :
      EndConjugate
        ((((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin'.restrict
          (mapsTo_range_sub_smul
            (((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin' (μ : E)))
        (((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin').restrict
          (mapsTo_range_sub_smul
            ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin') 1)) := by
    let P'_mat : Module.End E (Fin r' → E) :=
      (((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin'
    let P'_q : Module.End E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) :=
      (List.ofFn (mcQuotientEnd g μ)).prod
    have hcomm : Φ.symm.toLinearMap.comp P'_mat = P'_q.comp Φ.symm.toLinearMap := by
      apply LinearMap.ext; intro y; obtain ⟨q, rfl⟩ := Φ.surjective y
      simp only [P'_mat, P'_q, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
      rw [← hΦ_prod q, Φ.symm_apply_apply, Φ.symm_apply_apply]
    have hstep1 : EndConjugate
        (P'_mat.restrict (mapsTo_range_sub_smul P'_mat (μ : E)))
        (P'_q.restrict (mapsTo_range_sub_smul P'_q (μ : E))) := by
      let eR : LinearMap.range (P'_mat - (μ : E) • 1) ≃ₗ[E]
          LinearMap.range (P'_q - (μ : E) • 1) :=
        { toFun := fun x ↦ ⟨Φ.symm x.1, by
            obtain ⟨y, hy⟩ := x.2
            refine ⟨Φ.symm y, ?_⟩
            have h1 := congrArg (fun T ↦ T y) hcomm
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
            rw [← hy]
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
              map_smul, h1]⟩
          invFun := fun z ↦ ⟨Φ z.1, by
            obtain ⟨q, hq⟩ := z.2
            refine ⟨Φ q, ?_⟩
            rw [← hq]
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
              map_smul, P'_mat, P'_q, Matrix.toLin'_apply, hΦ_prod q]⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp
          left_inv := fun _ ↦ by ext; simp
          right_inv := fun _ ↦ by ext; simp }
      refine ⟨eR, ?_⟩
      apply LinearMap.ext; intro ⟨x, hx⟩
      ext
      have h1 := congrArg (fun T ↦ T x) hcomm
      simpa [eR] using h1
    exact hstep1.trans (mcQuotient_range_prod_sub_mu_conj g hirr_g hr hμ hn1)
  -- Rigidity index invariance via `range_shift_jordan_invariants`
  have hrig' : rigIndexGL A' = rigIndexGL A := by
    have hμ_ne_one : (1 : E) ≠ (μ : E) := fun h ↦ hμ (Units.ext h.symm)
    let dk : Fin n → ℕ := fun k ↦
      kerPowDim ((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) 1
    let dn : ℕ :=
      kerPowDim ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' - 1) 1
    have hZ_k : ∀ k : Fin n,
        (Module.finrank E
          (endCentralizer (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin') : ℤ) -
        (Module.finrank E
          (endCentralizer (A k.castSucc : Matrix (Fin r) (Fin r) E).toLin') : ℤ) =
        ((r' : ℤ) - (r : ℤ) + (dk k : ℤ)) ^ 2 - (dk k : ℤ) ^ 2 := by
      intro k
      have hshift := (range_shift_jordan_invariants hμ_ne_one (hrange_k k)).2.2.2.2
      have hZ_g : endCentralizer ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin') =
          endCentralizer (A k.castSucc : Matrix (Fin r) (Fin r) E).toLin' := by
        rw [endCentralizer_smul_unit _ μ]
        have hgk : (g k : Matrix (Fin r) (Fin r) E).toLin' =
            (δ k : E) • (A k.castSucc : Matrix (Fin r) (Fin r) E).toLin' := by
          apply LinearMap.ext; intro v
          simp [g, Matrix.toLin'_apply, Units.smul_def]
        rw [hgk, endCentralizer_smul_unit _ (δ k)]
      have hdk : kerPowDim
          ((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin' - (μ : E) • 1) 1 = dk k := by
        have hker :
            LinearMap.ker (((μ : E) • (g k : Matrix (Fin r) (Fin r) E).toLin' - (μ : E) • 1) ^ 1) =
            LinearMap.ker (((g k : Matrix (Fin r) (Fin r) E).toLin' - 1) ^ 1) := by
          ext v
          simp only [LinearMap.mem_ker, pow_one, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, ← smul_sub, smul_eq_zero, μ.ne_zero, false_or]
        dsimp only [dk]; rw [kerPowDim_eq_finrank_ker, kerPowDim_eq_finrank_ker, hker]
      rw [hZ_g, hdk, Module.finrank_fin_fun, Module.finrank_fin_fun] at hshift
      exact hshift
    have hZ_last :
        (Module.finrank E
          (endCentralizer (A' (Fin.last n) : Matrix (Fin r') (Fin r') E).toLin') : ℤ) -
        (Module.finrank E
          (endCentralizer (A (Fin.last n) : Matrix (Fin r) (Fin r) E).toLin') : ℤ) =
        ((r' : ℤ) - (r : ℤ) + (dn : ℤ)) ^ 2 - (dn : ℤ) ^ 2 := by
      have hshift := (range_shift_jordan_invariants hμ_ne_one.symm hrange_last).2.2.2.2
      have hZ_inv' : endCentralizer
          (((A' (Fin.last n))⁻¹ : GL (Fin r') E) : Matrix (Fin r') (Fin r') E).toLin' =
          endCentralizer (A' (Fin.last n) : Matrix (Fin r') (Fin r') E).toLin' := by
        apply endCentralizer_inv
        · apply LinearMap.ext; intro v
          simp [Matrix.toLin'_apply, mul_apply_eq_comp, Matrix.mulVec_mulVec]
        · apply LinearMap.ext; intro v
          simp [Matrix.toLin'_apply, mul_apply_eq_comp, Matrix.mulVec_mulVec]
      have hZ_Pg : endCentralizer
          ((μ : E) • ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin') =
          endCentralizer (A (Fin.last n) : Matrix (Fin r) (Fin r) E).toLin' := by
        rw [endCentralizer_smul_unit _ μ]
        have h1 := list_ofFn_prod_smul δ (fun k : Fin n ↦ A k.castSucc)
        have hA_prod : (List.ofFn (fun k : Fin n ↦ A k.castSucc)).prod = (A (Fin.last n))⁻¹ := by
          rw [last_eq_prod_init_inv hprod, inv_inv]
        have hPg : ((List.ofFn g).prod : Matrix (Fin r) (Fin r) E).toLin' =
            ((List.ofFn δ).prod : E) •
              (((A (Fin.last n))⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).toLin' := by
          apply LinearMap.ext; intro v
          change ((List.ofFn (fun k : Fin n ↦ δ k • A k.castSucc)).prod :
            Matrix (Fin r) (Fin r) E).mulVec v = _
          rw [h1, hA_prod]
          simp [Matrix.toLin'_apply, Units.smul_def, Matrix.smul_mulVec]
        rw [hPg, endCentralizer_smul_unit _ (List.ofFn δ).prod]
        apply endCentralizer_inv
        · apply LinearMap.ext; intro v
          simp [Matrix.toLin'_apply, mul_apply_eq_comp, Matrix.mulVec_mulVec]
        · apply LinearMap.ext; intro v
          simp [Matrix.toLin'_apply, mul_apply_eq_comp, Matrix.mulVec_mulVec]
      rw [hZ_inv', hZ_Pg, Module.finrank_fin_fun, Module.finrank_fin_fun, one_smul] at hshift
      exact hshift
    have hdim_sum : (r' : ℤ) + (∑ k : Fin n, (dk k : ℤ)) + (dn : ℤ) = (n : ℤ) * (r : ℤ) := by
      have h := finrank_quotient_mcReduced g hμ hn1
      have hΦr' : Module.finrank E ((Fin n → Fin r → E) ⧸ mcReducedSubspace g μ) = r' := by
        rw [Φ.finrank_eq, Module.finrank_fin_fun]
      rw [hΦr'] at h
      have hZ := congrArg (Nat.cast (R := ℤ)) h
      push_cast at hZ
      exact hZ
    have hsum_diff :
        (∑ i : Fin (n + 1),
          (Module.finrank E
            (endCentralizer (A' i : Matrix (Fin r') (Fin r') E).toLin') : ℤ)) -
        (∑ i : Fin (n + 1),
          (Module.finrank E
            (endCentralizer (A i : Matrix (Fin r) (Fin r) E).toLin') : ℤ)) =
        ((n : ℤ) - 1) * ((r' : ℤ) ^ 2 - (r : ℤ) ^ 2) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hsplit :
          ((∑ k : Fin n,
              (Module.finrank E
                (endCentralizer (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin') : ℤ)) +
            (Module.finrank E
              (endCentralizer (A' (Fin.last n) : Matrix (Fin r') (Fin r') E).toLin') : ℤ)) -
          ((∑ k : Fin n,
              (Module.finrank E
                (endCentralizer (A k.castSucc : Matrix (Fin r) (Fin r) E).toLin') : ℤ)) +
            (Module.finrank E
              (endCentralizer (A (Fin.last n) : Matrix (Fin r) (Fin r) E).toLin') : ℤ)) =
          (∑ k : Fin n,
            ((Module.finrank E
                (endCentralizer (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin') : ℤ) -
              (Module.finrank E
                (endCentralizer (A k.castSucc : Matrix (Fin r) (Fin r) E).toLin') : ℤ))) +
          ((Module.finrank E
              (endCentralizer (A' (Fin.last n) : Matrix (Fin r') (Fin r') E).toLin') : ℤ) -
            (Module.finrank E
              (endCentralizer (A (Fin.last n) : Matrix (Fin r) (Fin r) E).toLin') : ℤ)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsplit]
      have hsk :
          ∑ k : Fin n,
            ((Module.finrank E
                (endCentralizer (A' k.castSucc : Matrix (Fin r') (Fin r') E).toLin') : ℤ) -
              (Module.finrank E
                (endCentralizer (A k.castSucc : Matrix (Fin r) (Fin r) E).toLin') : ℤ)) =
          ∑ k : Fin n, (((r' : ℤ) - (r : ℤ) + (dk k : ℤ)) ^ 2 - (dk k : ℤ) ^ 2) :=
        Finset.sum_congr rfl fun k _ ↦ hZ_k k
      rw [hsk, hZ_last]
      have hsimp :
          ∑ k : Fin n, (((r' : ℤ) - (r : ℤ) + (dk k : ℤ)) ^ 2 - (dk k : ℤ) ^ 2) =
          (n : ℤ) * ((r' : ℤ) - (r : ℤ)) ^ 2 +
            2 * ((r' : ℤ) - (r : ℤ)) * ∑ k : Fin n, (dk k : ℤ) := by
        have h1 : ∀ k : Fin n,
            ((r' : ℤ) - (r : ℤ) + (dk k : ℤ)) ^ 2 - (dk k : ℤ) ^ 2 =
            ((r' : ℤ) - (r : ℤ)) ^ 2 + 2 * ((r' : ℤ) - (r : ℤ)) * (dk k : ℤ) := fun k ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [hsimp]
      have hsum_d_val : (∑ k : Fin n, (dk k : ℤ)) + (dn : ℤ) = (n : ℤ) * (r : ℤ) - (r' : ℤ) := by
        linarith
      linear_combination (2 * ((r' : ℤ) - (r : ℤ))) * hsum_d_val
    rw [rigIndexGL, rigIndexGL]
    push_cast
    linarith
  exact ⟨A', hprod', hirr', hrig', hΦ, hrange_k, hrange_last⟩

end PaperLib.AlgebraicGeometry.PerverseSheaves
