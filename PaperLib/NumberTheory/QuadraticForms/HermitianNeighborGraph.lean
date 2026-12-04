module

public import PaperLib.NumberTheory.QuadraticForms.StrongApproximationGenus
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kneser-Shimura-Kirschmer Hermitian Neighbor Graphs and Brandt-Hecke Mass Theory

Algebraic and spectral theory of $\mathfrak{p}$-neighbors in rank $n \ge 2$, determinant-fiber
transitivity of Kneser neighbor graphs over Shimura genus classes, and Brandt-Hecke mass theory
(Shimura 1964 §5, Kirschmer 2016 LNM 2179 Ch. 3-5).
-/

@[expose] public section

namespace QuadraticForms.HermitianNeighborGraph

/-! ### 1A. Symmetric Submodule Index-$q$ Neighbors and Automorphism Invariance -/
/-- Symmetric index-$q$ neighbor relation $[L : L \cap L'] = [L' : L \cap L'] = q$ ($q \ge 2$). -/
def IsIndexNeighbor (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] (q : ℕ) (L
    L' : Submodule R V) : Prop :=
  2 ≤ q ∧ Nat.card (L ⧸ (L ⊓ L').comap L.subtype) = q ∧
    Nat.card (L' ⧸ (L ⊓ L').comap L'.subtype) = q
/-- Explicit unfolding of `IsIndexNeighbor`. -/
theorem isIndexNeighbor_def (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] (q
    : ℕ) (L L' : Submodule R V) : IsIndexNeighbor R q L L' ↔ 2 ≤ q ∧ Nat.card (L ⧸ (L ⊓ L').comap
    L.subtype) = q ∧ Nat.card (L' ⧸ (L ⊓ L').comap L'.subtype) = q := Iff.rfl
/-- Symmetry of the index-$q$ neighbor relation. -/
theorem isIndexNeighbor_symm {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {q
    : ℕ} {L L' : Submodule R V} (h : IsIndexNeighbor R q L L') : IsIndexNeighbor R q L' L :=
  ⟨h.1, by simpa only [inf_comm] using h.2.2, by simpa only [inf_comm] using h.2.1⟩
private theorem natCard_self_quotient_comap_eq_one (R : Type*) [CommRing R] {V : Type*}
    [AddCommGroup V] [Module R V] (L : Submodule R V) : Nat.card (L ⧸ (L ⊓ L).comap L.subtype) = 1
    := by
  have htop : (L ⊓ L).comap L.subtype = (⊤ : Submodule R L) := by
    ext x
    simp
  rw [htop]
  exact Nat.card_unique
/-- Irreflexivity: no submodule is an index-$q$ neighbor of itself. -/
theorem not_isIndexNeighbor_self (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R
    V] (q : ℕ) (L : Submodule R V) : ¬ IsIndexNeighbor R q L L := by
  intro h
  have h1 := natCard_self_quotient_comap_eq_one R L
  have hq := h.1
  have hc := h.2.1
  omega
/-- Distinctness $L \ne L'$ of any two index-$q$ neighbor submodules. -/
theorem ne_of_isIndexNeighbor {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    {q : ℕ} {L L' : Submodule R V} (h : IsIndexNeighbor R q L L') : L ≠ L' := by
  rintro rfl
  exact not_isIndexNeighbor_self R q L h
private def mapIntersectionQuotientEquiv {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (e : V ≃ₗ[R] V) (L L' : Submodule R V) : (L ⧸ (L ⊓ L').comap L.subtype) ≃ (L.map
    (e : V →ₗ[R] V) ⧸ (L.map (e : V →ₗ[R] V) ⊓ L'.map (e : V →ₗ[R] V)).comap (L.map (e : V →ₗ[R]
    V)).subtype) := by
  let M := L.map (e : V →ₗ[R] V)
  let M' := L'.map (e : V →ₗ[R] V)
  let P : Submodule R L := (L ⊓ L').comap L.subtype
  let Q : Submodule R M := (M ⊓ M').comap M.subtype
  let f : L →ₗ[R] M :=
    ((e : V →ₗ[R] V).comp L.subtype).codRestrict M (fun x ↦ Submodule.mem_map_of_mem x.2)
  let g : M →ₗ[R] L := ((e.symm : V →ₗ[R] V).comp M.subtype).codRestrict L fun y ↦ by
    rcases y.2 with ⟨x, hx, hxe⟩
    have hyx : e.symm (y : V) = x := (e.symm_apply_eq).mpr hxe.symm
    exact hyx ▸ hx
  have hf : P ≤ Q.comap f := fun _ hx ↦
    ⟨Submodule.mem_map_of_mem hx.1, Submodule.mem_map_of_mem hx.2⟩
  have hg : Q ≤ P.comap g := fun y hy ↦ by
    rcases hy.1 with ⟨x₁, hx₁, hx₁e⟩
    rcases hy.2 with ⟨x₂, hx₂, hx₂e⟩
    have h1 : e.symm (y : V) = x₁ := (e.symm_apply_eq).mpr hx₁e.symm
    have h2 : e.symm (y : V) = x₂ := (e.symm_apply_eq).mpr hx₂e.symm
    change e.symm (y : V) ∈ L ∧ e.symm (y : V) ∈ L'
    exact ⟨h1 ▸ hx₁, h2 ▸ hx₂⟩
  exact { toFun := Submodule.mapQ P Q f hf, invFun := Submodule.mapQ Q P g hg
          left_inv := fun z ↦ Submodule.Quotient.induction_on P z fun x ↦
            congrArg (Submodule.Quotient.mk (p := P)) (Subtype.ext (e.symm_apply_apply (x : V)))
          right_inv := fun w ↦ Submodule.Quotient.induction_on Q w fun y ↦
            congrArg (Submodule.Quotient.mk (p := Q)) (Subtype.ext (e.apply_symm_apply (y : V))) }
/-- Invariance of `IsIndexNeighbor` under any $R$-linear automorphism $e : V \simeq_R V$. -/
theorem isIndexNeighbor_map_equiv {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R
    V] (e : V ≃ₗ[R] V) (q : ℕ) (L L' : Submodule R V) : IsIndexNeighbor R q (L.map (e : V →ₗ[R]
    V)) (L'.map (e : V →ₗ[R] V)) ↔ IsIndexNeighbor R q L L' := by
  have hL := Nat.card_congr (mapIntersectionQuotientEquiv e L L')
  have hR := Nat.card_congr (mapIntersectionQuotientEquiv e L' L)
  refine ⟨fun ⟨hq, h1, h2⟩ ↦ ⟨hq, hL.trans h1, ?_⟩, fun ⟨hq, h1, h2⟩ ↦ ⟨hq, hL.symm.trans h1, ?_⟩⟩
  · have h2' : Nat.card (L'.map (e : V →ₗ[R] V) ⧸
        (L'.map (e : V →ₗ[R] V) ⊓ L.map (e : V →ₗ[R] V)).comap
          (L'.map (e : V →ₗ[R] V)).subtype) = q := by simpa only [inf_comm] using h2
    simpa only [inf_comm] using hR.trans h2'
  · have h2' : Nat.card (L' ⧸ (L' ⊓ L).comap L'.subtype) = q := by simpa only [inf_comm] using h2
    simpa only [inf_comm] using hR.symm.trans h2'

/-! ### 1B. Kneser Coordinate Sublattices, Diagonal Steps, and Split Hyperbolic Isometries -/
/-- The coordinate congruence sublattice $\{v \in R^n \mid v_i \in (\pi)\}$ inside $R^n$. -/
def coordSublattice {n : ℕ} (R : Type*) [CommRing R] (π : R) (i : Fin n) : Submodule R (Fin n → R)
    :=
  Submodule.comap (LinearMap.proj i : (Fin n → R) →ₗ[R] R) (Ideal.span {π})
private noncomputable def coordSublatticeQuotientEquiv {n : ℕ} (R : Type*) [CommRing R] (π : R) (i
    j : Fin n) (hij : i ≠ j) : (coordSublattice R π i ⧸ (coordSublattice R π i ⊓ coordSublattice R
    π j).comap (coordSublattice R π i).subtype) ≃ₗ[R] (R ⧸ Ideal.span {π}) := by
  let L₁ := coordSublattice R π i
  let L₂ := coordSublattice R π j
  let φ : L₁ →ₗ[R] R ⧸ Ideal.span {π} :=
    ((Ideal.Quotient.mkₐ R (Ideal.span {π})).toLinearMap.comp
      (LinearMap.proj j : (Fin n → R) →ₗ[R] R)).comp L₁.subtype
  have hsurj : Function.Surjective φ := fun qbar ↦
    Submodule.Quotient.induction_on (Ideal.span {π}) qbar fun r ↦ by
      have hv : (Pi.single j r : Fin n → R) ∈ L₁ := by
        change (Pi.single j r : Fin n → R) i ∈ Ideal.span {π}
        rw [Pi.single_eq_of_ne hij]
        exact Ideal.zero_mem _
      refine ⟨⟨Pi.single j r, hv⟩, ?_⟩
      change Ideal.Quotient.mk (Ideal.span {π}) ((Pi.single j r : Fin n → R) j) =
        Submodule.Quotient.mk r
      rw [Pi.single_eq_same]
      rfl
  have hker : LinearMap.ker φ = (L₁ ⊓ L₂).comap L₁.subtype := by
    ext x
    change Ideal.Quotient.mk (Ideal.span {π}) (x.1 j) = 0 ↔ x.1 ∈ L₁ ∧ x.1 ∈ L₂
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)
/-- Distinct coordinates $i \ne j$ yield an index-$q$ neighbor pair when $|R/(\pi)| = q$. -/
theorem isIndexNeighbor_coordSublattice {n : ℕ} (R : Type*) [CommRing R] (π : R) {q : ℕ} (hq : 2 ≤
    q) (hcard : Nat.card (R ⧸ Ideal.span {π}) = q) (i j : Fin n) (hij : i ≠ j) : IsIndexNeighbor R
    q (coordSublattice R π i) (coordSublattice R π j) :=
  ⟨hq, hcard ▸ Nat.card_congr (coordSublatticeQuotientEquiv R π i j hij).toEquiv, by
    rw [← hcard]
    simpa only [inf_comm] using
      Nat.card_congr (coordSublatticeQuotientEquiv R π j i hij.symm).toEquiv⟩
/-- Over $\mathbb{Z}$ in rank $n \ge 2$, any $p \ge 2$ and $i \ne j$ give an index-$p$ neighbor. -/
theorem isIndexNeighbor_intCoordSublattice {n p : ℕ} (hp : 2 ≤ p) (i j : Fin n) (hij : i ≠ j) :
    IsIndexNeighbor ℤ p (coordSublattice ℤ (p : ℤ) i) (coordSublattice ℤ (p : ℤ) j) := by
  have hne : NeZero p := ⟨by omega⟩
  have hcard : Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p :=
    (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  exact isIndexNeighbor_coordSublattice ℤ (p : ℤ) hp hcard i j hij
/-- Diagonal scaling profile scaling coordinate $i$ by $\pi$ and coordinate $j$ by $\pi^{-1}$. -/
def neighborDiagVec {n : ℕ} {K : Type*} [Field K] (π : K) (i j : Fin n) : Fin n → K :=
  fun k ↦ if k = i then π else if k = j then π⁻¹ else 1
/-- The Kneser diagonal neighbor operator $\mathrm{diag}(\dots, \pi, \dots, \pi^{-1}, \dots)$. -/
def neighborDiagStep {n : ℕ} (K : Type*) [Field K] (π : K) (i j : Fin n) : Matrix (Fin n) (Fin n)
    K := Matrix.diagonal (neighborDiagVec π i j)
/-- At $\pi = 1$, the Kneser diagonal step reduces to the $n \times n$ identity matrix. -/
@[scoped simp] theorem neighborDiagStep_one {n : ℕ} (K : Type*) [Field K] (i j : Fin n) :
    neighborDiagStep K (1 : K) i j = 1 :=
  Matrix.ext fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp [neighborDiagStep, neighborDiagVec]
    · simp [neighborDiagStep, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
/-- Swapping $(i, j)$ inverts `neighborDiagStep K π i j` whenever $\pi \ne 0$ and $i \ne j$. -/
theorem neighborDiagStep_mul_swap_eq_one {n : ℕ} (K : Type*) [Field K] {π : K} (hπ : π ≠ 0) {i j :
    Fin n} (hij : i ≠ j) : neighborDiagStep K π i j * neighborDiagStep K π j i = 1 := by
  rw [neighborDiagStep, neighborDiagStep, Matrix.diagonal_mul_diagonal]
  have hvec : (fun k ↦ neighborDiagVec π i j k * neighborDiagVec π j i k) = fun _ ↦ (1 : K) := by
    funext k
    by_cases hki : k = i
    · simp [hki, neighborDiagVec, hij, mul_inv_cancel₀ hπ]
    · by_cases hkj : k = j
      · simp [hkj, neighborDiagVec, hij.symm, inv_mul_cancel₀ hπ]
      · simp [neighborDiagVec, hki, hkj]
  rw [hvec, Matrix.diagonal_one]
private theorem prod_two_coords_eq {n : ℕ} {M : Type*} [CommMonoid M] {i j : Fin n} (hij : i ≠ j)
    (u v : M) : (∏ k : Fin n, if k = i then u else if k = j then v else 1) = u * v := by
  let f : Fin n → M := fun k ↦ if k = i then u else if k = j then v else 1
  change (∏ k ∈ Finset.univ, f k) = u * v
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), ← Finset.mul_prod_erase _ f
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one fun k hk ↦ by
      simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1],
    mul_one]
  simp only [f, ↓reduceIte, hij.symm]
/-- Every Kneser diagonal step with $\pi \ne 0$ and $i \ne j$ has determinant $1$. -/
theorem det_neighborDiagStep {n : ℕ} (K : Type*) [Field K] {π : K} (hπ : π ≠ 0) {i j : Fin n} (hij
    : i ≠ j) : (neighborDiagStep K π i j).det = 1 := by
  rw [neighborDiagStep, Matrix.det_diagonal]
  dsimp only [neighborDiagVec]
  rw [prod_two_coords_eq hij, mul_inv_cancel₀ hπ]
/-- Twisted diagonal profile scaling coordinate $i$ by $\pi$ and $j$ by $\sigma(\pi)^{-1}$. -/
def hermitianDiagVec {n : ℕ} {K : Type*} [Field K] (σ : K →+* K) (π : K) (i j : Fin n) : Fin n → K
    := fun k ↦ if k = i then π else if k = j then (σ π)⁻¹ else 1
/-- Twisted diagonal Kneser step $\mathrm{diag}(\dots, \pi, \dots, \sigma(\pi)^{-1}, \dots)$. -/
def hermitianDiagStep {n : ℕ} {K : Type*} [Field K] (σ : K →+* K) (π : K) (i j : Fin n) : Matrix
    (Fin n) (Fin n) K := Matrix.diagonal (hermitianDiagVec σ π i j)
/-- Determinant of `hermitianDiagStep σ π i j` equals $\pi \sigma(\pi)^{-1}$. -/
theorem det_hermitianDiagStep {n : ℕ} {K : Type*} [Field K] (σ : K →+* K) {π : K} {i j : Fin n}
    (hij : i ≠ j) : (hermitianDiagStep σ π i j).det = π * (σ π)⁻¹ := by
  rw [hermitianDiagStep, Matrix.det_diagonal]
  exact prod_two_coords_eq hij π (σ π)⁻¹
/-- Full-rank split hyperbolic Hermitian Gram matrix $J_{i,j}$ swapping $i$ and $j$. -/
def hyperbolicPlaneGram {n : ℕ} (K : Type*) [CommRing K] (i j : Fin n) : Matrix (Fin n) (Fin n) K
    :=
  Matrix.submatrix (1 : Matrix (Fin n) (Fin n) K) (Equiv.swap i j) id
/-- For distinct $i \ne j$, `hyperbolicPlaneGram K i j` has determinant $-1$. -/
theorem det_hyperbolicPlaneGram {n : ℕ} (K : Type*) [CommRing K] {i j : Fin n} (hij : i ≠ j) :
    (hyperbolicPlaneGram K i j).det = -1 := by
  rw [hyperbolicPlaneGram, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp
/-- Exact $\sigma$-Hermitian isometry law preserving `hyperbolicPlaneGram K i j`. -/
theorem hermitianDiagStep_preserves_hyperbolicPlaneGram {n : ℕ} {K : Type*} [Field K] (σ : K →+*
    K) (hσ : ∀ x : K, σ (σ x) = x) {π : K} (hπ : π ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    (hermitianDiagStep σ π i j).transpose.map σ * hyperbolicPlaneGram K i j * hermitianDiagStep σ
    π i j = hyperbolicPlaneGram K i j := by
  have hσπ : σ π ≠ 0 := (map_ne_zero σ).mpr hπ
  have hJ : ∀ u v : Fin n, hyperbolicPlaneGram K i j u v = if Equiv.swap i j u = v then 1 else 0 :=
    fun u v ↦ by simp [hyperbolicPlaneGram, Matrix.one_apply]
  refine Matrix.ext fun a b ↦ ?_
  have hleft : ((hermitianDiagStep σ π i j).transpose.map σ * hyperbolicPlaneGram K i j) a b =
      σ (hermitianDiagVec σ π i j a) * hyperbolicPlaneGram K i j a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a
      (fun c _ hca ↦ by simp [hermitianDiagStep, Matrix.diagonal_apply_ne _ hca.symm])
      (fun habs ↦ absurd (Finset.mem_univ a) habs)]
    simp [hermitianDiagStep]
  have hright : hermitianDiagStep σ π i j b b = hermitianDiagVec σ π i j b :=
    Matrix.diagonal_apply_eq _ b
  rw [Matrix.mul_apply, Finset.sum_eq_single b
    (fun c _ hcb ↦ by simp [hermitianDiagStep, Matrix.diagonal_apply_ne _ hcb])
    (fun habs ↦ absurd (Finset.mem_univ b) habs), hleft, hright, hJ a b]
  by_cases hab : Equiv.swap i j a = b
  · simp only [hab, ↓reduceIte, mul_one]
    rw [← hab]
    by_cases hai : a = i
    · simp [hai, Equiv.swap_apply_left, hermitianDiagVec, hij.symm, mul_inv_cancel₀ hσπ]
    · by_cases haj : a = j
      · simp [haj, Equiv.swap_apply_right, hermitianDiagVec, hij.symm, hσ π, inv_mul_cancel₀ hπ]
      · simp [Equiv.swap_apply_of_ne_of_ne hai haj, hermitianDiagVec, hai, haj]
  · simp [hab]
/-- Coordinatewise scalar-extension $R$-linear map $R^n \to K^n$. -/
def scalarExtLinearMap (R K : Type*) [CommRing R] [Field K] [Algebra R K] (n : ℕ) : (Fin n → R)
    →ₗ[R] (Fin n → K) where
  toFun v k := algebraMap R K (v k)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp [Algebra.smul_def]
/-- The standard integral $R$-lattice $R^n \subseteq K^n$ inside the ambient vector space $K^n$. -/
def stdLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K] (n : ℕ) : Submodule R (Fin n →
    K) := LinearMap.range (scalarExtLinearMap R K n)
/-- $R$-linear automorphism of $K^n$ induced by `neighborDiagStep K (algebraMap R K π) i j`. -/
noncomputable def neighborDiagLinearEquiv {n : ℕ} (R K : Type*) [CommRing R] [Field K] [Algebra R
    K] {π : R} (hπ : algebraMap R K π ≠ 0) {i j : Fin n} (hij : i ≠ j) : (Fin n → K) ≃ₗ[R] (Fin n
    → K) :=
  { (Matrix.toLin' (neighborDiagStep K (algebraMap R K π) i j)).restrictScalars R with
    invFun := (Matrix.toLin' (neighborDiagStep K (algebraMap R K π) j i)).restrictScalars R
    left_inv := fun x ↦ by
      change (neighborDiagStep K (algebraMap R K π) j i).mulVec
        ((neighborDiagStep K (algebraMap R K π) i j).mulVec x) = x
      rw [Matrix.mulVec_mulVec, neighborDiagStep_mul_swap_eq_one K hπ hij.symm, Matrix.one_mulVec]
    right_inv := fun x ↦ by
      change (neighborDiagStep K (algebraMap R K π) i j).mulVec
        ((neighborDiagStep K (algebraMap R K π) j i).mulVec x) = x
      rw [Matrix.mulVec_mulVec, neighborDiagStep_mul_swap_eq_one K hπ hij, Matrix.one_mulVec] }
private theorem natCard_stdLattice_quotient_neighborDiag {n : ℕ} (R K : Type*) [CommRing R] [Field
    K] [Algebra R K] (hφ : Function.Injective (algebraMap R K)) {π : R} (hπ : π ≠ 0) {i j : Fin n}
    (hij : i ≠ j) : let hπK : algebraMap R K π ≠ 0 := (map_ne_zero_iff (algebraMap R K) hφ).mpr hπ
    let L := stdLattice R K n
    let L' := L.map (neighborDiagLinearEquiv R K hπK hij : (Fin n → K) →ₗ[R] (Fin n → K))
    Nat.card (L ⧸ (L ⊓ L').comap L.subtype) = Nat.card (R ⧸ Ideal.span {π}) := by
  intro hπK L L'
  let ιMap := scalarExtLinearMap R K n
  have hι_inj : Function.Injective ιMap := fun _ _ huv ↦ funext fun k ↦ hφ (congrFun huv k)
  let eStd : (Fin n → R) ≃ₗ[R] L :=
    (LinearEquiv.ofInjective ιMap hι_inj).trans (LinearEquiv.ofEq _ _ rfl)
  let projQuot : L →ₗ[R] R ⧸ Ideal.span {π} :=
    ((Ideal.Quotient.mkₐ R (Ideal.span {π})).toLinearMap.comp
      (LinearMap.proj i : (Fin n → R) →ₗ[R] R)).comp eStd.symm.toLinearMap
  have hsurj : Function.Surjective projQuot := fun qbar ↦
    Submodule.Quotient.induction_on (Ideal.span {π}) qbar fun r ↦ ⟨eStd (Pi.single i r), by
      change Ideal.Quotient.mk (Ideal.span {π}) ((eStd.symm (eStd (Pi.single i r))) i) =
        Submodule.Quotient.mk r
      rw [LinearEquiv.symm_apply_apply, Pi.single_eq_same]
      rfl⟩
  have hker : LinearMap.ker projQuot = (L ⊓ L').comap L.subtype := by
    ext x
    obtain ⟨v, rfl⟩ := eStd.surjective x
    change Ideal.Quotient.mk (Ideal.span {π}) ((eStd.symm (eStd v)) i) = 0 ↔
      (eStd v : Fin n → K) ∈ L ∧ (eStd v : Fin n → K) ∈ L'
    rw [LinearEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hev : (eStd v : Fin n → K) = ιMap v := rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨a, hva⟩
      let w : Fin n → R := fun k ↦ if k = i then a else if k = j then π * v j else v k
      refine ⟨(eStd v).2, ιMap w, ⟨w, rfl⟩, funext fun k ↦ ?_⟩
      rw [hev]
      change (Matrix.diagonal (neighborDiagVec (algebraMap R K π) i j)).mulVec (ιMap w) k =
        algebraMap R K (v k)
      rw [Matrix.mulVec_diagonal]
      by_cases hki : k = i
      · subst hki
        simp [neighborDiagVec, w, hva, ιMap, scalarExtLinearMap]
      · by_cases hkj : k = j
        · subst hkj
          simp [neighborDiagVec, w, hki, ιMap, scalarExtLinearMap, inv_mul_cancel_left₀ hπK]
        · simp [neighborDiagVec, w, hki, hkj, ιMap, scalarExtLinearMap]
    · rintro ⟨_, ⟨_, ⟨w, rfl⟩, hyx⟩⟩
      have hcoord := congrFun hyx i
      rw [hev] at hcoord
      change (Matrix.diagonal (neighborDiagVec (algebraMap R K π) i j)).mulVec (ιMap w) i =
        algebraMap R K (v i) at hcoord
      rw [Matrix.mulVec_diagonal] at hcoord
      simp only [neighborDiagVec, ↓reduceIte, ιMap, scalarExtLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, ← map_mul] at hcoord
      exact ⟨w i, (hφ hcoord).symm⟩
  exact Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective projQuot hsurj)).toEquiv
/-- Kneser sublattice-and-lift theorem in rank $n \ge 2$ for `stdLattice R K n`. -/
theorem isIndexNeighbor_stdLattice_neighborDiagStep {n : ℕ} (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] (hφ : Function.Injective (algebraMap R K)) {π : R} (hπ : π ≠ 0) {q : ℕ} (hq : 2
    ≤ q) (hcard : Nat.card (R ⧸ Ideal.span {π}) = q) {i j : Fin n} (hij : i ≠ j) : IsIndexNeighbor
    R q (stdLattice R K n) ((stdLattice R K n).map (neighborDiagLinearEquiv R K ((map_ne_zero_iff
    (algebraMap R K) hφ).mpr hπ) hij : (Fin n → K) →ₗ[R] (Fin n → K))) := by
  have hπK : algebraMap R K π ≠ 0 := (map_ne_zero_iff (algebraMap R K) hφ).mpr hπ
  let eD := neighborDiagLinearEquiv R K hπK hij
  let eSwap := neighborDiagLinearEquiv R K hπK hij.symm
  let L := stdLattice R K n
  refine ⟨hq, (natCard_stdLattice_quotient_neighborDiag R K hφ hπ hij).trans hcard, ?_⟩
  rw [← hcard, ← natCard_stdLattice_quotient_neighborDiag R K hφ hπ hij.symm]
  have hinv : ∀ z : Fin n → K, eD (eSwap z) = z := fun z ↦ by
    change (neighborDiagStep K (algebraMap R K π) i j).mulVec
      ((neighborDiagStep K (algebraMap R K π) j i).mulVec z) = z
    rw [Matrix.mulVec_mulVec, neighborDiagStep_mul_swap_eq_one K hπK hij, Matrix.one_mulVec]
  have hmap_swap : (L.map (eSwap : (Fin n → K) →ₗ[R] (Fin n → K))).map
      (eD : (Fin n → K) →ₗ[R] (Fin n → K)) = L := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨eSwap x, ⟨x, hx, rfl⟩, hinv x⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa [hinv z] using hz
  have heq := (Nat.card_congr (mapIntersectionQuotientEquiv eD L
    (L.map (eSwap : (Fin n → K) →ₗ[R] (Fin n → K))))).symm
  simpa only [hmap_swap, inf_comm] using heq

/-! ### 1C. Projective Split and Inert Neighbor Degrees in Arbitrary Rank $n \ge 2$ -/
/-- Projective neighbor degree $\sum_{k=0}^{n-1} q^k$ at a split prime (Kirschmer Prop. 4.2.2). -/
def splitNeighborDegree (n q : ℕ) : ℕ := ∑ k ∈ Finset.range n, q ^ k
/-- At rank $n = 0$, the split neighbor degree vanishes. -/
@[scoped simp] theorem splitNeighborDegree_zero (q : ℕ) : splitNeighborDegree 0 q = 0 := by
  simp [splitNeighborDegree]
/-- At rank $n = 1$, the split neighbor degree equals $1$. -/
@[scoped simp] theorem splitNeighborDegree_one (q : ℕ) : splitNeighborDegree 1 q = 1 := by
  simp [splitNeighborDegree]
/-- One-step recursion `splitNeighborDegree (n + 1) q = splitNeighborDegree n q + q ^ n`. -/
theorem splitNeighborDegree_succ (n q : ℕ) : splitNeighborDegree (n + 1) q = splitNeighborDegree n
    q + q ^ n := by simp [splitNeighborDegree, Finset.sum_range_succ]
/-- In rank $n = 2$, the split neighbor degree is $q + 1 = |\mathbb{P}^1(\mathbb{F}_q)|$. -/
theorem splitNeighborDegree_two (q : ℕ) : splitNeighborDegree 2 q = q + 1 := by
  rw [splitNeighborDegree_succ, splitNeighborDegree_one]
  ring
/-- In rank $n = 3$, the split neighbor degree is $q^2 + q + 1 = |\mathbb{P}^2(\mathbb{F}_q)|$. -/
theorem splitNeighborDegree_three (q : ℕ) : splitNeighborDegree 3 q = q ^ 2 + q + 1 := by
  rw [splitNeighborDegree_succ, splitNeighborDegree_two]
  ring
/-- Cyclotomic telescoping identity $(q - 1) \sum_{k=0}^{n-1} q^k = q^n - 1$ for $q \ge 1$. -/
theorem mul_splitNeighborDegree_eq (n : ℕ) {q : ℕ} (hq : 1 ≤ q) : (q - 1) * splitNeighborDegree n
    q = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [splitNeighborDegree_succ, mul_add, ih]
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hpow' : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q hq
    zify [hq, hpow, hpow']
    ring
/-- Closed quotient formula `splitNeighborDegree n q = (q ^ n - 1) / (q - 1)` for $q \ge 2$. -/
theorem splitNeighborDegree_eq_div (n : ℕ) {q : ℕ} (hq : 2 ≤ q) : splitNeighborDegree n q = (q ^ n
    - 1) / (q - 1) := by
  have hmul : splitNeighborDegree n q * (q - 1) = q ^ n - 1 := by
    rw [mul_comm]
    exact mul_splitNeighborDegree_eq n (by omega)
  rw [← hmul]
  exact (Nat.mul_div_cancel (splitNeighborDegree n q) (by omega)).symm
/-- For every rank $n \ge 2$ and residue size $q \ge 2$, `3 ≤ splitNeighborDegree n q`. -/
theorem three_le_splitNeighborDegree {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) : 3 ≤ splitNeighborDegree
    n q := by
  have h2 := Finset.sum_le_sum_of_subset (f := fun k ↦ q ^ k) (Finset.range_mono hn)
  change splitNeighborDegree 2 q ≤ splitNeighborDegree n q at h2
  rw [splitNeighborDegree_two] at h2
  omega
/-- Cardinality of $\mathbb{P}(F^n)$ over a finite field $F$ equals `splitNeighborDegree`. -/
theorem natCard_projectivization_eq_splitNeighborDegree (F : Type*) [Field F] [Fintype F] (n : ℕ)
    : Nat.card (Projectivization F (Fin n → F)) = splitNeighborDegree n (Fintype.card F) := by
  rw [Projectivization.card_of_finrank F (Fin n → F) (Module.finrank_fin_fun F),
    Nat.card_eq_fintype_card, splitNeighborDegree]
/-- Over $\mathbb{Z}/p\mathbb{Z}$ for prime $p$, $|\mathbb{P}^{n-1}(\mathbb{F}_p)|$ equals
`splitNeighborDegree n p`. -/
theorem natCard_projectivization_zmod_eq_splitNeighborDegree (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (Projectivization (ZMod p) (Fin n → ZMod p)) = splitNeighborDegree n p := by
  rw [natCard_projectivization_eq_splitNeighborDegree (ZMod p) n, ZMod.card p]
/-- Signed factor $q^m - (-1)^m \in \mathbb{Z}$ for unitary groups over $\mathbb{F}_{q^2}$. -/
def inertSignFactor (m q : ℕ) : ℤ := (q : ℤ) ^ m - (-1 : ℤ) ^ m
private theorem sq_sub_one_dvd_even_inertSignFactor (k q : ℕ) : ((q : ℤ) ^ 2 - 1) ∣
    inertSignFactor (2 * k) q := by
  have hsign : (-1 : ℤ) ^ (2 * k) = (1 : ℤ) ^ k := by
    rw [pow_mul]
    norm_num
  rw [inertSignFactor, pow_mul, hsign]
  exact sub_dvd_pow_sub_pow ((q : ℤ) ^ 2) 1 k
/-- Exact divisibility $(q^2 - 1) \mid (q^{m+1} - (-1)^{m+1})(q^m - (-1)^m)$ in $\mathbb{Z}$. -/
theorem sq_sub_one_dvd_inertSignFactor_mul (m q : ℕ) : ((q : ℤ) ^ 2 - 1) ∣ inertSignFactor (m + 1)
    q * inertSignFactor m q := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact dvd_mul_of_dvd_right (sq_sub_one_dvd_even_inertSignFactor k q) _
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact dvd_mul_of_dvd_left (sq_sub_one_dvd_even_inertSignFactor (k + 1) q) _
/-- Signed integer count $I_n(q) = \frac{(q^n - (-1)^n)(q^{n-1} - (-1)^{n-1})}{q^2 - 1}$ of
isotropic projective lines on a rank-$n$ Hermitian space over $\mathbb{F}_{q^2}/\mathbb{F}_q$. -/
def inertIsotropicCount (n q : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | m + 1 => (inertSignFactor (m + 1) q * inertSignFactor m q) / ((q : ℤ) ^ 2 - 1)
/-- At rank $n = 0$, `inertIsotropicCount 0 q = 0`. -/
@[scoped simp] theorem inertIsotropicCount_zero (q : ℕ) : inertIsotropicCount 0 q = 0 := rfl
/-- At rank $n = 1$, `inertIsotropicCount 1 q = 0` (rank-$1$ anisotropic obstruction). -/
@[scoped simp] theorem inertIsotropicCount_one (q : ℕ) : inertIsotropicCount 1 q = 0 := by
  simp [inertIsotropicCount, inertSignFactor]
/-- Identity $(q^2 - 1) I_{m+1}(q) = (q^{m+1} - (-1)^{m+1})(q^m - (-1)^m)$. -/
theorem mul_inertIsotropicCount_eq (m q : ℕ) : ((q : ℤ) ^ 2 - 1) * inertIsotropicCount (m + 1) q =
    inertSignFactor (m + 1) q * inertSignFactor m q := by
  dsimp [inertIsotropicCount]
  rw [mul_comm]
  exact Int.ediv_mul_cancel (sq_sub_one_dvd_inertSignFactor_mul m q)
private theorem inertSignFactor_nonneg (m : ℕ) {q : ℕ} (hq : 2 ≤ q) : 0 ≤ inertSignFactor m q :=
    by
  cases m with
  | zero => simp [inertSignFactor]
  | succ r =>
    rw [inertSignFactor]
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hpow : (2 : ℤ) ≤ (q : ℤ) ^ (r + 1) :=
      calc (2 : ℤ) ≤ (q : ℤ) ^ 1 := by simpa using hqZ
        _ ≤ (q : ℤ) ^ (r + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hsign : (-1 : ℤ) ^ (r + 1) ≤ 1 := by
      rcases Nat.even_or_odd (r + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, ← two_mul, pow_mul]
        norm_num
      · rw [ht, pow_add, pow_mul]
        norm_num
    linarith
/-- Nonnegativity of `inertIsotropicCount n q` for all $n \in \mathbb{N}$ and $q \ge 2$. -/
theorem inertIsotropicCount_nonneg (n : ℕ) {q : ℕ} (hq : 2 ≤ q) : 0 ≤ inertIsotropicCount n q := by
  cases n with
  | zero => simp
  | succ m =>
    dsimp [inertIsotropicCount]
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    exact Int.ediv_nonneg
      (mul_nonneg (inertSignFactor_nonneg (m + 1) hq) (inertSignFactor_nonneg m hq)) (by nlinarith)
/-- Two-step Witt hyperbolic recursion $I_{n+2}(q) = q^2 I_n(q) + q^{2n+1} + 1$ for $q \ge 2$. -/
theorem inertIsotropicCount_add_two (n : ℕ) {q : ℕ} (hq : 2 ≤ q) : inertIsotropicCount (n + 2) q =
    (q : ℤ) ^ 2 * inertIsotropicCount n q + (q : ℤ) ^ (2 * n + 1) + 1 := by
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  apply mul_left_cancel₀ (show (q : ℤ) ^ 2 - 1 ≠ 0 by nlinarith)
  cases n with
  | zero =>
    have hmul2 := mul_inertIsotropicCount_eq 1 q
    simp only [inertIsotropicCount_zero, mul_zero, zero_add] at hmul2 ⊢
    rw [hmul2]
    simp only [inertSignFactor]
    ring
  | succ m =>
    have hrew : ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 * inertIsotropicCount (m + 1) q +
          (q : ℤ) ^ (2 * (m + 1) + 1) + 1) =
        (q : ℤ) ^ 2 * (((q : ℤ) ^ 2 - 1) * inertIsotropicCount (m + 1) q) +
          ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ (2 * m + 3) + 1) := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
      ring
    rw [mul_inertIsotropicCount_eq (m + 2) q, hrew, mul_inertIsotropicCount_eq m q]
    simp only [inertSignFactor]
    have hsq : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [show (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) by ring,
      show (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m by ring,
      show (-1 : ℤ) ^ (m + 3) = -((-1 : ℤ) ^ m) by ring]
    linear_combination ((q : ℤ) ^ 2 - 1) * hsq
/-- Natural-number projective neighbor degree $I_n(q) \in \mathbb{N}$ at an inert prime. -/
def inertNeighborDegree (n q : ℕ) : ℕ := Int.natAbs (inertIsotropicCount n q)
/-- Boundary vanishing `inertNeighborDegree 0 q = 0`. -/
@[scoped simp] theorem inertNeighborDegree_zero (q : ℕ) : inertNeighborDegree 0 q = 0 := by
  simp [inertNeighborDegree]
/-- Rank-$1$ anisotropic vanishing `inertNeighborDegree 1 q = 0`. -/
@[scoped simp] theorem inertNeighborDegree_one (q : ℕ) : inertNeighborDegree 1 q = 0 := by
  simp [inertNeighborDegree]
/-- Exact integer cast `(inertNeighborDegree n q : ℤ) = inertIsotropicCount n q` for $q \ge 2$. -/
theorem natCast_inertNeighborDegree (n : ℕ) {q : ℕ} (hq : 2 ≤ q) : (inertNeighborDegree n q : ℤ) =
    inertIsotropicCount n q :=
  Int.natAbs_of_nonneg (inertIsotropicCount_nonneg n hq)
/-- Natural-number two-step Witt recursion for `inertNeighborDegree` when $q \ge 2$. -/
theorem inertNeighborDegree_add_two (n : ℕ) {q : ℕ} (hq : 2 ≤ q) : inertNeighborDegree (n + 2) q =
    q ^ 2 * inertNeighborDegree n q + q ^ (2 * n + 1) + 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_inertNeighborDegree (n + 2) hq]
  push_cast
  rw [natCast_inertNeighborDegree n hq]
  exact inertIsotropicCount_add_two n hq
/-- Rank-$2$ inert neighbor degree: `inertNeighborDegree 2 q = q + 1` for $q \ge 2$. -/
theorem inertNeighborDegree_two {q : ℕ} (hq : 2 ≤ q) : inertNeighborDegree 2 q = q + 1 := by
  simpa using inertNeighborDegree_add_two 0 hq
/-- Rank-$3$ inert neighbor degree: `inertNeighborDegree 3 q = q ^ 3 + 1` for $q \ge 2$. -/
theorem inertNeighborDegree_three {q : ℕ} (hq : 2 ≤ q) : inertNeighborDegree 3 q = q ^ 3 + 1 := by
    simpa using inertNeighborDegree_add_two 1 hq
/-- Rank-$4$ inert neighbor degree: `inertNeighborDegree 4 q = (q ^ 3 + 1) * (q ^ 2 + 1)`. -/
theorem inertNeighborDegree_four {q : ℕ} (hq : 2 ≤ q) : inertNeighborDegree 4 q = (q ^ 3 + 1) * (q
    ^ 2 + 1) := by
  have h := inertNeighborDegree_add_two 2 hq
  rw [inertNeighborDegree_two hq] at h
  calc inertNeighborDegree 4 q = q ^ 2 * (q + 1) + q ^ 5 + 1 := h
    _ = (q ^ 3 + 1) * (q ^ 2 + 1) := by ring
/-- Strict positivity `1 ≤ inertNeighborDegree n q` for ALL ranks $n \ge 2$ and $q \ge 2$. -/
theorem one_le_inertNeighborDegree {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) : 1 ≤ inertNeighborDegree n
    q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [inertNeighborDegree_add_two m hq]
  omega

/-! ### 2. Kneser Neighbor Graphs, Elementary Transvections, and Determinant-Fiber Transitivity -/
/-- The symmetric irreflexive `SimpleGraph` generated by an arbitrary neighbor relation `R`. -/
def neighborSimpleGraph {X : Type*} (R : X → X → Prop) : SimpleGraph X := SimpleGraph.fromRel R
/-- When `R` is symmetric and irreflexive, adjacency in `neighborSimpleGraph R` agrees with `R`. -/
theorem neighborSimpleGraph_adj_iff_of_symm_irrefl {X : Type*} {R : X → X → Prop} (hsymm : ∀ {x y
    : X}, R x y → R y x) (hirrefl : ∀ x : X, ¬ R x x) (x y : X) : (neighborSimpleGraph R).Adj x y
    ↔ R x y := by
  rw [neighborSimpleGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, fun hxy ↦ ⟨fun h ↦ hirrefl x (h ▸ hxy), Or.inl hxy⟩⟩
  rintro ⟨_, hxy | hyx⟩
  · exact hxy
  · exact hsymm hyx
/-- Kneser index-$q$ submodule neighbor graph on `Submodule R V`. -/
def latticeNeighborGraph (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V] (q :
    ℕ) : SimpleGraph (Submodule R V) :=
  neighborSimpleGraph (IsIndexNeighbor R (V := V) q)
/-- Adjacency in `latticeNeighborGraph R V q` coincides with `IsIndexNeighbor R q`. -/
theorem latticeNeighborGraph_adj_iff (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module
    R V] (q : ℕ) (L L' : Submodule R V) : (latticeNeighborGraph R V q).Adj L L' ↔ IsIndexNeighbor
    R q L L' :=
  neighborSimpleGraph_adj_iff_of_symm_irrefl
    (fun {x y : Submodule R V} (h : IsIndexNeighbor R q x y) ↦ isIndexNeighbor_symm h)
    (not_isIndexNeighbor_self R q) L L'
private theorem diagonal_mul_single_mul_diagonal {n : ℕ} {K : Type*} [CommRing K] (d₁ d₂ : Fin n →
    K) (r s : Fin n) (c : K) : Matrix.diagonal d₁ * Matrix.single r s c * Matrix.diagonal d₂ =
    Matrix.single r s (d₁ r * c * d₂ s) :=
  Matrix.ext fun a b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single b
      (fun x _ hxb ↦ by simp [Matrix.diagonal_apply_ne _ hxb])
      (fun h ↦ absurd (Finset.mem_univ b) h),
      Matrix.mul_apply, Finset.sum_eq_single a
      (fun x _ hxa ↦ by simp [Matrix.diagonal_apply_ne _ hxa.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp only [Matrix.diagonal_apply_eq, Matrix.single_apply]
    by_cases ha : r = a
    · subst ha
      by_cases hb : s = b
      · subst hb
        simp [mul_assoc]
      · simp [hb]
    · simp [ha]
/-- Conjugating $I + c E_{i,j}$ ($i \ne j$) by `neighborDiagStep K π i j` scales $c$ by $\pi^2$. -/
theorem neighborDiagStep_conj_transvection_same {n : ℕ} (K : Type*) [Field K] {π : K} (hπ : π ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (c : K) : neighborDiagStep K π i j * Matrix.transvection i j c *
    neighborDiagStep K π j i = Matrix.transvection i j (π ^ 2 * c) := by
  rw [Matrix.transvection, Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    neighborDiagStep_mul_swap_eq_one K hπ hij]
  apply congrArg (1 + ·)
  rw [neighborDiagStep, neighborDiagStep, diagonal_mul_single_mul_diagonal]
  apply congrArg (Matrix.single i j)
  simp only [neighborDiagVec, ↓reduceIte]
  ring
/-- Conjugating $I + c E_{i,k}$ ($k \notin \{i, j\}$) by `neighborDiagStep K π i j` scales $c$ by
$\pi$. -/
theorem neighborDiagStep_conj_transvection_other {n : ℕ} (K : Type*) [Field K] {π : K} (hπ : π ≠
    0) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (c : K) : neighborDiagStep K π i
    j * Matrix.transvection i k c * neighborDiagStep K π j i = Matrix.transvection i k (π * c) :=
    by
  rw [Matrix.transvection, Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    neighborDiagStep_mul_swap_eq_one K hπ hij]
  apply congrArg (1 + ·)
  rw [neighborDiagStep, neighborDiagStep, diagonal_mul_single_mul_diagonal]
  apply congrArg (Matrix.single i k)
  simp only [neighborDiagVec, ↓reduceIte, hik.symm, hjk.symm]
  ring
private def twoPlaneMatrix {n : ℕ} {K : Type*} [Zero K] [One K] (i j : Fin n) (p q r s : K) :
    Matrix (Fin n) (Fin n) K := fun a b ↦
  if a = i then (if b = i then p else if b = j then q else 0)
  else if a = j then (if b = i then r else if b = j then s else 0)
  else if a = b then 1 else 0
private theorem twoPlaneMatrix_mul {n : ℕ} {K : Type*} [CommRing K] {i j : Fin n} (hij : i ≠ j)
    (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : K) : twoPlaneMatrix i j p₁ q₁ r₁ s₁ * twoPlaneMatrix i j p₂ q₂ r₂
    s₂ = twoPlaneMatrix i j (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂) (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ +
    s₁ * s₂) :=
  Matrix.ext fun a b ↦ by
    rw [Matrix.mul_apply]
    have hsum_ij : ∀ f : Fin n → K, (∀ k, k ≠ i → k ≠ j → f k = 0) → (∑ k, f k) = f i + f j := by
      intro f hf
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.sum_eq_zero fun k hk ↦
          hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
        add_zero]
    by_cases hai : a = i
    · rw [hai, hsum_ij _ (fun k hki hkj ↦ by simp [twoPlaneMatrix, hki, hkj])]
      simp only [twoPlaneMatrix, ↓reduceIte, hij.symm]
      aesop
    · by_cases haj : a = j
      · rw [haj, hsum_ij _ (fun k hki hkj ↦ by simp [twoPlaneMatrix, hij.symm, hki, hkj])]
        simp only [twoPlaneMatrix, ↓reduceIte, hij.symm]
        aesop
      · rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [twoPlaneMatrix, hai, haj, hka.symm])
          (fun habs ↦ absurd (Finset.mem_univ a) habs)]
        simp [twoPlaneMatrix, hai, haj]
/-- Whitehead identity: `neighborDiagStep K π i j` factors into four $(i, j)$-transvections. -/
theorem neighborDiagStep_eq_mul_transvections {n : ℕ} (K : Type*) [Field K] {π : K} (hπ : π ≠ 0)
    {i j : Fin n} (hij : i ≠ j) : neighborDiagStep K π i j = Matrix.transvection i j (π - 1) *
    Matrix.transvection j i 1 * Matrix.transvection i j (π⁻¹ - 1) * Matrix.transvection j i (-π)
    := by
  have ht_ij : ∀ c : K, Matrix.transvection i j c = twoPlaneMatrix i j 1 c 0 1 := fun c ↦
    Matrix.ext fun _ _ ↦ by
      simp only [Matrix.transvection, twoPlaneMatrix, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      aesop
  have ht_ji : ∀ d : K, Matrix.transvection j i d = twoPlaneMatrix i j 1 0 d 1 := fun d ↦
    Matrix.ext fun _ _ ↦ by
      simp only [Matrix.transvection, twoPlaneMatrix, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      aesop
  have hdiag : neighborDiagStep K π i j = twoPlaneMatrix i j π 0 0 π⁻¹ := Matrix.ext fun _ _ ↦ by
    simp only [neighborDiagStep, neighborDiagVec, twoPlaneMatrix, Matrix.diagonal_apply]
    aesop
  rw [ht_ij (π - 1), ht_ji 1, ht_ij (π⁻¹ - 1), ht_ji (-π), twoPlaneMatrix_mul hij,
    twoPlaneMatrix_mul hij, twoPlaneMatrix_mul hij, hdiag]
  have heq : ∀ {p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : K}, p₁ = p₂ → q₁ = q₂ → r₁ = r₂ → s₁ = s₂ →
      twoPlaneMatrix i j p₁ q₁ r₁ s₁ = twoPlaneMatrix i j p₂ q₂ r₂ s₂ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  exact (heq (by linear_combination (-π) * mul_inv_cancel₀ hπ)
    (by linear_combination mul_inv_cancel₀ hπ) (by linear_combination -(inv_mul_cancel₀ hπ))
    (by ring)).symm
/-- Transitivity of $\mathrm{SL}_n(F)$ on projective lines $\mathbb{P}(F^n)$ over any field $F$. -/
theorem exists_sl_smul_projectivization_eq {n : ℕ} (F : Type*) [Field F] (L₁ L₂ : Projectivization
    F (Fin n → F)) : ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • L₁ = L₂ := by
  by_cases h : L₁ = L₂
  · exact ⟨1, by simp [h]⟩
  · rcases (MulAction.is_two_pretransitive_iff (G := Matrix.SpecialLinearGroup (Fin n) F)
        (α := Projectivization F (Fin n → F))).mp inferInstance h (Ne.symm h) with ⟨g, hg, _⟩
    exact ⟨g, hg⟩
/-- Every walk in a simple graph preserves any vertex invariant preserved by single edges. -/
theorem detClass_eq_of_walk {X C : Type*} {G : SimpleGraph X} {detClass : X → C} (hadj : ∀ {x y :
    X}, G.Adj x y → detClass x = detClass y) {x y : X} (p : G.Walk x y) : detClass x = detClass y
    := by
  induction p with
  | nil => rfl
  | cons hadj_step _ ih => exact (hadj hadj_step).trans ih
/-- Fiber preservation: reachability in `G` preserves any edge-invariant `detClass`. -/
theorem detClass_eq_of_reachable {X C : Type*} {G : SimpleGraph X} {detClass : X → C} (hadj : ∀ {x
    y : X}, G.Adj x y → detClass x = detClass y) {x y : X} (hreach : G.Reachable x y) : detClass x
    = detClass y :=
  hreach.elim (detClass_eq_of_walk hadj)
/-- Distinct determinant-class fibers are strictly disconnected in the neighbor graph. -/
theorem not_reachable_of_detClass_ne {X C : Type*} {G : SimpleGraph X} {detClass : X → C} (hadj :
    ∀ {x y : X}, G.Adj x y → detClass x = detClass y) {x y : X} (hne : detClass x ≠ detClass y) :
    ¬ G.Reachable x y :=
  fun hreach ↦ hne (detClass_eq_of_reachable hadj hreach)
/-- The symmetric irreflexive neighbor graph on a `Γ`-set `X` generated by `S : Set Γ`. -/
def orbitNeighborGraph (Γ : Type*) [Group Γ] (X : Type*) [MulAction Γ X] (S : Set Γ) : SimpleGraph
    X := neighborSimpleGraph (fun x y ↦ ∃ g ∈ S, g • x = y)
/-- Every element in `Subgroup.closure S` connects `x` to `g • x`. -/
theorem reachable_orbitNeighborGraph_of_mem_closure {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ
    X] {S : Set Γ} {g : Γ} (hg : g ∈ Subgroup.closure S) (x : X) : (orbitNeighborGraph Γ X
    S).Reachable x (g • x) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem s hs =>
    by_cases heq : s • x = x
    · rw [heq]
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm heq, Or.inl ⟨s, hs, rfl⟩⟩
  | one => simp
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rw [mul_smul]
    exact (ih₂ x).trans (ih₁ (g₂ • x))
  | inv g₀ _ ih => simpa [smul_inv_smul] using (ih (g₀⁻¹ • x)).symm
private theorem exists_closure_of_orbitWalk {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X] {S :
    Set Γ} {x y : X} (p : (orbitNeighborGraph Γ X S).Walk x y) : ∃ g ∈ Subgroup.closure S, g • x =
    y := by
  induction p with
  | nil => exact ⟨1, Subgroup.one_mem _, one_smul Γ _⟩
  | cons hadj _ ih =>
    rcases ih with ⟨g₂, hg₂, rfl⟩
    rcases hadj.2 with ⟨g₁, hg₁, rfl⟩ | ⟨g₁, hg₁, hvu⟩
    · exact ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ (Subgroup.subset_closure hg₁), mul_smul g₂ g₁ _⟩
    · refine ⟨g₂ * g₁⁻¹,
        Subgroup.mul_mem _ hg₂ (Subgroup.inv_mem _ (Subgroup.subset_closure hg₁)), ?_⟩
      rw [mul_smul, ← hvu, inv_smul_smul]
/-- Exact subgroup-orbit characterization of reachability in `orbitNeighborGraph Γ X S`. -/
theorem reachable_orbitNeighborGraph_iff_exists_closure {Γ : Type*} [Group Γ] {X : Type*}
    [MulAction Γ X] (S : Set Γ) (x y : X) : (orbitNeighborGraph Γ X S).Reachable x y ↔ ∃ g ∈
    Subgroup.closure S, g • x = y := by
  refine ⟨fun h ↦ h.elim exists_closure_of_orbitWalk, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact reachable_orbitNeighborGraph_of_mem_closure hg x
/-- Bounded-diameter walk law for words of length $\le m$ in `S`. -/
theorem exists_walk_length_le_of_list_prod {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X] {S :
    Set Γ} {x y : X} {m : ℕ} (l : List Γ) (hlen : l.length ≤ m) (hmem : ∀ g ∈ l, g ∈ S) (hact :
    l.prod • x = y) : ∃ p : (orbitNeighborGraph Γ X S).Walk x y, p.length ≤ m := by
  induction l generalizing y m with
  | nil =>
    rw [List.prod_nil, one_smul] at hact
    subst hact
    exact ⟨SimpleGraph.Walk.nil, Nat.zero_le m⟩
  | cons g tl ih =>
    rw [List.prod_cons, mul_smul] at hact
    subst hact
    let z : X := tl.prod • x
    obtain ⟨p₀, hp₀⟩ :=
      ih (le_refl tl.length) (fun h hh ↦ hmem h (List.mem_cons_of_mem g hh)) rfl
    change ∃ p : (orbitNeighborGraph Γ X S).Walk x (g • z), p.length ≤ m
    by_cases hgz : g • z = z
    · rw [hgz]
      simp only [List.length_cons] at hlen
      exact ⟨p₀, by omega⟩
    · have hadj : (orbitNeighborGraph Γ X S).Adj z (g • z) :=
        ⟨Ne.symm hgz, Or.inl ⟨g, hmem g List.mem_cons_self, rfl⟩⟩
      refine ⟨p₀.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
      rw [SimpleGraph.Walk.length_append]
      change p₀.length + 1 ≤ m
      simp only [List.length_cons] at hlen
      omega
/-- Kneser-Kirschmer determinant-fiber transitivity theorem (Kirschmer 2016, Theorem 4.2.5). -/
theorem reachable_orbitNeighborGraph_iff_detClass_eq {Γ : Type*} [Group Γ] {X C : Type*}
    [MulAction Γ X] {S : Set Γ} {detClass : X → C} (hpres : ∀ g ∈ S, ∀ x : X, detClass (g • x) =
    detClass x) (htrans : ∀ x y : X, detClass x = detClass y → ∃ g ∈ Subgroup.closure S, g • x =
    y) (x y : X) : (orbitNeighborGraph Γ X S).Reachable x y ↔ detClass x = detClass y := by
  have hadj : ∀ {u v : X}, (orbitNeighborGraph Γ X S).Adj u v → detClass u = detClass v := by
    intro u v huv
    rcases huv.2 with ⟨g, hg, rfl⟩ | ⟨g, hg, hvu⟩
    · exact (hpres g hg u).symm
    · rw [← hvu]
      exact hpres g hg v
  exact ⟨detClass_eq_of_reachable hadj,
    fun hdet ↦ (reachable_orbitNeighborGraph_iff_exists_closure S x y).mpr (htrans x y hdet)⟩
/-- Strong-approximation reduction for determinant-fiber transitivity via `SU ≤ closure S`. -/
theorem reachable_orbitNeighborGraph_iff_detClass_eq_of_su_le {Γ : Type*} [Group Γ] {X C : Type*}
    [MulAction Γ X] {S : Set Γ} {SU : Subgroup Γ} {detClass : X → C} (hpres : ∀ g ∈ S, ∀ x : X,
    detClass (g • x) = detClass x) (hgen : SU ≤ Subgroup.closure S) (hSU_trans : ∀ x y : X,
    detClass x = detClass y → ∃ g ∈ SU, g • x = y) (x y : X) : (orbitNeighborGraph Γ X
    S).Reachable x y ↔ detClass x = detClass y :=
  reachable_orbitNeighborGraph_iff_detClass_eq hpres
    (fun x y hxy ↦ match hSU_trans x y hxy with | ⟨g, hg, hgx⟩ => ⟨g, hgen hg, hgx⟩) x y
/-- Descent of an edge-invariant `detClass : X → C` to `G.ConnectedComponent`. -/
def componentDetClass {X C : Type*} (G : SimpleGraph X) (detClass : X → C) (hadj : ∀ {x y : X},
    G.Adj x y → detClass x = detClass y) : G.ConnectedComponent → C :=
  SimpleGraph.ConnectedComponent.lift detClass (fun _ _ p _ ↦ detClass_eq_of_walk hadj p)
/-- Evaluation of `componentDetClass` on `G.connectedComponentMk x` recovers `detClass x`. -/
@[scoped simp] theorem componentDetClass_mk {X C : Type*} (G : SimpleGraph X) (detClass : X → C)
    (hadj : ∀ {x y : X}, G.Adj x y → detClass x = detClass y) (x : X) : componentDetClass G
    detClass hadj (G.connectedComponentMk x) = detClass x := rfl
/-- Injectivity of `componentDetClass` when `G.Reachable x y ↔ detClass x = detClass y`. -/
theorem componentDetClass_injective {X C : Type*} {G : SimpleGraph X} {detClass : X → C} (hiff : ∀
    x y : X, G.Reachable x y ↔ detClass x = detClass y) : Function.Injective (componentDetClass G
    detClass (fun {x y} hadj ↦ (hiff x y).mp hadj.reachable)) := by
  intro c₁ c₂
  induction c₁, c₂ using SimpleGraph.ConnectedComponent.ind₂ with
  | h u v =>
    simp only [componentDetClass_mk, SimpleGraph.ConnectedComponent.eq]
    exact (hiff u v).mpr
/-- Canonical bijection between `G.ConnectedComponent` and `Set.range detClass`. -/
noncomputable def connectedComponentEquivDetRange {X C : Type*} (G : SimpleGraph X) (detClass : X
    → C) (hiff : ∀ x y : X, G.Reachable x y ↔ detClass x = detClass y) : G.ConnectedComponent ≃
    Set.range detClass :=
  Equiv.ofBijective
    (fun c ↦ ⟨componentDetClass G detClass (fun {x y} h ↦ (hiff x y).mp h.reachable) c,
      SimpleGraph.ConnectedComponent.ind (fun x ↦ ⟨x, rfl⟩) c⟩)
    ⟨fun _ _ hc ↦ componentDetClass_injective hiff (congrArg Subtype.val hc),
      fun ⟨_, ⟨x, rfl⟩⟩ ↦ ⟨G.connectedComponentMk x, rfl⟩⟩
/-- Component count `Nat.card G.ConnectedComponent = Nat.card (Set.range detClass)`. -/
theorem natCard_connectedComponent_eq_detRange {X C : Type*} (G : SimpleGraph X) (detClass : X →
    C) (hiff : ∀ x y : X, G.Reachable x y ↔ detClass x = detClass y) : Nat.card
    G.ConnectedComponent = Nat.card (Set.range detClass) :=
  Nat.card_congr (connectedComponentEquivDetRange G detClass hiff)
/-- Single-class determinant corollary: global connectivity when `[Subsingleton C]`. -/
theorem connected_of_subsingleton_detClass {Γ : Type*} [Group Γ] {X C : Type*} [Nonempty X]
    [Subsingleton C] [MulAction Γ X] {S : Set Γ} {detClass : X → C} (hpres : ∀ g ∈ S, ∀ x : X,
    detClass (g • x) = detClass x) (htrans : ∀ x y : X, detClass x = detClass y → ∃ g ∈
    Subgroup.closure S, g • x = y) : (orbitNeighborGraph Γ X S).Connected :=
  ⟨fun u v ↦
    (reachable_orbitNeighborGraph_iff_detClass_eq hpres htrans u v).mpr (Subsingleton.elim _ _)⟩

/-! ### 3. Brandt-Hecke Adjacency Matrices, Detailed Balance, and Stationary Mass Theory -/
/-- Simple graph on `ι` induced by positive off-diagonal support of a Brandt matrix `B`. -/
def brandtSimpleGraph {ι : Type*} (B : Matrix ι ι ℕ) : SimpleGraph ι :=
  neighborSimpleGraph (fun i j ↦ 0 < B i j)

section BrandtTheory

variable {ι : Type*} [Fintype ι]

/-- Brandt neighbor matrix predicate: positive weights, row sums `d`, and reciprocity. -/
def IsBrandtMatrix (w : ι → ℕ) (d : ℕ) (B : Matrix ι ι ℕ) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ i, ∑ j, B i j = d) ∧ (∀ i j, w j * B i j = w i * B j i)
/-- Explicit unfolding of `IsBrandtMatrix`. -/
theorem isBrandtMatrix_def (w : ι → ℕ) (d : ℕ) (B : Matrix ι ι ℕ) : IsBrandtMatrix w d B ↔ (∀ i, 0
    < w i) ∧ (∀ i, ∑ j, B i j = d) ∧ (∀ i j, w j * B i j = w i * B j i) := Iff.rfl
/-- Symmetric positivity `0 < B i j ↔ 0 < B j i` deduced from Brandt reciprocity. -/
theorem pos_iff_pos_of_isBrandtMatrix {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB : IsBrandtMatrix
    w d B) (i j : ι) : 0 < B i j ↔ 0 < B j i := by
  have hrec := hB.2.2 i j
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hm : 0 < w j * B i j := Nat.mul_pos (hB.1 j) hp
    rw [hrec] at hm
    exact Nat.pos_of_mul_pos_left hm
  · have hm : 0 < w i * B j i := Nat.mul_pos (hB.1 i) hp
    rw [← hrec] at hm
    exact Nat.pos_of_mul_pos_left hm
/-- Adjacency in `brandtSimpleGraph B` holds iff $i \ne j$ and $0 < B_{i,j}$. -/
theorem brandtSimpleGraph_adj_iff_of_isBrandtMatrix {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (i j : ι) : (brandtSimpleGraph B).Adj i j ↔ i ≠ j ∧ 0 < B i j := by
  rw [brandtSimpleGraph, neighborSimpleGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, fun ⟨hne, hij⟩ ↦ ⟨hne, Or.inl hij⟩⟩
  rintro ⟨hne, hij | hji⟩
  · exact ⟨hne, hij⟩
  · exact ⟨hne, (pos_iff_pos_of_isBrandtMatrix hB i j).mpr hji⟩
/-- Any Hecke power $B^k$ ($k \in \mathbb{N}$) of a Brandt matrix of degree $d$ has degree $d^k$. -/
theorem isBrandtMatrix_pow [DecidableEq ι] {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (k : ℕ) : IsBrandtMatrix w (d ^ k) (B ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨hB.1, fun i ↦ by simp [Matrix.one_apply], fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      rfl
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine ⟨hB.1, fun i ↦ ?_, fun u v ↦ ?_⟩
    · calc ∑ j, (B ^ m * B) i j = ∑ r, ∑ j, (B ^ m) i r * B r j := by
            simp_rw [Matrix.mul_apply]
            exact Finset.sum_comm
        _ = ∑ r, (B ^ m) i r * d := by simp_rw [← Finset.mul_sum, hB.2.1]
        _ = d ^ m * d := by rw [← Finset.sum_mul, ih.2.1 i]
    · have hQ : ((w v * (B ^ m * B) u v : ℕ) : ℚ) = ((w u * (B * B ^ m) v u : ℕ) : ℚ) := by
        have hw_ne : ∀ r : ι, (w r : ℚ) ≠ 0 := fun r ↦ by exact_mod_cast (hB.1 r).ne'
        push_cast
        simp only [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ mul_left_cancel₀ (hw_ne r) ?_
        have hr1 : (w r : ℚ) * ((B ^ m) u r : ℚ) = (w u : ℚ) * ((B ^ m) r u : ℚ) := by
          exact_mod_cast ih.2.2 u r
        have hr2 : (w v : ℚ) * (B r v : ℚ) = (w r : ℚ) * (B v r : ℚ) := by
          exact_mod_cast hB.2.2 r v
        linear_combination (B r v : ℚ) * (w v : ℚ) * hr1 + ((B ^ m) r u : ℚ) * (w u : ℚ) * hr2
      have heq_nat : w v * (B ^ m * B) u v = w u * (B * B ^ m) v u := by exact_mod_cast hQ
      rw [heq_nat, Commute.pow_self B m]
/-- Rational mass $M(\mathrm{gen}(L)) = \sum_i |\mathrm{Aut}(L_i)|^{-1}$ of a finite genus. -/
def genusMass (w : ι → ℕ) : ℚ := ∑ i, (w i : ℚ)⁻¹
/-- Inverse-automorphism stationary distribution $\pi_i = w_i^{-1} / M(\mathrm{gen}(L))$. -/
def massStationaryDist (w : ι → ℕ) (i : ι) : ℚ := (w i : ℚ)⁻¹ / genusMass w
/-- Normalized rational Markov transition matrix $P_{i,j} = B_{i,j} / d$ of the Brandt walk. -/
def brandtMarkovMatrix {ι : Type*} (d : ℕ) (B : Matrix ι ι ℕ) : Matrix ι ι ℚ :=
  fun i j ↦ (B i j : ℚ) / (d : ℚ)
/-- Entrywise evaluation of `brandtMarkovMatrix`. -/
@[scoped simp] theorem brandtMarkovMatrix_apply {ι : Type*} (d : ℕ) (B : Matrix ι ι ℕ) (i j : ι) :
    brandtMarkovMatrix d B i j = (B i j : ℚ) / (d : ℚ) := rfl
/-- Strict positivity `0 < genusMass w` on any nonempty genus with positive weights. -/
theorem genusMass_pos [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) : 0 < genusMass w := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨i₀, Finset.mem_univ i₀, inv_pos.mpr (by exact_mod_cast hw i₀)⟩
/-- Strict positivity `0 < massStationaryDist w i` at every class $i$ of a nonempty genus. -/
theorem massStationaryDist_pos [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) (i : ι) : 0 <
    massStationaryDist w i :=
  div_pos (inv_pos.mpr (by exact_mod_cast hw i)) (genusMass_pos hw)
/-- Probability normalization $\sum_i \pi_i = 1$ of `massStationaryDist w`. -/
theorem sum_massStationaryDist_eq_one [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) : ∑ i,
    massStationaryDist w i = 1 := by
  simp only [massStationaryDist, ← Finset.sum_div]
  exact div_self (genusMass_pos hw).ne'
/-- Row stochasticity $\sum_j P_{i,j} = 1$ of `brandtMarkovMatrix d B` when $0 < d$. -/
theorem sum_brandtMarkovMatrix_row {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hd : 0 < d) (hB :
    IsBrandtMatrix w d B) (i : ι) : ∑ j, brandtMarkovMatrix d B i j = 1 := by
  have hsum : ∑ j, (B i j : ℚ) = (d : ℚ) := by exact_mod_cast hB.2.1 i
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (∑ j, brandtMarkovMatrix d B i j) = (∑ j, (B i j : ℚ)) / (d : ℚ) by
    rw [Finset.sum_div]
    rfl, hsum, div_self hdQ]
/-- Rational divided reciprocity $B_{i,j} / w_i = B_{j,i} / w_j$ under `IsBrandtMatrix w d B`. -/
theorem div_weight_reciprocity_rat {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB : IsBrandtMatrix w d
    B) (i j : ι) : (B i j : ℚ) / (w i : ℚ) = (B j i : ℚ) / (w j : ℚ) := by
  have hwi : (w i : ℚ) ≠ 0 := by exact_mod_cast (hB.1 i).ne'
  have hwj : (w j : ℚ) ≠ 0 := by exact_mod_cast (hB.1 j).ne'
  have hrec : (w j : ℚ) * (B i j : ℚ) = (w i : ℚ) * (B j i : ℚ) := by exact_mod_cast hB.2.2 i j
  rw [div_eq_div_iff hwi hwj]
  linarith
/-- Unnormalized Brandt mass-stationarity identity $\sum_i B_{i,j} / w_i = d / w_j$. -/
theorem sum_div_weight_eq {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB : IsBrandtMatrix w d B) (j :
    ι) : ∑ i, (B i j : ℚ) / (w i : ℚ) = (d : ℚ) / (w j : ℚ) := by
  have hrow : ∑ i, (B j i : ℚ) = (d : ℚ) := by exact_mod_cast hB.2.1 j
  calc ∑ i, (B i j : ℚ) / (w i : ℚ) = ∑ i, (B j i : ℚ) / (w j : ℚ) :=
        Finset.sum_congr rfl fun i _ ↦ div_weight_reciprocity_rat hB i j
    _ = (∑ i, (B j i : ℚ)) / (w j : ℚ) := (Finset.sum_div _ _ _).symm
    _ = (d : ℚ) / (w j : ℚ) := by rw [hrow]
/-- Exact detailed balance $\pi_i P_{i,j} = \pi_j P_{j,i}$ of the Brandt Markov walk. -/
theorem massStationaryDist_detailed_balance [Nonempty ι] {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ}
    (hd : 0 < d) (hB : IsBrandtMatrix w d B) (i j : ι) : massStationaryDist w i *
    brandtMarkovMatrix d B i j = massStationaryDist w j * brandtMarkovMatrix d B j i := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hM_ne : genusMass w ≠ 0 := (genusMass_pos hB.1).ne'
  have hwi : (w i : ℚ) ≠ 0 := by exact_mod_cast (hB.1 i).ne'
  have hwj : (w j : ℚ) ≠ 0 := by exact_mod_cast (hB.1 j).ne'
  have hrec : (w j : ℚ) * (B i j : ℚ) = (w i : ℚ) * (B j i : ℚ) := by exact_mod_cast hB.2.2 i j
  simp only [massStationaryDist, brandtMarkovMatrix_apply]
  field_simp [hM_ne, hd_ne, hwi, hwj]
  linarith
/-- Exact Brandt-Hecke stationarity theorem: $\sum_i \pi_i P_{i,j} = \pi_j$. -/
theorem sum_massStationaryDist_mul_brandtMarkovMatrix [Nonempty ι] {w : ι → ℕ} {d : ℕ} {B : Matrix
    ι ι ℕ} (hd : 0 < d) (hB : IsBrandtMatrix w d B) (j : ι) : ∑ i, massStationaryDist w i *
    brandtMarkovMatrix d B i j = massStationaryDist w j := by
  calc ∑ i, massStationaryDist w i * brandtMarkovMatrix d B i j =
        ∑ i, massStationaryDist w j * brandtMarkovMatrix d B j i :=
      Finset.sum_congr rfl fun i _ ↦ massStationaryDist_detailed_balance hd hB i j
    _ = massStationaryDist w j * ∑ i, brandtMarkovMatrix d B j i := (Finset.mul_sum _ _ _).symm
    _ = massStationaryDist w j := by rw [sum_brandtMarkovMatrix_row hd hB j, mul_one]
/-- Real linear operator `(B *ᵥ f) i = ∑ j, B i j * f j` induced by a Brandt matrix `B`. -/
def brandtRealOp (B : Matrix ι ι ℕ) (f : ι → ℝ) : ι → ℝ := (B.map (Nat.cast : ℕ → ℝ)).mulVec f
/-- Pointwise evaluation of `brandtRealOp`. -/
theorem brandtRealOp_apply (B : Matrix ι ι ℕ) (f : ι → ℝ) (i : ι) : brandtRealOp B f i = ∑ j, (B i
    j : ℝ) * f j := by simp [brandtRealOp, Matrix.mulVec, dotProduct]
/-- Mass-weighted inner product $\langle f, g \rangle_w = \sum_i w_i^{-1} f(i) g(i)$. -/
noncomputable def massInnerProd (w : ι → ℕ) (f g : ι → ℝ) : ℝ := ∑ i, (1 / (w i : ℝ)) * f i * g i
/-- Vanishing of `massInnerProd w f 0`. -/
@[scoped simp] theorem massInnerProd_zero_right (w : ι → ℕ) (f : ι → ℝ) : massInnerProd w f 0 = 0
    := by simp [massInnerProd]
/-- Strict positivity $0 < \langle f, f \rangle_w$ for every nonzero $f \ne 0$ when $w_i > 0$. -/
theorem massInnerProd_self_pos_of_ne_zero {w : ι → ℕ} (hw : ∀ i, 0 < w i) {f : ι → ℝ} (hf : f ≠ 0)
    : 0 < massInnerProd w f f := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ 1 / (w i : ℝ) * f i * f i := fun i _ ↦ by
    have hwi : (0 : ℝ) ≤ 1 / (w i : ℝ) := by positivity
    nlinarith [mul_self_nonneg (f i)]
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun heq ↦ hf (funext fun i ↦ ?_)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq.symm i (Finset.mem_univ i)
  have hwi : (0 : ℝ) < 1 / (w i : ℝ) := one_div_pos.mpr (by exact_mod_cast hw i)
  rcases mul_eq_zero.mp (show 1 / (w i : ℝ) * (f i * f i) = 0 by linarith) with hbad | hf0
  · linarith
  · exact mul_self_eq_zero.mp hf0
private theorem div_weight_reciprocity_real {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (i j : ι) : (B i j : ℝ) / (w i : ℝ) = (B j i : ℝ) / (w j : ℝ) := by
  have hwi : (w i : ℝ) ≠ 0 := by exact_mod_cast (hB.1 i).ne'
  have hwj : (w j : ℝ) ≠ 0 := by exact_mod_cast (hB.1 j).ne'
  have hrec : (w j : ℝ) * (B i j : ℝ) = (w i : ℝ) * (B j i : ℝ) := by exact_mod_cast hB.2.2 i j
  rw [div_eq_div_iff hwi hwj]
  linarith
/-- Self-adjointness $\langle B f, g \rangle_w = \langle f, B g \rangle_w$ of `brandtRealOp B`. -/
theorem massInnerProd_brandtRealOp_selfAdjoint {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (f g : ι → ℝ) : massInnerProd w (brandtRealOp B f) g = massInnerProd w f
    (brandtRealOp B g) := by
  simp only [massInnerProd, brandtRealOp_apply]
  have hl : (∑ i, 1 / (w i : ℝ) * (∑ j, (B i j : ℝ) * f j) * g i) =
      ∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * f j * g i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr : (∑ j, 1 / (w j : ℝ) * f j * ∑ i, (B j i : ℝ) * g i) =
      ∑ j, ∑ i, ((B j i : ℝ) / (w j : ℝ)) * f j * g i :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hl, hr, ← Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [div_weight_reciprocity_real hB i j]
/-- Brandt Dirichlet energy $\frac{1}{2} \sum_{i,j} \frac{B_{i,j}}{w_i} (f(i) - f(j))^2$. -/
noncomputable def brandtDirichletEnergy (w : ι → ℕ) (B : Matrix ι ι ℕ) (f : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (f i - f j) ^ 2
/-- Vanishing of `brandtDirichletEnergy` at $0$. -/
@[scoped simp] theorem brandtDirichletEnergy_zero (w : ι → ℕ) (B : Matrix ι ι ℕ) :
    brandtDirichletEnergy w B 0 = 0 := by simp [brandtDirichletEnergy]
/-- Nonnegativity $0 \le \mathcal{E}_{w,B}(f)$ of `brandtDirichletEnergy`. -/
theorem brandtDirichletEnergy_nonneg (w : ι → ℕ) (B : Matrix ι ι ℕ) (f : ι → ℝ) : 0 ≤
    brandtDirichletEnergy w B f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
private theorem sum_brandt_signed_quadratic {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (s : ℝ) (hs : s ^ 2 = 1) (f : ι → ℝ) : (1 / 2 : ℝ) * ∑ i, ∑ j, ((B i j :
    ℝ) / (w i : ℝ)) * (f i + s * f j) ^ 2 = massInnerProd w f ((d : ℝ) • f + s • brandtRealOp B f)
    := by
  have h1 : (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * f i ^ 2) =
      ∑ i, 1 / (w i : ℝ) * f i * ((d : ℝ) * f i) := Finset.sum_congr rfl fun i _ ↦ by
    have hrow : ∑ j, (B i j : ℝ) = (d : ℝ) := by exact_mod_cast hB.2.1 i
    rw [show (∑ j, ((B i j : ℝ) / (w i : ℝ)) * f i ^ 2) =
      (∑ j, (B i j : ℝ)) * (f i ^ 2 / (w i : ℝ)) by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, hrow]
    ring
  have h2 : (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (s ^ 2 * f j ^ 2)) =
      ∑ i, 1 / (w i : ℝ) * f i * ((d : ℝ) * f i) := by
    simp only [hs, one_mul]
    rw [show (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * f j ^ 2) =
      ∑ i, ∑ j, ((B j i : ℝ) / (w j : ℝ)) * f j ^ 2 from Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [div_weight_reciprocity_real hB i j], Finset.sum_comm]
    exact h1
  have hcross : (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (s * f i * f j)) =
      ∑ i, 1 / (w i : ℝ) * f i * (s * brandtRealOp B f i) := Finset.sum_congr rfl fun i _ ↦ by
    rw [brandtRealOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (f i + s * f j) ^ 2) =
      (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * f i ^ 2) +
        2 * (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (s * f i * f j)) +
        (∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (s ^ 2 * f j ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, h1, h2, hcross, massInnerProd,
    show (1 / 2 : ℝ) * ((∑ i, 1 / (w i : ℝ) * f i * ((d : ℝ) * f i)) +
      2 * (∑ i, 1 / (w i : ℝ) * f i * (s * brandtRealOp B f i)) +
      (∑ i, 1 / (w i : ℝ) * f i * ((d : ℝ) * f i))) =
      (∑ i, 1 / (w i : ℝ) * f i * ((d : ℝ) * f i)) +
      (∑ i, 1 / (w i : ℝ) * f i * (s * brandtRealOp B f i)) by ring, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
/-- Exact Green-Dirichlet identity $\langle f, (d I - B) f \rangle_w = \mathcal{E}_{w,B}(f)$. -/
theorem massInnerProd_sub_brandtRealOp_eq_dirichlet {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (f : ι → ℝ) : massInnerProd w f ((d : ℝ) • f - brandtRealOp B f) =
    brandtDirichletEnergy w B f := by
  have h := sum_brandt_signed_quadratic hB (-1) (by norm_num) f
  have hsub : (d : ℝ) • f + (-1 : ℝ) • brandtRealOp B f = (d : ℝ) • f - brandtRealOp B f := by
    ext i
    simp [sub_eq_add_neg]
  rw [← hsub, ← h, brandtDirichletEnergy]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Bipartite Green identity $\langle f, (d I + B) f \rangle_w = \frac{1}{2} \sum_{i,j} (B_{i,j} /
w_i) (f(i) + f(j))^2$. -/
theorem massInnerProd_add_brandtRealOp_eq_antiDirichlet {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB
    : IsBrandtMatrix w d B) (f : ι → ℝ) : massInnerProd w f ((d : ℝ) • f + brandtRealOp B f) = (1
    / 2 : ℝ) * ∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (f i + f j) ^ 2 := by
  simpa using (sum_brandt_signed_quadratic hB 1 (by norm_num) f).symm
private theorem massInnerProd_smul_right (w : ι → ℕ) (c : ℝ) (f : ι → ℝ) : massInnerProd w f (c •
    f) = c * massInnerProd w f f := by
  simp only [massInnerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Upper spectral bound: every real eigenvalue $\mu$ of `brandtRealOp B` satisfies $\mu \le d$. -/
theorem eigenvalue_le_degree {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB : IsBrandtMatrix w d B) {μ
    : ℝ} {f : ι → ℝ} (hf : f ≠ 0) (heig : brandtRealOp B f = μ • f) : μ ≤ (d : ℝ) := by
  have h0 := brandtDirichletEnergy_nonneg w B f
  rw [← massInnerProd_sub_brandtRealOp_eq_dirichlet hB f, heig, ← sub_smul,
    massInnerProd_smul_right] at h0
  nlinarith [massInnerProd_self_pos_of_ne_zero hB.1 hf]
/-- Lower spectral bound: every real eigenvalue $\mu$ of `brandtRealOp B` satisfies $-d \le \mu$. -/
theorem neg_degree_le_eigenvalue {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB : IsBrandtMatrix w d
    B) {μ : ℝ} {f : ι → ℝ} (hf : f ≠ 0) (heig : brandtRealOp B f = μ • f) : -(d : ℝ) ≤ μ := by
  have h0 : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, ((B i j : ℝ) / (w i : ℝ)) * (f i + f j) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [← massInnerProd_add_brandtRealOp_eq_antiDirichlet hB f, heig, ← add_smul,
    massInnerProd_smul_right] at h0
  nlinarith [massInnerProd_self_pos_of_ne_zero hB.1 hf]
/-- Two-sided Brandt-Hecke spectral bound $|\mu| \le d$ for every real eigenvalue $\mu$ of `B`. -/
theorem abs_eigenvalue_le_degree {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB : IsBrandtMatrix w d
    B) {μ : ℝ} {f : ι → ℝ} (hf : f ≠ 0) (heig : brandtRealOp B f = μ • f) : |μ| ≤ (d : ℝ) :=
  abs_le.mpr ⟨neg_degree_le_eigenvalue hB hf heig, eigenvalue_le_degree hB hf heig⟩
/-- Exact Dirichlet kernel criterion: `brandtDirichletEnergy w B f = 0` iff `f` is constant across
every positive entry `0 < B i j`. -/
theorem brandtDirichletEnergy_eq_zero_iff {w : ι → ℕ} (hw : ∀ i, 0 < w i) (B : Matrix ι ι ℕ) (f :
    ι → ℝ) : brandtDirichletEnergy w B f = 0 ↔ ∀ i j, 0 < B i j → f i = f j := by
  rw [brandtDirichletEnergy, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine ⟨fun hall i j hBij ↦ ?_, fun hconst i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hi := hall i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hi
    have hij := hi j (Finset.mem_univ j)
    have hcoeff : (0 : ℝ) < (B i j : ℝ) / (w i : ℝ) :=
      div_pos (by exact_mod_cast hBij) (by exact_mod_cast hw i)
    rcases mul_eq_zero.mp hij with hbad | hsq
    · linarith
    · linarith [sq_eq_zero_iff.mp hsq]
  · by_cases hpos : 0 < B i j
    · rw [hconst i j hpos]
      ring
    · simp [Nat.eq_zero_of_not_pos hpos]
/-- Zero-energy functions are constant on every connected component of `brandtSimpleGraph B`. -/
theorem eq_of_reachable_of_dirichletEnergy_zero {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) {f : ι → ℝ} (henergy : brandtDirichletEnergy w B f = 0) {i j : ι}
    (hreach : (brandtSimpleGraph B).Reachable i j) : f i = f j :=
  detClass_eq_of_reachable
    (fun {u v} hadj ↦ ((brandtDirichletEnergy_eq_zero_iff hB.1 B f).mp henergy) u v
      ((brandtSimpleGraph_adj_iff_of_isBrandtMatrix hB u v).mp hadj).2)
    hreach
/-- On a connected Brandt neighbor graph, `brandtRealOp B f = d • f` iff `f` is constant. -/
theorem brandtRealOp_eq_smul_iff_const_of_connected {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ} (hB :
    IsBrandtMatrix w d B) (hconn : (brandtSimpleGraph B).Connected) (f : ι → ℝ) : brandtRealOp B f
    = (d : ℝ) • f ↔ ∀ i j, f i = f j := by
  refine ⟨fun heig i j ↦ ?_, fun hconst ↦ funext fun i ↦ ?_⟩
  · have henergy : brandtDirichletEnergy w B f = 0 := by
      rw [← massInnerProd_sub_brandtRealOp_eq_dirichlet hB f, heig, sub_self,
        massInnerProd_zero_right]
    exact eq_of_reachable_of_dirichletEnergy_zero hB henergy (hconn.preconnected i j)
  · rw [brandtRealOp_apply, Pi.smul_apply, smul_eq_mul]
    have hrow : ∑ j, (B i j : ℝ) = (d : ℝ) := by exact_mod_cast hB.2.1 i
    rw [show (∑ j, (B i j : ℝ) * f j) = (∑ j, (B i j : ℝ)) * f i by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hconst j i], hrow]
/-- Uniqueness of the stationary probability distribution on a connected Brandt neighbor graph. -/
theorem eq_massStationaryDist_of_stationary_of_connected {w : ι → ℕ} {d : ℕ} {B : Matrix ι ι ℕ}
    (hd : 0 < d) (hB : IsBrandtMatrix w d B) (hconn : (brandtSimpleGraph B).Connected) {π : ι → ℚ}
    (hsum : ∑ i, π i = 1) (hstat : ∀ j, ∑ i, π i * brandtMarkovMatrix d B i j = π j) :
    π = massStationaryDist w := by
  have hne : Nonempty ι := hconn.nonempty
  let g : ι → ℝ := fun i ↦ (π i : ℝ) * (w i : ℝ)
  have hg_eig : brandtRealOp B g = (d : ℝ) • g := funext fun j ↦ by
    rw [brandtRealOp_apply, Pi.smul_apply, smul_eq_mul]
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hj2 : (∑ i, π i * (B i j : ℚ)) / (d : ℚ) = π j := by
      rw [Finset.sum_div]
      convert hstat j using 2
      simp [brandtMarkovMatrix_apply, mul_div_assoc]
    have hstatQ : ∑ i, π i * (B i j : ℚ) = (d : ℚ) * π j := by linarith [(div_eq_iff hdQ).mp hj2]
    have hstatR : ∑ i, (π i : ℝ) * (B i j : ℝ) = (d : ℝ) * (π j : ℝ) := by exact_mod_cast hstatQ
    calc (∑ i, (B j i : ℝ) * g i) = ∑ i, (w j : ℝ) * ((π i : ℝ) * (B i j : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hrec : (w i : ℝ) * (B j i : ℝ) = (w j : ℝ) * (B i j : ℝ) := by
              exact_mod_cast hB.2.2 j i
            dsimp [g]
            linear_combination (π i : ℝ) * hrec
      _ = (w j : ℝ) * ∑ i, (π i : ℝ) * (B i j : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (d : ℝ) * g j := by
        rw [hstatR]
        dsimp [g]
        ring
  have hg_const := (brandtRealOp_eq_smul_iff_const_of_connected hB hconn g).mp hg_eig
  have hQ_const : ∀ i j, π i * (w i : ℚ) = π j * (w j : ℚ) := fun i j ↦ by
    exact_mod_cast (show (π i : ℝ) * (w i : ℝ) = (π j : ℝ) * (w j : ℝ) from hg_const i j)
  funext j
  have h1 : 1 = (π j * (w j : ℚ)) * genusMass w := by
    rw [← hsum, genusMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : (w i : ℚ) ≠ 0 := by exact_mod_cast (hB.1 i).ne'
    rw [← hQ_const i j]
    field_simp [hwi]
  have hM_ne : genusMass w ≠ 0 := (genusMass_pos hB.1).ne'
  have hwj_ne : (w j : ℚ) ≠ 0 := by exact_mod_cast (hB.1 j).ne'
  rw [massStationaryDist]
  field_simp [hM_ne, hwj_ne]
  linarith
/-- Finite set of genus classes lying in a given determinant fiber `detClass i = c`. -/
def fiberFinset {C : Type*} [DecidableEq C] (detClass : ι → C) (c : C) : Finset ι :=
  Finset.univ.filter (fun i ↦ detClass i = c)
/-- Partial mass $M_c = \sum_{\mathrm{detClass}(i) = c} w_i^{-1}$ of determinant fiber $c$. -/
def fiberGenusMass {C : Type*} [DecidableEq C] (w : ι → ℕ) (detClass : ι → C) (c : C) : ℚ :=
  ∑ i ∈ fiberFinset detClass c, (w i : ℚ)⁻¹
/-- Fiber-restricted inverse-automorphism probability distribution supported on `detClass i = c`. -/
def fiberStationaryDist {C : Type*} [DecidableEq C] (w : ι → ℕ) (detClass : ι → C) (c : C) (i : ι)
    : ℚ := if detClass i = c then (w i : ℚ)⁻¹ / fiberGenusMass w detClass c else 0
private theorem fiberGenusMass_pos {C : Type*} [DecidableEq C] {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {detClass : ι → C} {c : C} (hc : ∃ i₀ : ι, detClass i₀ = c) : 0 < fiberGenusMass w detClass c :=
  let ⟨i₀, hi₀⟩ := hc
  Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩, inv_pos.mpr (by exact_mod_cast hw i₀)⟩
/-- Normalization $\sum_i \pi^{(c)}_i = 1$ of `fiberStationaryDist` on any nonempty fiber $c$. -/
theorem sum_fiberStationaryDist_eq_one {C : Type*} [DecidableEq C] {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {detClass : ι → C} {c : C} (hc : ∃ i₀ : ι, detClass i₀ = c) :
    ∑ i, fiberStationaryDist w detClass c i = 1 := by
  have hsum : (∑ i, fiberStationaryDist w detClass c i) =
      ∑ i ∈ fiberFinset detClass c, (w i : ℚ)⁻¹ / fiberGenusMass w detClass c := by
    simp [fiberStationaryDist, fiberFinset, Finset.sum_filter]
  rw [hsum, ← Finset.sum_div, ← fiberGenusMass]
  exact div_self (fiberGenusMass_pos hw hc).ne'
/-- Additive decomposition of total `genusMass` over the image of `detClass`. -/
theorem sum_fiberGenusMass_eq_genusMass {C : Type*} [DecidableEq C] (w : ι → ℕ) (detClass : ι → C)
    : ∑ c ∈ Finset.univ.image detClass, fiberGenusMass w detClass c = genusMass w :=
  Finset.sum_fiberwise_of_maps_to
    (fun i _ ↦ Finset.mem_image_of_mem detClass (Finset.mem_univ i)) (fun i ↦ (w i : ℚ)⁻¹)
/-- Fiberwise Brandt stationarity on each nonempty determinant fiber $c$. -/
theorem sum_fiberStationaryDist_mul_brandtMarkovMatrix {C : Type*} [DecidableEq C] {w : ι → ℕ} {d
    : ℕ} {B : Matrix ι ι ℕ} {detClass : ι → C} {c : C} (hd : 0 < d) (hB : IsBrandtMatrix w d B)
    (hinv : ∀ i j, 0 < B i j → detClass i = detClass j) (hc : ∃ i₀ : ι, detClass i₀ = c) (j : ι) :
    ∑ i, fiberStationaryDist w detClass c i * brandtMarkovMatrix d B i j =
      fiberStationaryDist w detClass c j := by
  by_cases hj : detClass j = c
  · have hM : fiberGenusMass w detClass c ≠ 0 := (fiberGenusMass_pos hB.1 hc).ne'
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hwj : (w j : ℚ) ≠ 0 := by exact_mod_cast (hB.1 j).ne'
    have hfilter : (∑ i, fiberStationaryDist w detClass c i * brandtMarkovMatrix d B i j) =
        ∑ i ∈ fiberFinset detClass c,
          ((w i : ℚ)⁻¹ / fiberGenusMass w detClass c) * ((B i j : ℚ) / (d : ℚ)) := by
      simp [fiberStationaryDist, brandtMarkovMatrix_apply, fiberFinset, Finset.sum_filter]
    have hswap : (∑ i ∈ fiberFinset detClass c,
          ((w i : ℚ)⁻¹ / fiberGenusMass w detClass c) * ((B i j : ℚ) / (d : ℚ))) =
        ((w j : ℚ)⁻¹ / fiberGenusMass w detClass c) *
          ∑ i ∈ fiberFinset detClass c, ((B j i : ℚ) / (d : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : (w i : ℚ) ≠ 0 := by exact_mod_cast (hB.1 i).ne'
      have hrec : (w j : ℚ) * (B i j : ℚ) = (w i : ℚ) * (B j i : ℚ) := by exact_mod_cast hB.2.2 i j
      field_simp [hM, hdQ, hwi, hwj]
      linarith
    have hfull : (∑ i ∈ fiberFinset detClass c, ((B j i : ℚ) / (d : ℚ))) =
        ∑ i, brandtMarkovMatrix d B j i :=
      Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ by
        rw [fiberFinset, Finset.mem_filter] at hnot
        have hzero : B j i = 0 := by
          by_contra hp
          exact hnot ⟨Finset.mem_univ i, (hinv j i (Nat.pos_of_ne_zero hp)).symm.trans hj⟩
        simp [hzero]
    rw [hfilter, hswap, hfull, sum_brandtMarkovMatrix_row hd hB j, mul_one]
    simp [fiberStationaryDist, hj]
  · simp only [fiberStationaryDist, hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : detClass i = c
    · have hzero : B i j = 0 := by
        by_contra hp
        exact hj ((hinv i j (Nat.pos_of_ne_zero hp)).symm.trans hi)
      simp [hi, hzero]
    · simp [hi]

end BrandtTheory

/-! ### 3B. Kneser-Shimura Genus-Neighbor Synthesis over Unitary Ray Classes -/
/-- Identification of `hyperbolicPlaneGram` with `StrongApproximationGenus.hyperbolicSwapGram`. -/
theorem hyperbolicPlaneGram_eq_swapGram {n : ℕ} (K : Type*) [CommRing K] (i j : Fin n) :
    hyperbolicPlaneGram K i j = StrongApproximationGenus.hyperbolicSwapGram n i j :=
  Matrix.ext fun r s ↦ by
    rw [StrongApproximationGenus.hyperbolicSwapGram_apply]
    simp [hyperbolicPlaneGram, Matrix.one_apply]
/-- Unitary isometry and norm-one determinant of `hermitianDiagStep` on `hyperbolicSwapGram`. -/
theorem isUnitaryMatrix_hermitianDiagStep {n : ℕ} {K : Type*} [Field K] {σ : K →+* K}
    (hσ : Function.Involutive σ) {π : K} (hπ : π ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    StrongApproximationGenus.IsUnitaryMatrix σ
        (StrongApproximationGenus.hyperbolicSwapGram n i j) (hermitianDiagStep σ π i j) ∧
      StrongApproximationGenus.normElem σ (hermitianDiagStep σ π i j).det = 1 := by
  have hu : StrongApproximationGenus.IsUnitaryMatrix σ
      (StrongApproximationGenus.hyperbolicSwapGram n i j) (hermitianDiagStep σ π i j) := by
    rw [StrongApproximationGenus.isUnitaryMatrix_def, StrongApproximationGenus.conjTransposeMap_def,
      ← hyperbolicPlaneGram_eq_swapGram]
    exact hermitianDiagStep_preserves_hyperbolicPlaneGram σ hσ hπ hij
  have hdet_ne : (StrongApproximationGenus.hyperbolicSwapGram (E := K) n i j).det ≠ 0 := by
    rw [(StrongApproximationGenus.isHermitianGram_and_det_hyperbolicSwapGram σ hij).2.2]
    exact neg_ne_zero.mpr one_ne_zero
  exact ⟨hu, StrongApproximationGenus.normElem_det_eq_one_of_det_ne_zero hdet_ne hu⟩
/-- Kneser-Shimura connected-component bijection onto `UnitaryRayClass` on `GenusClass Γ K`. -/
noncomputable def genusOrbitComponentEquivRayClass {G_A A_norm1 H : Type*} [Group G_A]
    [CommGroup A_norm1] [Group H] {detHom : G_A →* A_norm1} (hsurj : Function.Surjective detHom)
    (Γ K : Subgroup G_A) [MulAction H (StrongApproximationGenus.GenusClass Γ K)] (S : Set H)
    (hpres : ∀ g ∈ S, ∀ c : StrongApproximationGenus.GenusClass Γ K,
      StrongApproximationGenus.genusDetMap detHom Γ K (g • c) =
        StrongApproximationGenus.genusDetMap detHom Γ K c)
    (htrans : ∀ c₁ c₂ : StrongApproximationGenus.GenusClass Γ K,
      StrongApproximationGenus.genusDetMap detHom Γ K c₁ =
        StrongApproximationGenus.genusDetMap detHom Γ K c₂ →
        ∃ g ∈ Subgroup.closure S, g • c₁ = c₂) :
    (orbitNeighborGraph H (StrongApproximationGenus.GenusClass Γ K) S).ConnectedComponent ≃
      StrongApproximationGenus.UnitaryRayClass detHom Γ K :=
  Equiv.ofBijective
    (componentDetClass (orbitNeighborGraph H (StrongApproximationGenus.GenusClass Γ K) S)
      (StrongApproximationGenus.genusDetMap detHom Γ K) (fun {x y} hadj ↦
        (reachable_orbitNeighborGraph_iff_detClass_eq hpres htrans x y).mp hadj.reachable))
    ⟨componentDetClass_injective (reachable_orbitNeighborGraph_iff_detClass_eq hpres htrans),
      fun r ↦ match (StrongApproximationGenus.surjective_genusDetMap hsurj Γ K 1).2 r with
        | ⟨c, hc⟩ => ⟨(orbitNeighborGraph H _ S).connectedComponentMk c, hc⟩⟩
/-- Cardinality of Kneser neighbor components on `GenusClass Γ K` equals `|UnitaryRayClass|`. -/
theorem natCard_genusOrbitComponent_eq_rayClass {G_A A_norm1 H : Type*} [Group G_A]
    [CommGroup A_norm1] [Group H] {detHom : G_A →* A_norm1} (hsurj : Function.Surjective detHom)
    (Γ K : Subgroup G_A) [MulAction H (StrongApproximationGenus.GenusClass Γ K)] (S : Set H)
    (hpres : ∀ g ∈ S, ∀ c : StrongApproximationGenus.GenusClass Γ K,
      StrongApproximationGenus.genusDetMap detHom Γ K (g • c) =
        StrongApproximationGenus.genusDetMap detHom Γ K c)
    (htrans : ∀ c₁ c₂ : StrongApproximationGenus.GenusClass Γ K,
      StrongApproximationGenus.genusDetMap detHom Γ K c₁ =
        StrongApproximationGenus.genusDetMap detHom Γ K c₂ →
        ∃ g ∈ Subgroup.closure S, g • c₁ = c₂) :
    Nat.card (orbitNeighborGraph H (StrongApproximationGenus.GenusClass Γ K) S).ConnectedComponent =
      Nat.card (StrongApproximationGenus.UnitaryRayClass detHom Γ K) :=
  Nat.card_congr (genusOrbitComponentEquivRayClass hsurj Γ K S hpres htrans)

/-! ### 4. Closed Higher-Rank Ground Realizations and Boundary Counterexamples -/
/-- Closed dyadic rank-$2$ coordinate sublattice $\{v \in \mathbb{Z}^2 \mid 2 \mid v_0\}$. -/
def dyadicLatticeLeft : Submodule ℤ (Fin 2 → ℤ) := coordSublattice ℤ (2 : ℤ) 0
/-- Closed dyadic rank-$2$ coordinate sublattice $\{v \in \mathbb{Z}^2 \mid 2 \mid v_1\}$. -/
def dyadicLatticeRight : Submodule ℤ (Fin 2 → ℤ) := coordSublattice ℤ (2 : ℤ) 1
/-- Closed $0$-binder index-$2$ Kneser neighbor realization in $\mathbb{Z}^2$. -/
theorem isIndexNeighbor_dyadicLatticePair : IsIndexNeighbor ℤ 2 dyadicLatticeLeft
    dyadicLatticeRight :=
  isIndexNeighbor_intCoordSublattice (by omega) 0 1 (by decide)
/-- Closed triadic rank-$3$ coordinate sublattice $\{v \in \mathbb{Z}^3 \mid 3 \mid v_0\}$. -/
def triadicRank3LatticeLeft : Submodule ℤ (Fin 3 → ℤ) := coordSublattice ℤ (3 : ℤ) 0
/-- Closed triadic rank-$3$ coordinate sublattice $\{v \in \mathbb{Z}^3 \mid 3 \mid v_2\}$. -/
def triadicRank3LatticeRight : Submodule ℤ (Fin 3 → ℤ) := coordSublattice ℤ (3 : ℤ) 2
/-- Closed $0$-binder index-$3$ Kneser neighbor realization in $\mathbb{Z}^3$. -/
theorem isIndexNeighbor_triadicRank3LatticePair :
    IsIndexNeighbor ℤ 3 triadicRank3LatticeLeft triadicRank3LatticeRight :=
  isIndexNeighbor_intCoordSublattice (by omega) 0 2 (by decide)
/-- Automorphism group orders $w = (16, 8)$ for the asymmetric two-class rank-$2$ Brandt matrix. -/
def asymmetricRank2Weights : Fin 2 → ℕ := ![16, 8]
/-- Closed $2 \times 2$ asymmetric Brandt matrix of degree $d = 2$ for $w = (16, 8)$. -/
def asymmetricRank2Brandt : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![0, 2], ![1, 1]]
/-- Verification that `asymmetricRank2Brandt` satisfies `IsBrandtMatrix` with $d = 2$. -/
theorem isBrandtMatrix_asymmetricRank2Brandt : IsBrandtMatrix asymmetricRank2Weights 2
    asymmetricRank2Brandt := by
  rw [isBrandtMatrix_def]
  decide
/-- Genuine multiplicity asymmetry $B_{0,1} = 2 \ne 1 = B_{1,0}$ of `asymmetricRank2Brandt`. -/
theorem asymmetricRank2Brandt_entry_ne : asymmetricRank2Brandt 0 1 ≠ asymmetricRank2Brandt 1 0 :=
    by decide
/-- Global connectivity of `brandtSimpleGraph asymmetricRank2Brandt`. -/
theorem connected_brandtSimpleGraph_asymmetricRank2Brandt : (brandtSimpleGraph
    asymmetricRank2Brandt).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
/-- Exact genus mass $M = \frac{3}{16}$ and stationary law $(\frac{1}{3}, \frac{2}{3})$ of
`asymmetricRank2Weights`. -/
theorem massStationaryDist_asymmetricRank2Weights : genusMass asymmetricRank2Weights = 3 / 16 ∧
    massStationaryDist asymmetricRank2Weights 0 = 1 / 3 ∧ massStationaryDist
    asymmetricRank2Weights 1 = 2 / 3 := by
  simp [massStationaryDist, genusMass, Fin.sum_univ_two, asymmetricRank2Weights]
  norm_num
/-- Automorphism group orders $w = (24, 8, 12)$ for the three-class rank-$3$ Brandt matrix. -/
def asymmetricRank3Weights : Fin 3 → ℕ := ![24, 8, 12]
/-- Closed $3 \times 3$ Brandt neighbor matrix of true rank-$3$ inert degree $I_3(2) = 9$. -/
def asymmetricRank3ThreeClassBrandt : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![2, 3, 4], ![1, 6, 2], ![2, 3, 4]]
/-- Verification that `asymmetricRank3ThreeClassBrandt` has Brandt degree $I_3(2) = 9$. -/
theorem isBrandtMatrix_asymmetricRank3ThreeClassBrandt : IsBrandtMatrix asymmetricRank3Weights
    (inertNeighborDegree 3 2) asymmetricRank3ThreeClassBrandt := by
  have hd : inertNeighborDegree 3 2 = 9 := by
    rw [inertNeighborDegree_three (by omega)]
    norm_num
  rw [hd, isBrandtMatrix_def]
  decide
/-- Global connectivity of `brandtSimpleGraph asymmetricRank3ThreeClassBrandt`. -/
theorem connected_brandtGraph_asymmetricRank3Brandt : (brandtSimpleGraph
    asymmetricRank3ThreeClassBrandt).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
  · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
/-- Exact genus mass $M = \frac{1}{4}$ and stationary law $(\frac{1}{6}, \frac{1}{2}, \frac{1}{3})$
of `asymmetricRank3Weights`. -/
theorem massStationaryDist_asymmetricRank3Weights : genusMass asymmetricRank3Weights = 1 / 4 ∧
    massStationaryDist asymmetricRank3Weights 0 = 1 / 6 ∧ massStationaryDist
    asymmetricRank3Weights 1 = 1 / 2 ∧ massStationaryDist asymmetricRank3Weights 2 = 1 / 3 := by
  simp [massStationaryDist, genusMass, Fin.sum_univ_three, asymmetricRank3Weights]
  norm_num
/-- Automorphism group orders $w = (12, 6, 24, 8)$ on a four-class genus with two fibers. -/
def twoFiberFourClassWeights : Fin 4 → ℕ := ![12, 6, 24, 8]
/-- Closed $4 \times 4$ block-diagonal Brandt matrix of degree `splitNeighborDegree 2 2 = 3`. -/
def twoFiberFourClassBrandt : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![1, 2, 0, 0], ![1, 2, 0, 0], ![0, 0, 0, 3], ![0, 0, 1, 2]]
/-- Two-valued determinant-class invariant partitioning `Fin 4` into $\{0, 1\}$ and $\{2, 3\}$. -/
def twoFiberDetClass : Fin 4 → Fin 2 := ![0, 0, 1, 1]
/-- Verification that `twoFiberFourClassBrandt` satisfies `IsBrandtMatrix` of degree $3$. -/
theorem isBrandtMatrix_twoFiberFourClassBrandt : IsBrandtMatrix twoFiberFourClassWeights
    (splitNeighborDegree 2 2) twoFiberFourClassBrandt := by
  rw [splitNeighborDegree_two, isBrandtMatrix_def]
  decide
private theorem twoFiberDetClass_eq_of_pos (i j : Fin 4) (h : 0 < twoFiberFourClassBrandt i j) :
    twoFiberDetClass i = twoFiberDetClass j := by
  have hall : ∀ a b : Fin 4, twoFiberFourClassBrandt a b * (twoFiberDetClass a).1 =
      twoFiberFourClassBrandt a b * (twoFiberDetClass b).1 := by decide
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left h (hall i j))
/-- Exact fiber reachability on `twoFiberFourClassBrandt`. -/
theorem reachable_twoFiberFourClassBrandt_iff (i j : Fin 4) : (brandtSimpleGraph
    twoFiberFourClassBrandt).Reachable i j ↔ twoFiberDetClass i = twoFiberDetClass j := by
  have hblk : ∀ a b : Fin 4, (if a = b then 0 else
      if twoFiberDetClass a = twoFiberDetClass b then 1 - twoFiberFourClassBrandt a b
      else 0) = 0 := by decide
  refine ⟨detClass_eq_of_reachable fun {u v} hadj ↦ twoFiberDetClass_eq_of_pos u v
    ((brandtSimpleGraph_adj_iff_of_isBrandtMatrix
      isBrandtMatrix_twoFiberFourClassBrandt u v).mp hadj).2, fun hdet ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    exact SimpleGraph.Reachable.refl i
  · have hsub := hblk i j
    simp only [hij, hdet, ↓reduceIte] at hsub
    exact SimpleGraph.Adj.reachable ⟨hij, Or.inl (by omega)⟩
/-- Exact component count: `brandtSimpleGraph twoFiberFourClassBrandt` has $2$ components. -/
theorem natCard_connectedComponent_twoFiberFourClassBrandt : Nat.card (brandtSimpleGraph
    twoFiberFourClassBrandt).ConnectedComponent = 2 := by
  rw [natCard_connectedComponent_eq_detRange _ twoFiberDetClass
    reachable_twoFiberFourClassBrandt_iff]
  have hsurj : Function.Surjective twoFiberDetClass := fun c ↦ by
    fin_cases c
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  rw [Set.range_eq_univ.mpr hsurj, Nat.card_univ, Nat.card_fin]
/-- Rank-one anisotropic boundary: rank-$1$ inert spaces have zero isotropic lines. -/
theorem not_pos_inertNeighborDegree_rank_one (q : ℕ) : ¬ 0 < inertNeighborDegree 1 q := by simp
/-- Uniform probability distribution $(\frac{1}{2}, \frac{1}{2})$ on `Fin 2`. -/
def uniformDistFin2 : Fin 2 → ℚ := Function.const (Fin 2) (1 / 2)
/-- Non-stationarity of `uniformDistFin2` on `asymmetricRank2Brandt`. -/
theorem not_uniform_stationary_asymmetricRank2Brandt : ¬ (∀ j : Fin 2, ∑ i : Fin 2,
    uniformDistFin2 i * brandtMarkovMatrix 2 asymmetricRank2Brandt i j = uniformDistFin2 j) := by
  intro hall
  have h0 := hall 0
  simp [uniformDistFin2, Fin.sum_univ_two, asymmetricRank2Brandt] at h0
/-- Multi-fiber disconnection: `twoFiberFourClassBrandt` is not globally connected. -/
theorem not_connected_twoFiberFourClassBrandt : ¬ (brandtSimpleGraph
    twoFiberFourClassBrandt).Connected := by
  intro hconn
  have h02 := (reachable_twoFiberFourClassBrandt_iff 0 2).mp (hconn.preconnected 0 2)
  exact absurd h02 (by decide)
/-- Multi-fiber non-uniqueness: stationary probability distributions are not unique when the
Brandt neighbor graph has multiple determinant fibers. -/
theorem not_unique_stationary_twoFiberFourClassBrandt : ¬ (∀ π : Fin 4 → ℚ, (∑ i, π i = 1) → (∀ j,
    ∑ i, π i * brandtMarkovMatrix 3 twoFiberFourClassBrandt i j = π j) → π = massStationaryDist
    twoFiberFourClassWeights) := by
  intro huniq
  let π₀ : Fin 4 → ℚ := fiberStationaryDist twoFiberFourClassWeights twoFiberDetClass 0
  have hB3 : IsBrandtMatrix twoFiberFourClassWeights 3 twoFiberFourClassBrandt := by
    simpa [splitNeighborDegree_two] using isBrandtMatrix_twoFiberFourClassBrandt
  have hc0 : ∃ i₀ : Fin 4, twoFiberDetClass i₀ = 0 := ⟨0, rfl⟩
  have heq := huniq π₀ (sum_fiberStationaryDist_eq_one hB3.1 hc0)
    (sum_fiberStationaryDist_mul_brandtMarkovMatrix (by omega) hB3 twoFiberDetClass_eq_of_pos hc0)
  have h2 := congrFun heq 2
  have hπ0_two : π₀ 2 = 0 := by simp [π₀, fiberStationaryDist, twoFiberDetClass]
  linarith [massStationaryDist_pos hB3.1 2]

end QuadraticForms.HermitianNeighborGraph
