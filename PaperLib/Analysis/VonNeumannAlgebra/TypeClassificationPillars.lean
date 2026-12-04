module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.VonNeumannAlgebra.TypeWitnesses
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.VonNeumannAlgebra.AbelianMatrixDiagonalization
import PaperLib.Analysis.VonNeumannAlgebra.CentralTypeDecomposition
import PaperLib.Analysis.VonNeumannAlgebra.FillmoreSymmetries
import PaperLib.Analysis.VonNeumannAlgebra.MasaSubprojection
import PaperLib.Analysis.VonNeumannAlgebra.ProperlyInfiniteHalving
import PaperLib.Analysis.VonNeumannAlgebra.SymmetryProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Von Neumann Algebra Type Classification Pillars, Corollaries, and Sharpness Witnesses

Canonical structural theorems for the Murray--von Neumann type classification of concrete von
Neumann algebras, together with derived corollaries and base-case / sharpness witnesses. Six of
the seven classical pillars are proved unconditionally under standard Lean axioms via the
companion `PaperLib.Analysis.VonNeumannAlgebra` modules, while the general center-valued trace
existence theorem on arbitrary finite concrete von Neumann algebras remains registered as a
peer-reviewed published `megatheorem`.

## Main declarations

* Published pillar (`megatheorem`):
  * `PaperLib.VonNeumannAlgebra.kadisonRingrose_centerValuedTrace_exists`
* Derived corollary depending on the center-valued trace pillar (`@[megatheorem_corollary]`):
  * `PaperLib.VonNeumannAlgebra.kadison_masa_equal_partition`
* Proved structural theorems and corollaries (standard Lean axioms only):
  * `PaperLib.VonNeumannAlgebra.kadisonRingrose_central_type_decomposition`
  * `PaperLib.VonNeumannAlgebra.kadisonRingrose_properlyInfinite_halving`
  * `PaperLib.VonNeumannAlgebra.kadison_diagonalization_cstarMatrix_of_isAbelian`
  * `PaperLib.VonNeumannAlgebra.kadison_masa_subprojection_trace_smul`
  * `PaperLib.VonNeumannAlgebra.exists_twisted_unitaries_of_isTypeII1`
  * `PaperLib.VonNeumannAlgebra.fillmore_properlyInfinite_four_symmetries`
  * `PaperLib.VonNeumannAlgebra.isTypeIn_exists_unitary_diagonal`
* Unmarked base-case and sharpness witnesses (standard Lean axioms only):
  * `PaperLib.VonNeumannAlgebra.kadison_diagonalization_one_by_one`
  * `PaperLib.VonNeumannAlgebra.properlyInfinite_halving_top_lp_nat`
  * `PaperLib.VonNeumannAlgebra.not_exists_isCenterValuedTrace_top_lp_nat`
  * `PaperLib.VonNeumannAlgebra.not_exists_twisted_unitaries_of_isAbelian_half`
  * `PaperLib.VonNeumannAlgebra.not_four_symmetries_top_euclideanSpace_one`
-/

open scoped ComplexOrder ENNReal InnerProductSpace Matrix
open TauCeti

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

/-! ### Section 1: Type Classification Pillars -/

section Pillars

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Existence, uniqueness, and projection comparison via the center-valued trace**
(R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
Academic Press / AMS, 1986/1997, Theorems 8.2.8, 8.4.3, and 8.4.4): every finite concrete von
Neumann algebra `M` admits a unique normal faithful center-valued trace `τ : M →ₗ[ℂ] M.center`,
and two $*$-projections in `M` are Murray--von Neumann equivalent (resp. subequivalent) if and
only if their center-valued traces are equal (resp. ordered in `M.center`). -/
megatheorem kadisonRingrose_centerValuedTrace_exists
    {M : VonNeumannAlgebra H} (hM : M.IsFinite) :
    ∃ τ : M →ₗ[ℂ] M.center,
      IsCenterValuedTrace M τ ∧
      (∀ τ', IsCenterValuedTrace M τ' → τ' = τ) ∧
      (∀ p q : M, IsStarProjection p → IsStarProjection q →
        (StarProjection.MurrayVonNeumannEquiv p q ↔ τ p = τ q)) ∧
      (∀ p q : M, IsStarProjection p → IsStarProjection q →
        (StarProjection.MurrayVonNeumannSubequiv p q ↔ τ p ≤ τ q))

/-- **Central type decomposition of a concrete von Neumann algebra**
(R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
Academic Press / AMS, 1986/1997, Theorems 6.5.2 and 6.6.5): the identity of any concrete von
Neumann algebra `M` splits into mutually orthogonal central $*$-projections
$(z_{\mathrm{I}, n})_{n \in \mathbb{N}}$, $z_{\mathrm{II}_1}$, and $z_\infty$ whose nonzero
corners are respectively of Type $\mathrm{I}_{n+1}$, Type $\mathrm{II}_1$, and properly
infinite. -/
theorem kadisonRingrose_central_type_decomposition (M : VonNeumannAlgebra H) :
    ∃ (zI : ℕ → {z : M // StarProjection.IsCentralStarProjection z})
      (zII1 zInf : {z : M // StarProjection.IsCentralStarProjection z}),
      (∀ m n, m ≠ n → (zI m : M) * (zI n : M) = 0) ∧
      projSupFamily (fun n ↦ (zI n : M)) + (zII1 : M) + (zInf : M) = 1 ∧
      (∀ n, (zI n : M) ≠ 0 →
        IsTypeIn (cornerVonNeumannAlgebra M (zI n).1.2 (isStarProjection_coe (zI n).2.1))
          (n + 1)) ∧
      ((zII1 : M) ≠ 0 →
        IsTypeII1 (cornerVonNeumannAlgebra M zII1.1.2 (isStarProjection_coe zII1.2.1))) ∧
      ((zInf : M) ≠ 0 →
        IsProperlyInfinite (cornerVonNeumannAlgebra M zInf.1.2
          (isStarProjection_coe zInf.2.1))) :=
  exists_central_type_decomposition M

/-- **Halving lemma for properly infinite von Neumann algebras**
(R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
Academic Press / AMS, 1986/1997, Lemma 6.3.3): in every properly infinite concrete von Neumann
algebra `M`, the identity decomposes as the sum of two orthogonal $*$-projections `e₁` and `e₂`
with `e₁ ∼ e₂ ∼ 1`. -/
theorem kadisonRingrose_properlyInfinite_halving
    {M : VonNeumannAlgebra H} (hM : M.IsProperlyInfinite) :
    ∃ e₁ e₂ : M,
      IsStarProjection e₁ ∧
      IsStarProjection e₂ ∧
      e₁ * e₂ = 0 ∧
      e₁ + e₂ = 1 ∧
      StarProjection.MurrayVonNeumannEquiv e₁ e₂ ∧
      StarProjection.MurrayVonNeumannEquiv e₁ 1 :=
  exists_properlyInfinite_halving hM

/-- **Kadison unitary diagonalization over an abelian von Neumann algebra**
(R. V. Kadison, *Diagonalizing matrices*, Amer. J. Math. 106 (1984), 1451--1468, Lemma 3.7 and
Theorem 3.19): every normal $n \times n$ matrix over an abelian concrete von Neumann algebra `C`
is unitarily diagonalizable over `C`. -/
theorem kadison_diagonalization_cstarMatrix_of_isAbelian
    {C : VonNeumannAlgebra H} (hC : C.IsAbelian) {n : ℕ}
    (A : CStarMatrix (Fin n) (Fin n) C) [IsStarNormal A] :
    ∃ (W : CStarMatrix (Fin n) (Fin n) C) (d : Fin n → C),
      W ∈ unitary (CStarMatrix (Fin n) (Fin n) C) ∧
      W * A * star W = CStarMatrix.ofMatrix (Matrix.diagonal d) :=
  exists_unitary_diagonalization_cstarMatrix_of_isAbelian hC A

/-- **Kadison subprojection theorem in a MASA of a Type $\mathrm{II}_1$ von Neumann algebra**
(R. V. Kadison, *Diagonalizing matrices*, Amer. J. Math. 106 (1984), 1451--1468, Proposition 3.13
and Corollary 3.14): if `A` is a maximal abelian subalgebra of a Type $\mathrm{II}_1$ concrete
von Neumann algebra `M` with center-valued trace `τ`, then for every $*$-projection `p ∈ A` and
real scalar `r ∈ [0, 1]`, there exists a $*$-projection `q ∈ A` with `q ≤ p` and
`τ q = r • τ p`. -/
theorem kadison_masa_subprojection_trace_smul
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ)
    {p : M} (hpA : (p : H →L[ℂ] H) ∈ A) (hp : IsStarProjection p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ q : M,
      (q : H →L[ℂ] H) ∈ A ∧
      IsStarProjection q ∧
      StarProjection.ProjLe q p ∧
      τ q = (r : ℂ) • τ p :=
  exists_masa_subprojection_trace_smul hM hA hτ hpA hp hr0 hr1

/-- **Existence of twisted unitary pairs in a Type $\mathrm{II}_1$ von Neumann algebra**
(F. J. Murray and J. von Neumann, *On rings of operators. IV*, Ann. of Math. 44 (1943), 716--808,
Theorem XIII; R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator
Algebras*, Vol. II, Proposition 12.2.3 and Theorem 12.2.4; M. A. Rieffel, *C\*-algebras
associated with irrational rotations*, Pacific J. Math. 93 (1981), 415--429): every Type
$\mathrm{II}_1$ concrete von Neumann algebra `M` contains, for every real parameter `θ`, a pair
of unitaries `U, V ∈ M` satisfying $U V = e^{2 \pi i \theta} V U$. -/
theorem exists_twisted_unitaries_of_isTypeII1
    {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) (θ : ℝ) :
    ∃ U V : M,
      U ∈ unitary M ∧
      V ∈ unitary M ∧
      U * V = Complex.exp (2 * Real.pi * Complex.I * θ) • (V * U) := by
  obtain ⟨u, v, huv⟩ := exists_unitary_weyl_pair_of_isTypeII1 hM θ
  exact ⟨v.1, u.1, v.2, u.2, huv⟩

/-- **Fillmore's four-symmetries factorization in a properly infinite von Neumann algebra**
(P. A. Fillmore, *On products of symmetries*, Canad. J. Math. 18 (1966), 897--900, Theorem,
p. 900): every unitary element of a properly infinite concrete von Neumann algebra is a product
of four symmetries (self-adjoint unitaries). -/
theorem fillmore_properlyInfinite_four_symmetries
    {M : VonNeumannAlgebra H} (hM : M.IsProperlyInfinite) {U : M} (hU : U ∈ unitary M) :
    ∃ S : Fin 4 → M,
      (∀ i, S i ∈ unitary M ∧ IsSelfAdjoint (S i)) ∧
      U = S 0 * S 1 * S 2 * S 3 :=
  exists_four_symmetries_of_isProperlyInfinite hM hU

end Pillars

/-! ### Section 2: Corollaries -/

section Corollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Equal-trace orthogonal partition of unity inside a MASA of a Type $\mathrm{II}_1$ algebra**
(R. V. Kadison, *Diagonalizing matrices*, Amer. J. Math. 106 (1984), Corollary 3.15): for every
$n > 0$, any MASA `A` of a Type $\mathrm{II}_1$ concrete von Neumann algebra `M` with
center-valued trace `τ` contains $n$ pairwise orthogonal, pairwise Murray--von Neumann equivalent
$*$-projections summing to `1`, each having center-valued trace $n^{-1} \cdot 1$. -/
@[megatheorem_corollary]
theorem kadison_masa_equal_partition
    {M A : VonNeumannAlgebra H} (hM : M.IsTypeII1) (hA : IsMaximalAbelianSubalgebra M A)
    {τ : M →ₗ[ℂ] M.center} (hτ : M.IsCenterValuedTrace τ) {n : ℕ} (hn : 0 < n) :
    ∃ e : Fin n → M,
      (∀ i, (e i : H →L[ℂ] H) ∈ A) ∧
      (∀ i, IsStarProjection (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∑ i : Fin n, e i = 1) ∧
      (∀ i, τ (e i) = ((n : ℂ)⁻¹) • 1) ∧
      (∀ i j, StarProjection.MurrayVonNeumannEquiv (e i) (e j)) := by
  have hrec : ∀ k : ℕ, 0 < k → ∀ p : M, (p : H →L[ℂ] H) ∈ A → IsStarProjection p →
      ∃ e : Fin k → M,
        (∀ i, (e i : H →L[ℂ] H) ∈ A) ∧
        (∀ i, IsStarProjection (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∑ i : Fin k, e i = p) ∧
        (∀ i, τ (e i) = ((k : ℂ)⁻¹) • τ p) := by
    intro k
    induction k with
    | zero => intro hk; exact absurd hk (lt_irrefl 0)
    | succ m ih =>
      intro _ p hpA hp
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨fun _ ↦ p, fun _ ↦ hpA, fun _ ↦ hp,
          fun i j hij ↦ absurd (Fin.ext (by omega)) hij, by simp, fun _ ↦ by simp⟩
      · have hr0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        have hr1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
          refine inv_le_one_of_one_le₀ ?_
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        obtain ⟨q, hqA, hq, hqp, hτq⟩ :=
          kadison_masa_subprojection_trace_smul hM hA hτ hpA hp hr0 hr1
        have hp'A : ((p - q : M) : H →L[ℂ] H) ∈ A := sub_mem hpA hqA
        have hp' : IsStarProjection (p - q) := hqp.isStarProjection_sub hq hp
        have hqp' : q * (p - q) = 0 := hqp.mul_sub hq
        have hp'q : (p - q) * q = 0 :=
          StarProjection.mul_eq_zero_symm_of_isStarProjection hq hp' hqp'
        obtain ⟨e', he'A, he'proj, he'orth, he'sum, he'τ⟩ := ih hm (p - q) hp'A hp'
        have he'q : ∀ i : Fin m, e' i * q = 0 := fun i ↦ by
          have hle : StarProjection.ProjLe (e' i) (p - q) := by
            rw [← he'sum]
            exact projLe_finset_sum (fun j _ ↦ he'proj j)
              (fun j _ l _ hjl ↦ he'orth j l hjl) (Finset.mem_univ i)
          calc e' i * q = (e' i * (p - q)) * q := by rw [StarProjection.projLe_iff.mp hle]
            _ = e' i * ((p - q) * q) := mul_assoc _ _ _
            _ = 0 := by rw [hp'q, mul_zero]
        have hqe' : ∀ i : Fin m, q * e' i = 0 := fun i ↦
          StarProjection.mul_eq_zero_symm_of_isStarProjection (he'proj i) hq (he'q i)
        have hτq' : τ q = (((m + 1 : ℕ) : ℂ)⁻¹) • τ p := by
          simpa using hτq
        have hτp' : τ (p - q) = ((m : ℂ) * (((m + 1 : ℕ) : ℂ)⁻¹)) • τ p := by
          rw [map_sub, hτq']
          have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hcoeff : (1 : ℂ) - ((m + 1 : ℕ) : ℂ)⁻¹ = (m : ℂ) * ((m + 1 : ℕ) : ℂ)⁻¹ := by
            field_simp [hm1]
            push_cast
            ring
          calc τ p - ((m + 1 : ℕ) : ℂ)⁻¹ • τ p
              = ((1 : ℂ) - ((m + 1 : ℕ) : ℂ)⁻¹) • τ p := by rw [sub_smul, one_smul]
            _ = ((m : ℂ) * ((m + 1 : ℕ) : ℂ)⁻¹) • τ p := by rw [hcoeff]
        refine ⟨Fin.cons q e', ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hqA he'A i
        · intro i
          refine Fin.cases hq he'proj i
        · intro i j hij
          refine Fin.cases (fun j hij ↦ Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ hqe' j') j hij)
            (fun i' j hij ↦ Fin.cases (fun _ ↦ he'q i')
              (fun j' h ↦ he'orth i' j' (fun h' ↦ h (congrArg Fin.succ h'))) j hij) i j hij
        · rw [Fin.sum_univ_succ]
          change q + ∑ i : Fin m, e' i = p
          rw [he'sum, add_sub_cancel]
        · intro i
          refine Fin.cases hτq' (fun j ↦ ?_) i
          change τ (e' j) = (((m + 1 : ℕ) : ℂ)⁻¹) • τ p
          rw [he'τ j, hτp', smul_smul]
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  obtain ⟨e, heA, heproj, heorth, hesum, heτ⟩ := hrec n hn 1 A.one_mem (.one M)
  have heτ1 : ∀ i, τ (e i) = ((n : ℂ)⁻¹) • 1 := fun i ↦ by
    rw [heτ i, hτ.map_one]
  obtain ⟨τ₀, _, huniq, hequiv, _⟩ := kadisonRingrose_centerValuedTrace_exists hM.isFinite
  have hτeq : τ = τ₀ := huniq τ hτ
  refine ⟨e, heA, heproj, heorth, hesum, heτ1, fun i j ↦ ?_⟩
  rw [hequiv (e i) (e j) (heproj i) (heproj j), ← hτeq, heτ1 i, heτ1 j]

/-- **Unitary diagonalization of normal elements in a Type $\mathrm{I}_n$ von Neumann algebra**:
for every normal element `A` of a Type $\mathrm{I}_n$ concrete von Neumann algebra `M`, there
exists a unitary `W ∈ M` such that `W * A * star W` becomes diagonal under the matrix
$*$-isomorphism `typeInEquivCStarMatrixCenter hM : M ≃⋆ₐ[ℂ] M_n(Z(M))`. -/
theorem isTypeIn_exists_unitary_diagonal
    {M : VonNeumannAlgebra H} {n : ℕ} (hM : IsTypeIn M n) (A : M) [IsStarNormal A] :
    ∃ (W : M) (d : Fin n → M.center),
      W ∈ unitary M ∧
      typeInEquivCStarMatrixCenter hM (W * A * star W) =
        CStarMatrix.ofMatrix (Matrix.diagonal d) := by
  let φ := typeInEquivCStarMatrixCenter hM
  have hφ_mul : ∀ x y, φ (x * y) = φ x * φ y := φ.map_mul'
  have hφ_star : ∀ x, φ (star x) = star (φ x) := φ.map_star'
  have hφs_mul : ∀ x y, φ.symm (x * y) = φ.symm x * φ.symm y := φ.symm.map_mul'
  have hφs_star : ∀ x, φ.symm (star x) = star (φ.symm x) := φ.symm.map_star'
  have hφs_one : φ.symm 1 = 1 := φ.symm.toRingEquiv.map_one
  have hnorm : IsStarNormal (φ A) :=
    ⟨by
      change star (φ A) * φ A = φ A * star (φ A)
      rw [← hφ_star A, ← hφ_mul, ← hφ_mul, IsStarNormal.star_comm_self.eq]⟩
  obtain ⟨W₀, d, hW₀, hdiag⟩ :=
    kadison_diagonalization_cstarMatrix_of_isAbelian (center_isAbelian M) (φ A)
  refine ⟨φ.symm W₀, d, ?_, ?_⟩
  · rw [Unitary.mem_iff] at hW₀ ⊢
    constructor
    · rw [← hφs_star W₀, ← hφs_mul, hW₀.1, hφs_one]
    · rw [← hφs_star W₀, ← hφs_mul, hW₀.2, hφs_one]
  · change φ (φ.symm W₀ * A * star (φ.symm W₀)) = CStarMatrix.ofMatrix (Matrix.diagonal d)
    rw [hφ_mul, hφ_mul, hφ_star, StarAlgEquiv.apply_symm_apply]
    exact hdiag

end Corollaries

/-! ### Section 3: Base-Case and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseCasesAndSharpness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Base case ($n = 1$) of Kadison diagonalization (standard Lean axioms)**: every $1 \times 1$
$C^*$-matrix over any concrete von Neumann algebra is already diagonalized by the identity
unitary. -/
theorem kadison_diagonalization_one_by_one
    {C : VonNeumannAlgebra H} (A : CStarMatrix (Fin 1) (Fin 1) C) :
    ∃ (W : CStarMatrix (Fin 1) (Fin 1) C) (d : Fin 1 → C),
      W ∈ unitary (CStarMatrix (Fin 1) (Fin 1) C) ∧
      W * A * star W = CStarMatrix.ofMatrix (Matrix.diagonal d) := by
  refine ⟨1, fun _ ↦ A 0 0, Unitary.mem_iff.mpr ⟨by simp, by simp⟩, ?_⟩
  rw [one_mul, star_one, mul_one]
  refine CStarMatrix.ext fun i j ↦ ?_
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  change A 0 0 = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) 0 0
  simp

private noncomputable def lpEvenIso :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ if n % 2 = 0 then x (n / 2) else 0, by
    apply memℓp_gen
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hx := (lp.memℓp x).summable h2
    have hcomp : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
    have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k),
        ‖if n % 2 = 0 then x (n / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun n hn ↦ by
      have hne : n % 2 ≠ 0 := fun h0 ↦ hn ⟨n / 2, by dsimp only; omega⟩
      simp [hne]
    rw [← hcomp.summable_iff hsupp]
    have hfn : ((fun n ↦ ‖if n % 2 = 0 then x (n / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal) ∘
        fun k ↦ 2 * k) = fun k ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := funext fun k ↦ by
      simp [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
    rwa [hfn]⟩
  map_add' x y := Subtype.ext <| funext fun n ↦ by
    change (if n % 2 = 0 then x (n / 2) + y (n / 2) else 0) =
      (if n % 2 = 0 then x (n / 2) else 0) + (if n % 2 = 0 then y (n / 2) else 0)
    split_ifs <;> simp
  map_smul' c x := Subtype.ext <| funext fun n ↦ by
    change (if n % 2 = 0 then c * x (n / 2) else 0) =
      c * (if n % 2 = 0 then x (n / 2) else 0)
    split_ifs <;> simp
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    have hcomp : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp only at h; omega
    have htsum := hcomp.tsum_eq (f := fun n ↦ ‖if n % 2 = 0 then x (n / 2) else 0‖ ^
      (2 : ℝ≥0∞).toReal) fun n hn ↦ by
        by_contra hnot
        have hne : n % 2 ≠ 0 := fun h0 ↦ hnot ⟨n / 2, by dsimp only; omega⟩
        exact hn (by simp [hne])
    have hfn : (fun k : ℕ ↦ ‖if (2 * k) % 2 = 0 then x ((2 * k) / 2) else 0‖ ^
        (2 : ℝ≥0∞).toReal) = fun k ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := funext fun k ↦ by
      simp [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
    change (∑' n, ‖if n % 2 = 0 then x (n / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal) = _
    rw [← htsum, hfn]

private noncomputable def lpOddIso :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ if n % 2 = 1 then x (n / 2) else 0, by
    apply memℓp_gen
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hx := (lp.memℓp x).summable h2
    have hcomp : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
      dsimp only at h; omega
    have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
        ‖if n % 2 = 1 then x (n / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun n hn ↦ by
      have hne : n % 2 ≠ 1 := fun h1 ↦ hn ⟨n / 2, by dsimp only; omega⟩
      simp [hne]
    rw [← hcomp.summable_iff hsupp]
    have hfn : ((fun n ↦ ‖if n % 2 = 1 then x (n / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal) ∘
        fun k ↦ 2 * k + 1) = fun k ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := funext fun k ↦ by
      have hm : (2 * k + 1) % 2 = 1 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp [hm, hd]
    rwa [hfn]⟩
  map_add' x y := Subtype.ext <| funext fun n ↦ by
    change (if n % 2 = 1 then x (n / 2) + y (n / 2) else 0) =
      (if n % 2 = 1 then x (n / 2) else 0) + (if n % 2 = 1 then y (n / 2) else 0)
    split_ifs <;> simp
  map_smul' c x := Subtype.ext <| funext fun n ↦ by
    change (if n % 2 = 1 then c * x (n / 2) else 0) =
      c * (if n % 2 = 1 then x (n / 2) else 0)
    split_ifs <;> simp
  norm_map' x := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    have hcomp : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by
      dsimp only at h; omega
    have htsum := hcomp.tsum_eq (f := fun n ↦ ‖if n % 2 = 1 then x (n / 2) else 0‖ ^
      (2 : ℝ≥0∞).toReal) fun n hn ↦ by
        by_contra hnot
        have hne : n % 2 ≠ 1 := fun h1 ↦ hnot ⟨n / 2, by dsimp only; omega⟩
        exact hn (by simp [hne])
    have hfn : (fun k : ℕ ↦ ‖if (2 * k + 1) % 2 = 1 then x ((2 * k + 1) / 2) else 0‖ ^
        (2 : ℝ≥0∞).toReal) = fun k ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := funext fun k ↦ by
      have hm : (2 * k + 1) % 2 = 1 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp [hm, hd]
    change (∑' n, ‖if n % 2 = 1 then x (n / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal) = _
    rw [← htsum, hfn]

/-- **Base case of the halving lemma on $\mathcal{B}(\ell^2(\mathbb{N}))$ (standard Lean axioms)**:
splitting $\ell^2(\mathbb{N})$ into even and odd coordinates decomposes the identity of
$\mathcal{B}(\ell^2(\mathbb{N}))$ into two orthogonal projections `e₁`, `e₂` with
`e₁ ∼ e₂ ∼ 1`. -/
theorem properlyInfinite_halving_top_lp_nat :
    ∃ e₁ e₂ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)),
      IsStarProjection e₁ ∧
      IsStarProjection e₂ ∧
      e₁ * e₂ = 0 ∧
      e₁ + e₂ = 1 ∧
      StarProjection.MurrayVonNeumannEquiv e₁ e₂ ∧
      StarProjection.MurrayVonNeumannEquiv e₁ 1 := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  let M : VonNeumannAlgebra H₀ := ⊤
  let V₁ : H₀ →L[ℂ] H₀ := lpEvenIso.toContinuousLinearMap
  let V₂ : H₀ →L[ℂ] H₀ := lpOddIso.toContinuousLinearMap
  have hV₁ : star V₁ * V₁ = 1 := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact lpEvenIso.inner_map_map x y
  have hV₂ : star V₂ * V₂ = 1 := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact lpOddIso.inner_map_map x y
  have hV₁₂ : star V₁ * V₂ = 0 := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      zero_apply, inner_zero_left, lp.inner_eq_tsum]
    have hzero : ∀ n : ℕ, ⟪V₂ x n, V₁ y n⟫_ℂ = 0 := fun n ↦ by
      change ⟪if n % 2 = 1 then x (n / 2) else 0, if n % 2 = 0 then y (n / 2) else 0⟫_ℂ = 0
      by_cases h : n % 2 = 0
      · simp [h]
      · simp [h]
    simp_rw [hzero, tsum_zero]
  have hstarV₁_apply : ∀ (x : H₀) (k : ℕ), star V₁ x k = x (2 * k) := fun x k ↦ by
    let ek : H₀ := lp.single 2 k (1 : ℂ)
    have h1 : ⟪ek, star V₁ x⟫_ℂ = star V₁ x k := by
      rw [lp.inner_eq_tsum, tsum_eq_single k]
      · simp [ek]
      · intro n hn; simp [ek, Pi.single_eq_of_ne hn]
    have h2 : ⟪V₁ ek, x⟫_ℂ = x (2 * k) := by
      rw [lp.inner_eq_tsum, tsum_eq_single (2 * k)]
      · change ⟪if (2 * k) % 2 = 0 then ek ((2 * k) / 2) else 0, x (2 * k)⟫_ℂ = x (2 * k)
        simp [ek, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
      · intro n hn
        change ⟪if n % 2 = 0 then ek (n / 2) else 0, x n⟫_ℂ = 0
        by_cases h0 : n % 2 = 0
        · have hne : n / 2 ≠ k := by omega
          simp [ek, h0, Pi.single_eq_of_ne hne]
        · simp [h0]
    rw [← h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, h2]
  have hstarV₂_apply : ∀ (x : H₀) (k : ℕ), star V₂ x k = x (2 * k + 1) := fun x k ↦ by
    let ek : H₀ := lp.single 2 k (1 : ℂ)
    have h1 : ⟪ek, star V₂ x⟫_ℂ = star V₂ x k := by
      rw [lp.inner_eq_tsum, tsum_eq_single k]
      · simp [ek]
      · intro n hn; simp [ek, Pi.single_eq_of_ne hn]
    have h2 : ⟪V₂ ek, x⟫_ℂ = x (2 * k + 1) := by
      rw [lp.inner_eq_tsum, tsum_eq_single (2 * k + 1)]
      · change ⟪if (2 * k + 1) % 2 = 1 then ek ((2 * k + 1) / 2) else 0,
          x (2 * k + 1)⟫_ℂ = x (2 * k + 1)
        have hm : (2 * k + 1) % 2 = 1 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp [ek, hm, hd]
      · intro n hn
        change ⟪if n % 2 = 1 then ek (n / 2) else 0, x n⟫_ℂ = 0
        by_cases h1 : n % 2 = 1
        · have hne : n / 2 ≠ k := by omega
          simp [ek, h1, Pi.single_eq_of_ne hne]
        · simp [h1]
    rw [← h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, h2]
  let e₁ : M := ⟨V₁ * star V₁, mem_top⟩
  let e₂ : M := ⟨V₂ * star V₂, mem_top⟩
  have he₁_proj : IsStarProjection e₁ := by
    have h := (TauCeti.IsPartialIsometry.of_star_mul_self_eq_one hV₁).isStarProjection_mul_star_self
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  have he₂_proj : IsStarProjection e₂ := by
    have h := (TauCeti.IsPartialIsometry.of_star_mul_self_eq_one hV₂).isStarProjection_mul_star_self
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  refine ⟨e₁, e₂, he₁_proj, he₂_proj, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (V₁ * star V₁) * (V₂ * star V₂) = 0
    calc (V₁ * star V₁) * (V₂ * star V₂)
        = V₁ * (star V₁ * V₂) * star V₂ := by simp [mul_assoc]
      _ = 0 := by rw [hV₁₂, mul_zero, zero_mul]
  · apply Subtype.ext
    ext x n
    change V₁ (star V₁ x) n + V₂ (star V₂ x) n = x n
    change (if n % 2 = 0 then star V₁ x (n / 2) else 0) +
      (if n % 2 = 1 then star V₂ x (n / 2) else 0) = x n
    rw [hstarV₁_apply, hstarV₂_apply]
    by_cases h0 : n % 2 = 0
    · have hdiv : 2 * (n / 2) = n := by omega
      simp [h0, hdiv]
    · have h1 : n % 2 = 1 := by omega
      have hdiv : 2 * (n / 2) + 1 = n := by omega
      simp [h1, hdiv]
  · rw [StarProjection.murrayVonNeumannEquiv_iff]
    refine ⟨⟨V₂ * star V₁, mem_top⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · change star (V₂ * star V₁) * (V₂ * star V₁) = V₁ * star V₁
      rw [star_mul, star_star]
      calc V₁ * star V₂ * (V₂ * star V₁)
          = V₁ * (star V₂ * V₂) * star V₁ := by simp [mul_assoc]
        _ = V₁ * star V₁ := by rw [hV₂, mul_one]
    · change (V₂ * star V₁) * star (V₂ * star V₁) = V₂ * star V₂
      rw [star_mul, star_star]
      calc V₂ * star V₁ * (V₁ * star V₂)
          = V₂ * (star V₁ * V₁) * star V₂ := by simp [mul_assoc]
        _ = V₂ * star V₂ := by rw [hV₁, mul_one]
  · rw [StarProjection.murrayVonNeumannEquiv_iff]
    refine ⟨⟨star V₁, mem_top⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · change star (star V₁) * star V₁ = V₁ * star V₁
      rw [star_star]
    · change star V₁ * star (star V₁) = 1
      rw [star_star, hV₁]

/-- **Sharpness of center-valued trace existence (standard Lean axioms)**: the properly infinite
algebra $\mathcal{B}(\ell^2(\mathbb{N}))$ admits no normal faithful center-valued trace. -/
theorem not_exists_isCenterValuedTrace_top_lp_nat :
    ¬ ∃ τ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) →ₗ[ℂ]
        (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).center,
      IsCenterValuedTrace (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) τ := by
  rintro ⟨τ, hτ⟩
  exact isProperlyInfinite_top_lp_nat.not_isFinite hτ.isFinite

/-- **Sharpness of twisted unitary existence (standard Lean axioms)**: a nontrivial abelian
concrete von Neumann algebra contains no pair of anticommuting unitaries ($\theta = 1/2$). -/
theorem not_exists_twisted_unitaries_of_isAbelian_half
    {C : VonNeumannAlgebra H} (hC : C.IsAbelian) [Nontrivial C] :
    ¬ ∃ U V : C,
      U ∈ unitary C ∧
      V ∈ unitary C ∧
      U * V = Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ)) • (V * U) := by
  rintro ⟨U, V, hU, hV, hUV⟩
  have hcomm : U * V = V * U := Subtype.ext (hC.comm U.2 V.2)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℝ)) = (-1 : ℂ) := by
    have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hcomm, hexp, neg_one_smul] at hUV
  have h2 : (2 : ℂ) • (V * U) = 0 := by
    calc (2 : ℂ) • (V * U) = V * U + V * U := two_smul ℂ (V * U)
      _ = -(V * U) + V * U := congrArg (· + V * U) hUV
      _ = 0 := neg_add_cancel _
  have hVU0 : V * U = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : (1 : C) = 0 := by
    calc (1 : C) = (star V * V) * (U * star U) := by
          rw [(Unitary.mem_iff.mp hV).1, (Unitary.mem_iff.mp hU).2, one_mul]
      _ = star V * (V * U) * star U := by simp [mul_assoc]
      _ = 0 := by rw [hVU0, mul_zero, zero_mul]
  exact one_ne_zero h10

/-- **Sharpness of Fillmore's four-symmetries theorem (standard Lean axioms)**: in the finite
Type $\mathrm{I}_1$ algebra $\mathcal{B}(\mathbb{C}^1) = \top$, the scalar unitary
$i \cdot 1$ is unitary yet cannot be written as a product of four symmetries. -/
theorem not_four_symmetries_top_euclideanSpace_one :
    (Complex.I • (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))))) ∈
        unitary (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))) ∧
      ¬ ∃ S : Fin 4 → (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))),
        (∀ i, S i ∈ unitary (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1))) ∧
          IsSelfAdjoint (S i)) ∧
        Complex.I • (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1)))) =
          S 0 * S 1 * S 2 * S 3 := by
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 1)) := ⊤
  let e0 : EuclideanSpace ℂ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℂ)
  let eval0 : M → ℂ := fun T ↦ T.1 e0 0
  have heval_vec : ∀ (T : M) (v : EuclideanSpace ℂ (Fin 1)), T.1 v = (eval0 T * v 0) • e0 := by
    intro T v
    have hv : v = (v 0) • e0 := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [e0]
    conv_lhs => rw [hv]
    rw [map_smul]
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change v 0 * T.1 e0 0 = eval0 T * v 0 * e0 0
    simp [eval0, e0, mul_comm]
  have heval_mul : ∀ A B : M, eval0 (A * B) = eval0 A * eval0 B := fun A B ↦ by
    change A.1 (B.1 e0) 0 = eval0 A * eval0 B
    rw [heval_vec A (B.1 e0)]
    simp [eval0, e0]
  have heval_one : eval0 1 = 1 := by
    change ((1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) e0) 0 = 1
    simp [e0]
  have heval_I : eval0 (Complex.I • (1 : M)) = Complex.I := by
    change ((Complex.I • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) e0) 0 =
      Complex.I
    simp [e0]
  constructor
  · rw [Unitary.mem_iff]
    constructor
    · rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.conj_I,
        neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    · rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.conj_I,
        mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  · rintro ⟨S, hS, hEq⟩
    have hsq : ∀ i : Fin 4, eval0 (S i) = 1 ∨ eval0 (S i) = -1 := fun i ↦ by
      have hmul : S i * S i = 1 := by
        have h1 := (Unitary.mem_iff.mp (hS i).1).2
        rwa [(hS i).2.star_eq] at h1
      have hc : eval0 (S i) * eval0 (S i) = 1 := by
        rw [← heval_mul, hmul, heval_one]
      have hfac : (eval0 (S i) - 1) * (eval0 (S i) + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    have heval_prod : eval0 (S 0 * S 1 * S 2 * S 3) =
        eval0 (S 0) * eval0 (S 1) * eval0 (S 2) * eval0 (S 3) := by
      rw [heval_mul, heval_mul, heval_mul]
    have hI_eq : Complex.I = eval0 (S 0) * eval0 (S 1) * eval0 (S 2) * eval0 (S 3) := by
      rw [← heval_I, hEq, heval_prod]
    have him : (eval0 (S 0) * eval0 (S 1) * eval0 (S 2) * eval0 (S 3)).im = 0 := by
      rcases hsq 0 with h0 | h0 <;> rcases hsq 1 with h1 | h1 <;>
        rcases hsq 2 with h2 | h2 <;> rcases hsq 3 with h3 | h3 <;>
        simp [h0, h1, h2, h3]
    have hI_im := congrArg Complex.im hI_eq
    rw [Complex.I_im, him] at hI_im
    exact one_ne_zero hI_im

end BaseCasesAndSharpness

end

end PaperLib.VonNeumannAlgebra
