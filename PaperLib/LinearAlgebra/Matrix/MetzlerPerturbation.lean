module

public import PaperLib.LinearAlgebra.Matrix.KolmogorovEigenspace
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Complex.OrderedRoots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Spectral Bound Calculus, Kolmogorov Kernel Decomposition, and Diagonal Perturbations

Additional spectral-bound calculus for `Matrix.spectralBound`, ergodic kernel basis decomposition
of reducible `Matrix.IsKolmogorov` matrices via `Matrix.KolmogorovNormalForm`, and smooth
diagonal-perturbation asymptotics, strict monotonicity, and strict convexity of
`(Matrix.diagonal r + m • L).spectralBound`.

## Main declarations

* `Matrix.le_spectralBound_of_aeval_charpoly`, `Matrix.exists_aeval_charpoly_re_eq_spectralBound`,
  `Matrix.spectralBound_le_iff`, `Matrix.spectralBound_smul_of_nonneg`,
  `Matrix.spectralBound_diagonal`, `Matrix.spectralBound_eq_perronRoot_sub_of_nonneg`,
  `Matrix.IsMetzler.exists_simplex_eigenvector_spectralBound`,
  `Matrix.IsMetzler.spectralBound_of_isBlockIrreducible`, `Matrix.continuous_spectralBound`.
* `Matrix.IsKolmogorov.sum_mulVec`, `Matrix.IsKolmogorov.eigenvalue_zero_or_sum_eq_zero`,
  `Matrix.IsKolmogorov.spectral_structure`.
* `Matrix.spectralBound_diagonal_add_smul_const`,
  `Matrix.tendsto_spectralBound_diagonal_add_smul_zero`,
  `Matrix.tendsto_spectralBound_diagonal_add_smul_atTop`,
  `Matrix.contDiffAt_spectralBound_diagonal_add_smul`,
  `Matrix.differentiableAt_spectralBound_diagonal_add_smul`,
  `Matrix.differentiableAt_deriv_spectralBound_diagonal_add_smul`,
  `Matrix.deriv_deriv_spectralBound_diagonal_add_smul_pos`,
  `Matrix.deriv_spectralBound_diagonal_add_smul_neg`.
* `Matrix.finTwoKolmogorovWitness`, `Matrix.finTwoKolmogorovWitness_apply`,
  `Matrix.finTwoKolmogorovWitness_properties`,
  `Matrix.finThreeReducibleKolmogorovWitness`, `Matrix.finThreeReducibleKolmogorovWitness_apply`,
  `Matrix.finThreeReducibleKolmogorovWitness_properties`.
-/

public section

open Filter Polynomial
open scoped BigOperators ContDiff Matrix Topology

namespace Matrix

/-! ### 1. Spectral bound characteristic-polynomial calculus and global continuity -/

section SpectralBoundCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma aeval_charpoly_eq_zero_iff_mem_spectrum (A : Matrix ι ι ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔ z ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map_ofReal, Polynomial.IsRoot.def,
    Polynomial.eval_map]
  rfl

private lemma aeval_charpoly_eq_zero_iff_mem_roots (A : Matrix ι ι ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔ z ∈ (A.charpoly.map Complex.ofRealHom).roots := by
  rw [Polynomial.mem_roots (A.charpoly_monic.map Complex.ofRealHom).ne_zero, Polynomial.IsRoot.def,
    Polynomial.eval_map]
  rfl

private lemma aeval_charpoly_eq_zero_iff_exists_mulVec (A : Matrix ι ι ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ A.map Complex.ofReal *ᵥ v = z • v := by
  rw [aeval_charpoly_eq_zero_iff_mem_spectrum, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]

/-- Every complex root `z` of `A.charpoly` has real part at most `A.spectralBound`. -/
theorem le_spectralBound_of_aeval_charpoly {A : Matrix ι ι ℝ} {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) : z.re ≤ A.spectralBound :=
  re_le_spectralBound ((aeval_charpoly_eq_zero_iff_mem_spectrum A z).mp hz)

/-- On a nonempty finite index type, `A.spectralBound` is attained as the real part of a complex
root of `A.charpoly`. -/
theorem exists_aeval_charpoly_re_eq_spectralBound [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ z.re = A.spectralBound := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralBound A
  exact ⟨μ, (aeval_charpoly_eq_zero_iff_mem_spectrum A μ).mpr hμ, hre⟩

/-- On a nonempty finite index type, `A.spectralBound ≤ c` holds iff every complex root of
`A.charpoly` has real part at most `c`. -/
theorem spectralBound_le_iff [Nonempty ι] {A : Matrix ι ι ℝ} {c : ℝ} :
    A.spectralBound ≤ c ↔ ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z.re ≤ c :=
  ⟨fun h _ hz ↦ (le_spectralBound_of_aeval_charpoly hz).trans h, fun h ↦
    let ⟨z₀, hz₀, hre⟩ := exists_aeval_charpoly_re_eq_spectralBound A; hre ▸ h z₀ hz₀⟩

/-- Scaling `A` by a nonnegative real scalar `c ≥ 0` scales the spectral bound by `c`. -/
theorem spectralBound_smul_of_nonneg [Nonempty ι] (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).spectralBound = c * A.spectralBound := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, zero_mul]
    refine le_antisymm (spectralBound_le_iff.mpr fun z hz ↦ by
      rw [Matrix.charpoly_zero, map_pow, Polynomial.aeval_X,
        pow_eq_zero_iff Fintype.card_ne_zero] at hz; simp [hz]) ?_
    simpa using le_spectralBound_of_aeval_charpoly (A := (0 : Matrix ι ι ℝ)) (z := 0)
      (by rw [Matrix.charpoly_zero, map_pow, Polynomial.aeval_X, zero_pow Fintype.card_ne_zero])
  · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hroot : ∀ w : ℂ, Polynomial.aeval w (c • A).charpoly = 0 ↔
        Polynomial.aeval (w / c) A.charpoly = 0 := fun w ↦ by
      rw [aeval_charpoly_eq_zero_iff_exists_mulVec, aeval_charpoly_eq_zero_iff_exists_mulVec]
      refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
      rw [show (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal by ext i j; simp,
        smul_mulVec]
      refine ⟨fun h ↦ ?_, fun h ↦ by
        simpa [smul_smul, mul_div_cancel₀ _ hcC] using congrArg ((c : ℂ) • ·) h⟩
      have h' := congrArg ((c : ℂ)⁻¹ • ·) h
      rw [smul_smul, inv_mul_cancel₀ hcC, one_smul, smul_smul, mul_comm _ w] at h'
      simpa [div_eq_mul_inv] using h'
    refine le_antisymm (spectralBound_le_iff.mpr fun w hw ↦ ?_) ?_
    · have hle := le_spectralBound_of_aeval_charpoly ((hroot w).mp hw)
      have hre : (w / c).re = w.re / c := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm w _, Complex.re_ofReal_mul]; ring
      rw [hre, div_le_iff₀ hc_pos] at hle; linarith
    · obtain ⟨z, hz, hre⟩ := exists_aeval_charpoly_re_eq_spectralBound A
      simpa [Complex.re_ofReal_mul, hre] using le_spectralBound_of_aeval_charpoly
        ((hroot ((c : ℂ) * z)).mpr (by rw [mul_div_cancel_left₀ z hcC]; exact hz))

/-- The spectral bound of `Matrix.diagonal d` on a nonempty finite index type equals
`Finset.univ.sup' Finset.univ_nonempty d`. -/
theorem spectralBound_diagonal [Nonempty ι] (d : ι → ℝ) :
    (Matrix.diagonal d).spectralBound = Finset.univ.sup' Finset.univ_nonempty d := by
  have hroot : ∀ z : ℂ, Polynomial.aeval z (Matrix.diagonal d).charpoly = 0 ↔ ∃ i : ι, z = d i :=
    fun z ↦ by
      rw [Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff]
      simp [sub_eq_zero, Algebra.algebraMap_eq_smul_one]
  refine le_antisymm (spectralBound_le_iff.mpr fun z hz ↦ by
    obtain ⟨i, rfl⟩ := (hroot z).mp hz
    simpa only [Complex.ofReal_re] using Finset.le_sup' d (Finset.mem_univ i)) ?_
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  rw [hi₀]; simpa using le_spectralBound_of_aeval_charpoly ((hroot (d i₀)).mpr ⟨i₀, rfl⟩)

/-- If `A + s • 1` is entrywise nonnegative, then `A.spectralBound = perronRoot (A + s • 1) - s`. -/
theorem spectralBound_eq_perronRoot_sub_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ} {s : ℝ}
    (hB : (A + s • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg) :
    A.spectralBound = perronRoot (A + s • (1 : Matrix ι ι ℝ)) - s := by
  linarith [spectralBound_add_smul_one A s, (spectralBound_eq_perronRoot_of_nonneg hB).1]

/-- Every Metzler matrix on a nonempty finite index type admits an entrywise nonnegative eigenvector
in the standard simplex corresponding to its spectral bound. -/
theorem IsMetzler.exists_simplex_eigenvector_spectralBound [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ A *ᵥ v = A.spectralBound • v := by
  obtain ⟨_, w, hw0, hwne, hAw⟩ := hA.exists_mulVec_eq_smul_spectralBound
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hwne
  have hsum_pos : 0 < ∑ i, w i :=
    Finset.sum_pos' (fun i _ ↦ hw0 i) ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hw0 i₀) hi₀.symm⟩
  refine ⟨(∑ i, w i)⁻¹ • w, fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw0 i),
    by simp [← Finset.mul_sum, hsum_pos.ne'], ?_⟩
  rw [Matrix.mulVec_smul, hAw, smul_comm]

/-- **Perron–Frobenius spectral theorem for block-irreducible Metzler matrices** (simplex form):
for any block-irreducible Metzler matrix `A : Matrix ι ι ℝ`:
1. `A.spectralBound` is a simple root of `A.charpoly`;
2. there exists a unique nonnegative eigenvector `v` in the standard simplex for `A.spectralBound`,
   and every such eigenvector has strictly positive entries;
3. every complex root `z ≠ A.spectralBound` of `A.charpoly` satisfies `z.re < A.spectralBound`. -/
theorem IsMetzler.spectralBound_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) (hirr : A.IsBlockIrreducible) :
    A.charpoly.rootMultiplicity A.spectralBound = 1 ∧
      (∃! v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ A *ᵥ v = A.spectralBound • v) ∧
      (∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → A *ᵥ v = A.spectralBound • v →
        ∀ i, 0 < v i) ∧
      (∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z ≠ A.spectralBound →
        z.re < A.spectralBound) := by
  have _ : Nonempty ι := hirr.nonempty
  obtain ⟨_, _, u, hu_pos, hAu, huniq_pos⟩ :=
    hA.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr
  have hsum_u : 0 < ∑ i, u i := Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
  let v₀ : ι → ℝ := (∑ i, u i)⁻¹ • u
  have hv₀_pos : ∀ i, 0 < v₀ i := fun i ↦ mul_pos (inv_pos.mpr hsum_u) (hu_pos i)
  have hv₀_sum : ∑ i, v₀ i = 1 := by simp [v₀, ← Finset.mul_sum, hsum_u.ne']
  have hAv₀ : A *ᵥ v₀ = A.spectralBound • v₀ := by
    rw [Matrix.mulVec_smul, hAu, smul_comm]
  have huniq : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → A *ᵥ w = A.spectralBound • w →
      w = v₀ := fun w hw_nn hw_sum hAw ↦ by
    obtain ⟨c, rfl⟩ :=
      hA.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible hirr hv₀_pos hAv₀ hAw
    have hc1 : c = 1 := by simpa [← Finset.mul_sum, hv₀_sum] using hw_sum
    rw [hc1, one_smul]
  refine ⟨hA.rootMultiplicity_spectralBound_eq_one_of_isBlockIrreducible hirr,
    ⟨v₀, ⟨fun i ↦ (hv₀_pos i).le, hv₀_sum, hAv₀⟩, fun w ⟨h1, h2, h3⟩ ↦ huniq w h1 h2 h3⟩,
    fun w h1 h2 h3 i ↦ huniq w h1 h2 h3 ▸ hv₀_pos i, fun z hz hzne ↦ ?_⟩
  exact hA.re_lt_spectralBound_of_isBlockIrreducible hirr
    ((aeval_charpoly_eq_zero_iff_mem_spectrum A z).mp hz) hzne

private lemma continuous_coeff_prod {X κ : Type*} [TopologicalSpace X] (s : Finset κ)
    (P : κ → X → ℝ[X]) (hP : ∀ i ∈ s, ∀ m : ℕ, Continuous fun x ↦ (P i x).coeff m) :
    ∀ k : ℕ, Continuous fun x ↦ (∏ i ∈ s, P i x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    intro k
    rw [show (fun x ↦ (∏ i ∈ insert a s, P i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k, (P a x).coeff p.1 * (∏ i ∈ s, P i x).coeff p.2 from
      funext fun x ↦ by rw [Finset.prod_insert ha, Polynomial.coeff_mul]]
    exact continuous_finsetSum _ fun p _ ↦ (hP a (Finset.mem_insert_self a s) p.1).mul
      (ih (fun i hi m ↦ hP i (Finset.mem_insert_of_mem hi) m) p.2)

private lemma continuous_charpoly_coeff (k : ℕ) :
    Continuous fun A : Matrix ι ι ℝ ↦ A.charpoly.coeff k := by
  have hcharmat : ∀ (i j : ι) (m : ℕ),
      Continuous fun A : Matrix ι ι ℝ ↦ (Matrix.charmatrix A i j).coeff m := fun i j m ↦ by
    by_cases hij : i = j
    · subst hij
      rw [show (fun A : Matrix ι ι ℝ ↦ (Matrix.charmatrix A i i).coeff m) =
          fun A ↦ (X : ℝ[X]).coeff m - (if m = 0 then A i i else 0) by
        funext A; simp [Matrix.charmatrix_apply_eq, Polynomial.coeff_C]]
      by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte]
      · exact continuous_const.sub (continuous_apply_apply i i)
      · exact continuous_const
    · rw [show (fun A : Matrix ι ι ℝ ↦ (Matrix.charmatrix A i j).coeff m) =
          fun A ↦ -(if m = 0 then A i j else 0) by
        funext A; simp [Matrix.charmatrix_apply_ne, hij, Polynomial.coeff_C]]
      by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte]
      · exact (continuous_apply_apply i j).neg
      · exact continuous_const
  rw [show (fun A : Matrix ι ι ℝ ↦ A.charpoly.coeff k) =
      fun A ↦ ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : ι, Matrix.charmatrix A (σ i) i).coeff k by
    funext A; rw [Matrix.charpoly, Matrix.det_apply', ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Polynomial.coeff_intCast_mul]]
  exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
    (continuous_coeff_prod Finset.univ (fun i A ↦ Matrix.charmatrix A (σ i) i)
      (fun i _ m ↦ hcharmat (σ i) i m) k)

/-- **Global continuity of the spectral bound**: on a nonempty finite index type,
`A ↦ A.spectralBound` is continuous on `Matrix ι ι ℝ`. -/
theorem continuous_spectralBound [Nonempty ι] :
    Continuous (spectralBound (ι := ι)) := by
  set d := Fintype.card ι
  let kMax : Fin d := ⟨d - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let coeffMap : Matrix ι ι ℝ → (Fin d → ℂ) := fun A i ↦ (A.charpoly.coeff i.1 : ℂ)
  rw [show (spectralBound (ι := ι)) = fun A ↦ Complex.orderedRootRe d kMax (coeffMap A) by
    funext A
    have hpoly : A.charpoly.map Complex.ofRealHom = Polynomial.monicCoeffPoly (coeffMap A) := by
      have hnat : (A.charpoly.map Complex.ofRealHom).natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _),
          Matrix.charpoly_natDegree_eq_dim]
      ext m; rcases lt_trichotomy m d with hlt | rfl | hgt
      · rw [Polynomial.coeff_monicCoeffPoly_of_lt _ hlt, Polynomial.coeff_map]; rfl
      · rw [Polynomial.coeff_monicCoeffPoly_self, ← hnat, Polynomial.coeff_natDegree,
          (A.charpoly_monic.map Complex.ofRealHom).leadingCoeff]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hnat ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by simpa [Polynomial.natDegree_monicCoeffPoly] using hgt)]
    refine le_antisymm (spectralBound_le_iff.mpr fun z hz ↦ ?_) ?_
    · have hmem : z ∈ (Polynomial.monicCoeffPoly (coeffMap A)).roots := by
        rwa [← hpoly, ← aeval_charpoly_eq_zero_iff_mem_roots]
      set r := (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly (coeffMap A)).choose
      rw [← (Polynomial.exists_ofFn_eq_roots_monicCoeffPoly (coeffMap A)).choose_spec] at hmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
      obtain ⟨k, hk⟩ := Tuple.exists_sortedFun_eq (fun j ↦ (r j).re) i
      exact (show (r i).re = Complex.orderedRootRe d k (coeffMap A) by
          rw [Complex.orderedRootRe_def, hk]).trans_le
        (Complex.monotone_orderedRootRe (coeffMap A) (Fin.le_def.mpr (by dsimp [kMax]; omega)))
    · obtain ⟨z, hz_root, hre⟩ := Complex.exists_isRoot_re_eq_orderedRootRe d kMax (coeffMap A)
      exact hre ▸ le_spectralBound_of_aeval_charpoly <| by
        rw [aeval_charpoly_eq_zero_iff_mem_roots, hpoly,
          Polynomial.mem_roots (Polynomial.monicCoeffPoly_ne_zero _)]; exact hz_root]
  exact (Complex.continuous_orderedRootRe d kMax).comp
    (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_charpoly_coeff i.1))

end SpectralBoundCalculus

/-! ### 2. Kolmogorov conservation, eigenvalue dichotomy, and reducible kernel basis -/

section KolmogorovStructure

/-- A Kolmogorov matrix over a commutative ordered ring conserves coordinate sums under
`Matrix.mulVec`: `∑ i, (L *ᵥ v) i = 0`. -/
theorem IsKolmogorov.sum_mulVec {ι R : Type*} [Fintype ι] [CommRing R] [PartialOrder R]
    {L : Matrix ι ι R} (hL : L.IsKolmogorov) (v : ι → R) :
    ∑ i, (L *ᵥ v) i = 0 := by
  simp only [mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hL.colSum_eq_zero j, zero_mul]

/-- If `L *ᵥ v = lam • v` for a Kolmogorov matrix `L` over an ordered integral domain, then either
`lam = 0` or `∑ i, v i = 0`. -/
theorem IsKolmogorov.eigenvalue_zero_or_sum_eq_zero {ι R : Type*} [Fintype ι]
    [CommRing R] [PartialOrder R] [IsDomain R] {L : Matrix ι ι R} (hL : L.IsKolmogorov)
    {lam : R} {v : ι → R} (hv : L *ᵥ v = lam • v) :
    lam = 0 ∨ ∑ i, v i = 0 := by
  have hsum : ∑ i, (L *ᵥ v) i = lam * ∑ i, v i := by
    simp [hv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hL.sum_mulVec v, eq_comm] at hsum
  exact mul_eq_zero.mp hsum

/-- **Spectral and kernel structure of Kolmogorov matrices**: for any `L : Matrix ι ι ℝ` satisfying
`L.IsKolmogorov` on a nonempty finite index type, letting `k = L.charpoly.rootMultiplicity 0`:
1. `1 ≤ k` and `L.spectralBound = 0`;
2. every nonzero complex root `z` of `L.charpoly` satisfies `z.re < 0`;
3. `Module.finrank ℝ (LinearMap.ker L.mulVecLin) = k`;
4. `LinearMap.ker L.mulVecLin` admits a basis `p : Fin k → (ι → ℝ)` of probability vectors in the
   standard simplex (`∀ r i, 0 ≤ p r i`, `∑ i, p r i = 1`, `L *ᵥ p r = 0`);
5. if `L` is block-irreducible, then `k = 1`. -/
theorem IsKolmogorov.spectral_structure {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : Matrix ι ι ℝ} (hL : L.IsKolmogorov) :
    let k := L.charpoly.rootMultiplicity 0
    1 ≤ k ∧ L.spectralBound = 0 ∧
      (∀ z : ℂ, Polynomial.aeval z L.charpoly = 0 → z ≠ 0 → z.re < 0) ∧
      Module.finrank ℝ (LinearMap.ker L.mulVecLin) = k ∧
      (∃ p : Fin k → (ι → ℝ), LinearIndependent ℝ p ∧
        ∀ r, (∀ i, 0 ≤ p r i) ∧ ∑ i, p r i = 1 ∧ L *ᵥ p r = 0) ∧
      (L.IsBlockIrreducible → k = 1) := by
  classical
  dsimp only
  set k := L.charpoly.rootMultiplicity 0
  obtain ⟨nf⟩ := hL.exists_normalForm
  obtain ⟨hmult, hre_lt⟩ := nf.rootMultiplicity_zero_charpoly hL
  have hk_pos : 1 ≤ k := by rw [show k = nf.numClosed from hmult]; exact nf.numClosed_pos
  choose v hv_pos hv0 hv_sum hv_span using
    fun a : Fin nf.numClosed ↦ nf.exists_smul_closedBlock_of_mulVec_eq_zero hL a
  let p₀ : Fin nf.numClosed → (ι → ℝ) := fun a i ↦
    if hi : i ∈ nf.closedSet a then v a ⟨i, hi⟩ else 0
  have hp₀_nn : ∀ a i, 0 ≤ p₀ a i := fun a i ↦ by
    dsimp only [p₀]; split_ifs with hi
    · exact (hv_pos a ⟨i, hi⟩).le
    · exact le_rfl
  have hp₀_sum : ∀ a, ∑ i, p₀ a i = 1 := fun a ↦ by
    rw [← Finset.sum_add_sum_compl (nf.closedSet a) (p₀ a),
      show ∑ i ∈ (nf.closedSet a)ᶜ, p₀ a i = 0 from Finset.sum_eq_zero fun i hi ↦ by
        simp [p₀, Finset.mem_compl.mp hi], add_zero, ← Finset.sum_coe_sort (nf.closedSet a)]
    simpa [p₀] using hv_sum a
  have hp₀_eig : ∀ a, L *ᵥ p₀ a = 0 := fun a ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Finset.sum_add_sum_compl (nf.closedSet a) (fun j ↦ L i j * p₀ a j),
      show ∑ j ∈ (nf.closedSet a)ᶜ, L i j * p₀ a j = 0 from Finset.sum_eq_zero fun j hj ↦ by
        simp [p₀, Finset.mem_compl.mp hj], add_zero,
      ← Finset.sum_coe_sort (nf.closedSet a)]
    by_cases hi : i ∈ nf.closedSet a
    · have hcoe : ∑ j : ↥(nf.closedSet a), L i j.1 * p₀ a j.1 =
          ∑ j : ↥(nf.closedSet a), nf.closedBlock a ⟨i, hi⟩ j * v a j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [p₀]
      rw [hcoe]
      simpa [Matrix.mulVec, dotProduct] using congrFun (hv0 a) ⟨i, hi⟩
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [nf.apply_eq_zero_of_notMem_closedSet a hi j.2, zero_mul]
  let e : Fin k ≃ Fin nf.numClosed := Fin.castOrderIso hmult |>.toEquiv
  let p : Fin k → (ι → ℝ) := fun r ↦ p₀ (e r)
  have hp_lin : LinearIndependent ℝ p := Fintype.linearIndependent_iff.mpr fun g hg r ↦ by
    obtain ⟨i₀, hi₀_cl, hi₀_eq⟩ := nf.isClosed_closedSet (e r)
    have hi₀_mem : i₀ ∈ nf.closedSet (e r) := hi₀_eq ▸ self_mem_transitionClass L i₀
    have hgi₀ := congrFun hg i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi₀
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by
      have hne : e s ≠ e r := fun h ↦ hsr (e.injective h)
      have hi₀_not : i₀ ∉ nf.closedSet (e s) :=
        Finset.disjoint_right.mp (nf.pairwise_disjoint_closedSet hne) hi₀_mem
      simp [p, p₀, hi₀_not])
      (fun hr ↦ absurd (Finset.mem_univ r) hr), mul_eq_zero] at hgi₀
    exact hgi₀.resolve_right (by simpa [p, p₀, hi₀_mem] using (hv_pos (e r) ⟨i₀, hi₀_mem⟩).ne')
  have hker_span : LinearMap.ker L.mulVecLin = Submodule.span ℝ (Set.range p) := by
    refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hw
      have htr := (nf.apply_eq_zero_of_mulVec_eq_zero_transient hL hw).2
      let c : Fin nf.numClosed → ℝ := fun a ↦ ∑ j : ↥(nf.closedSet a), w j.1
      have hw_eq : w = ∑ r : Fin k, c (e r) • p r := by
        have heq0 : w = ∑ a : Fin nf.numClosed, c a • p₀ a := by
          ext i
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          rcases isClosedState_or_isTransientState L i with hcl | htr_i
          · obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff i).mpr hcl
            rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by
              have hi_not : i ∉ nf.closedSet a' :=
                Finset.disjoint_left.mp (nf.pairwise_disjoint_closedSet ha'.symm) ha
              simp [p₀, hi_not]) (fun ha_mem ↦ absurd (Finset.mem_univ a) ha_mem)]
            have hres := congrFun (hv_span a hw) ⟨i, ha⟩
            simp only [Pi.smul_apply, smul_eq_mul, p₀, ha, ↓reduceDIte] at hres ⊢
            dsimp only [c]; exact hres
          · rw [htr i htr_i, eq_comm]
            exact Finset.sum_eq_zero fun a _ ↦ by
              have hi_not : i ∉ nf.closedSet a := fun him ↦
                htr_i ((nf.mem_closedSet_iff i).mp ⟨a, him⟩)
              simp [p₀, hi_not]
        rw [heq0]
        exact (Equiv.sum_comp e (fun a ↦ c a • p₀ a)).symm
      rw [hw_eq]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply]
      exact hp₀_eig (e r)
  refine ⟨hk_pos, hL.spectralBound_eq_zero, fun z hz hz0 ↦
      hre_lt z ((aeval_charpoly_eq_zero_iff_mem_spectrum L z).mp hz) hz0,
    by rw [hker_span, finrank_span_eq_card hp_lin, Fintype.card_fin],
    ⟨p, hp_lin, fun r ↦ ⟨hp₀_nn (e r), hp₀_sum (e r), hp₀_eig (e r)⟩⟩,
    fun hirr ↦ ?_⟩
  have hsimp := hL.isSimpleEigenvalue_zero_of_isBlockIrreducible hirr
  rw [isSimpleEigenvalue_iff] at hsimp
  have hrm := rootMultiplicity_charpoly_ofReal L 0
  simpa [k] using hrm.symm.trans hsimp

end KolmogorovStructure

/-! ### 3. Diagonal perturbations: asymptotics, strict monotonicity, and strict convexity -/

section DiagonalPerturbation

section SmoothSpectralBranch

private lemma isSimpleRightLeftVec {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hM : A.IsMetzler) (hirr : A.IsBlockIrreducible) :
    ∃ (u v : ι → ℝ), (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      ∑ i, u i = 1 ∧ v ⬝ᵥ u = 1 ∧ A *ᵥ u = A.spectralBound • u ∧
      Aᵀ *ᵥ v = A.spectralBound • v ∧
      (∀ w : ι → ℝ, A *ᵥ w = A.spectralBound • w → ∃ c : ℝ, w = c • u) := by
  have _ : Nonempty ι := hirr.nonempty
  obtain ⟨_, _, u₀, hu₀_pos, hAu₀, _⟩ :=
    hM.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr
  have hsum_u : 0 < ∑ i, u₀ i := Finset.sum_pos (fun i _ ↦ hu₀_pos i) Finset.univ_nonempty
  let u : ι → ℝ := (∑ i, u₀ i)⁻¹ • u₀
  have hu : ∀ i, 0 < u i := fun i ↦ mul_pos (inv_pos.mpr hsum_u) (hu₀_pos i)
  have hAu : A *ᵥ u = A.spectralBound • u := by rw [Matrix.mulVec_smul, hAu₀, smul_comm]
  obtain ⟨_, _, v₀, hv₀_pos, hAv₀, _⟩ :=
    hM.transpose.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible
      (isBlockIrreducible_transpose_iff.mpr hirr)
  rw [spectralBound_transpose] at hAv₀
  have hdot_pos : 0 < v₀ ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv₀_pos i) (hu i)) Finset.univ_nonempty
  refine ⟨u, (v₀ ⬝ᵥ u)⁻¹ • v₀, hu, fun i ↦ mul_pos (inv_pos.mpr hdot_pos) (hv₀_pos i),
    by simp [u, ← Finset.mul_sum, hsum_u.ne'],
    by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hdot_pos.ne'], hAu,
    by rw [Matrix.mulVec_smul, hAv₀, smul_comm],
    fun w hw ↦ hM.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible hirr hu hAu hw⟩

private lemma linear_path_isMetzler_isBlockIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) (t : ℝ) :
    (L + t • Matrix.diagonal r).IsMetzler ∧ (L + t • Matrix.diagonal r).IsBlockIrreducible := by
  rw [show L + t • Matrix.diagonal r = L + Matrix.diagonal (t • r) by
    ext i j; by_cases hij : i = j <;> simp [hij],
    isMetzler_add_diagonal_iff, isBlockIrreducible_add_diagonal_iff]
  exact ⟨hM, hirr⟩

private lemma hasDerivAt_const_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • b) b t := by
  simpa using (hasDerivAt_id t).smul_const b

private lemma hasDerivAt_const_add_mul (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
  simpa [smul_eq_mul] using hasDerivAt_const_add_smul a b t

private lemma contDiffAt_spectralBound_linear_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) (t₀ : ℝ) :
    let g : ℝ → ℝ := fun t ↦ (L + t • Matrix.diagonal r).spectralBound
    ∃ u : ℝ → (ι → ℝ), ContDiffAt ℝ ∞ g t₀ ∧ ContDiffAt ℝ ∞ u t₀ ∧
      (∀ᶠ t in 𝓝 t₀, (∀ i, 0 < u t i) ∧ ∑ i, u t i = 1 ∧
        (L + t • Matrix.diagonal r) *ᵥ u t = g t • u t) := by
  have _ : Nonempty ι := hirr.nonempty
  let A : ℝ → Matrix ι ι ℝ := fun t ↦ L + t • Matrix.diagonal r
  let g : ℝ → ℝ := fun t ↦ (A t).spectralBound
  have hA := linear_path_isMetzler_isBlockIrreducible hM hirr r
  obtain ⟨u₀, v₀, hu₀, _, hu₀_sum, hv₀u₀, hAu₀, hAv₀, huniq₀⟩ :=
    isSimpleRightLeftVec (hA t₀).1 (hA t₀).2
  let F : ℝ × ((ι → ℝ) × ℝ) → (ι → ℝ) × ℝ :=
    fun p ↦ (A p.1 *ᵥ p.2.1 - p.2.2 • p.2.1, ∑ i, p.2.1 i - 1)
  have hF0 : F (t₀, (u₀, g t₀)) = (0, 0) := by
    ext i
    · change (A t₀ *ᵥ u₀) i - g t₀ * u₀ i = 0; rw [hAu₀]; simp [A, g]
    · simp [F, hu₀_sum]
  have hF_at : ContDiffAt ℝ ∞ F (t₀, (u₀, g t₀)) := (ContDiff.prodMk
    (contDiff_pi.mpr fun i ↦ (ContDiff.sum fun j _ ↦
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).mul
        ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).comp (contDiff_fst.comp contDiff_snd))).sub
      ((contDiff_snd.comp contDiff_snd).mul
        ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd))))
    ((ContDiff.sum fun i _ ↦
      (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp (contDiff_fst.comp contDiff_snd)).sub
      contDiff_const)).contDiffAt
  let DF2 : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ) :=
    fderiv ℝ F (t₀, (u₀, g t₀)) ∘L ContinuousLinearMap.inr ℝ ℝ ((ι → ℝ) × ℝ)
  have hDF2_apply : ∀ p : (ι → ℝ) × ℝ,
      DF2 p = (A t₀ *ᵥ p.1 - g t₀ • p.1 - p.2 • u₀, ∑ i, p.1 i) := fun p ↦ by
    let γ : ℝ → ℝ × ((ι → ℝ) × ℝ) := fun s ↦ (t₀, (u₀ + s • p.1, g t₀ + s * p.2))
    have hγ : HasDerivAt γ (0, p) 0 := (hasDerivAt_const (0 : ℝ) t₀).prodMk
      ((hasDerivAt_const_add_smul u₀ p.1 0).prodMk (hasDerivAt_const_add_mul (g t₀) p.2 0))
    have hγ0 : γ 0 = (t₀, (u₀, g t₀)) := by simp [γ]
    have hF_fd : HasFDerivAt F (fderiv ℝ F (t₀, (u₀, g t₀))) (γ 0) := by
      rw [hγ0]; exact (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hderiv_poly : HasDerivAt (fun s ↦ F (γ s))
        (A t₀ *ᵥ p.1 - g t₀ • p.1 - p.2 • u₀, ∑ i, p.1 i) 0 := by
      rw [show (fun s ↦ F (γ s)) = fun s ↦ (A t₀ *ᵥ u₀ - g t₀ • u₀ +
          s • (A t₀ *ᵥ p.1 - g t₀ • p.1 - p.2 • u₀) - (s ^ 2 * p.2) • p.1,
          (∑ i, u₀ i - 1) + s * ∑ i, p.1 i) by
        funext s; ext i
        · simp only [F, γ, mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, add_smul, smul_add]; ring
        · simp only [F, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]; ring]
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const_add_mul (∑ i, u₀ i - 1) (∑ i, p.1 i) 0)
      have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 * p.2) • p.1) 0 (0 : ℝ) := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const p.2).smul_const p.1
      exact ((hasDerivAt_const_add_smul (A t₀ *ᵥ u₀ - g t₀ • u₀)
        (A t₀ *ᵥ p.1 - g t₀ • p.1 - p.2 • u₀) 0).sub h2).congr_deriv (sub_zero _)
    exact (hderiv_poly.deriv.symm.trans (hF_fd.comp_hasDerivAt 0 hγ).deriv).symm
  have hDF2_inj : LinearMap.ker (DF2 : ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']; rintro ⟨du, dl⟩ h0
    have h12 := congrArg id (h0.symm.trans (hDF2_apply (du, dl))).symm
    have h1 : A t₀ *ᵥ du - g t₀ • du - dl • u₀ = 0 := congrArg Prod.fst h12
    have h2 : ∑ i, du i = 0 := congrArg Prod.snd h12
    have hdot := congrArg (v₀ ⬝ᵥ ·) h1
    rw [dotProduct_zero, dotProduct_sub, dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose,
      hAv₀, smul_dotProduct, dotProduct_smul, sub_self, zero_sub, neg_eq_zero, dotProduct_smul,
      hv₀u₀, smul_eq_mul, mul_one] at hdot
    subst hdot; rw [zero_smul, sub_zero, sub_eq_zero] at h1
    obtain ⟨c, rfl⟩ := huniq₀ du h1
    have hc0 : c = 0 := by simpa [← Finset.mul_sum, hu₀_sum] using h2
    subst hc0; simp
  have hDF2_inv : DF2.IsInvertible :=
    ⟨(LinearEquiv.ofBijective (DF2 : ((ι → ℝ) × ℝ) →ₗ[ℝ] ((ι → ℝ) × ℝ))
      ⟨LinearMap.ker_eq_bot.mp hDF2_inj,
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hDF2_inj)⟩
      ).toContinuousLinearEquiv, rfl⟩
  let ψ := hF_at.implicitFunction (by simp) hDF2_inv
  have hψ_cd : ContDiffAt ℝ ∞ ψ t₀ := hF_at.contDiffAt_implicitFunction (by simp) hDF2_inv
  have hψ_self : ψ t₀ = (u₀, g t₀) := hF_at.implicitFunction_apply_self (by simp) hDF2_inv
  have hψ_ev : ∀ᶠ t in 𝓝 t₀, F (t, ψ t) = (0, 0) := by
    simpa [hF0] using hF_at.eventually_apply_implicitFunction (by simp) hDF2_inv
  have hψ_pos : ∀ᶠ t in 𝓝 t₀, ∀ i : ι, 0 < (ψ t).1 i := by
    rw [eventually_all]; intro i
    have hpos0 : 0 < (ψ t₀).1 i := by rw [hψ_self]; exact hu₀ i
    exact (((continuous_apply i).comp continuous_fst).continuousAt.comp
      hψ_cd.continuousAt).eventually (lt_mem_nhds hpos0)
  have hψ_eq : (fun t ↦ (ψ t).2) =ᶠ[𝓝 t₀] g := by
    filter_upwards [hψ_ev, hψ_pos] with t htF hpos
    have hAt : A t *ᵥ (ψ t).1 = (ψ t).2 • (ψ t).1 := sub_eq_zero.mp (congrArg Prod.fst htF)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hne : (ψ t).1 ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hpos i₀).ne'⟩
    obtain ⟨_, _, _, _, _, huniq_t⟩ :=
      (hA t).1.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible (hA t).2
    exact (huniq_t (ψ t).1 (ψ t).2 (fun i ↦ (hpos i).le) hne hAt).1
  refine ⟨fun t ↦ (ψ t).1, (contDiffAt_snd.comp t₀ hψ_cd).congr_of_eventuallyEq hψ_eq.symm,
    contDiffAt_fst.comp t₀ hψ_cd, ?_⟩
  filter_upwards [hψ_pos, hψ_ev, hψ_eq] with t hpos htF hgt
  refine ⟨hpos, sub_eq_zero.mp (congrArg Prod.snd htF), ?_⟩
  have hAt : A t *ᵥ (ψ t).1 = (ψ t).2 • (ψ t).1 := sub_eq_zero.mp (congrArg Prod.fst htF)
  rwa [hgt] at hAt

private lemma hasDerivAt_mulVec_linear_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (r : ι → ℝ) {q : ℝ → (ι → ℝ)} {q' : ι → ℝ} {t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ (L + s • Matrix.diagonal r) *ᵥ q s)
      ((L + t • Matrix.diagonal r) *ᵥ q' + Matrix.diagonal r *ᵥ q t) t := by
  rw [hasDerivAt_pi]; intro i
  refine (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_const_add_mul (L i j) (Matrix.diagonal r i j) t).mul
      ((hasDerivAt_pi.mp hq) j)).congr_deriv ?_
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]

private lemma balanced_sum_sq_eq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, W i j = 0) (hcol : ∀ j, ∑ i, W i j = 0) (x : ι → ℝ) :
    ∑ i, ∑ j, W i j * (x i - x j) ^ 2 = -2 * ∑ i, ∑ j, W i j * x i * x j := by
  simp_rw [show ∀ i j, W i j * (x i - x j) ^ 2 =
    x i ^ 2 * W i j - 2 * (W i j * x i * x j) + x j ^ 2 * W i j from fun i j ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow,
    mul_zero, Finset.sum_const_zero, zero_sub]
  have h2 : ∑ i, ∑ j, x j ^ 2 * W i j = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congrArg (x j ^ 2 * ·) (hcol j); rwa [Finset.mul_sum, mul_zero] at hj
  rw [h2, add_zero]
  linarith [show (∑ i, ∑ j, 2 * (W i j * x i * x j)) = 2 * ∑ i, ∑ j, W i j * x i * x j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm]

private lemma hasDerivAt_and_secondDeriv_linear_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) (t₀ : ℝ) :
    let g : ℝ → ℝ := fun t ↦ (L + t • Matrix.diagonal r).spectralBound
    ContDiffAt ℝ ∞ g t₀ ∧
      (∀ u₀ v₀ : ι → ℝ, (∀ i, 0 < u₀ i) → (∀ i, 0 < v₀ i) → v₀ ⬝ᵥ u₀ = 1 →
        (L + t₀ • Matrix.diagonal r) *ᵥ u₀ = g t₀ • u₀ →
        (L + t₀ • Matrix.diagonal r)ᵀ *ᵥ v₀ = g t₀ • v₀ →
        deriv g t₀ = ∑ i, v₀ i * u₀ i * r i ∧
          ((∃ i j, r i ≠ r j) → 0 < deriv (deriv g) t₀)) := by
  have _ : Nonempty ι := hirr.nonempty
  let A : ℝ → Matrix ι ι ℝ := fun t ↦ L + t • Matrix.diagonal r
  let g : ℝ → ℝ := fun t ↦ (A t).spectralBound
  obtain ⟨u, hg_cd, hu_cd, hev⟩ := contDiffAt_spectralBound_linear_path hM hirr r t₀
  refine ⟨hg_cd, fun u₀ v₀ hu₀ hv₀ hvu hAu₀ hAv₀ ↦ ?_⟩
  have hev0 := hev.self_of_nhds
  have hAt₀ := linear_path_isMetzler_isBlockIrreducible hM hirr r t₀
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hAu₀_eq : (A t₀) *ᵥ u₀ = (A t₀).spectralBound • u₀ := hAu₀
  obtain ⟨c_rel, hc_rel⟩ :=
    hAt₀.1.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible hAt₀.2 hu₀ hAu₀_eq hev0.2.2
  have hc_rel_pos : 0 < c_rel := by
    have hi := congrFun hc_rel i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact pos_of_mul_pos_left (hi ▸ hev0.1 i₀) (hu₀ i₀).le
  let w : ℝ → (ι → ℝ) := fun t ↦ c_rel⁻¹ • u t
  have hw_cd : ContDiffAt ℝ ∞ w t₀ := hu_cd.const_smul c_rel⁻¹
  have hw_t₀ : w t₀ = u₀ := by
    simp only [w, hc_rel, smul_smul, inv_mul_cancel₀ hc_rel_pos.ne', one_smul]
  have hw_ev : ∀ᶠ t in 𝓝 t₀, (∀ i, 0 < w t i) ∧ ∑ i, w t i = c_rel⁻¹ ∧
      (L + t • Matrix.diagonal r) *ᵥ w t = g t • w t := hev.mono fun t ⟨ht1, ht2, ht3⟩ ↦
    ⟨fun i ↦ mul_pos (inv_pos.mpr hc_rel_pos) (ht1 i),
      by simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ht2, mul_one],
      by rw [mulVec_smul, ht3, smul_comm]⟩
  let F : ℝ → (ι → ℝ) := fun t ↦ (L + t • Matrix.diagonal r) *ᵥ w t - g t • w t
  have hF_ev : F =ᶠ[𝓝 t₀] 0 := hw_ev.mono fun t ht ↦ sub_eq_zero.mpr ht.2.2
  have heq1 : (L + t₀ • Matrix.diagonal r) *ᵥ deriv w t₀ + Matrix.diagonal r *ᵥ u₀ -
      (deriv g t₀ • u₀ + g t₀ • deriv w t₀) = 0 :=
    ((((hasDerivAt_mulVec_linear_path L r (hw_cd.differentiableAt (by simp)).hasDerivAt).sub
      ((hg_cd.differentiableAt (by simp)).hasDerivAt.smul
        (hw_cd.differentiableAt (by simp)).hasDerivAt)).congr_deriv
      (by rw [hw_t₀, add_comm (deriv g t₀ • u₀)])).deriv.symm.trans
      (hF_ev.deriv_eq.trans (by simp)))
  have hcanc_v : ∀ z : ι → ℝ,
      v₀ ⬝ᵥ ((L + t₀ • Matrix.diagonal r) *ᵥ z - g t₀ • z) = 0 := fun z ↦ by
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, hAv₀, smul_dotProduct,
      dotProduct_smul, sub_self]
  have hdiag_dot : ∀ z : ι → ℝ, v₀ ⬝ᵥ (Matrix.diagonal r *ᵥ z) = ∑ i, v₀ i * z i * r i := fun z ↦ by
    simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdg : deriv g t₀ = ∑ i, v₀ i * u₀ i * r i := by
    have hdot := congrArg (v₀ ⬝ᵥ ·) heq1
    rw [show v₀ ⬝ᵥ ((L + t₀ • Matrix.diagonal r) *ᵥ deriv w t₀ + Matrix.diagonal r *ᵥ u₀ -
        (deriv g t₀ • u₀ + g t₀ • deriv w t₀)) =
        v₀ ⬝ᵥ ((L + t₀ • Matrix.diagonal r) *ᵥ deriv w t₀ - g t₀ • deriv w t₀) +
          v₀ ⬝ᵥ (Matrix.diagonal r *ᵥ u₀) - deriv g t₀ * (v₀ ⬝ᵥ u₀) by
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring,
      hcanc_v, zero_add, hdiag_dot, hvu, mul_one, dotProduct_zero, sub_eq_zero] at hdot
    exact hdot.symm
  refine ⟨hdg, fun hne ↦ ?_⟩
  let G : ℝ → (ι → ℝ) := fun t ↦
    (L + t • Matrix.diagonal r) *ᵥ deriv w t + Matrix.diagonal r *ᵥ w t -
      (deriv g t • w t + g t • deriv w t)
  have hG_ev : G =ᶠ[𝓝 t₀] 0 := by
    filter_upwards [hF_ev.deriv, (hw_cd.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).eventually
      (by simp), (hg_cd.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
      with t hdt hwt hgt
    have hF_dt : HasDerivAt F (G t) t :=
      ((hasDerivAt_mulVec_linear_path L r (hwt.differentiableAt (by norm_num)).hasDerivAt).sub
        ((hgt.differentiableAt (by norm_num)).hasDerivAt.smul
          (hwt.differentiableAt (by norm_num)).hasDerivAt)).congr_deriv
        (by dsimp only [G]; rw [add_comm (deriv g t • w t)])
    exact hF_dt.deriv.symm.trans (by simpa using hdt)
  let rhs2 : ι → ℝ :=
    ((L + t₀ • Matrix.diagonal r) *ᵥ deriv (deriv w) t₀ + Matrix.diagonal r *ᵥ deriv w t₀) +
      Matrix.diagonal r *ᵥ deriv w t₀ -
      ((deriv (deriv g) t₀ • u₀ + deriv g t₀ • deriv w t₀) +
        (deriv g t₀ • deriv w t₀ + g t₀ • deriv (deriv w) t₀))
  have hG_hasDeriv : HasDerivAt G rhs2 t₀ := by
    have hw1 := (hw_cd.differentiableAt (by simp)).hasDerivAt
    have hw2 := ((hw_cd.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
    have hg1 := (hg_cd.differentiableAt (by simp)).hasDerivAt
    have hg2 := ((hg_cd.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
    have hdiag_w : HasDerivAt (fun s ↦ Matrix.diagonal r *ᵥ w s)
        (Matrix.diagonal r *ᵥ deriv w t₀) t₀ := by
      rw [hasDerivAt_pi]; intro i
      simpa [mulVec_diagonal] using ((hasDerivAt_pi.mp hw1) i).const_mul (r i)
    refine (((hasDerivAt_mulVec_linear_path L r hw2).add hdiag_w).sub
      ((hg2.smul hw1).add (hg1.smul hw2))).congr_deriv ?_
    rw [hw_t₀]; ext i
    simp only [rhs2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have heq2 : rhs2 = 0 := hG_hasDeriv.deriv.symm.trans (hG_ev.deriv_eq.trans (by simp))
  have hg2_eq : deriv (deriv g) t₀ = 2 * ∑ i, v₀ i * (r i - deriv g t₀) * deriv w t₀ i := by
    have hdot := congrArg (v₀ ⬝ᵥ ·) heq2
    rw [show v₀ ⬝ᵥ rhs2 =
        v₀ ⬝ᵥ ((L + t₀ • Matrix.diagonal r) *ᵥ deriv (deriv w) t₀ - g t₀ • deriv (deriv w) t₀) +
        2 * (v₀ ⬝ᵥ (Matrix.diagonal r *ᵥ deriv w t₀) - deriv g t₀ * (v₀ ⬝ᵥ deriv w t₀)) -
        deriv (deriv g) t₀ * (v₀ ⬝ᵥ u₀) by
      simp only [rhs2, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring,
      hcanc_v, zero_add, hdiag_dot, hvu, mul_one, dotProduct_zero, sub_eq_zero] at hdot
    exact hdot.symm.trans (by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
  set M : Matrix ι ι ℝ := L + t₀ • Matrix.diagonal r - g t₀ • (1 : Matrix ι ι ℝ)
  set x : ι → ℝ := fun i ↦ deriv w t₀ i / u₀ i
  have hx_mul : ∀ i, deriv w t₀ i = x i * u₀ i := fun i ↦ (div_mul_cancel₀ _ (hu₀ i).ne').symm
  have hM_row_mul : ∀ i, (M *ᵥ deriv w t₀) i = -(r i - deriv g t₀) * u₀ i := fun i ↦ by
    have hi := congrFun heq1 i
    simp only [M, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulVec_diagonal, Pi.zero_apply] at hi ⊢; linarith
  let W : Matrix ι ι ℝ := Matrix.of fun i j ↦ v₀ i * M i j * u₀ j
  have hW_row : ∀ i, ∑ j, W i j = 0 := fun i ↦ by
    have hMu : (M *ᵥ u₀) i = 0 := by
      rw [show M = L + t₀ • Matrix.diagonal r - g t₀ • (1 : Matrix ι ι ℝ) from rfl,
        sub_mulVec, smul_mulVec, one_mulVec, hAu₀, sub_self, Pi.zero_apply]
    rw [show ∑ j, W i j = v₀ i * (M *ᵥ u₀) i by
      simp only [W, Matrix.of_apply, mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring, hMu, mul_zero]
  have hW_col : ∀ j, ∑ i, W i j = 0 := fun j ↦ by
    have hvM : (Mᵀ *ᵥ v₀) j = 0 := by
      rw [show Mᵀ = (L + t₀ • Matrix.diagonal r)ᵀ - g t₀ • (1 : Matrix ι ι ℝ) from by
          simp [M, transpose_sub, transpose_smul, transpose_one],
        sub_mulVec, smul_mulVec, one_mulVec, hAv₀, sub_self, Pi.zero_apply]
    rw [show ∑ i, W i j = u₀ j * (Mᵀ *ᵥ v₀) j by
      simp only [W, Matrix.of_apply, mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_apply]; ring, hvM, mul_zero]
  have hg2_sq : deriv (deriv g) t₀ = ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
    rw [balanced_sum_sq_eq W hW_row hW_col x, hg2_eq,
      show -2 * ∑ i, ∑ j, W i j * x i * x j =
        2 * ∑ i, v₀ i * (r i - deriv g t₀) * deriv w t₀ i by
      have hrow_sum : ∀ i, ∑ j, W i j * x i * x j = v₀ i * x i * (M *ᵥ deriv w t₀) i := fun i ↦ by
        simp only [W, Matrix.of_apply, mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hx_mul j]; ring
      simp_rw [hrow_sum, hM_row_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_mul i]; ring]
  have hterm_nn : ∀ i j : ι, 0 ≤ W i j * (x i - x j) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hv₀ i).le (by simpa [M, hij] using hM i j hij))
        (hu₀ j).le) (sq_nonneg _)
  refine lt_of_le_of_ne (hg2_sq ▸ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn i j) fun hzero ↦ ?_
  rw [← hzero] at hg2_sq
  have hall0 : ∀ i j : ι, W i j * (x i - x j) ^ 2 = 0 := fun i j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn i j).mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)).mp hg2_sq.symm i
          (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hstep : ∀ i j : ι, i ≠ j → 0 < L i j → x i = x j := fun i j hij hLij ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall0 i j)).resolve_left
      (mul_pos (mul_pos (hv₀ i) (by simpa [M, hij] using hLij)) (hu₀ j)).ne'))
  have hx_const : ∀ i j : ι, x i = x j := fun i j ↦ by
    induction hirr.forall_reflTransGen_ne_and_pos (fun a b hij ↦ hM a b hij) i j with
    | refl => rfl
    | @tail b c _ hbc ih => exact ih.trans (hstep b c hbc.1 hbc.2)
  have hdw_eq : deriv w t₀ = x i₀ • u₀ := by ext i; rw [hx_mul i, hx_const i i₀]; rfl
  have hdw_sum : ∑ i, deriv w t₀ i = 0 := by
    have hdsum1 : HasDerivAt (fun t ↦ ∑ i, w t i) (∑ i, deriv w t₀ i) t₀ :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_pi.mp (hw_cd.differentiableAt (by simp)).hasDerivAt) i
    have hsum_ev : (fun t ↦ ∑ i, w t i) =ᶠ[𝓝 t₀] (fun _ ↦ c_rel⁻¹) :=
      hw_ev.mono fun t ht ↦ ht.2.1
    exact hdsum1.deriv.symm.trans (hsum_ev.deriv_eq.trans (by simp))
  have hc0 : x i₀ = 0 := (mul_eq_zero.mp (by
    simpa [hdw_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using hdw_sum)).resolve_right
      (Finset.sum_pos (fun i _ ↦ hu₀ i) Finset.univ_nonempty).ne'
  have hr_eq : ∀ i, r i = deriv g t₀ := fun i ↦ by
    have h0 := hM_row_mul i; rw [hdw_eq, hc0, zero_smul, mulVec_zero, Pi.zero_apply] at h0
    linarith [(mul_eq_zero.mp h0.symm).resolve_right (hu₀ i).ne']
  obtain ⟨i, j, hij⟩ := hne; exact hij ((hr_eq i).trans (hr_eq j).symm)

end SmoothSpectralBranch

section PerturbationAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant potential invariance: if `r` is constant with value `c` and `L` is a Kolmogorov
matrix, then `(Matrix.diagonal r + m • L).spectralBound = c` for all `m ≥ 0`. -/
theorem spectralBound_diagonal_add_smul_const [Nonempty ι] {L : Matrix ι ι ℝ}
    (hL : L.IsKolmogorov) {r : ι → ℝ} {c : ℝ} (hr : ∀ i, r i = c) {m : ℝ} (hm : 0 ≤ m) :
    (Matrix.diagonal r + m • L).spectralBound = c := by
  rw [show Matrix.diagonal r = c • (1 : Matrix ι ι ℝ) by
    ext i j; by_cases hij : i = j <;> simp [hij, hr],
    add_comm, spectralBound_add_smul_one, spectralBound_smul_of_nonneg L hm,
    hL.spectralBound_eq_zero, mul_zero, zero_add]

/-- Small-migration limit: as `m → 0⁺`, `(Matrix.diagonal r + m • L).spectralBound` converges to
`Finset.univ.sup' Finset.univ_nonempty r`. -/
theorem tendsto_spectralBound_diagonal_add_smul_zero [Nonempty ι] (L : Matrix ι ι ℝ) (r : ι → ℝ) :
    Tendsto (fun m : ℝ ↦ (Matrix.diagonal r + m • L).spectralBound) (𝓝[>] 0)
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty r)) := by
  rw [← spectralBound_diagonal r]
  exact ((by simpa [Function.comp_def, zero_smul, add_zero] using (continuous_spectralBound.comp
    (continuous_const.add (continuous_id.smul continuous_const))).tendsto (0 : ℝ) :
    Tendsto (fun m : ℝ ↦ (Matrix.diagonal r + m • L).spectralBound) (𝓝 0) _)).mono_left
    nhdsWithin_le_nhds

private lemma perspective_diagonal_add_smul [Nonempty ι] (L : Matrix ι ι ℝ) (r : ι → ℝ)
    {m : ℝ} (hm : 0 < m) :
    (Matrix.diagonal r + m • L).spectralBound =
      m * (L + m⁻¹ • Matrix.diagonal r).spectralBound := by
  rw [show Matrix.diagonal r + m • L = m • (L + m⁻¹ • Matrix.diagonal r) by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_comm],
    spectralBound_smul_of_nonneg _ hm.le]

/-- Large-migration averaging limit: for a block-irreducible Kolmogorov matrix `L` with positive
simplex nullvector `q`, `(Matrix.diagonal r + m • L).spectralBound → ∑ i, q i * r i` as
`m → ∞`. -/
theorem tendsto_spectralBound_diagonal_add_smul_atTop [Nonempty ι] {L : Matrix ι ι ℝ}
    (hL : L.IsKolmogorov) (hirr : L.IsBlockIrreducible) {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i, q i = 1) (hLq : L *ᵥ q = 0) (r : ι → ℝ) :
    Tendsto (fun m : ℝ ↦ (Matrix.diagonal r + m • L).spectralBound) atTop
      (𝓝 (∑ i, q i * r i)) := by
  let g : ℝ → ℝ := fun t ↦ (L + t • Matrix.diagonal r).spectralBound
  have hg_cd := (hasDerivAt_and_secondDeriv_linear_path hL.isMetzler hirr r 0).1
  have hL0 := hL.spectralBound_eq_zero
  have hT_ones : Lᵀ *ᵥ (fun _ ↦ 1) = 0 := by
    rw [← vecMul_transpose]; exact hL.vecMul_ones_eq_zero
  have hdg0 : deriv g 0 = ∑ i, q i * r i := by
    simpa using ((hasDerivAt_and_secondDeriv_linear_path hL.isMetzler hirr r 0).2 q (fun _ ↦ 1)
      hq_pos (fun _ ↦ one_pos) (by simpa [dotProduct] using hq_sum) (by simpa [hL0] using hLq)
      (by simpa [hL0] using hT_ones)).1
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    simpa [g, smul_eq_mul, zero_add] using
      (hg_cd.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero_right
  rw [show g 0 = 0 by simpa [g] using hL0, hdg0] at hslope
  refine (hslope.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  simp only [Function.comp_def, inv_inv, sub_zero, perspective_diagonal_add_smul L r hm, g]

/-- Smoothness (`ContDiffAt ℝ ∞`) of `m ↦ (Matrix.diagonal r + m • L).spectralBound` on
`m > 0`. -/
theorem contDiffAt_spectralBound_diagonal_add_smul [Nonempty ι] {L : Matrix ι ι ℝ}
    (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) {m : ℝ} (hm : 0 < m) :
    ContDiffAt ℝ ∞ (fun x : ℝ ↦ (Matrix.diagonal r + x • L).spectralBound) m := by
  have hg_cd := (hasDerivAt_and_secondDeriv_linear_path hM hirr r m⁻¹).1
  refine (contDiffAt_id.mul (hg_cd.comp m (contDiffAt_inv ℝ hm.ne'))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hm] with x hx; exact perspective_diagonal_add_smul L r hx

/-- Differentiability of `m ↦ (Matrix.diagonal r + m • L).spectralBound` at every `m > 0`. -/
theorem differentiableAt_spectralBound_diagonal_add_smul [Nonempty ι] {L : Matrix ι ι ℝ}
    (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) {m : ℝ} (hm : 0 < m) :
    DifferentiableAt ℝ (fun x : ℝ ↦ (Matrix.diagonal r + x • L).spectralBound) m :=
  (contDiffAt_spectralBound_diagonal_add_smul hM hirr r hm).differentiableAt (by simp)

/-- Second-order differentiability of `m ↦ (Matrix.diagonal r + m • L).spectralBound` on
`m > 0`. -/
theorem differentiableAt_deriv_spectralBound_diagonal_add_smul [Nonempty ι] {L : Matrix ι ι ℝ}
    (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) {m : ℝ} (hm : 0 < m) :
    DifferentiableAt ℝ (deriv fun x : ℝ ↦ (Matrix.diagonal r + x • L).spectralBound) m :=
  ((contDiffAt_spectralBound_diagonal_add_smul hM hirr r hm).derivWithin
    (m := ∞) (by simp)).differentiableAt (by simp)

private lemma deriv_formulas_diagonal_add_smul [Nonempty ι] {L : Matrix ι ι ℝ}
    (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) (r : ι → ℝ) {m : ℝ} (hm : 0 < m) :
    let f : ℝ → ℝ := fun x ↦ (Matrix.diagonal r + x • L).spectralBound
    let g : ℝ → ℝ := fun t ↦ (L + t • Matrix.diagonal r).spectralBound
    deriv f m = g m⁻¹ - m⁻¹ * deriv g m⁻¹ ∧
      deriv (deriv f) m = m⁻¹ ^ 3 * deriv (deriv g) m⁻¹ := by
  let f : ℝ → ℝ := fun x ↦ (Matrix.diagonal r + x • L).spectralBound
  let g : ℝ → ℝ := fun t ↦ (L + t • Matrix.diagonal r).spectralBound
  have hg_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ g t := fun t ↦
    (hasDerivAt_and_secondDeriv_linear_path hM hirr r t).1
  have hdf_ev : deriv f =ᶠ[𝓝 m] fun x ↦ g x⁻¹ - x⁻¹ * deriv g x⁻¹ := by
    filter_upwards [Ioi_mem_nhds hm] with x (hx : 0 < x)
    have hf_ev_x : f =ᶠ[𝓝 x] fun y ↦ y * g y⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact perspective_diagonal_add_smul L r hy
    have hprod : HasDerivAt (fun y : ℝ ↦ y * g y⁻¹)
        (1 * g x⁻¹ + x * (deriv g x⁻¹ * -(x ^ 2)⁻¹)) x :=
      (hasDerivAt_id x).mul (((hg_cd x⁻¹).differentiableAt (by simp)).hasDerivAt.comp x
        (hasDerivAt_inv hx.ne'))
    exact (hf_ev_x.deriv_eq).trans (by rw [hprod.deriv]; field_simp [hx.ne']; ring)
  have hinv_at := hasDerivAt_inv hm.ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ g x⁻¹ - x⁻¹ * deriv g x⁻¹)
      (deriv g m⁻¹ * -(m ^ 2)⁻¹ -
        (-(m ^ 2)⁻¹ * deriv g m⁻¹ + m⁻¹ * (deriv (deriv g) m⁻¹ * -(m ^ 2)⁻¹))) m :=
    (((hg_cd m⁻¹).differentiableAt (by simp)).hasDerivAt.comp m hinv_at).sub (hinv_at.mul
      ((((hg_cd m⁻¹).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt.comp
        m hinv_at))
  exact ⟨hdf_ev.self_of_nhds,
    (hdf_ev.deriv_eq).trans (by rw [hsub.deriv]; field_simp [hm.ne']; ring)⟩

private lemma deriv_deriv_linear_path_pos {L : Matrix ι ι ℝ} (hM : L.IsMetzler)
    (hirr : L.IsBlockIrreducible) {r : ι → ℝ} (hr : ∃ i j, r i ≠ r j) (t : ℝ) :
    0 < deriv (deriv fun s : ℝ ↦ (L + s • Matrix.diagonal r).spectralBound) t := by
  have hAt := linear_path_isMetzler_isBlockIrreducible hM hirr r t
  obtain ⟨u₀, v₀, hu₀, hv₀, _, hvu, hAu₀, hAv₀, _⟩ := isSimpleRightLeftVec hAt.1 hAt.2
  exact ((hasDerivAt_and_secondDeriv_linear_path hM hirr r t).2 u₀ v₀ hu₀ hv₀ hvu hAu₀ hAv₀).2 hr

/-- **Strict convexity of the perturbed spectral bound**: if `L` is block-irreducible Metzler and
`r : ι → ℝ` is nonconstant, then `deriv (deriv f) m > 0` for all `m > 0`. -/
theorem deriv_deriv_spectralBound_diagonal_add_smul_pos [Nonempty ι] {L : Matrix ι ι ℝ}
    (hM : L.IsMetzler) (hirr : L.IsBlockIrreducible) {r : ι → ℝ} (hr : ∃ i j, r i ≠ r j)
    {m : ℝ} (hm : 0 < m) :
    0 < deriv (deriv fun x : ℝ ↦ (Matrix.diagonal r + x • L).spectralBound) m := by
  rw [(deriv_formulas_diagonal_add_smul hM hirr r hm).2]
  exact mul_pos (pow_pos (inv_pos.mpr hm) 3) (deriv_deriv_linear_path_pos hM hirr hr m⁻¹)

/-- **Strict monotonicity (decreasing) of the perturbed spectral bound**: if `L` is a
block-irreducible Kolmogorov matrix and `r : ι → ℝ` is nonconstant, then `deriv f m < 0` for all
`m > 0`. -/
theorem deriv_spectralBound_diagonal_add_smul_neg [Nonempty ι] {L : Matrix ι ι ℝ}
    (hL : L.IsKolmogorov) (hirr : L.IsBlockIrreducible) {r : ι → ℝ} (hr : ∃ i j, r i ≠ r j)
    {m : ℝ} (hm : 0 < m) :
    deriv (fun x : ℝ ↦ (Matrix.diagonal r + x • L).spectralBound) m < 0 := by
  let g : ℝ → ℝ := fun t ↦ (L + t • Matrix.diagonal r).spectralBound
  rw [show deriv (fun x : ℝ ↦ (Matrix.diagonal r + x • L).spectralBound) m =
      g m⁻¹ - m⁻¹ * deriv g m⁻¹ from (deriv_formulas_diagonal_add_smul hL.isMetzler hirr r hm).1]
  have hg_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ g t := fun t ↦
    (hasDerivAt_and_secondDeriv_linear_path hL.isMetzler hirr r t).1
  have hm_inv_pos : 0 < m⁻¹ := inv_pos.mpr hm
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g (deriv g) hm_inv_pos
    (fun t _ ↦ (hg_cd t).differentiableAt (by simp) |>.continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_cd t).differentiableAt (by simp) |>.hasDerivAt)
  have hgt_eq : g m⁻¹ = m⁻¹ * deriv g ξ := by
    rw [show g 0 = 0 by simpa [g] using hL.spectralBound_eq_zero,
      sub_zero, sub_zero] at hmv; linarith [(eq_div_iff hm_inv_pos.ne').mp hmv]
  have hξ_lt : deriv g ξ < deriv g m⁻¹ :=
    (strictMono_of_deriv_pos fun t ↦ deriv_deriv_linear_path_pos hL.isMetzler hirr hr t) hξ.2
  rw [hgt_eq]; nlinarith

end PerturbationAPI

end DiagonalPerturbation

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete `Fin 2` block-irreducible Kolmogorov matrix `[[-1, 1], [1, -1]]`. -/
noncomputable def finTwoKolmogorovWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]

/-- Entry evaluation for `Matrix.finTwoKolmogorovWitness`. -/
@[simp]
theorem finTwoKolmogorovWitness_apply (i j : Fin 2) :
    finTwoKolmogorovWitness i j = if i = j then (-1 : ℝ) else 1 := by
  fin_cases i <;> fin_cases j <;> simp [finTwoKolmogorovWitness]

/-- Properties of `Matrix.finTwoKolmogorovWitness`: Kolmogorov, block-irreducible, spectral bound
`0`, simple zero root, and for `r = ![2, 0]` endpoint limits `2` and `1` with `f' < 0 < f''` on
`(0, ∞)`. -/
theorem finTwoKolmogorovWitness_properties :
    finTwoKolmogorovWitness.IsKolmogorov ∧ finTwoKolmogorovWitness.IsBlockIrreducible ∧
      finTwoKolmogorovWitness.spectralBound = 0 ∧
      finTwoKolmogorovWitness.charpoly.rootMultiplicity 0 = 1 ∧
      (let r : Fin 2 → ℝ := ![2, 0]
       Tendsto (fun m : ℝ ↦ (Matrix.diagonal r + m • finTwoKolmogorovWitness).spectralBound)
         (𝓝[>] 0) (𝓝 2) ∧
       Tendsto (fun m : ℝ ↦ (Matrix.diagonal r + m • finTwoKolmogorovWitness).spectralBound)
         atTop (𝓝 1) ∧
       ∀ m : ℝ, 0 < m →
         deriv (fun x : ℝ ↦ (Matrix.diagonal r + x • finTwoKolmogorovWitness).spectralBound) m < 0 ∧
         0 < deriv (deriv fun x : ℝ ↦
           (Matrix.diagonal r + x • finTwoKolmogorovWitness).spectralBound) m) := by
  have hL : finTwoKolmogorovWitness.IsKolmogorov := by
    refine ⟨fun i j hij ↦ by simp [hij], fun j ↦ ?_⟩
    fin_cases j <;> simp [Fin.sum_univ_two]
  have hirr : finTwoKolmogorovWitness.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    have hcard : s.card < 2 := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp
      (have := Finset.card_pos.mpr hs; by omega : s.card = 1)
    fin_cases a
    · have := hzero 1 (by decide) 0 (by decide); simp at this
    · have := hzero 0 (by decide) 1 (by decide); simp at this
  let r : Fin 2 → ℝ := ![2, 0]
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hsup : Finset.univ.sup' Finset.univ_nonempty r = 2 := le_antisymm
    (by rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [r])
    (le_trans (by norm_num [r]) (Finset.le_sup' r (Finset.mem_univ (0 : Fin 2))))
  have hLq : finTwoKolmogorovWitness *ᵥ q = 0 := by
    ext i; fin_cases i <;> simp [q, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hL, hirr, hL.spectralBound_eq_zero,
    hL.spectral_structure.2.2.2.2.2 hirr,
    by simpa [hsup] using tendsto_spectralBound_diagonal_add_smul_zero finTwoKolmogorovWitness r,
    by simpa [show ∑ i : Fin 2, q i * r i = 1 by simp [q, r, Fin.sum_univ_two]] using
      tendsto_spectralBound_diagonal_add_smul_atTop hL hirr
        (fun i ↦ by fin_cases i <;> norm_num [q]) (by simp [q, Fin.sum_univ_two]; norm_num) hLq r,
    fun m hm ↦ ⟨deriv_spectralBound_diagonal_add_smul_neg hL hirr ⟨0, 1, by norm_num [r]⟩ hm,
      deriv_deriv_spectralBound_diagonal_add_smul_pos hL.isMetzler hirr ⟨0, 1, by norm_num [r]⟩
        hm⟩⟩

/-- Concrete `Fin 3` reducible Kolmogorov matrix with two ergodic classes `{0}`, `{1}` and one
transient state `{2}`. -/
noncomputable def finThreeReducibleKolmogorovWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 0, 1], ![0, 0, 1], ![0, 0, -2]]

/-- Entry evaluation for `Matrix.finThreeReducibleKolmogorovWitness`. -/
@[simp]
theorem finThreeReducibleKolmogorovWitness_apply (i j : Fin 3) :
    finThreeReducibleKolmogorovWitness i j =
      if j = 2 then (if i = 2 then (-2 : ℝ) else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [finThreeReducibleKolmogorovWitness]

/-- Properties of `Matrix.finThreeReducibleKolmogorovWitness`: Kolmogorov, block-reducible, spectral
bound `0`, zero-root multiplicity `2`, `finrank ker = 2`, and eigenvalue `-2`. -/
theorem finThreeReducibleKolmogorovWitness_properties :
    finThreeReducibleKolmogorovWitness.IsKolmogorov ∧
      finThreeReducibleKolmogorovWitness.IsBlockReducible ∧
      finThreeReducibleKolmogorovWitness.spectralBound = 0 ∧
      finThreeReducibleKolmogorovWitness.charpoly.rootMultiplicity 0 = 2 ∧
      Module.finrank ℝ (LinearMap.ker finThreeReducibleKolmogorovWitness.mulVecLin) = 2 ∧
      Polynomial.aeval (-2 : ℂ) finThreeReducibleKolmogorovWitness.charpoly = 0 := by
  have hL : finThreeReducibleKolmogorovWitness.IsKolmogorov := by
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases j <;> simp [Fin.sum_univ_three]; norm_num
  have hchar : finThreeReducibleKolmogorovWitness.charpoly = (X + C 2) * (X - C 0) ^ 2 := by
    rw [Matrix.charpoly_of_isUpperTriangular _ (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp),
      Fin.prod_univ_three]
    simp; ring
  have hnz : (X + C (2 : ℝ)).eval 0 ≠ 0 := by norm_num
  have hmult : finThreeReducibleKolmogorovWitness.charpoly.rootMultiplicity 0 = 2 := by
    rw [hchar, Polynomial.rootMultiplicity_mul_X_sub_C_pow (fun h0 ↦ hnz (by simp [h0])),
      Polynomial.rootMultiplicity_eq_zero hnz, zero_add]
  exact ⟨hL, ⟨{0}, Finset.singleton_nonempty 0, by decide, fun i hi j hj ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩,
    hL.spectralBound_eq_zero, hmult,
    by simpa [hmult] using hL.spectral_structure.2.2.2.1,
    by rw [hchar]; simp⟩

end Witnesses

end Matrix
