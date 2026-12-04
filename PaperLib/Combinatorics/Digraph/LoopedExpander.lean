module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Tactic

/-!
# Spectral Expansion of Symmetric Regular Graphs with Self-Loops

This module develops spectral expansion criteria and looped expander mixing bounds for symmetric
regular directed graphs (`_root_.Digraph V` satisfying `Digraph.IsSymmetric`, i.e., undirected
graphs in which self-loops are permitted). All results are proved under standard Lean axioms.

1. **Real symmetric adjacency and top eigenvalue**: for any symmetric `k`-regular looped graph `D`
   on a nonempty finite vertex set `V`, `D.adjMatrix ℝ` is real symmetric (Hermitian), every real
   eigenvalue satisfies `|μᵢ| ≤ k`, and the leading antitone eigenvalue equals `k`.
2. **Eigenvalue-modulus spectral expansion**: if all real eigenvalues except the largest one have
   absolute value at most `μ` (`0 ≤ μ`), then `D.IsSpectralExpander k μ` holds and
   `|#(D.interedges B C) - (k / |V|) * (#B * #C)| ≤ μ * √(#B * #C)`.
3. **Two-step walk polarity criterion**: if `A ^ 2 = c • J + γ • 1` with `0 ≤ γ`, then
   `D.IsSpectralExpander k √γ` holds unconditionally on any finite `V`.
4. **Sharpness counterexample for one-sided eigenvalue bounds**: on `K_{2,2}` (`Fin 4`), every
   eigenvalue except the largest (`2`) is `≤ 0`, yet `B = {0, 1}`, `C = {2, 3}` violates expander
   mixing at `λ = 0`, proving that `|μᵢ| ≤ λ` cannot be weakened to `μᵢ ≤ λ`.

## Main definitions

- `PaperLib.Digraph.bipartiteTwoTwoDigraph`: the complete bipartite graph `K_{2,2}` on `Fin 4`,
  viewed as a symmetric loopless `2`-regular digraph.

## Main results

- `PaperLib.Digraph.IsSymmetric.adjMatrix_transpose`,
  `PaperLib.Digraph.IsSymmetric.isHermitian_adjMatrix_real`.
- `PaperLib.Digraph.IsSymmetric.abs_eigenvalues_le_degree`,
  `PaperLib.Digraph.IsSymmetric.eigenvalues_le_degree`,
  `PaperLib.Digraph.IsSymmetric.exists_eigenvalues_eq_degree`,
  `PaperLib.Digraph.IsSymmetric.eigenvalues₀_zero_eq_degree`.
- `PaperLib.Digraph.IsSymmetric.isSpectralExpander_of_eigenvalues`,
  `PaperLib.Digraph.IsSymmetric.abs_card_interedges_sub_div_le_of_eigenvalues`,
  `PaperLib.Digraph.IsSymmetric.isSpectralExpander_of_eigenvalues₀`,
  `PaperLib.Digraph.IsSymmetric.abs_card_interedges_sub_div_le_of_eigenvalues₀`.
- `PaperLib.Digraph.IsSymmetric.isSpectralExpander_of_adjMatrix_sq_eq`,
  `PaperLib.Digraph.IsSymmetric.abs_card_interedges_sub_div_le_of_adjMatrix_sq_eq`.
- `PaperLib.Digraph.bipartiteTwoTwoDigraph_def`,
  `PaperLib.Digraph.bipartiteTwoTwoDigraph_adj`,
  `PaperLib.Digraph.isSymmetric_bipartiteTwoTwoDigraph`,
  `PaperLib.Digraph.isLoopless_bipartiteTwoTwoDigraph`,
  `PaperLib.Digraph.isRegularOfDegree_bipartiteTwoTwoDigraph`,
  `PaperLib.Digraph.exists_symmetric_regular_eigenvalues_le_zero_not_expanderMixing`.

## References

- S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bull. Amer.
  Math. Soc. **43** (2006), 439–561, doi:10.1090/s0273-0979-06-01126-8.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2012,
  doi:10.1007/978-1-4614-1939-6.
- L. A. Vinh, *The Szemerédi–Trotter type theorem and the sum-product estimate in finite fields*,
  European J. Combin. **32** (2011), 1177–1181, doi:10.1016/j.ejc.2011.06.008.
- I. Gutman, I. Redžepović, B. Furtula, and A. M. Sahal, *Energy of graphs with self-loops*,
  MATCH Commun. Math. Comput. Chem. **87** (2021), 645–652, doi:10.46793/match.87-3.645g.
-/

public section

open Finset Function
open scoped Matrix

namespace PaperLib.Digraph

open _root_.Digraph

section HermitianAndSpectrum

variable {V : Type*}

/-- For a symmetric directed graph (with self-loops permitted), the adjacency matrix over any
type with `0` and `1` equals its transpose. -/
theorem IsSymmetric.adjMatrix_transpose {D : _root_.Digraph V} (hD : D.IsSymmetric)
    (R : Type*) [Zero R] [One R] :
    (D.adjMatrix R)ᵀ = D.adjMatrix R := by
  rw [_root_.Digraph.adjMatrix_transpose, isSymmetric_iff_reverse_eq.mp hD]

/-- The real adjacency matrix of a symmetric looped graph `D : _root_.Digraph V` is Hermitian
(real symmetric). -/
theorem IsSymmetric.isHermitian_adjMatrix_real {D : _root_.Digraph V} (hD : D.IsSymmetric) :
    (D.adjMatrix ℝ).IsHermitian := by
  simpa [Matrix.IsHermitian] using IsSymmetric.adjMatrix_transpose hD ℝ

private lemma euclidean_norm_sq_eq_dotProduct [Fintype V] (f : V → ℝ) :
    ‖WithLp.toLp 2 f‖ ^ 2 = f ⬝ᵥ f := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma inner_eigenvectorBasis_mulVec [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : D.IsSymmetric) (i : V) (g : V → ℝ) :
    inner ℝ ((IsSymmetric.isHermitian_adjMatrix_real hD).eigenvectorBasis i)
      (WithLp.toLp 2 (D.adjMatrix ℝ *ᵥ g)) =
      (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i *
        inner ℝ ((IsSymmetric.isHermitian_adjMatrix_real hD).eigenvectorBasis i)
          (WithLp.toLp 2 g) := by
  let hH := IsSymmetric.isHermitian_adjMatrix_real hD
  let T := (D.adjMatrix ℝ).toEuclideanLin
  have hTsymm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hb : T (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply] using hH.mulVec_eigenvectorBasis i
  change inner ℝ (hH.eigenvectorBasis i) (T (WithLp.toLp 2 g)) = _
  rw [← hTsymm (hH.eigenvectorBasis i) (WithLp.toLp 2 g), hb, inner_smul_left]
  simp

private lemma inner_eigenvectorBasis_const_one_mul [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} {k : ℕ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) (i : V) :
    (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i *
      inner ℝ ((IsSymmetric.isHermitian_adjMatrix_real hD).eigenvectorBasis i)
        (WithLp.toLp 2 (const V 1)) =
      (k : ℝ) *
        inner ℝ ((IsSymmetric.isHermitian_adjMatrix_real hD).eigenvectorBasis i)
          (WithLp.toLp 2 (const V 1)) := by
  have h1 := inner_eigenvectorBasis_mulVec hD i (const V 1)
  have hmul : D.adjMatrix ℝ *ᵥ const V 1 = (k : ℝ) • const V 1 := by
    rw [hreg.adjMatrix_mulVec_const (1 : ℝ), mul_one]
    ext u
    simp
  rw [hmul] at h1
  have hsmul : WithLp.toLp 2 ((k : ℝ) • const V (1 : ℝ)) =
      (k : ℝ) • WithLp.toLp 2 (const V 1) := rfl
  rw [hsmul, inner_smul_right] at h1
  exact h1.symm

/-- Every real eigenvalue of a symmetric `k`-regular looped graph on a finite vertex set `V` has
absolute value at most `k`. -/
theorem IsSymmetric.abs_eigenvalues_le_degree [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    {k : ℕ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) (i : V) :
    |(IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i| ≤ (k : ℝ) := by
  let hH := IsSymmetric.isHermitian_adjMatrix_real hD
  let b := hH.eigenvectorBasis i
  have hb_norm : b.ofLp ⬝ᵥ b.ofLp = 1 := by
    rw [← euclidean_norm_sq_eq_dotProduct, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have : Nonempty V := ⟨i⟩
  obtain ⟨u₀, _, hu₀⟩ := exists_max_image univ (fun u : V ↦ |b.ofLp u|) univ_nonempty
  have hpos : 0 < |b.ofLp u₀| := by
    by_contra hle
    push Not at hle
    have hall : ∀ u : V, b.ofLp u = 0 := fun u ↦
      abs_nonpos_iff.mp ((hu₀ u (mem_univ u)).trans hle)
    have : b.ofLp ⬝ᵥ b.ofLp = 0 := by simp [dotProduct, hall]
    linarith
  have hmul : D.adjMatrix ℝ *ᵥ b.ofLp = hH.eigenvalues i • b.ofLp := hH.mulVec_eigenvectorBasis i
  have hrow := congrFun hmul u₀
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have habs_row : |hH.eigenvalues i| * |b.ofLp u₀| ≤ (k : ℝ) * |b.ofLp u₀| := by
    calc |hH.eigenvalues i| * |b.ofLp u₀|
        = |hH.eigenvalues i * b.ofLp u₀| := (abs_mul _ _).symm
      _ = |(D.adjMatrix ℝ *ᵥ b.ofLp) u₀| := by rw [hrow]
      _ = |∑ v : V, D.adjMatrix ℝ u₀ v * b.ofLp v| := rfl
      _ ≤ ∑ v : V, |D.adjMatrix ℝ u₀ v * b.ofLp v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : V, D.adjMatrix ℝ u₀ v * |b.ofLp u₀| := by
          refine sum_le_sum fun v _ ↦ ?_
          rw [abs_mul]
          have hnn : 0 ≤ D.adjMatrix ℝ u₀ v := by
            classical simp only [adjMatrix_apply]; split_ifs <;> norm_num
          rw [abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hu₀ v (mem_univ v)) hnn
      _ = (∑ v : V, D.adjMatrix ℝ u₀ v) * |b.ofLp u₀| := (sum_mul _ _ _).symm
      _ = (k : ℝ) * |b.ofLp u₀| := by rw [hreg.sum_adjMatrix_row ℝ u₀]
  exact le_of_mul_le_mul_right habs_row hpos

/-- Every real eigenvalue of a symmetric `k`-regular looped graph is bounded above by `k`. -/
theorem IsSymmetric.eigenvalues_le_degree [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    {k : ℕ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) (i : V) :
    (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i ≤ (k : ℝ) :=
  (le_abs_self _).trans (IsSymmetric.abs_eigenvalues_le_degree hD hreg i)

/-- On a nonempty finite vertex set `V`, the degree `k` occurs among the real eigenvalues of any
symmetric `k`-regular looped graph `D`. -/
theorem IsSymmetric.exists_eigenvalues_eq_degree [Fintype V] [DecidableEq V] [Nonempty V]
    {D : _root_.Digraph V} {k : ℕ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) :
    ∃ i₀ : V, (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i₀ = (k : ℝ) := by
  let hH := IsSymmetric.isHermitian_adjMatrix_real hD
  let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 (const V 1)
  have hnorm_pos : 0 < ‖onesE‖ ^ 2 := by
    rw [euclidean_norm_sq_eq_dotProduct]
    simp only [dotProduct, const_apply, mul_one, sum_const, card_univ, nsmul_eq_mul]
    exact_mod_cast Fintype.card_pos
  rw [← hH.eigenvectorBasis.sum_sq_norm_inner_right onesE] at hnorm_pos
  have hex : ∃ i₀ ∈ (univ : Finset V),
      0 < ‖inner ℝ (hH.eigenvectorBasis i₀) onesE‖ ^ 2 := by
    by_contra hnone
    push Not at hnone
    exact absurd (sum_nonpos hnone) hnorm_pos.not_ge
  obtain ⟨i₀, _, hi₀⟩ := hex
  have hinn_ne : inner ℝ (hH.eigenvectorBasis i₀) onesE ≠ 0 := fun h0 ↦ by simp [h0] at hi₀
  have h1 := inner_eigenvectorBasis_const_one_mul hD hreg i₀
  have hsub : (hH.eigenvalues i₀ - (k : ℝ)) * inner ℝ (hH.eigenvectorBasis i₀) onesE = 0 := by
    linarith
  exact ⟨i₀, sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hinn_ne)⟩

/-- For a symmetric `k`-regular looped graph on a nonempty finite vertex set `V`, the largest
sorted real eigenvalue `eigenvalues₀ 0` equals the degree `k`. -/
theorem IsSymmetric.eigenvalues₀_zero_eq_degree [Fintype V] [DecidableEq V] [Nonempty V]
    {D : _root_.Digraph V} {k : ℕ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) :
    (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  classical
  let hH := IsSymmetric.isHermitian_adjMatrix_real hD
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let z : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  obtain ⟨i₀, hi₀⟩ := IsSymmetric.exists_eigenvalues_eq_degree hD hreg
  have hle : hH.eigenvalues₀ z ≤ (k : ℝ) := by
    have hz_eq : hH.eigenvalues (e z) = hH.eigenvalues₀ z := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [← hz_eq]
    exact IsSymmetric.eigenvalues_le_degree hD hreg (e z)
  have hge : (k : ℝ) ≤ hH.eigenvalues₀ z := by
    have hj₀_eq : hH.eigenvalues i₀ = hH.eigenvalues₀ (e.symm i₀) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    have hanti : hH.eigenvalues₀ (e.symm i₀) ≤ hH.eigenvalues₀ z :=
      hH.eigenvalues₀_antitone (Fin.zero_le (e.symm i₀))
    linarith
  exact le_antisymm hle hge

end HermitianAndSpectrum

section SpectralExpansionCriteria

variable {V : Type*} [Fintype V]

/-- **Looped spectral expansion from nontrivial Hermitian eigenvalue moduli**: if `D` is a
symmetric `k`-regular graph (with self-loops permitted) on a finite vertex set `V`, `0 ≤ μ`, and
all real eigenvalues except at most one index `i₀` satisfy `|eigenvalues i| ≤ μ`, then
`D.IsSpectralExpander k μ`. -/
theorem IsSymmetric.isSpectralExpander_of_eigenvalues [DecidableEq V] {D : _root_.Digraph V}
    {k : ℕ} {μ : ℝ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) (hμ : 0 ≤ μ)
    (heig : ∃ i₀ : V, ∀ i : V, i ≠ i₀ →
      |(IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i| ≤ μ) :
    D.IsSpectralExpander k μ := by
  rcases le_or_gt (k : ℝ) μ with hkμ | hμk
  · exact hreg.isSpectralExpander_self.mono hkμ
  · obtain ⟨i₀, hi₀⟩ := heig
    have : Nonempty V := ⟨i₀⟩
    let hH := IsSymmetric.isHermitian_adjMatrix_real hD
    let b := hH.eigenvectorBasis
    let ones : V → ℝ := const V 1
    let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
    have hones_orth : ∀ i : V, i ≠ i₀ → inner ℝ (b i) onesE = 0 := fun i hi ↦ by
      have hne : hH.eigenvalues i ≠ (k : ℝ) :=
        (((le_abs_self _).trans (hi₀ i hi)).trans_lt hμk).ne
      have h1 := inner_eigenvectorBasis_const_one_mul hD hreg i
      have hsub : (hH.eigenvalues i - (k : ℝ)) * inner ℝ (b i) onesE = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
      conv_lhs => rw [← b.sum_repr' onesE]
      rw [sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
        (fun h ↦ absurd (mem_univ i₀) h)]
    have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := by
      intro h0
      have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
      have hval : ones i₀ = 0 := congrFun (congrArg WithLp.ofLp hzero) i₀
      simp [ones] at hval
    rw [isSpectralExpander_iff_mulVec]
    refine ⟨hμ, hreg, fun g hg ↦ ?_⟩
    let gE : EuclideanSpace ℝ V := WithLp.toLp 2 g
    have hg_orth_ones : inner ℝ onesE gE = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct, onesE, ones, gE] using hg
    have hg_orth_i₀ : inner ℝ (b i₀) gE = 0 := by
      rw [hones_repr, inner_smul_left] at hg_orth_ones
      simp only [conj_trivial] at hg_orth_ones
      exact (mul_eq_zero.mp hg_orth_ones).resolve_left hones_inn_ne
    have hnorm_g : g ⬝ᵥ g = ∑ i : V, (inner ℝ (b i) gE) ^ 2 := by
      rw [← euclidean_norm_sq_eq_dotProduct g, ← b.sum_sq_norm_inner_right gE]
      exact sum_congr rfl fun i _ ↦ by simp [sq_abs]
    have hnorm_Ag : (D.adjMatrix ℝ *ᵥ g) ⬝ᵥ (D.adjMatrix ℝ *ᵥ g) =
        ∑ i : V, (hH.eigenvalues i) ^ 2 * (inner ℝ (b i) gE) ^ 2 := by
      rw [← euclidean_norm_sq_eq_dotProduct,
        ← b.sum_sq_norm_inner_right (WithLp.toLp 2 (D.adjMatrix ℝ *ᵥ g))]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [inner_eigenvectorBasis_mulVec hD i g, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hnorm_Ag, hnorm_g, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      rw [hg_orth_i₀]
      simp
    · have hsq : (hH.eigenvalues i) ^ 2 ≤ μ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i hi) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Looped Expander Mixing Lemma via nontrivial Hermitian eigenvalue moduli**: if `D` is a
symmetric `k`-regular looped graph on a finite vertex set `V`, `0 ≤ μ`, and all real eigenvalues
except at most one index `i₀` satisfy `|eigenvalues i| ≤ μ`, then for all vertex sets `B, C`,
`|#(D.interedges B C) - (k / |V|) * (#B * #C)| ≤ μ * √(#B * #C)`. -/
theorem IsSymmetric.abs_card_interedges_sub_div_le_of_eigenvalues [DecidableEq V]
    {D : _root_.Digraph V} {k : ℕ} {μ : ℝ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k)
    (hμ : 0 ≤ μ)
    (heig : ∃ i₀ : V, ∀ i : V, i ≠ i₀ →
      |(IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i| ≤ μ)
    (B C : Finset V) :
    |(#(D.interedges B C) : ℝ) - (k : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      μ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) :=
  (IsSymmetric.isSpectralExpander_of_eigenvalues hD hreg hμ
    heig).abs_card_interedges_sub_div_le_mul_sqrt_card B C

/-- **Sorted-spectrum looped spectral expansion**: if `D` is a symmetric `k`-regular looped graph
on a nonempty finite vertex set `V`, `0 ≤ μ`, and every sorted eigenvalue `eigenvalues₀ j` with
`0 < j` (i.e., every eigenvalue except the largest eigenvalue `eigenvalues₀ 0 = k`) satisfies
`|eigenvalues₀ j| ≤ μ`, then `D.IsSpectralExpander k μ`. -/
theorem IsSymmetric.isSpectralExpander_of_eigenvalues₀ [DecidableEq V] [Nonempty V]
    {D : _root_.Digraph V} {k : ℕ} {μ : ℝ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k)
    (hμ : 0 ≤ μ)
    (heig : ∀ j : Fin (Fintype.card V), 0 < (j : ℕ) →
      |(IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues₀ j| ≤ μ) :
    D.IsSpectralExpander k μ := by
  classical
  let hH := IsSymmetric.isHermitian_adjMatrix_real hD
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let z : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  refine IsSymmetric.isSpectralExpander_of_eigenvalues hD hreg hμ ⟨e z, fun i hi ↦ ?_⟩
  let j : Fin (Fintype.card V) := e.symm i
  have hj_ne : j ≠ z := fun h ↦ hi (by dsimp [j] at h; rw [← h, e.apply_symm_apply])
  have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0)
  have hval : hH.eigenvalues i = hH.eigenvalues₀ j := rfl
  rw [hval]
  exact heig j hj_pos

/-- **Looped Expander Mixing Lemma via sorted real eigenvalues (`eigenvalues₀`)**: for any
symmetric `k`-regular looped graph on a nonempty finite vertex set `V`, if every sorted eigenvalue
`eigenvalues₀ j` with `0 < j` has `|eigenvalues₀ j| ≤ μ` (`0 ≤ μ`), then for all `B, C : Finset V`,
`|#(D.interedges B C) - (k / |V|) * (#B * #C)| ≤ μ * √(#B * #C)`. -/
theorem IsSymmetric.abs_card_interedges_sub_div_le_of_eigenvalues₀ [DecidableEq V] [Nonempty V]
    {D : _root_.Digraph V} {k : ℕ} {μ : ℝ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k)
    (hμ : 0 ≤ μ)
    (heig : ∀ j : Fin (Fintype.card V), 0 < (j : ℕ) →
      |(IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues₀ j| ≤ μ)
    (B C : Finset V) :
    |(#(D.interedges B C) : ℝ) - (k : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      μ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) :=
  (IsSymmetric.isSpectralExpander_of_eigenvalues₀ hD hreg hμ
    heig).abs_card_interedges_sub_div_le_mul_sqrt_card B C

/-- **Two-step walk polarity criterion for looped spectral expansion**: if `D` is a symmetric
`k`-regular looped graph on a finite vertex set `V` whose real adjacency matrix `A = D.adjMatrix ℝ`
satisfies `A * A = c • J + γ • 1` for some `c : ℝ` and `0 ≤ γ`, then
`D.IsSpectralExpander k (Real.sqrt γ)`. -/
theorem IsSymmetric.isSpectralExpander_of_adjMatrix_sq_eq [DecidableEq V] {D : _root_.Digraph V}
    {k : ℕ} {c γ : ℝ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k) (hγ : 0 ≤ γ)
    (hsq : D.adjMatrix ℝ * D.adjMatrix ℝ =
      c • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) + γ • (1 : Matrix V V ℝ)) :
    D.IsSpectralExpander k (Real.sqrt γ) := by
  rw [isSpectralExpander_iff_mulVec]
  refine ⟨Real.sqrt_nonneg γ, hreg, fun g hg ↦ ?_⟩
  rw [Real.sq_sqrt hγ]
  let A := D.adjMatrix ℝ
  have hAt : Aᵀ = A := IsSymmetric.adjMatrix_transpose hD ℝ
  have hA2g : (A * A) *ᵥ g = γ • g := by
    rw [hsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext u
    simp [Matrix.mulVec, dotProduct, hg]
  have hdot : (A *ᵥ g) ⬝ᵥ (A *ᵥ g) = γ * (g ⬝ᵥ g) := by
    calc (A *ᵥ g) ⬝ᵥ (A *ᵥ g)
        = (g ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ g) := by rw [Matrix.vecMul_transpose]
      _ = g ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ g)) := (Matrix.dotProduct_mulVec g Aᵀ (A *ᵥ g)).symm
      _ = g ⬝ᵥ ((A * A) *ᵥ g) := by rw [hAt, Matrix.mulVec_mulVec]
      _ = g ⬝ᵥ (γ • g) := by rw [hA2g]
      _ = γ * (g ⬝ᵥ g) := by rw [dotProduct_smul, smul_eq_mul]
  exact hdot.le

/-- **Looped Expander Mixing Lemma from `A * A = c • J + γ • 1`**: under the hypotheses of
`IsSymmetric.isSpectralExpander_of_adjMatrix_sq_eq`, every pair of vertex subsets `B, C` satisfies
`|#(D.interedges B C) - (k / |V|) * (#B * #C)| ≤ √γ * √(#B * #C)`. -/
theorem IsSymmetric.abs_card_interedges_sub_div_le_of_adjMatrix_sq_eq [DecidableEq V]
    {D : _root_.Digraph V} {k : ℕ} {c γ : ℝ} (hD : D.IsSymmetric) (hreg : D.IsRegularOfDegree k)
    (hγ : 0 ≤ γ)
    (hsq : D.adjMatrix ℝ * D.adjMatrix ℝ =
      c • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) + γ • (1 : Matrix V V ℝ))
    (B C : Finset V) :
    |(#(D.interedges B C) : ℝ) - (k : ℝ) / (Fintype.card V : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
      Real.sqrt γ * Real.sqrt ((#B : ℝ) * (#C : ℝ)) :=
  (IsSymmetric.isSpectralExpander_of_adjMatrix_sq_eq hD hreg hγ
    hsq).abs_card_interedges_sub_div_le_mul_sqrt_card B C

end SpectralExpansionCriteria

section BipartiteCounterexampleAndWitnesses

/-- The complete bipartite graph `K_{2,2}` on `Fin 4` with parts `{0, 1}` and `{2, 3}`, viewed as a
symmetric loopless `2`-regular `_root_.Digraph (Fin 4)`. -/
@[expose] def bipartiteTwoTwoDigraph : _root_.Digraph (Fin 4) where
  Adj u v := u.val < 2 ↔ 2 ≤ v.val

/-- Definitional unfolding of `PaperLib.Digraph.bipartiteTwoTwoDigraph`. -/
theorem bipartiteTwoTwoDigraph_def :
    bipartiteTwoTwoDigraph = ⟨fun u v : Fin 4 ↦ u.val < 2 ↔ 2 ≤ v.val⟩ :=
  rfl

/-- Adjacency characterization for `PaperLib.Digraph.bipartiteTwoTwoDigraph`. -/
@[simp, grind =]
theorem bipartiteTwoTwoDigraph_adj (u v : Fin 4) :
    bipartiteTwoTwoDigraph.Adj u v ↔ (u.val < 2 ↔ 2 ≤ v.val) :=
  Iff.rfl

/-- Decidability of adjacency in `PaperLib.Digraph.bipartiteTwoTwoDigraph`. -/
instance instDecidableRelBipartiteTwoTwoDigraphAdj :
    DecidableRel bipartiteTwoTwoDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < 2 ↔ 2 ≤ v.val))

/-- `PaperLib.Digraph.bipartiteTwoTwoDigraph` is symmetric. -/
theorem isSymmetric_bipartiteTwoTwoDigraph : bipartiteTwoTwoDigraph.IsSymmetric := by
  intro u v h
  simp only [bipartiteTwoTwoDigraph_adj] at h ⊢
  omega

/-- `PaperLib.Digraph.bipartiteTwoTwoDigraph` is loopless. -/
theorem isLoopless_bipartiteTwoTwoDigraph : bipartiteTwoTwoDigraph.IsLoopless := by
  intro v
  simp only [bipartiteTwoTwoDigraph_adj]
  omega

/-- `PaperLib.Digraph.bipartiteTwoTwoDigraph` is `2`-regular. -/
theorem isRegularOfDegree_bipartiteTwoTwoDigraph :
    bipartiteTwoTwoDigraph.IsRegularOfDegree 2 := by
  intro u
  rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
  fin_cases u <;> decide

private lemma quadForm_bipartiteTwoTwo_nonpos_of_sum_zero {x : Fin 4 → ℝ}
    (hx : ∑ u : Fin 4, x u = 0) :
    x ⬝ᵥ (bipartiteTwoTwoDigraph.adjMatrix ℝ *ᵥ x) ≤ 0 := by
  have hsum : x 0 + x 1 + x 2 + x 3 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hx
  have hquad : x ⬝ᵥ (bipartiteTwoTwoDigraph.adjMatrix ℝ *ᵥ x) =
      2 * (x 0 + x 1) * (x 2 + x 3) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, adjMatrix_apply,
      bipartiteTwoTwoDigraph_adj]
    norm_num
    ring
  rw [hquad]
  have h23 : x 2 + x 3 = -(x 0 + x 1) := by linarith
  rw [h23]
  nlinarith [sq_nonneg (x 0 + x 1)]

private lemma exists_eigenvalues_two_and_nonpos_bipartiteTwoTwo :
    ∃ i₀ : Fin 4,
      (IsSymmetric.isHermitian_adjMatrix_real
        isSymmetric_bipartiteTwoTwoDigraph).eigenvalues i₀ = 2 ∧
      ∀ i : Fin 4, i ≠ i₀ →
        (IsSymmetric.isHermitian_adjMatrix_real
          isSymmetric_bipartiteTwoTwoDigraph).eigenvalues i ≤ 0 := by
  let hH := IsSymmetric.isHermitian_adjMatrix_real isSymmetric_bipartiteTwoTwoDigraph
  obtain ⟨i₀, hi₀⟩ := IsSymmetric.exists_eigenvalues_eq_degree
    isSymmetric_bipartiteTwoTwoDigraph isRegularOfDegree_bipartiteTwoTwoDigraph
  norm_num at hi₀
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hpos
  push Not at hpos
  let b := hH.eigenvectorBasis
  let onesE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (const (Fin 4) 1)
  let c₀ : ℝ := inner ℝ (b i) onesE
  let c₁ : ℝ := -inner ℝ (b i₀) onesE
  let w : EuclideanSpace ℝ (Fin 4) := c₀ • b i₀ + c₁ • b i
  have hw_sum : ∑ u : Fin 4, w.ofLp u = 0 := by
    have hinn : inner ℝ onesE w = 0 := by
      simp only [w, c₀, c₁, inner_add_right, inner_smul_right, real_inner_comm]
      ring
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinn
    simpa [dotProduct, onesE] using hinn
  have hw_quad_le := quadForm_bipartiteTwoTwo_nonpos_of_sum_zero hw_sum
  have hw_mul : bipartiteTwoTwoDigraph.adjMatrix ℝ *ᵥ w.ofLp =
      c₀ • (hH.eigenvalues i₀ • (b i₀).ofLp) + c₁ • (hH.eigenvalues i • (b i).ofLp) := by
    change bipartiteTwoTwoDigraph.adjMatrix ℝ *ᵥ (c₀ • (b i₀).ofLp + c₁ • (b i).ofLp) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hH.mulVec_eigenvectorBasis i₀, hH.mulVec_eigenvectorBasis i]
  have hb00 : (b i₀).ofLp ⬝ᵥ (b i₀).ofLp = 1 := by
    rw [← euclidean_norm_sq_eq_dotProduct, b.orthonormal.1 i₀, one_pow]
  have hbii : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
    rw [← euclidean_norm_sq_eq_dotProduct, b.orthonormal.1 i, one_pow]
  have hb0i : (b i₀).ofLp ⬝ᵥ (b i).ofLp = 0 := by
    have horth : inner ℝ (b i) (b i₀) = 0 := b.orthonormal.2 hi
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [dotProduct] using horth
  have hbi0 : (b i).ofLp ⬝ᵥ (b i₀).ofLp = 0 := by rw [dotProduct_comm, hb0i]
  have hw_quad_eq : w.ofLp ⬝ᵥ (bipartiteTwoTwoDigraph.adjMatrix ℝ *ᵥ w.ofLp) =
      hH.eigenvalues i₀ * c₀ ^ 2 + hH.eigenvalues i * c₁ ^ 2 := by
    rw [hw_mul]
    change (c₀ • (b i₀).ofLp + c₁ • (b i).ofLp) ⬝ᵥ _ = _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hb00, hbii, hb0i, hbi0]
    ring
  have hc_not_both_zero : c₀ ^ 2 + c₁ ^ 2 ≠ 0 := by
    intro hboth
    have hc1 : inner ℝ onesE (b i₀) = 0 := by
      have : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
      rw [real_inner_comm]
      linarith [show c₁ = -inner ℝ (b i₀) onesE from rfl]
    have hbi0_sum : ∑ u : Fin 4, (b i₀).ofLp u = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hc1
      simpa [dotProduct, onesE] using hc1
    have hq := quadForm_bipartiteTwoTwo_nonpos_of_sum_zero hbi0_sum
    rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hb00, hi₀] at hq
    linarith
  rw [hw_quad_eq, hi₀] at hw_quad_le
  rcases eq_or_ne c₁ 0 with hc10 | hc1ne
  · have hc0ne : c₀ ≠ 0 := fun hc00 ↦ hc_not_both_zero (by simp [hc00, hc10])
    have : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hc0ne
    linarith [mul_nonneg hpos.le (sq_nonneg c₁)]
  · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hc1ne
    nlinarith [sq_nonneg c₀]

/-- **Counterexample to one-sided eigenvalue bounds without absolute values**: `K_{2,2}`
(`bipartiteTwoTwoDigraph`) is a symmetric, loopless, `2`-regular graph on `Fin 4` whose largest
real eigenvalue is `2` and all three remaining real eigenvalues satisfy the one-sided bound
`μᵢ ≤ 0` (`λ = 0`), yet for `B = {0, 1}` and `C = {2, 3}` the discrepancy is
`|e(B, C) - (2 / 4) * (#B * #C)| = 2 > 0 = 0 * √(#B * #C)`. -/
theorem exists_symmetric_regular_eigenvalues_le_zero_not_expanderMixing :
    ∃ D : _root_.Digraph (Fin 4),
      ∃ (hD : D.IsSymmetric),
        D.IsLoopless ∧
        D.IsRegularOfDegree 2 ∧
        (∀ j : Fin (Fintype.card (Fin 4)), 0 < (j : ℕ) →
          (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues₀ j ≤ 0) ∧
        (∃ i₀ : Fin 4, (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i₀ = 2 ∧
          ∀ i : Fin 4, i ≠ i₀ →
            (IsSymmetric.isHermitian_adjMatrix_real hD).eigenvalues i ≤ 0) ∧
        ∃ B C : Finset (Fin 4),
          ¬ (|(#(D.interedges B C) : ℝ) -
              (2 : ℝ) / (Fintype.card (Fin 4) : ℝ) * ((#B : ℝ) * (#C : ℝ))| ≤
            (0 : ℝ) * Real.sqrt ((#B : ℝ) * (#C : ℝ))) := by
  obtain ⟨i₀, hi₀, hnonpos⟩ := exists_eigenvalues_two_and_nonpos_bipartiteTwoTwo
  refine ⟨bipartiteTwoTwoDigraph, isSymmetric_bipartiteTwoTwoDigraph,
    isLoopless_bipartiteTwoTwoDigraph, isRegularOfDegree_bipartiteTwoTwoDigraph, ?_,
    ⟨i₀, hi₀, hnonpos⟩, ?_⟩
  · let hH := IsSymmetric.isHermitian_adjMatrix_real isSymmetric_bipartiteTwoTwoDigraph
    let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Fintype.equivOfCardEq (Fintype.card_fin _)
    intro j hj
    by_cases hjeq : e j = i₀
    · let z : Fin (Fintype.card (Fin 4)) := ⟨0, Fintype.card_pos⟩
      have hne_z : j ≠ z := fun h ↦ by simp [z, h] at hj
      have hi_z_ne : e z ≠ i₀ := fun hz ↦ hne_z (e.injective (hjeq.trans hz.symm))
      have hz_le := hnonpos (e z) hi_z_ne
      have hz_eq : hH.eigenvalues (e z) = hH.eigenvalues₀ z := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [hz_eq] at hz_le
      exact (hH.eigenvalues₀_antitone (Fin.zero_le j)).trans hz_le
    · have hj_le := hnonpos (e j) hjeq
      have hj_eq : hH.eigenvalues (e j) = hH.eigenvalues₀ j := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rwa [hj_eq] at hj_le
  · let B : Finset (Fin 4) := {0, 1}
    let C : Finset (Fin 4) := {2, 3}
    have hE : #(bipartiteTwoTwoDigraph.interedges B C) = 4 := by
      rw [interedges_def]
      decide
    have hB : #B = 2 := by decide
    have hC : #C = 2 := by decide
    have hV : Fintype.card (Fin 4) = 4 := by decide
    refine ⟨B, C, ?_⟩
    rw [hE, hB, hC, hV]
    norm_num

/- Non-vacuity witness on a genuine looped graph: the complete looped graph
`⊤ : _root_.Digraph (Fin 2)` (with self-loops at both vertices) satisfies `IsSymmetric`,
`¬ IsLoopless`, `IsRegularOfDegree 2`, and `IsSpectralExpander 2 0`. -/
example :
    ∃ D : _root_.Digraph (Fin 2),
      D.IsSymmetric ∧
      ¬ D.IsLoopless ∧
      D.IsRegularOfDegree 2 ∧
      D.IsSpectralExpander 2 0 := by
  refine ⟨⊤, fun _ _ _ ↦ trivial, ?_, isRegularOfDegree_top, isSpectralExpander_top_zero⟩
  intro hloop
  exact hloop 0 trivial

end BipartiteCounterexampleAndWitnesses

end PaperLib.Digraph
