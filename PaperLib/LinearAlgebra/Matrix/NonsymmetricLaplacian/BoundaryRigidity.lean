/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import PaperLib.LinearAlgebra.Matrix.NonsymmetricLaplacian.Sector

/-!
# Hamiltonian-Cycle Boundary Rigidity for Nonsymmetric Laplacian Matrices

This module proves the Dmitriev--Dynkin (1946) / Agaev--Chebotarev (2005) boundary equality
characterization for the eigenvalue argument sector $|\mathrm{arg}(\mu)| \le \frac{\pi}{2} -
\frac{\pi}{|n|}$ ($|n| \ge 3$) of real nonsymmetric Laplacian matrices:

1. **Uniformly weighted Hamiltonian-cycle Laplacians** (`PaperLib.Matrix.IsUniformCycleLaplacian`,
   `PaperLib.Matrix.cycleFundamentalEigenvalue`): a matrix $L \in M_n(\mathbb{R})$ is a uniformly
   weighted Hamiltonian-cycle Laplacian if under a vertex enumeration
   $e : \mathrm{Fin}\;|n| \simeq n$ its entries satisfy $L_{e_r, e_r} = c$,
   $L_{e_r, e_{\mathrm{prev}(r)}} = -c$, and $L_{e_r, e_s} = 0$ otherwise for some constant weight
   $c > 0$; for $|n| \ge 2$, this is equivalent to $L$ being a Laplacian matrix whose associated
   digraph `laplacianDigraph L` is isomorphic to `Digraph.directedCycle (Fintype.card n)` with
   constant arc weight $c > 0$.
2. **Exact fundamental mode, uniqueness, and regular-polygon eigenvectors**
   (`PaperLib.Matrix.IsUniformCycleLaplacian.exists_eigenvector_cycleFundamentalEigenvalue`,
   `PaperLib.Matrix.IsUniformCycleLaplacian.eq_cycleFundamentalEigenvalue_of_arg_eq`): for
   $|n| \ge 3$, $\mu_1 = c(1 - e^{-2\pi i / |n|})$ is the unique eigenvalue of $L$ with argument
   $\frac{\pi}{2} - \frac{\pi}{|n|}$, satisfying $\|\mu_1\| = 2c\sin(\pi/|n|)$ and
   $\mathrm{Im}(\mu_1) = c\sin(2\pi/|n|)$, and every corresponding eigenvector enumerates the
   vertices of a regular $|n|$-gon centered at $0$.
3. **Dmitriev--Dynkin Boundary Rigidity Theorem**
   (`PaperLib.Matrix.IsLaplacianMatrix.exists_arg_eigenvalue_eq_iff_isUniformCycleLaplacian`): for
   $3 \le |n|$, a real Laplacian matrix $L \in M_n(\mathbb{R})$ admits a complex eigenvalue of
   argument $\frac{\pi}{2} - \frac{\pi}{|n|}$ if and only if `IsUniformCycleLaplacian L` holds.
4. **Concrete `Fin 3` checks**: internal positive uniform $3$-cycle and negative
   unequal-weight $3$-cycle checks demonstrating that equal arc weights around the Hamiltonian
   cycle are indispensable.

## Main definitions

* `PaperLib.Matrix.IsUniformCycleLaplacian`: predicate characterizing uniformly weighted
  Hamiltonian-cycle Laplacian matrices.
* `PaperLib.Matrix.cycleFundamentalEigenvalue`: fundamental cycle eigenvalue
  $c(1 - e^{-2\pi i / N})$.

## Main results

* `PaperLib.Matrix.isUniformCycleLaplacian_def`,
  `PaperLib.Matrix.IsUniformCycleLaplacian.isLaplacianMatrix`,
  `PaperLib.Matrix.isUniformCycleLaplacian_iff_iso_directedCycle`.
* `PaperLib.Matrix.cycleFundamentalEigenvalue_def`,
  `PaperLib.Matrix.im_cycleFundamentalEigenvalue`,
  `PaperLib.Matrix.norm_cycleFundamentalEigenvalue`,
  `PaperLib.Matrix.arg_cycleFundamentalEigenvalue`,
  `PaperLib.Matrix.IsUniformCycleLaplacian.exists_eigenvector_cycleFundamentalEigenvalue`,
  `PaperLib.Matrix.IsUniformCycleLaplacian.eq_cycleFundamentalEigenvalue_of_arg_eq`.
* `PaperLib.Matrix.IsLaplacianMatrix.isUniformCycleLaplacian_of_arg_eigenvalue_eq`,
  `PaperLib.Matrix.IsLaplacianMatrix.exists_arg_eigenvalue_eq_iff_isUniformCycleLaplacian`.

## References

* Pavel Chebotarev and Rafig Agaev, *Forest matrices around the Laplacian matrix*,
  Linear Algebra and its Applications 356 (2002), 253--274,
  `doi:10.1016/s0024-3795(02)00388-9`.
* R. Bruce Kellogg, *On complex eigenvalues of $M$ and $P$ matrices*,
  Numerische Mathematik 19 (1972), 170--175, `doi:10.1007/bf01402527`.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Classics in Applied Mathematics 9, SIAM, 1994, `doi:10.1137/1.9781611971262`.
* Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*,
  Cambridge University Press, 1991, `doi:10.1017/cbo9780511840371`.
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Uniformly weighted Hamiltonian-cycle Laplacians and digraph bridge -/

section CycleLaplacian

/-- A square matrix $L \in M_n(\mathbb{R})$ is a *uniformly weighted Hamiltonian-cycle Laplacian*
if $|n| \ge 1$ and there exist a bijection $e : \mathrm{Fin}\;|n| \simeq n$ and a uniform arc weight
$c > 0$ such that $L_{e_r, e_r} = c$, $L_{e_r, e_{\mathrm{prev}(r)}} = -c$, and $L_{e_r, e_s} = 0$
for all $s \notin \{\mathrm{prev}(r), r\}$. -/
@[expose] def IsUniformCycleLaplacian {n : Type*} [Fintype n] (L : Matrix n n ℝ) : Prop :=
  ∃ (hk : 1 ≤ Fintype.card n) (e : Fin (Fintype.card n) ≃ n) (c : ℝ),
    0 < c ∧ ∀ r s : Fin (Fintype.card n),
      L (e r) (e s) = if r = s then c else if s = cyclicPred hk r then -c else 0

/-- Definitional unfolding of `PaperLib.Matrix.IsUniformCycleLaplacian`. -/
theorem isUniformCycleLaplacian_def {n : Type*} [Fintype n] (L : Matrix n n ℝ) :
    IsUniformCycleLaplacian L =
      ∃ (hk : 1 ≤ Fintype.card n) (e : Fin (Fintype.card n) ≃ n) (c : ℝ),
        0 < c ∧ ∀ r s : Fin (Fintype.card n),
          L (e r) (e s) = if r = s then c else if s = cyclicPred hk r then -c else 0 := rfl

private lemma cyclicPred_ne_self {N : ℕ} (hN2 : 2 ≤ N) (r : Fin N) :
    cyclicPred (by omega : 1 ≤ N) r ≠ r := by
  intro heq
  have hval := congrArg Fin.val heq
  have hr := r.isLt
  rw [cyclicPred_def] at hval
  split_ifs at hval with hr0 <;> simp only at hval <;> omega

/-- For $2 \le |n|$, every uniformly weighted Hamiltonian-cycle Laplacian is a Laplacian matrix. -/
theorem IsUniformCycleLaplacian.isLaplacianMatrix {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {L : Matrix n n ℝ} (hU : IsUniformCycleLaplacian L) :
    IsLaplacianMatrix L := by
  obtain ⟨hk, e, c, hc, hL_eq⟩ := hU
  refine ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    have hval := hL_eq (e.symm i) (e.symm j)
    simp only [e.apply_symm_apply, hne, ↓reduceIte] at hval
    rw [hval]; split_ifs <;> linarith
  · rw [← Equiv.sum_comp e (fun s ↦ L i s)]
    set r := e.symm i
    have hi_eq : i = e r := (e.apply_symm_apply i).symm
    rw [hi_eq]
    have hpred_ne : cyclicPred hk r ≠ r := cyclicPred_ne_self hn r
    have hsum : ∑ s : Fin (Fintype.card n), L (e r) (e s) =
        L (e r) (e r) + L (e r) (e (cyclicPred hk r)) := by
      classical
      have hsub : ({r, cyclicPred hk r} : Finset (Fin (Fintype.card n))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun s _ hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rw [hL_eq r s]; simp [Ne.symm hs.1, hs.2]),
        Finset.sum_pair hpred_ne.symm]
    rw [hsum, hL_eq r r, hL_eq r (cyclicPred hk r)]
    simp [hpred_ne.symm]

private def finRevEquiv (N : ℕ) : Fin N ≃ Fin N where
  toFun r := ⟨N - 1 - r.val, by have := r.isLt; omega⟩
  invFun r := ⟨N - 1 - r.val, by have := r.isLt; omega⟩
  left_inv r := Fin.ext (by dsimp; have := r.isLt; omega)
  right_inv r := Fin.ext (by dsimp; have := r.isLt; omega)

private lemma cyclicPred_iff_directedCycle_rev {N : ℕ} (hN2 : 2 ≤ N) (r s : Fin N) :
    s = cyclicPred (by omega : 1 ≤ N) r ↔
      (Digraph.directedCycle N).Adj (finRevEquiv N r) (finRevEquiv N s) := by
  rw [Digraph.directedCycle_adj]
  rw [cyclicPred_def]; dsimp [finRevEquiv]
  have hr := r.isLt
  have hs := s.isLt
  split_ifs with hr0
  · have hmod : (N - 1 - r.val + 1) % N = 0 := by
      rw [hr0, show N - 1 - 0 + 1 = N by omega, Nat.mod_self]
    rw [hmod]
    constructor
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro h; exact Fin.ext (by dsimp; omega)
  · have hlt : N - 1 - r.val + 1 < N := by omega
    have hmod : (N - 1 - r.val + 1) % N = N - r.val := by
      rw [Nat.mod_eq_of_lt hlt]; omega
    rw [hmod]
    constructor
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro h; exact Fin.ext (by dsimp; omega)

/-- **Digraph characterization of `PaperLib.Matrix.IsUniformCycleLaplacian`** ($|n| \ge 2$):
$L$ is a uniformly weighted Hamiltonian-cycle Laplacian if and only if $L$ is a Laplacian matrix
whose associated digraph `laplacianDigraph L` is isomorphic to
`Digraph.directedCycle (Fintype.card n)` and all arcs of `laplacianDigraph L` carry the same
weight $c > 0$ (`L i j = -c`). -/
theorem isUniformCycleLaplacian_iff_iso_directedCycle {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {L : Matrix n n ℝ} :
    IsUniformCycleLaplacian L ↔
      IsLaplacianMatrix L ∧
        Nonempty ((laplacianDigraph L).Iso (Digraph.directedCycle (Fintype.card n))) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ i j : n, (laplacianDigraph L).Adj i j → L i j = -c := by
  set N := Fintype.card n
  have hk : 1 ≤ N := by omega
  constructor
  · intro hU
    have hL := hU.isLaplacianMatrix hn
    obtain ⟨hk', e, c, hc, hL_eq⟩ := hU
    let φ : (laplacianDigraph L).Iso (Digraph.directedCycle N) :=
      { toEquiv := e.symm.trans (finRevEquiv N)
        map_rel_iff' := by
          intro i j
          simp only [Equiv.trans_apply, laplacianDigraph_adj_iff]
          rw [← cyclicPred_iff_directedCycle_rev hn (e.symm i) (e.symm j)]
          have hval := hL_eq (e.symm i) (e.symm j)
          simp only [e.apply_symm_apply] at hval
          constructor
          · intro hpred
            have hne' : e.symm i ≠ cyclicPred hk' (e.symm i) := (cyclicPred_ne_self hn _).symm
            have hpred' : e.symm j = cyclicPred hk' (e.symm i) := hpred
            have hij : i ≠ j := fun h ↦ hne' ((congrArg e.symm h).trans hpred')
            simp only [hpred', hne', ↓reduceIte] at hval
            exact ⟨hij, by linarith⟩
          · rintro ⟨hij, hneg⟩
            have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
            simp only [hne, ↓reduceIte] at hval
            by_contra hnot
            have hnot' : e.symm j ≠ cyclicPred hk' (e.symm i) := hnot
            simp only [hnot', ↓reduceIte] at hval; linarith }
    refine ⟨hL, ⟨φ⟩, c, hc, fun i j hadj ↦ ?_⟩
    have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hadj.1
    have hval := hL_eq (e.symm i) (e.symm j)
    simp only [e.apply_symm_apply, hne, ↓reduceIte] at hval
    split_ifs at hval with hp
    · exact hval
    · linarith [hadj.2]
  · rintro ⟨hL, ⟨φ⟩, c, hc, hw⟩
    let e : Fin N ≃ n := (finRevEquiv N).symm.trans φ.toEquiv.symm
    have hadj_iff : ∀ r s : Fin N,
        (laplacianDigraph L).Adj (e r) (e s) ↔ s = cyclicPred hk r := by
      intro r s
      rw [cyclicPred_iff_directedCycle_rev hn r s]
      have hmap := φ.map_rel_iff' (a := e r) (b := e s)
      simpa [e, finRevEquiv] using hmap.symm
    refine ⟨hk, e, c, hc, fun r s ↦ ?_⟩
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      classical
      have hpred_ne : cyclicPred hk r ≠ r := cyclicPred_ne_self hn r
      have hadj_pred : (laplacianDigraph L).Adj (e r) (e (cyclicPred hk r)) :=
        (hadj_iff r (cyclicPred hk r)).mpr rfl
      have hval_pred : L (e r) (e (cyclicPred hk r)) = -c := hw _ _ hadj_pred
      have hzero_other : ∀ t ∈ Finset.univ.erase r,
          t ≠ cyclicPred hk r → L (e r) (e t) = 0 := by
        intro t ht hne_p
        have hnot_adj : ¬ (laplacianDigraph L).Adj (e r) (e t) := by
          rw [hadj_iff]; exact hne_p
        rw [laplacianDigraph_adj_iff, not_and_or, not_lt] at hnot_adj
        have her_ne : e r ≠ e t := e.injective.ne (Finset.ne_of_mem_erase ht).symm
        exact le_antisymm (hL.offDiag_nonpos her_ne)
          (hnot_adj.resolve_left (not_not.mpr her_ne))
      have hrow := hL.rowSum_eq_zero (e r)
      rw [← Equiv.sum_comp e (fun x ↦ L (e r) x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpred_ne, Finset.mem_univ _⟩)] at hrow
      have hrest0 : ∑ x ∈ (Finset.univ.erase r).erase (cyclicPred hk r), L (e r) (e x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ hzero_other x (Finset.mem_of_mem_erase hx)
          (Finset.ne_of_mem_erase hx)
      rw [hval_pred, hrest0, add_zero] at hrow
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      split_ifs with hp
      · exact hw _ _ ((hadj_iff r s).mpr hp)
      · have hnot_adj : ¬ (laplacianDigraph L).Adj (e r) (e s) := by rwa [hadj_iff]
        rw [laplacianDigraph_adj_iff, not_and_or, not_lt] at hnot_adj
        have her_ne : e r ≠ e s := e.injective.ne hrs
        exact le_antisymm (hL.offDiag_nonpos her_ne)
          (hnot_adj.resolve_left (not_not.mpr her_ne))

end CycleLaplacian

/-! ### 2. Fundamental mode, uniqueness, and regular-polygon eigenvectors -/

section FundamentalMode

/-- The fundamental non-real eigenvalue $\mu_1(c, N) = c(1 - e^{-2\pi i / N})$ of a uniformly
weighted Hamiltonian-cycle Laplacian of order $N$ and arc weight $c$. -/
@[expose] noncomputable def cycleFundamentalEigenvalue (c : ℝ) (N : ℕ) : ℂ :=
  (c : ℂ) * (1 - (↑(Real.cos (2 * Real.pi / N)) - ↑(Real.sin (2 * Real.pi / N)) * Complex.I))

/-- Definitional unfolding of `PaperLib.Matrix.cycleFundamentalEigenvalue`. -/
theorem cycleFundamentalEigenvalue_def (c : ℝ) (N : ℕ) :
    cycleFundamentalEigenvalue c N =
      (c : ℂ) * (1 - (↑(Real.cos (2 * Real.pi / N)) -
        ↑(Real.sin (2 * Real.pi / N)) * Complex.I)) := rfl

/-- Exponential representation of `PaperLib.Matrix.cycleFundamentalEigenvalue`. -/
theorem cycleFundamentalEigenvalue_eq_exp (c : ℝ) (N : ℕ) :
    cycleFundamentalEigenvalue c N =
      (c : ℂ) * (1 - Complex.exp (-(2 * Real.pi / N : ℝ) * Complex.I)) := by
  rw [cycleFundamentalEigenvalue_def, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- Polar decomposition of $1 - e^{-i\theta}$ for $\theta \in (0, 2\pi)$:
$1 - (\cos\theta - i\sin\theta) =
2\sin(\theta/2)(\cos(\pi/2 - \theta/2) + i\sin(\pi/2 - \theta/2))$. -/
private lemma one_sub_conj_cis_polar (θ : ℝ) :
    (1 : ℂ) - (↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I) =
      ↑(2 * Real.sin (θ / 2)) *
        (↑(Real.cos (Real.pi / 2 - θ / 2)) + ↑(Real.sin (Real.pi / 2 - θ / 2)) * Complex.I) := by
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h1 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h1
  rw [hcos, hsin]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

/-- Imaginary part of `PaperLib.Matrix.cycleFundamentalEigenvalue`:
$\mathrm{Im}(\mu_1) = c\sin(2\pi/N)$. -/
theorem im_cycleFundamentalEigenvalue (c : ℝ) (N : ℕ) :
    (cycleFundamentalEigenvalue c N).im = c * Real.sin (2 * Real.pi / N) := by
  rw [cycleFundamentalEigenvalue_def]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Norm of `PaperLib.Matrix.cycleFundamentalEigenvalue` for $c \ge 0$ and $N \ge 1$:
$\|\mu_1\| = 2 c \sin(\pi/N)$. -/
theorem norm_cycleFundamentalEigenvalue {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) :
    ‖cycleFundamentalEigenvalue c N‖ = 2 * c * Real.sin (Real.pi / N) := by
  rw [cycleFundamentalEigenvalue_def, one_sub_conj_cis_polar (2 * Real.pi / N)]
  have hhalf : (2 * Real.pi / N) / 2 = Real.pi / N := by ring
  rw [hhalf]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsin_nn : 0 ≤ Real.sin (Real.pi / N) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_pos Real.pi_pos hN_pos).le
      (div_le_self Real.pi_pos.le (by exact_mod_cast hN))
  have hnorm_cis : ‖(↑(Real.cos (Real.pi / 2 - Real.pi / N)) +
      ↑(Real.sin (Real.pi / 2 - Real.pi / N)) * Complex.I : ℂ)‖ = 1 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.norm_cos_add_sin_mul_I (Real.pi / 2 - Real.pi / N)
  rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, hnorm_cis, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hc (mul_nonneg zero_le_two hsin_nn))]
  ring

/-- Argument of `PaperLib.Matrix.cycleFundamentalEigenvalue` for $c > 0$ and $N \ge 2$:
$\mathrm{arg}(\mu_1) = \frac{\pi}{2} - \frac{\pi}{N}$. -/
theorem arg_cycleFundamentalEigenvalue {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 2 ≤ N) :
    Complex.arg (cycleFundamentalEigenvalue c N) = Real.pi / 2 - Real.pi / N := by
  rw [cycleFundamentalEigenvalue_def, one_sub_conj_cis_polar (2 * Real.pi / N)]
  have hhalf : (2 * Real.pi / N) / 2 = Real.pi / N := by ring
  rw [hhalf, ← mul_assoc, ← Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsin_pos : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N)))
  have hrad_pos : 0 < c * (2 * Real.sin (Real.pi / N)) := by positivity
  have hmem : Real.pi / 2 - Real.pi / N ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hle : Real.pi / N ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by exact_mod_cast hN)
    have hpos : 0 < Real.pi / N := div_pos Real.pi_pos hN_pos
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact Complex.arg_mul_cos_add_sin_mul_I hrad_pos hmem

/-- Every uniformly weighted Hamiltonian-cycle Laplacian on $2 \le |n|$ vertices admits a
regular-polygon eigenvector for `cycleFundamentalEigenvalue c (Fintype.card n)`. -/
theorem IsUniformCycleLaplacian.exists_eigenvector_cycleFundamentalEigenvalue
    {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n) {L : Matrix n n ℝ}
    {hk : 1 ≤ Fintype.card n} {e : Fin (Fintype.card n) ≃ n} {c : ℝ}
    (hL_eq : ∀ r s : Fin (Fintype.card n),
      L (e r) (e s) = if r = s then c else if s = cyclicPred hk r then -c else 0) :
    let N := Fintype.card n
    let v : n → ℂ := fun i ↦
      Complex.exp ((2 * Real.pi * (e.symm i : ℕ) / N : ℝ) * Complex.I)
    v ≠ 0 ∧ L.map Complex.ofReal *ᵥ v = cycleFundamentalEigenvalue c N • v := by
  dsimp only
  let N := Fintype.card n
  let v : n → ℂ := fun i ↦ Complex.exp ((2 * Real.pi * (e.symm i : ℕ) / N : ℝ) * Complex.I)
  have hv_ne : v ≠ 0 := fun h0 ↦ Complex.exp_ne_zero _ (congrFun h0 (e ⟨0, hk⟩))
  refine ⟨hv_ne, ?_⟩
  ext i
  change (L.map Complex.ofReal *ᵥ v) i = (cycleFundamentalEigenvalue c N • v) i
  rw [mulVec, dotProduct, ← Equiv.sum_comp e]
  set r := e.symm i
  have hi_eq : i = e r := (e.apply_symm_apply i).symm
  rw [hi_eq]
  simp only [map_apply]
  have hpred_ne : cyclicPred hk r ≠ r := cyclicPred_ne_self hn r
  have hsum : ∑ s : Fin N, (L (e r) (e s) : ℂ) * v (e s) =
      (L (e r) (e r) : ℂ) * v (e r) +
        (L (e r) (e (cyclicPred hk r)) : ℂ) * v (e (cyclicPred hk r)) := by
    have hsub : ({r, cyclicPred hk r} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun s _ hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rw [hL_eq r s]; simp [Ne.symm hs.1, hs.2]),
      Finset.sum_pair hpred_ne.symm]
  rw [hsum, hL_eq r r, hL_eq r (cyclicPred hk r)]
  simp only [↓reduceIte, hpred_ne.symm, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul]
  -- Relate `v (e (cyclicPred hk r))` to `exp(-2π i / N) * v (e r)`.
  have hv_pred : v (e (cyclicPred hk r)) =
      Complex.exp (-(2 * Real.pi / N : ℝ) * Complex.I) * v (e r) := by
    dsimp only [v]
    rw [e.symm_apply_apply, e.symm_apply_apply, ← Complex.exp_add]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    by_cases hr0 : r.val = 0
    · have hcp : (cyclicPred hk r).val = N - 1 := by rw [cyclicPred_def]; simp [hr0, N]
      have hr_zero : ((2 * Real.pi * (r : ℕ) / N : ℝ) * Complex.I) = 0 := by
        rw [hr0]; simp
      rw [hcp, hr_zero, add_zero, Nat.cast_sub hk, Nat.cast_one]
      have hdiff : ((2 * Real.pi * ((N : ℝ) - 1) / N : ℝ) * Complex.I) -
          (-(2 * Real.pi / N : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
        have hN_neC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_ne
        push_cast; field_simp [hN_neC]; ring
      rw [show ((2 * Real.pi * ((N : ℝ) - 1) / N : ℝ) * Complex.I) =
          (-(2 * Real.pi / N : ℝ) * Complex.I) + 2 * Real.pi * Complex.I by
            linear_combination hdiff,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · have hcp : (cyclicPred hk r).val = r.val - 1 := by rw [cyclicPred_def]; simp [hr0]
      have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
      rw [hcp, Nat.cast_sub hr1, Nat.cast_one]
      congr 1; push_cast; field_simp [hN_ne]; ring
  rw [hv_pred, cycleFundamentalEigenvalue_eq_exp]
  ring

private lemma cyclicPred_iterate_sub {N : ℕ} (hk : 1 ≤ N) (x : Fin N) :
    ∀ d : ℕ, d ≤ x.val → ((cyclicPred hk)^[d] x).val = x.val - d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    rw [Function.iterate_succ_apply', cyclicPred_def]
    have hprev := ih (by omega)
    have hne0 : ((cyclicPred hk)^[d] x).val ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    omega

private lemma cyclicPred_iterate_from_zero {N : ℕ} (hk : 1 ≤ N) (r : Fin N) :
    (cyclicPred hk)^[N - r.val] ⟨0, hk⟩ = r := by
  have hr := r.isLt
  have hsplit : N - r.val = (N - 1 - r.val) + 1 := by omega
  have hiter_eq : (cyclicPred hk)^[N - r.val] = (cyclicPred hk)^[(N - 1 - r.val) + 1] :=
    congrArg (fun m ↦ (cyclicPred hk)^[m]) hsplit
  rw [hiter_eq, Function.iterate_add_apply]
  have hstep1 : (cyclicPred hk)^[1] ⟨0, hk⟩ = ⟨N - 1, Nat.sub_lt hk zero_lt_one⟩ := by
    rw [Function.iterate_one, cyclicPred_def]; simp
  rw [hstep1]
  apply Fin.ext
  have hsub := cyclicPred_iterate_sub hk ⟨N - 1, Nat.sub_lt hk zero_lt_one⟩ (N - 1 - r.val)
    (by dsimp; omega)
  dsimp at hsub ⊢
  omega

private lemma cyclicPred_iterate_self {N : ℕ} (hk : 1 ≤ N) (r : Fin N) :
    (cyclicPred hk)^[N] r = r := by
  have hr := r.isLt
  have hreach0 : (cyclicPred hk)^[r.val] r = ⟨0, hk⟩ := by
    apply Fin.ext
    have h := cyclicPred_iterate_sub hk r r.val le_rfl
    dsimp; omega
  have hsplit : N = (N - r.val) + r.val := by omega
  have hiter_eq : (cyclicPred hk)^[N] = (cyclicPred hk)^[(N - r.val) + r.val] :=
    congrArg (fun m ↦ (cyclicPred hk)^[m]) hsplit
  rw [hiter_eq, Function.iterate_add_apply, hreach0]
  exact cyclicPred_iterate_from_zero hk r

/-- **Uniqueness of the boundary eigenvalue and regular-polygon eigenvector structure**:
if $L$ is a uniformly weighted Hamiltonian-cycle Laplacian on $3 \le |n|$ vertices with vertex
enumeration $e : \mathrm{Fin}\;|n| \simeq n$ and weight $c > 0$, then for every complex eigenpair
$L u = \mu u$ ($u \ne 0$) with $\mathrm{arg}(\mu) = \frac{\pi}{2} - \frac{\pi}{|n|}$:
1. $\mu = \mathrm{cycleFundamentalEigenvalue}\;c\;|n|$,
2. $\|\mu\| = 2c\sin(\pi/|n|)$ and $\mathrm{Im}(\mu) = c\sin(2\pi/|n|)$, and
3. $\|u(e r)\|$ is a positive constant and
   $u(e(\mathrm{cyclicPred}\;hk\;r)) = e^{-2\pi i / |n|} u(e r)$ for all $r$. -/
theorem IsUniformCycleLaplacian.eq_cycleFundamentalEigenvalue_of_arg_eq
    {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n) {L : Matrix n n ℝ}
    {hk : 1 ≤ Fintype.card n} {e : Fin (Fintype.card n) ≃ n} {c : ℝ} (hc : 0 < c)
    (hL_eq : ∀ r s : Fin (Fintype.card n),
      L (e r) (e s) = if r = s then c else if s = cyclicPred hk r then -c else 0)
    {μ : ℂ} {u : n → ℂ} (hu : u ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ u = μ • u)
    (harg : Complex.arg μ = Real.pi / 2 - Real.pi / Fintype.card n) :
    let N := Fintype.card n
    μ = cycleFundamentalEigenvalue c N ∧
      ‖μ‖ = 2 * c * Real.sin (Real.pi / N) ∧
      μ.im = c * Real.sin (2 * Real.pi / N) ∧
      (∀ r : Fin N, u (e r) ≠ 0 ∧ ‖u (e r)‖ = ‖u (e ⟨0, hk⟩)‖) ∧
      (∀ r : Fin N, u (e (cyclicPred hk r)) =
        Complex.exp (-(2 * Real.pi / N : ℝ) * Complex.I) * u (e r)) := by
  dsimp only
  let N := Fintype.card n
  -- Step 1: Recurrence `u (e (cyclicPred hk r)) = ω * u (e r)` where `ω = 1 - μ / c`.
  set ω : ℂ := 1 - μ / (c : ℂ)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpred_ne : ∀ r : Fin N, cyclicPred hk r ≠ r := cyclicPred_ne_self (by omega)
  have hrec : ∀ r : Fin N, u (e (cyclicPred hk r)) = ω * u (e r) := by
    intro r
    have hrow := congrFun heig (e r)
    rw [mulVec, dotProduct, ← Equiv.sum_comp e] at hrow
    simp only [map_apply] at hrow
    have hsum : ∑ s : Fin N, (L (e r) (e s) : ℂ) * u (e s) =
        (L (e r) (e r) : ℂ) * u (e r) +
          (L (e r) (e (cyclicPred hk r)) : ℂ) * u (e (cyclicPred hk r)) := by
      have hsub : ({r, cyclicPred hk r} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun s _ hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rw [hL_eq r s]; simp [Ne.symm hs.1, hs.2]),
        Finset.sum_pair (hpred_ne r).symm]
    rw [hsum, hL_eq r r, hL_eq r (cyclicPred hk r)] at hrow
    simp only [↓reduceIte, (hpred_ne r).symm, Complex.ofReal_neg, Pi.smul_apply,
      smul_eq_mul] at hrow
    have hlin : (c : ℂ) * u (e (cyclicPred hk r)) = ((c : ℂ) - μ) * u (e r) := by
      linear_combination -hrow
    have hdiv := congrArg ((c : ℂ)⁻¹ * ·) hlin
    dsimp only [ω]
    rw [inv_mul_cancel_left₀ hc_ne] at hdiv
    rw [hdiv]; field_simp [hc_ne]
  have hiter : ∀ (m : ℕ) (r : Fin N), u (e ((cyclicPred hk)^[m] r)) = ω ^ m * u (e r) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [Function.iterate_succ_apply', hrec, ih r, pow_succ']; ring
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have hω_pow : ω ^ N = 1 := by
    have hN := hiter N (e.symm i₀)
    rw [cyclicPred_iterate_self hk (e.symm i₀), e.apply_symm_apply] at hN
    exact mul_right_cancel₀ hi₀ (hN.symm.trans (one_mul _).symm)
  have hω_norm : ‖ω‖ = 1 := by
    have hpow_norm : ‖ω‖ ^ N = 1 := by rw [← norm_pow, hω_pow, norm_one]
    have hne0 : N ≠ 0 := by omega
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have : ‖ω‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt1 (norm_nonneg _) hne0
      simp [hpow_norm] at this
    · have : 1 ^ N < ‖ω‖ ^ N := pow_lt_pow_left₀ hgt1 zero_le_one hne0
      simp [hpow_norm] at this
  -- Step 2: Express `ω = exp(-i φ)` with `φ ∈ (0, 2π)` via `arg μ = π/2 - π/N`.
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have harg_pos : 0 < Real.pi / 2 - Real.pi / N := by
    have hle : Real.pi / N ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
    linarith [Real.pi_pos]
  have hμ_ne0 : μ ≠ 0 := fun h0 ↦ by rw [h0, Complex.arg_zero] at harg; linarith
  have _hμ_im_pos : 0 < μ.im := by
    have him := Complex.norm_mul_sin_arg μ
    rw [harg, Real.sin_pi_div_two_sub] at him
    have hcos_pos : 0 < Real.cos (Real.pi / N) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hN_pos, Real.pi_pos],
        by
          have : Real.pi / N ≤ Real.pi / 3 :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
          linarith [Real.pi_pos]⟩
    rw [← him]; exact mul_pos (norm_pos_iff.mpr hμ_ne0) hcos_pos
  -- From `‖1 - μ / c‖ = 1` and `arg (μ / c) = π/2 - π/N`, determine `‖μ / c‖ = 2 sin(π/N)`.
  set z : ℂ := μ / (c : ℂ)
  have hz_arg : Complex.arg z = Real.pi / 2 - Real.pi / N := by
    have hmul : z = (c⁻¹ : ℝ) * μ := by dsimp [z]; rw [div_eq_inv_mul, Complex.ofReal_inv]
    rw [hmul, Complex.arg_real_mul μ (inv_pos.mpr hc), harg]
  have hz_ne0 : z ≠ 0 := div_ne_zero hμ_ne0 hc_ne
  have hz_polar : z = ↑‖z‖ * (↑(Real.sin (Real.pi / N)) +
      ↑(Real.cos (Real.pi / N)) * Complex.I) := by
    have hp := (Complex.norm_mul_cos_add_sin_mul_I z).symm
    rw [hz_arg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hp
    exact hp
  have hz_norm : ‖z‖ = 2 * Real.sin (Real.pi / N) := by
    have h1 : ‖(1 : ℂ) - z‖ ^ 2 = 1 := by
      have : (1 : ℂ) - z = ω := rfl
      rw [this, hω_norm, one_pow]
    rw [← Complex.normSq_eq_norm_sq] at h1
    have hre_z : z.re = ‖z‖ * Real.sin (Real.pi / N) := by
      have hz_re := congrArg Complex.re hz_polar
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero] at hz_re
      linarith
    have him_z : z.im = ‖z‖ * Real.cos (Real.pi / N) := by
      have hz_im := congrArg Complex.im hz_polar
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, mul_one, zero_add, add_zero] at hz_im
      linarith
    rw [Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      hre_z, him_z] at h1
    have hsc := Real.cos_sq_add_sin_sq (Real.pi / N)
    have hpoly : ‖z‖ * (‖z‖ - 2 * Real.sin (Real.pi / N)) = 0 := by
      linear_combination h1 - ‖z‖ ^ 2 * hsc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left (norm_ne_zero_iff.mpr hz_ne0))
  have hμ_eq : μ = cycleFundamentalEigenvalue c N := by
    have hμz : μ = (c : ℂ) * z := by dsimp [z]; field_simp [hc_ne]
    rw [hμz, hz_polar, hz_norm, cycleFundamentalEigenvalue_def,
      one_sub_conj_cis_polar (2 * Real.pi / N)]
    have hhalf : (2 * Real.pi / N) / 2 = Real.pi / N := by ring
    rw [hhalf, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hω_eq : ω = Complex.exp (-(2 * Real.pi / N : ℝ) * Complex.I) := by
    dsimp [ω]
    rw [hμ_eq, cycleFundamentalEigenvalue_eq_exp, mul_div_cancel_left₀ _ hc_ne]
    ring
  refine ⟨hμ_eq, ?_, ?_, ?_, ?_⟩
  · rw [hμ_eq]; exact norm_cycleFundamentalEigenvalue hc.le hk
  · rw [hμ_eq]; exact im_cycleFundamentalEigenvalue c N
  · have hnorm_all : ∀ q : Fin N, ‖u (e q)‖ = ‖u (e ⟨0, hk⟩)‖ := fun q ↦ by
      rw [← cyclicPred_iterate_from_zero hk q, hiter (N - q.val) ⟨0, hk⟩,
        norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    have hu0_ne : u (e ⟨0, hk⟩) ≠ 0 := by
      intro h0_zero
      have hnorm0 : ‖u (e ⟨0, hk⟩)‖ = 0 := by rw [h0_zero, norm_zero]
      have hi₀_norm : ‖u i₀‖ = ‖u (e ⟨0, hk⟩)‖ := by
        rw [← e.apply_symm_apply i₀]; exact hnorm_all (e.symm i₀)
      exact hi₀ (norm_eq_zero.mp (hi₀_norm.trans hnorm0))
    intro r
    refine ⟨fun hzr ↦ hu0_ne (norm_eq_zero.mp ((hnorm_all r).symm.trans (norm_eq_zero.mpr hzr))),
      hnorm_all r⟩
  · intro r
    rw [hrec r, hω_eq]

end FundamentalMode

/-! ### 3. Dmitriev--Dynkin Boundary Rigidity Theorem -/

section BoundaryRigidity

private lemma IsLaplacianMatrix.isBlockIrreducible_of_boundary_sector_eq
    {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n) {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ v = μ • v) (hμ_im_pos : 0 < μ.im)
    (hsec_eq : μ.im * Real.sin (Real.pi / Fintype.card n) =
      μ.re * Real.cos (Real.pi / Fintype.card n)) :
    L.IsBlockIrreducible := by
  classical
  set N := Fintype.card n
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ_le3 : Real.pi / N ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hcos_pos : 0 < Real.cos (Real.pi / N) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hN_pos, Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  have hne_n : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  by_contra hnot_irr
  have hred : L.IsBlockReducible := by
    rw [isBlockIrreducible_def, not_and_or, not_not] at hnot_irr
    exact hnot_irr.resolve_left (not_not.mpr hne_n)
  have hdet0 : (L.map Complex.ofReal - μ • 1).det = 0 := by
    by_contra hdet_ne
    have hker : (L.map Complex.ofReal - μ • 1) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
    exact hv (_root_.Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hker)
  have hredC : (L.map Complex.ofReal - μ • 1).IsBlockReducible := by
    obtain ⟨t, ht_ne, ht_proper, hzero⟩ := hred
    refine ⟨t, ht_ne, ht_proper, fun i hi j hj ↦ ?_⟩
    have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
    simp [hij, hzero i hi j hj]
  obtain ⟨t, ht_ne, ht_proper, hfac⟩ :=
    hredC.exists_det_eq_principalMinor_mul_principalMinor_compl
  rw [hdet0] at hfac
  have hcontra_block : ∀ s : Finset n, s.Nonempty → s ≠ Finset.univ →
      (L.map Complex.ofReal - μ • 1).principalMinor s = 0 → False := by
    intro s _ hs_proper hmin0
    let B : Matrix s s ℝ := L.submatrix Subtype.val Subtype.val
    have hBM : B.IsMMatrix := IsMMatrix.submatrix_injective hL.isMMatrix Subtype.val_injective
    have hBdet : (B.map Complex.ofReal - μ • 1).det = 0 := by
      rw [principalMinor_def] at hmin0
      have hmat : (L.map Complex.ofReal - μ • 1).submatrix Subtype.val Subtype.val =
          B.map Complex.ofReal - μ • 1 := by
        ext x y; by_cases hxy : x = y <;> simp [B, hxy]
      rwa [hmat] at hmin0
    obtain ⟨w, hw_ne, hBw0⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hBdet
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hBw0
    have hs_card_lt : Fintype.card s < N := by
      rw [Fintype.card_coe]
      simpa [N] using Finset.card_lt_card
        (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hs_proper⟩)
    have hs3 : 3 ≤ Fintype.card s := by
      by_contra hlt3
      exact hμ_im_pos.ne'
        (IsZMatrix.im_eq_zero_of_card_le_two hBM.isZMatrix (by omega) hw_ne hBw0)
    obtain ⟨_, hsec_s⟩ := IsMMatrix.abs_im_mul_sin_le_re_mul_cos hBM (by omega) hw_ne hBw0
    rw [abs_of_pos hμ_im_pos] at hsec_s
    have hs_pos_r : (0 : ℝ) < Fintype.card s := by
      exact_mod_cast (by omega : 0 < Fintype.card s)
    have hlt_ang : Real.pi / N < Real.pi / Fintype.card s :=
      div_lt_div_of_pos_left Real.pi_pos hs_pos_r (by exact_mod_cast hs_card_lt)
    have hs_pi3 : Real.pi / Fintype.card s ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hs3)
    have hcos_s_pos : 0 < Real.cos (Real.pi / Fintype.card s) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hs_pos_r, Real.pi_pos],
        by linarith [Real.pi_pos]⟩
    have htan_lt : Real.sin (Real.pi / N) / Real.cos (Real.pi / N) <
        Real.sin (Real.pi / Fintype.card s) / Real.cos (Real.pi / Fintype.card s) := by
      rw [← Real.tan_eq_sin_div_cos, ← Real.tan_eq_sin_div_cos]
      exact Real.strictMonoOn_tan
        ⟨by linarith [div_pos Real.pi_pos hN_pos, Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [div_pos Real.pi_pos hs_pos_r, Real.pi_pos], by linarith [Real.pi_pos]⟩
        hlt_ang
    have h1 := mul_lt_mul_of_pos_left htan_lt hμ_im_pos
    have h2 : μ.im * (Real.sin (Real.pi / Fintype.card s) /
        Real.cos (Real.pi / Fintype.card s)) ≤ μ.re := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hcos_s_pos).mpr hsec_s
    have h3 : μ.im * (Real.sin (Real.pi / N) / Real.cos (Real.pi / N)) = μ.re := by
      rw [← mul_div_assoc, div_eq_iff hcos_pos.ne']; exact hsec_eq
    linarith
  rcases mul_eq_zero.mp hfac.symm with hmt | hmtc
  · exact hcontra_block t ht_ne ht_proper hmt
  · have htc_proper : tᶜ ≠ Finset.univ := by
      intro hall; obtain ⟨x, hx⟩ := ht_ne
      exact (Finset.mem_compl.mp (hall ▸ Finset.mem_univ x)) hx
    have htc_ne : tᶜ.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply ht_proper; ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hxt
      have : x ∈ (∅ : Finset n) := hemp ▸ Finset.mem_compl.mpr hxt
      exact Finset.notMem_empty x this
    exact hcontra_block tᶜ htc_ne htc_proper hmtc

/-- **Dmitriev--Dynkin Boundary Rigidity (forward direction)**: if $3 \le |n|$ and a real Laplacian
matrix $L \in M_n(\mathbb{R})$ admits a complex eigenpair $L v = \mu v$ ($v \ne 0$) with
$\mathrm{arg}(\mu) = \frac{\pi}{2} - \frac{\pi}{|n|}$, then `IsUniformCycleLaplacian L`. -/
theorem IsLaplacianMatrix.isUniformCycleLaplacian_of_arg_eigenvalue_eq
    {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n) {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ v = μ • v)
    (harg : Complex.arg μ = Real.pi / 2 - Real.pi / Fintype.card n) :
    IsUniformCycleLaplacian L := by
  classical
  set N := Fintype.card n
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hδ_le3 : Real.pi / N ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have harg_pos : 0 < Real.pi / 2 - Real.pi / N := by linarith [Real.pi_pos]
  have hμ_ne0 : μ ≠ 0 := fun h0 ↦ by rw [h0, Complex.arg_zero] at harg; linarith
  have hcos_pos : 0 < Real.cos (Real.pi / N) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hN_pos, Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN_pos) (by linarith [Real.pi_pos])
  have hμ_im : μ.im = ‖μ‖ * Real.cos (Real.pi / N) := by
    have h := Complex.norm_mul_sin_arg μ
    rw [harg, Real.sin_pi_div_two_sub] at h; exact h.symm
  have hμ_re : μ.re = ‖μ‖ * Real.sin (Real.pi / N) := by
    have h := Complex.norm_mul_cos_arg μ
    rw [harg, Real.cos_pi_div_two_sub] at h; exact h.symm
  have hμ_im_pos : 0 < μ.im := by rw [hμ_im]; exact mul_pos (norm_pos_iff.mpr hμ_ne0) hcos_pos
  have hsec_eq : μ.im * Real.sin (Real.pi / N) = μ.re * Real.cos (Real.pi / N) := by
    rw [hμ_im, hμ_re]; ring
  have hL_irr : L.IsBlockIrreducible :=
    hL.isBlockIrreducible_of_boundary_sector_eq hn hv heig hμ_im_pos hsec_eq
  -- Apply the block-irreducible equality rigidity lemma directly to `L` and `v`.
  obtain ⟨_, _, hrig⟩ :=
    hL.im_mul_sin_le_re_mul_cos_of_isBlockIrreducible hL_irr hμ_im_pos hv heig
  obtain ⟨k, hk1, hk_eq_N, e, hv_ne0, _, hv_step, hL_off0⟩ := hrig hsec_eq
  subst hk_eq_N
  set c : ℝ := μ.im / Real.sin (2 * Real.pi / N)
  have hsin2_pos : 0 < Real.sin (2 * Real.pi / N) := by
    have h2 : 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / N) := by ring
    rw [h2, Real.sin_two_mul]
    positivity
  have hc_pos : 0 < c := div_pos hμ_im_pos hsin2_pos
  refine ⟨hk1, e, c, hc_pos, fun r s ↦ ?_⟩
  have hpred_ne : cyclicPred hk1 r ≠ r := cyclicPred_ne_self (by omega) r
  have hpred_val : L (e r) (e (cyclicPred hk1 r)) = -c := by
    have hrow := congrFun heig (e r)
    rw [mulVec, dotProduct, ← Equiv.sum_comp e] at hrow
    simp only [map_apply] at hrow
    have hsum : ∑ t : Fin N, (L (e r) (e t) : ℂ) * v (e t) =
        (L (e r) (e r) : ℂ) * v (e r) +
          (L (e r) (e (cyclicPred hk1 r)) : ℂ) * v (e (cyclicPred hk1 r)) := by
      have hsub : ({r, cyclicPred hk1 r} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun t _ ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        rw [hL_off0 r t ht.2 ht.1]; simp),
        Finset.sum_pair hpred_ne.symm]
    have hdiag_eq : L (e r) (e r) = -L (e r) (e (cyclicPred hk1 r)) := by
      have hrs := hL.rowSum_eq_zero (e r)
      rw [← Equiv.sum_comp e] at hrs
      have hsub : ({r, cyclicPred hk1 r} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun t _ ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        exact hL_off0 r t ht.2 ht.1),
        Finset.sum_pair hpred_ne.symm] at hrs
      linarith
    rw [hsum, hdiag_eq, Complex.ofReal_neg, hv_step r, Pi.smul_apply, smul_eq_mul] at hrow
    have hcancel := mul_right_cancel₀ (hv_ne0 r) (show
        (-(L (e r) (e (cyclicPred hk1 r)) : ℂ) *
          (1 - (↑(Real.cos (2 * Real.pi / N)) - ↑(Real.sin (2 * Real.pi / N)) * Complex.I))) *
            v (e r) = μ * v (e r) by linear_combination hrow)
    have him_eq := congrArg Complex.im hcancel
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im] at him_eq
    have h1 : -L (e r) (e (cyclicPred hk1 r)) * Real.sin (2 * Real.pi / N) = μ.im := by linarith
    have h2 : -L (e r) (e (cyclicPred hk1 r)) = c := (eq_div_iff hsin2_pos.ne').mpr h1
    linarith
  have hdiag_val : L (e r) (e r) = c := by
    have hrs := hL.rowSum_eq_zero (e r)
    rw [← Equiv.sum_comp e] at hrs
    have hsub : ({r, cyclicPred hk1 r} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun t _ ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact hL_off0 r t ht.2 ht.1),
      Finset.sum_pair hpred_ne.symm, hpred_val] at hrs
    linarith
  by_cases hrs : r = s
  · subst hrs; simp [hdiag_val]
  · simp only [hrs, ↓reduceIte]
    by_cases hsp : s = cyclicPred hk1 r
    · subst hsp; simp [hpred_val]
    · simp only [hsp, ↓reduceIte]; exact hL_off0 r s hsp (Ne.symm hrs)

/-- **Dmitriev--Dynkin Boundary Rigidity Theorem** ($3 \le |n|$):
a real Laplacian matrix $L \in M_n(\mathbb{R})$ has a complex eigenvalue of argument
$\frac{\pi}{2} - \frac{\pi}{|n|}$ if and only if $L$ is a uniformly weighted Hamiltonian-cycle
Laplacian (`IsUniformCycleLaplacian L`). -/
theorem IsLaplacianMatrix.exists_arg_eigenvalue_eq_iff_isUniformCycleLaplacian
    {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n) {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    (∃ (μ : ℂ) (v : n → ℂ), v ≠ 0 ∧ L.map Complex.ofReal *ᵥ v = μ • v ∧
      Complex.arg μ = Real.pi / 2 - Real.pi / Fintype.card n) ↔
    IsUniformCycleLaplacian L := by
  constructor
  · rintro ⟨μ, v, hv, heig, harg⟩
    exact hL.isUniformCycleLaplacian_of_arg_eigenvalue_eq hn hv heig harg
  · rintro ⟨hk, e, c, hc, hL_eq⟩
    have ⟨hv_ne, heig⟩ :=
      IsUniformCycleLaplacian.exists_eigenvector_cycleFundamentalEigenvalue (by omega) hL_eq
    exact ⟨cycleFundamentalEigenvalue c (Fintype.card n), _, hv_ne, heig,
      arg_cycleFundamentalEigenvalue hc (by omega)⟩

end BoundaryRigidity

/-! ### 4. Concrete `Fin 3` witnesses -/

section Witnesses

-- Positive witness on `Fin 3`: the unit-weight $3$-cycle Laplacian is a uniformly weighted
-- Hamiltonian-cycle Laplacian and admits an eigenvalue with argument $\pi/6 = \pi/2 - \pi/3$.
example :
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      _root_.Matrix.of ![![1, 0, -1], ![-1, 1, 0], ![0, -1, 1]]
    IsLaplacianMatrix L ∧ IsUniformCycleLaplacian L ∧
      ∃ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 ∧ L.map Complex.ofReal *ᵥ v = μ • v ∧
        Complex.arg μ = Real.pi / 6 := by
  dsimp only
  set L : Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of ![![1, 0, -1], ![-1, 1, 0], ![0, -1, 1]]
  have hU : IsUniformCycleLaplacian L := by
    refine ⟨by simp, Equiv.refl (Fin 3), 1, zero_lt_one, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s <;>
      (rw [cyclicPred_def]; dsimp [L]; norm_num [Fin.ext_iff]; rfl)
  have hL : IsLaplacianMatrix L := hU.isLaplacianMatrix (by simp)
  obtain ⟨μ, v, hv, heig, harg⟩ :=
    (hL.exists_arg_eigenvalue_eq_iff_isUniformCycleLaplacian (by simp)).mpr hU
  rw [Fintype.card_fin] at harg
  refine ⟨hL, hU, μ, v, hv, heig, ?_⟩
  linarith

-- Negative sharpness witness on `Fin 3`: the unequal-weight Hamiltonian-cycle Laplacian
-- $L = \begin{pmatrix} 1 & 0 & -1 \\ -1 & 1 & 0 \\ 0 & -1/2 & 1/2 \end{pmatrix}$ has
-- Hamiltonian-cycle
-- digraph `laplacianDigraph L` isomorphic to `Digraph.directedCycle 3`, yet admits NO eigenvalue of
-- argument $\frac{\pi}{6} = \frac{\pi}{2} - \frac{\pi}{3}$.
private theorem nonuniformCycleLaplacian_fin_three_not_boundary :
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      _root_.Matrix.of ![![1, 0, -1], ![-1, 1, 0], ![0, -(1 / 2 : ℝ), (1 / 2 : ℝ)]]
    IsLaplacianMatrix L ∧
      Nonempty ((laplacianDigraph L).Iso (Digraph.directedCycle 3)) ∧
      ¬ ∃ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 ∧ L.map Complex.ofReal *ᵥ v = μ • v ∧
        Complex.arg μ = Real.pi / 6 := by
  dsimp only
  set L : Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of ![![1, 0, -1], ![-1, 1, 0], ![0, -(1 / 2 : ℝ), (1 / 2 : ℝ)]]
  have hL : IsLaplacianMatrix L := by
    refine ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [L]
    · fin_cases i <;> norm_num [Fin.sum_univ_three, L]
  have hiso : Nonempty ((laplacianDigraph L).Iso (Digraph.directedCycle 3)) := by
    refine ⟨{ toEquiv := finRevEquiv 3, map_rel_iff' := ?_ }⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [L, laplacianDigraph_adj_iff, finRevEquiv, Digraph.directedCycle_adj]
  refine ⟨hL, hiso, fun hex ↦ ?_⟩
  obtain ⟨μ, v, hv, heig, harg⟩ := hex
  have harg' : Complex.arg μ = Real.pi / 2 - Real.pi / Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]; linarith
  have hU := hL.isUniformCycleLaplacian_of_arg_eigenvalue_eq (by simp) hv heig harg'
  obtain ⟨c, _, hconst⟩ :=
    ((isUniformCycleLaplacian_iff_iso_directedCycle (by simp)).mp hU).2.2
  have h02 : L 0 2 = -c := hconst 0 2 ⟨by decide, by dsimp [L]; norm_num⟩
  have h21 : L 2 1 = -c := hconst 2 1 ⟨by decide, by dsimp [L]; norm_num⟩
  change (-1 : ℝ) = -c at h02
  change -(1 / 2 : ℝ) = -c at h21
  linarith

end Witnesses

end PaperLib.Matrix
