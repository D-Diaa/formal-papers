module

public import PaperLib.Geometry.RealAlgebraic.ElekesSzaboBase
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Stack.Basic

/-!
# Cylindrical Algebraic Decomposition Grid Counting and Dimension-Drop Bounds

This module proves Cartesian grid intersection bounds for cylindrical algebraic decomposition (CAD)
cells and low-dimensional semialgebraic sets under standard Lean axioms, together with
dimension-drop theorems for nonzero real polynomial zero loci and semialgebraic relations with
finite-to-one $(s - 1)$-coordinate projections:

1. **CAD cell grid counting** (`PaperLib.RealAlgebraic.card_le_pow_of_mem_isCAD`,
   `PaperLib.RealAlgebraic.exists_grid_card_le_of_semialgebraicDim_le`,
   `PaperLib.RealAlgebraic.exists_hasSemialgebraicGridBound_of_semialgebraicDim_le`):
   every finite subset $F \subseteq E \cap \prod_{i=1}^n S_i$ of a $d$-dimensional CAD cell $E$
   with $|S_i| \le m$ satisfies $|F| \le m^d$, proved by induction on `TauCeti.IsCAD` via the
   section/sector dichotomy in `TauCeti.stackCells`. Summing over the cells of an adapted CAD
   contained in a semialgebraic set $Q \subseteq \mathbb{R}^n$ of dimension $\le d$ gives
   $|F| \le C m^d$ for a constant $C > 0$; in particular, when $s \ge 2$ and $\dim Q \le s - 2$,
   $Q$ satisfies `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c`
   for some $c > 0$.
2. **Dimension drop for polynomial zero loci and finite-to-one projections**
   (`PaperLib.RealAlgebraic.semialgebraicDim_eval_eq_zero_lt`,
   `PaperLib.RealAlgebraic.semialgebraicDim_eval_eq_zero_le_pred`,
   `PaperLib.RealAlgebraic.semialgebraicDim_lt_of_hasFiniteToOneCoordProj`,
   `PaperLib.RealAlgebraic.semialgebraicDim_le_pred_of_hasFiniteToOneCoordProj`):
   nonzero polynomials cannot vanish on nonempty open subsets of $\mathbb{R}^n$, and relations with
   finite-to-one $(s - 1)$-coordinate projections cannot contain nonempty open subsets of
   $\mathbb{R}^s$; hence both have semialgebraic dimension strictly below the ambient dimension.
3. **Unconditional base cases and sharpness witnesses** (`PaperLib.RealAlgebraic.diagLine3`,
   `PaperLib.RealAlgebraic.hasSemialgebraicGridBound_diagLine3`,
   `PaperLib.RealAlgebraic.diagLine3_elekes_szabo_base`,
   `PaperLib.RealAlgebraic.semialgebraicDim_sumZeroHyperplane`,
   `PaperLib.RealAlgebraic.sumZeroHyperplane_dim_sharpness`,
   `PaperLib.RealAlgebraic.sumZeroHyperplane_three_sharpness`):
   the diagonal line in $\mathbb{R}^3$ has dimension $1 = 3 - 2$ and satisfies
   `HasCartesianGridBound 3 diagLine3 ((3 : ℝ) - 4 / 3) 1`, whereas the sum-zero hyperplane $H_s$
   ($s \ge 2$, including $s = 3$) has dimension $s - 1$, is semialgebraic with finite-to-one
   coordinate projections, and satisfies no Cartesian grid bound with exponent $s - 4 / 3$.

## Main definitions

- `PaperLib.RealAlgebraic.diagLine3`

## Main results

- `PaperLib.RealAlgebraic.card_le_pow_of_mem_isCAD`
- `PaperLib.RealAlgebraic.exists_grid_card_le_of_semialgebraicDim_le`
- `PaperLib.RealAlgebraic.exists_hasSemialgebraicGridBound_of_semialgebraicDim_le`
- `PaperLib.RealAlgebraic.semialgebraicDim_eval_eq_zero_lt`,
  `PaperLib.RealAlgebraic.semialgebraicDim_eval_eq_zero_le_pred`
- `PaperLib.RealAlgebraic.semialgebraicDim_lt_of_hasFiniteToOneCoordProj`,
  `PaperLib.RealAlgebraic.semialgebraicDim_le_pred_of_hasFiniteToOneCoordProj`
- `PaperLib.RealAlgebraic.diagLine3_def`, `PaperLib.RealAlgebraic.mem_diagLine3_iff`,
  `PaperLib.RealAlgebraic.isSemialgebraic_diagLine3`,
  `PaperLib.RealAlgebraic.hasFiniteToOneCoordProj_diagLine3`,
  `PaperLib.RealAlgebraic.semialgebraicDim_diagLine3`,
  `PaperLib.RealAlgebraic.hasSemialgebraicGridBound_diagLine3`,
  `PaperLib.RealAlgebraic.diagLine3_elekes_szabo_base`
- `PaperLib.RealAlgebraic.semialgebraicDim_sumZeroHyperplane`,
  `PaperLib.RealAlgebraic.sumZeroHyperplane_dim_sharpness`,
  `PaperLib.RealAlgebraic.sumZeroHyperplane_three_sharpness`

## References

* Collins (1975), *Automata Theory and Formal Languages*, LNCS 33, Springer, pp. 134–183.
* Bochnak–Coste–Roy (1998), *Real Algebraic Geometry*, Springer, ISBN 978-3-540-64663-1.
-/

public section

open Function MvPolynomial Set Topology
open TauCeti (IsCAD IsSemialgebraic cylinder isSemialgebraic_eval_eq_zero sectionSet sectorSet
  semialgebraicDim stackCells)
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

/-! ### 1. Cartesian Grid Counting on CAD Cells -/

section CadCounting

private lemma card_le_card_image_tail_mul {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (S : Fin (n + 1) → Finset ℝ) (F : Finset (Fin (n + 1) → ℝ))
    (hF : F ⊆ Fintype.piFinset S) :
    F.card ≤ (F.image Fin.tail).card * (S 0).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x ↦ (Fin.tail x, x 0)) ?_ ?_
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx),
       Fintype.mem_piFinset.mp (hF (Finset.mem_coe.mp hx)) 0⟩)
  · intro x _ y _ hxy
    have h0 : x 0 = y 0 := congrArg Prod.snd hxy
    have h1 : Fin.tail x = Fin.tail y := congrArg Prod.fst hxy
    calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = Fin.cons (y 0) (Fin.tail y) := by rw [h0, h1]
      _ = y := Fin.cons_self_tail y

/-- **Cartesian grid counting on CAD cells.** Any finite subset $F \subseteq E \cap
\prod_{i=1}^n S_i$ of a $d$-dimensional cell $E$ of a cylindrical algebraic decomposition, with
each factor $S_i \subseteq \mathbb{R}$ of cardinality at most $m$, has cardinality at most
$m^d$. -/
theorem card_le_pow_of_mem_isCAD {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) {d : ℕ}
    (hdim : semialgebraicDim E = (d : WithBot ℕ∞)) {m : ℕ} {S : Fin n → Finset ℝ}
    {F : Finset (Fin n → ℝ)} (hS : ∀ i, (S i).card ≤ m) (hF : F ⊆ Fintype.piFinset S)
    (hFE : (↑F : Set (Fin n → ℝ)) ⊆ E) :
    F.card ≤ m ^ d := by
  classical
  induction h𝒞 generalizing d with
  | zero =>
    rw [mem_singleton_iff.mp hE, TauCeti.semialgebraicDim_univ] at hdim
    have hd0 : d = 0 := by exact_mod_cast hdim.symm
    subst hd0
    rw [pow_zero]
    exact Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  | @succ n 𝒟 k θ h𝒟 hθ ih =>
    obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.mp hE
    obtain ⟨dC, hdC, f, hf⟩ := h𝒟.exists_semialgebraicDim_eq hC
    have hneC : C.Nonempty := (h𝒟.isConnected hC).nonempty
    have := hneC.to_subtype
    let S' : Fin n → Finset ℝ := fun l ↦ S l.succ
    have hS' : ∀ l, (S' l).card ≤ m := fun l ↦ hS l.succ
    let F' : Finset (Fin n → ℝ) := F.image Fin.tail
    have hF' : F' ⊆ Fintype.piFinset S' := by
      intro y hy
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hy
      exact Fintype.mem_piFinset.mpr fun l ↦ Fintype.mem_piFinset.mp (hF hxF) l.succ
    rcases TauCeti.mem_stackCells.mp hEC with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hF'C : (↑F' : Set (Fin n → ℝ)) ⊆ C := by
        intro y hy
        obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact (TauCeti.mem_image_cylinder.mp (hFE hxF)).1
      have himg_ne : (cylinder C '' sectionSet (θ C) i).Nonempty :=
        (TauCeti.sectionSet_nonempty (θ C) i).image _
      have hdim_eq : semialgebraicDim (cylinder C '' sectionSet (θ C) i) = dC :=
        TauCeti.semialgebraicDim_eq_of_isOpenEmbedding himg_ne
          (hf.comp (TauCeti.isOpenEmbedding_tail_image_cylinder_sectionSet i
            ((hθ C hC).continuous i)))
      have hd_eq : d = dC := by exact_mod_cast hdim.symm.trans hdim_eq
      have hinj : Set.InjOn Fin.tail (↑F : Set (Fin (n + 1) → ℝ)) := by
        intro x hx y hy hxy
        obtain ⟨hxC, hxsec⟩ := TauCeti.mem_image_cylinder.mp (hFE hx)
        obtain ⟨hyC, hysec⟩ := TauCeti.mem_image_cylinder.mp (hFE hy)
        have h0 : x 0 = y 0 := by
          rw [TauCeti.mem_sectionSet] at hxsec hysec
          have hsub : (⟨Fin.tail x, hxC⟩ : C) = ⟨Fin.tail y, hyC⟩ := Subtype.ext hxy
          calc x 0 = θ C i ⟨Fin.tail x, hxC⟩ := hxsec.symm
            _ = θ C i ⟨Fin.tail y, hyC⟩ := congrArg (θ C i) hsub
            _ = y 0 := hysec
        exact (Fin.cons_self_tail x).symm.trans
          ((congrArg₂ Fin.cons h0 hxy).trans (Fin.cons_self_tail y))
      rw [hd_eq, ← Finset.card_image_of_injOn hinj]
      exact ih hC hdC hS' hF' hF'C
    · have hF'C : (↑F' : Set (Fin n → ℝ)) ⊆ C := by
        intro y hy
        obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact (TauCeti.mem_image_cylinder.mp (hFE hxF)).1
      have himg_ne : (cylinder C '' sectorSet (θ C) j).Nonempty :=
        (TauCeti.sectorSet_nonempty (θ := θ C) (fun x ↦ (hθ C hC).strictMono x) j).image _
      have hdim_eq : semialgebraicDim (cylinder C '' sectorSet (θ C) j) = (dC + 1 : ℕ) :=
        TauCeti.semialgebraicDim_eq_of_isOpenEmbedding himg_ne
          (TauCeti.isOpenEmbedding_cons_image_cylinder_sectorSet hf (hθ C hC).continuous j)
      have hd_eq : d = dC + 1 := by exact_mod_cast hdim.symm.trans hdim_eq
      calc F.card ≤ F'.card * (S 0).card := card_le_card_image_tail_mul S F hF
        _ ≤ m ^ dC * m := Nat.mul_le_mul (ih hC hdC hS' hF' hF'C) (hS 0)
        _ = m ^ (dC + 1) := (pow_succ m dC).symm
        _ = m ^ d := by rw [hd_eq]

/-- **Cartesian grid counting for semialgebraic sets of bounded dimension.** Every
semialgebraic set $Q \subseteq \mathbb{R}^n$ ($n \ge 1$) of semialgebraic dimension at most $d$
admits a positive integer constant $C$ such that for all $m \in \mathbb{N}$, all finite sets
$S_1, \dots, S_n \subseteq \mathbb{R}$ with $|S_i| \le m$, and every finite subset
$F \subseteq Q \cap \prod_{i=1}^n S_i$, one has $|F| \le C m^d$. -/
theorem exists_grid_card_le_of_semialgebraicDim_le {n : ℕ} (hn : 1 ≤ n)
    {Q : Set (Fin n → ℝ)} (hQ : IsSemialgebraic Q) {d : ℕ}
    (hd : semialgebraicDim Q ≤ (d : WithBot ℕ∞)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (S : Fin n → Finset ℝ) (F : Finset (Fin n → ℝ)),
      (∀ i, (S i).card ≤ m) → F ⊆ Fintype.piFinset S → (↑F : Set (Fin n → ℝ)) ⊆ Q →
      F.card ≤ C * m ^ d := by
  classical
  obtain ⟨𝒞, h𝒞, hadapt⟩ := hQ.exists_isCAD_subset_or_disjoint
  have hfin : {E ∈ 𝒞 | E ⊆ Q}.Finite := h𝒞.finite.subset (sep_subset _ _)
  let 𝒜 : Finset (Set (Fin n → ℝ)) := hfin.toFinset
  have hQ_eq : Q = ⋃₀ {E ∈ 𝒞 | E ⊆ Q} := (h𝒞.sUnion_sep_subset hadapt).symm
  refine ⟨max 𝒜.card 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    fun m S F hS hF hFQ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hxF
      have h0 : (S ⟨0, hn⟩).card = 0 := Nat.eq_zero_of_le_zero (hS ⟨0, hn⟩)
      exact Finset.notMem_empty _
        (Finset.card_eq_zero.mp h0 ▸ Fintype.mem_piFinset.mp (hF hxF) ⟨0, hn⟩)
    simp [hF_empty]
  · have hsub : F ⊆ 𝒜.biUnion fun E ↦ F.filter (· ∈ E) := by
      intro x hxF
      have hxQ : x ∈ ⋃₀ {E ∈ 𝒞 | E ⊆ Q} := hQ_eq ▸ hFQ hxF
      obtain ⟨E, hE, hxE⟩ := mem_sUnion.mp hxQ
      exact Finset.mem_biUnion.mpr ⟨E, hfin.mem_toFinset.mpr hE, Finset.mem_filter.mpr ⟨hxF, hxE⟩⟩
    have hcell (E : Set (Fin n → ℝ)) (hE : E ∈ 𝒜) : (F.filter (· ∈ E)).card ≤ m ^ d := by
      have hE' : E ∈ 𝒞 ∧ E ⊆ Q := hfin.mem_toFinset.mp hE
      obtain ⟨dE, hdE, _, _⟩ := h𝒞.exists_semialgebraicDim_eq hE'.1
      have hdE_le : dE ≤ d := by
        exact_mod_cast hdE ▸ (TauCeti.semialgebraicDim_mono hE'.2).trans hd
      have hle_dE : (F.filter (· ∈ E)).card ≤ m ^ dE :=
        card_le_pow_of_mem_isCAD h𝒞 hE'.1 hdE hS ((Finset.filter_subset _ _).trans hF)
          fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact hle_dE.trans (Nat.pow_le_pow_right hm hdE_le)
    calc F.card ≤ (𝒜.biUnion fun E ↦ F.filter (· ∈ E)).card := Finset.card_le_card hsub
      _ ≤ ∑ E ∈ 𝒜, (F.filter (· ∈ E)).card := Finset.card_biUnion_le
      _ ≤ ∑ _E ∈ 𝒜, m ^ d := Finset.sum_le_sum hcell
      _ = 𝒜.card * m ^ d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ max 𝒜.card 1 * m ^ d := Nat.mul_le_mul_right _ (le_max_left _ _)

/-- **Power-saving grid bound for codimension-$\ge 2$ semialgebraic sets.** For $s \ge 2$, any
semialgebraic subset $Q \subseteq \mathbb{R}^s$ of semialgebraic dimension at most $s - 2$
satisfies `HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c` for some $c > 0$. -/
theorem exists_hasSemialgebraicGridBound_of_semialgebraicDim_le {s : ℕ} (hs : 2 ≤ s)
    {Q : Set (Fin s → ℝ)} (hQ : IsSemialgebraic Q)
    (hd : semialgebraicDim Q ≤ ((s - 2 : ℕ) : WithBot ℕ∞)) :
    ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q ((s : ℝ) - 4 / 3) c := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_grid_card_le_of_semialgebraicDim_le (by omega : 1 ≤ s) hQ hd
  refine ⟨(C : ℝ), Nat.cast_pos.mpr hC_pos, fun m S F hS hF hFQ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hxF
      have h0 : (S ⟨0, by omega⟩).card = 0 := Nat.eq_zero_of_le_zero (hS ⟨0, by omega⟩)
      exact Finset.notMem_empty _
        (Finset.card_eq_zero.mp h0 ▸ Fintype.mem_piFinset.mp (hF hxF) ⟨0, by omega⟩)
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hle : (F.card : ℝ) ≤ (C : ℝ) * (m : ℝ) ^ (s - 2 : ℕ) := by
      exact_mod_cast hC m S F hS hF hFQ
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp : ((s - 2 : ℕ) : ℝ) ≤ (s : ℝ) - 4 / 3 := by
      rw [Nat.cast_sub hs]
      linarith
    have hrpow : (m : ℝ) ^ (s - 2 : ℕ) ≤ (m : ℝ) ^ ((s : ℝ) - 4 / 3) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 hexp
    exact hle.trans (by gcongr)

end CadCounting

/-! ### 2. Dimension Drop for Polynomial Zero Loci and Finite-to-One Projections -/

section DimensionDrop

private lemma eq_zero_of_eval_eq_zero_on_open :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {U : Set (Fin n → ℝ)},
      IsOpen U → U.Nonempty → (∀ x ∈ U, eval x p = 0) → p = 0
  | 0, p, _, _, ⟨x₀, hx₀⟩, hU => by
    rw [MvPolynomial.eq_C_of_isEmpty p] at hU ⊢
    have hc : p.coeff 0 = 0 := by simpa using hU x₀ hx₀
    simp [hc]
  | n + 1, p, U, hUo, ⟨x₀, hx₀⟩, hU => by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
    let V : Set (Fin n → ℝ) := Metric.ball (Fin.tail x₀) r
    have hVo : IsOpen V := Metric.isOpen_ball
    have hVne : V.Nonempty := ⟨Fin.tail x₀, Metric.mem_ball_self hr_pos⟩
    have hcoeff : ∀ k : ℕ, (finSuccEquiv ℝ n p).coeff k = 0 := by
      intro k
      refine eq_zero_of_eval_eq_zero_on_open hVo hVne fun x' hx' ↦ ?_
      have hroot : ∀ t ∈ Metric.ball (x₀ 0) r,
          (Polynomial.map (eval x') (finSuccEquiv ℝ n p)).IsRoot t := by
        intro t ht
        rw [Polynomial.IsRoot, ← eval_eq_eval_mv_eval']
        refine hU (Fin.cons t x') (hr_sub ((dist_pi_lt_iff hr_pos).mpr fun i ↦ ?_))
        cases i using Fin.cases with
        | zero => simpa using ht
        | succ j =>
          simpa [Fin.tail] using (dist_le_pi_dist x' (Fin.tail x₀) j).trans_lt hx'
      have hinf : (Metric.ball (x₀ 0) r).Infinite := by
        rw [Real.ball_eq_Ioo]
        exact Set.Ioo_infinite (by linarith)
      have hpoly : Polynomial.map (eval x') (finSuccEquiv ℝ n p) = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono hroot)
      have hck := congrArg (fun f ↦ f.coeff k) hpoly
      simpa using hck
    exact (finSuccEquiv ℝ n).injective (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by
      simpa using hcoeff k))

private lemma exists_natCast_eq_semialgebraicDim {n : ℕ} {s : Set (Fin n → ℝ)}
    (hne : s.Nonempty) : ∃ d ≤ n, semialgebraicDim s = d := by
  have hle := TauCeti.semialgebraicDim_le s
  cases hdim : semialgebraicDim s using WithBot.recBotCoe with
  | bot => exact (TauCeti.semialgebraicDim_eq_bot_iff.not.mpr hne.ne_empty hdim).elim
  | coe a =>
    obtain ⟨d, rfl, hdn⟩ := ENat.le_natCast_iff.mp (by exact_mod_cast hdim ▸ hle : a ≤ (n : ℕ∞))
    exact ⟨d, hdn, rfl⟩

private lemma interior_nonempty_of_semialgebraicDim_eq {n : ℕ} {Q : Set (Fin n → ℝ)}
    (hQ : IsSemialgebraic Q) (hdim : semialgebraicDim Q = (n : WithBot ℕ∞)) :
    (_root_.interior Q).Nonempty := by
  obtain ⟨𝒞, h𝒞, hadapt⟩ := hQ.exists_isCAD_subset_or_disjoint
  have hne : {E ∈ 𝒞 | E ⊆ Q}.Nonempty := by
    refine nonempty_iff_ne_empty.mpr fun h0 ↦ ?_
    rw [h𝒞.semialgebraicDim_eq_iSup hadapt, h0] at hdim
    simp at hdim
  obtain ⟨E, hE, hmax⟩ :=
    exists_max_image _ semialgebraicDim (h𝒞.finite.subset (sep_subset _ _)) hne
  have hEdim : semialgebraicDim E = (n : WithBot ℕ∞) := by
    refine le_antisymm (TauCeti.semialgebraicDim_le E) ?_
    rw [← hdim, h𝒞.semialgebraicDim_eq_iSup hadapt]
    exact iSup₂_le hmax
  obtain ⟨d, ι, hι, hf⟩ := h𝒞.exists_injective_isOpenEmbedding_comp hE.1
  have hEne : E.Nonempty := (h𝒞.isConnected hE.1).nonempty
  obtain rfl : d = n := by
    exact_mod_cast (TauCeti.semialgebraicDim_eq_of_isOpenEmbedding hEne hf).symm.trans hEdim
  let e := Equiv.ofBijective ι (Finite.injective_iff_bijective.mp hι)
  let Φ : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
    { toFun := (· ∘ e.symm)
      invFun := (· ∘ e)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (e.symm i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (e i) }
  have hcomp : Φ ∘ (fun x : E ↦ x.1 ∘ ι) = (Subtype.val : E → Fin d → ℝ) := by
    funext x i
    exact congrArg x.1 (e.apply_symm_apply i)
  have hopenE : IsOpen E := by
    have hOE : IsOpenEmbedding (Subtype.val : E → Fin d → ℝ) := by
      rw [← hcomp]
      exact Φ.isOpenEmbedding.comp hf
    simpa using hOE.isOpen_range
  obtain ⟨x, hxE⟩ := hEne
  exact ⟨x, mem_interior.mpr ⟨E, hE.2, hopenE, hxE⟩⟩

private lemma interior_eval_eq_zero_empty {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    _root_.interior {x : Fin n → ℝ | eval x p = 0} = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    hp (eq_zero_of_eval_eq_zero_on_open isOpen_interior ⟨_, hx⟩ fun _ hy ↦ interior_subset hy)

/-- **Strict dimension drop for nonzero polynomial zero loci.** For any nonzero real polynomial
$p \in \mathbb{R}[X_1, \dots, X_n]$, its zero set has semialgebraic dimension strictly less than
$n$. -/
theorem semialgebraicDim_eval_eq_zero_lt {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    semialgebraicDim {x : Fin n → ℝ | eval x p = 0} < (n : WithBot ℕ∞) := by
  refine lt_of_le_of_ne (TauCeti.semialgebraicDim_le _) fun heq ↦ ?_
  have hne := interior_nonempty_of_semialgebraicDim_eq (isSemialgebraic_eval_eq_zero p) heq
  exact hne.ne_empty (interior_eval_eq_zero_empty hp)

/-- **Codimension-one bound for nonzero polynomial zero loci.** For $n \ge 1$ and any nonzero
polynomial $p \in \mathbb{R}[X_1, \dots, X_n]$, its zero set has semialgebraic dimension at most
$n - 1$. -/
theorem semialgebraicDim_eval_eq_zero_le_pred {n : ℕ} (hn : 1 ≤ n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    semialgebraicDim {x : Fin n → ℝ | eval x p = 0} ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  rcases ({x : Fin n → ℝ | eval x p = 0}).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hne
    have hdn : d < n := by exact_mod_cast hd ▸ semialgebraicDim_eval_eq_zero_lt hp
    rw [hd]
    exact_mod_cast (by omega : d ≤ n - 1)

/-- **Strict dimension drop from finite-to-one coordinate projections.** For $s \ge 1$, any
semialgebraic subset $Q \subseteq \mathbb{R}^s$ satisfying `HasFiniteToOneCoordProj s Q` has
semialgebraic dimension strictly less than $s$. -/
theorem semialgebraicDim_lt_of_hasFiniteToOneCoordProj {s : ℕ} (hs : 1 ≤ s)
    {Q : Set (Fin s → ℝ)} (hQ : IsSemialgebraic Q) (hproj : HasFiniteToOneCoordProj s Q) :
    semialgebraicDim Q < (s : WithBot ℕ∞) := by
  refine lt_of_le_of_ne (TauCeti.semialgebraicDim_le Q) fun heq ↦ ?_
  obtain ⟨y₀, hy₀⟩ := interior_nonempty_of_semialgebraicDim_eq hQ heq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  let k : Fin s := ⟨0, hs⟩
  have hfib_inf : {x ∈ Q | ∀ i : Fin s, i ≠ k → x i = y₀ i}.Infinite := by
    have hball_inf : (Metric.ball (y₀ k) r).Infinite := by
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
    refine (hball_inf.image (Function.update_injective y₀ k).injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨interior_subset (hr_sub ((dist_pi_lt_iff hr_pos).mpr fun i ↦ ?_)), fun i hi ↦ ?_⟩
    · by_cases hik : i = k
      · subst hik
        simpa using ht
      · simp [Function.update_of_ne hik, hr_pos]
    · simp [Function.update_of_ne hi]
  exact hfib_inf (hproj k y₀)

/-- **Codimension-one bound from finite-to-one coordinate projections.** For $s \ge 1$, any
semialgebraic subset $Q \subseteq \mathbb{R}^s$ satisfying `HasFiniteToOneCoordProj s Q` has
semialgebraic dimension at most $s - 1$. -/
theorem semialgebraicDim_le_pred_of_hasFiniteToOneCoordProj {s : ℕ} (hs : 1 ≤ s)
    {Q : Set (Fin s → ℝ)} (hQ : IsSemialgebraic Q) (hproj : HasFiniteToOneCoordProj s Q) :
    semialgebraicDim Q ≤ ((s - 1 : ℕ) : WithBot ℕ∞) := by
  rcases Q.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hne
    have hds : d < s := by
      exact_mod_cast hd ▸ semialgebraicDim_lt_of_hasFiniteToOneCoordProj hs hQ hproj
    rw [hd]
    exact_mod_cast (by omega : d ≤ s - 1)

end DimensionDrop

/-! ### 3. Unconditional Base Cases and Dimension-Threshold Sharpness Witnesses -/

section Witnesses

/-- The diagonal line $\{(t, t, t) \in \mathbb{R}^3 \mid t \in \mathbb{R}\}$ in $\mathbb{R}^3$,
a $1$-dimensional semialgebraic set satisfying `HasFiniteToOneCoordProj 3` and the dimension
threshold $\dim \le 3 - 2 = 1$. -/
@[expose]
def diagLine3 : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | x 1 = x 0 ∧ x 2 = x 0}

/-- Definitional equality for `PaperLib.RealAlgebraic.diagLine3`. -/
theorem diagLine3_def :
    diagLine3 = {x : Fin 3 → ℝ | x 1 = x 0 ∧ x 2 = x 0} :=
  rfl

/-- Membership characterization for `PaperLib.RealAlgebraic.diagLine3`. -/
theorem mem_diagLine3_iff {x : Fin 3 → ℝ} :
    x ∈ diagLine3 ↔ x 1 = x 0 ∧ x 2 = x 0 :=
  Iff.rfl

/-- The diagonal line `diagLine3` is semialgebraic in $\mathbb{R}^3$. -/
theorem isSemialgebraic_diagLine3 : IsSemialgebraic diagLine3 := by
  have h1 := isSemialgebraic_eval_eq_zero (X 1 - X 0 : MvPolynomial (Fin 3) ℝ)
  have h2 := isSemialgebraic_eval_eq_zero (X 2 - X 0 : MvPolynomial (Fin 3) ℝ)
  convert h1.inter h2 using 1
  ext x
  rw [mem_diagLine3_iff]
  simp [sub_eq_zero]

/-- Every $2$-coordinate projection of `diagLine3` is injective, hence finite-to-one. -/
theorem hasFiniteToOneCoordProj_diagLine3 : HasFiniteToOneCoordProj 3 diagLine3 := by
  intro k y
  refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hx0 : x₁ 0 = x₂ 0 := by
    fin_cases k
    · exact (hx₁.1.1.symm.trans ((hx₁.2 1 (by decide)).trans (hx₂.2 1 (by decide)).symm)).trans
        hx₂.1.1
    · exact (hx₁.2 0 (by decide)).trans (hx₂.2 0 (by decide)).symm
    · exact (hx₁.2 0 (by decide)).trans (hx₂.2 0 (by decide)).symm
  ext i
  fin_cases i
  · exact hx0
  · exact hx₁.1.1.trans (hx0.trans hx₂.1.1.symm)
  · exact hx₁.1.2.trans (hx0.trans hx₂.1.2.symm)

/-- The diagonal line `diagLine3` has semialgebraic dimension $1$. -/
theorem semialgebraicDim_diagLine3 : semialgebraicDim diagLine3 = (1 : ℕ) := by
  let e : (Fin 1 → ℝ) → Fin 3 → ℝ := fun t _ ↦ t 0
  have he : IsEmbedding e :=
    .of_comp (by fun_prop) (g := fun x : Fin 3 → ℝ ↦ fun _ : Fin 1 ↦ x 0) (by fun_prop) <| by
      convert (Homeomorph.refl (Fin 1 → ℝ)).isEmbedding using 1
      funext t i
      fin_cases i
      rfl
  have himg : e '' Set.univ = diagLine3 := by
    ext x
    refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨by simp [← ht, e], by simp [← ht, e]⟩, fun hx ↦ ?_⟩
    refine ⟨fun _ ↦ x 0, Set.mem_univ _, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hx.1.symm
    · exact hx.2.symm
  rw [← himg, TauCeti.semialgebraicDim_image_of_isEmbedding he, TauCeti.semialgebraicDim_univ]

/-- The diagonal line `diagLine3` satisfies
`HasCartesianGridBound 3 diagLine3 ((3 : ℝ) - 4 / 3) 1`. -/
theorem hasSemialgebraicGridBound_diagLine3 :
    HasCartesianGridBound 3 diagLine3 ((3 : ℝ) - 4 / 3) 1 := by
  intro m S F hS hF hFQ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hxF
      have h0 : (S 0).card = 0 := Nat.eq_zero_of_le_zero (hS 0)
      exact Finset.notMem_empty _
        (Finset.card_eq_zero.mp h0 ▸ Fintype.mem_piFinset.mp (hF hxF) 0)
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hinj : Set.InjOn (fun x : Fin 3 → ℝ ↦ x 0) (↑F : Set (Fin 3 → ℝ)) := by
      intro x hx y hy hxy
      have hx' := hFQ hx
      have hy' := hFQ hy
      ext i
      fin_cases i
      · exact hxy
      · exact hx'.1.trans (hxy.trans hy'.1.symm)
      · exact hx'.2.trans (hxy.trans hy'.2.symm)
    have hcard_le : F.card ≤ m := by
      calc F.card = (F.image fun x : Fin 3 → ℝ ↦ x 0).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (S 0).card := Finset.card_le_card fun t ht ↦ by
            obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp ht
            exact Fintype.mem_piFinset.mp (hF hxF) 0
        _ ≤ m := hS 0
    have hle : (F.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_le
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpow : (m : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) - 4 / 3) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ (3 : ℝ) - 4 / 3 by norm_num)
    simpa using hle.trans hrpow

/-- **Unconditional $1$-dimensional base case in $\mathbb{R}^3$.** The diagonal line `diagLine3`
is nonempty, semialgebraic, satisfies `HasFiniteToOneCoordProj 3`, has semialgebraic dimension
$1 = 3 - 2$, and satisfies `HasCartesianGridBound 3 diagLine3 ((3 : ℝ) - 4 / 3) 1` (hence also
with some constant $c > 0$). -/
theorem diagLine3_elekes_szabo_base :
    diagLine3.Nonempty ∧ IsSemialgebraic diagLine3 ∧ HasFiniteToOneCoordProj 3 diagLine3 ∧
      semialgebraicDim diagLine3 = (1 : ℕ) ∧
      HasCartesianGridBound 3 diagLine3 ((3 : ℝ) - 4 / 3) 1 :=
  ⟨⟨0, by simp [diagLine3]⟩, isSemialgebraic_diagLine3, hasFiniteToOneCoordProj_diagLine3,
    semialgebraicDim_diagLine3, hasSemialgebraicGridBound_diagLine3⟩

/-- For every $s \ge 1$, the sum-zero hyperplane `sumZeroHyperplane s` has semialgebraic
dimension $s - 1$. -/
theorem semialgebraicDim_sumZeroHyperplane {s : ℕ} (hs : 1 ≤ s) :
    semialgebraicDim (sumZeroHyperplane s) = ((s - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let e : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun y ↦ Fin.cons (-∑ i : Fin k, y i) y
  have he : IsEmbedding e :=
    .of_comp (by fun_prop) (g := Fin.tail) (by fun_prop) <| by
      convert (Homeomorph.refl (Fin k → ℝ)).isEmbedding using 1
      funext y
      simp [e]
  have himg : e '' Set.univ = sumZeroHyperplane (k + 1) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_sumZeroHyperplane_iff, Fin.sum_univ_succ]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨Fin.tail x, ?_⟩⟩
    · rw [← hy]
      simp [e]
    · have hx0 : x 0 = -∑ i : Fin k, x i.succ := eq_neg_of_add_eq_zero_left hx
      ext i
      cases i using Fin.cases with
      | zero => exact hx0.symm
      | succ j => rfl
  rw [← himg, TauCeti.semialgebraicDim_image_of_isEmbedding he, TauCeti.semialgebraicDim_univ]
  simp

/-- **Sharpness of the $\dim \le s - 2$ threshold ($s \ge 2$).** For $s \ge 2$, the sum-zero
hyperplane `sumZeroHyperplane s` is semialgebraic, satisfies `HasFiniteToOneCoordProj s`, has
semialgebraic dimension $s - 1$, and admits no Cartesian grid bound
`HasCartesianGridBound s (sumZeroHyperplane s) ((s : ℝ) - 4 / 3) c` with $c > 0$. -/
theorem sumZeroHyperplane_dim_sharpness {s : ℕ} (hs : 2 ≤ s) :
    IsSemialgebraic (sumZeroHyperplane s) ∧ HasFiniteToOneCoordProj s (sumZeroHyperplane s) ∧
      semialgebraicDim (sumZeroHyperplane s) = ((s - 1 : ℕ) : WithBot ℕ∞) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s (sumZeroHyperplane s) ((s : ℝ) - 4 / 3) c :=
  ⟨isSemialgebraic_sumZeroHyperplane s, hasFiniteToOneCoordProj_sumZeroHyperplane s,
    semialgebraicDim_sumZeroHyperplane (by omega),
    fun ⟨c, _, hc⟩ ↦ not_exists_hasCartesianGridBound_sumZeroHyperplane hs
      (by linarith : (s : ℝ) - 4 / 3 < (s : ℝ) - 1) ⟨c, hc⟩⟩

/-- **Sharpness witness in $\mathbb{R}^3$.** The hyperplane `sumZeroHyperplane 3` has
semialgebraic dimension $2 = 3 - 1$, satisfies `IsSemialgebraic` and `HasFiniteToOneCoordProj 3`,
and fails `HasCartesianGridBound 3 (sumZeroHyperplane 3) ((3 : ℝ) - 4 / 3) c` for every
$c > 0$. -/
theorem sumZeroHyperplane_three_sharpness :
    IsSemialgebraic (sumZeroHyperplane 3) ∧ HasFiniteToOneCoordProj 3 (sumZeroHyperplane 3) ∧
      semialgebraicDim (sumZeroHyperplane 3) = (2 : ℕ) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound 3 (sumZeroHyperplane 3) ((3 : ℝ) - 4 / 3) c :=
  sumZeroHyperplane_dim_sharpness (by decide)

end Witnesses

end PaperLib.RealAlgebraic
