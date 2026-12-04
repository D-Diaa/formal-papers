module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.Defs

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.BernoulliEval
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.DilatonEquation
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.EdgeContraction
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentDegreeBound
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.SeriesEquation
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.WittenKontsevichTop

/-!
# Cell-Graph Higher-Genus Catalan Laurent Polynomiality

This module combines the cell-graph edge-contraction recursion, spectral Catalan series bridge,
Laurent degree bound, multivariate dilaton equation, Harer--Zagier one-vertex Bernoulli evaluation,
and Witten--Kontsevich top-degree identification into the unconditional Laurent polynomiality
theorem for higher-genus labeled cell-graph enumeration $C_{g,n}(\mu_1, \dots, \mu_n)$, together
with exact low-genus cell-graph counts, verified base-witness series coefficients, and sharpness of
the stability condition `2 < 2 * g + n`, under standard Lean axioms.

## Main definitions

* `PaperLib.CellGraph.catalanLaurentPoly`: distinguished multivariate Laurent polynomial
  $F_{g,n}(t_1, \dots, t_n) \in \mathbb{Q}[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ for stable $(g, n)$.

## Main results

* `PaperLib.CellGraph.cellGraphCount_zero_two`, `PaperLib.CellGraph.cellGraphCount_zero_four`,
  `PaperLib.CellGraph.cellGraphCount_zero_six`,
  `PaperLib.CellGraph.cellGraphCount_zero_eq_catalan_small`,
  `PaperLib.CellGraph.cellGraphCount_one_two`, `PaperLib.CellGraph.cellGraphCount_one_four`,
  `PaperLib.CellGraph.cellGraphCount_one_six`,
  `PaperLib.CellGraph.cellGraphCount_zero_one_one_two`: exact low-genus cell-graph counts.
* `PaperLib.CellGraph.laurentWitness11_coeff_two`,
  `PaperLib.CellGraph.laurentWitness11_coeff_four`,
  `PaperLib.CellGraph.laurentWitness11_coeff_six`,
  `PaperLib.CellGraph.laurentWitness03_coeff_one_one_two`: verified series coefficients of the
  explicit base witnesses.
* `PaperLib.CellGraph.not_exists_catalanLaurentPoly_zero_one`: sharpness of the stability
  condition `2 < 2 * g + n` at `(0, 1)`.
* `PaperLib.CellGraph.exists_catalanLaurentPoly`, `PaperLib.CellGraph.catalanLaurentPoly_series`,
  `PaperLib.CellGraph.catalanLaurentPoly_deg`, `PaperLib.CellGraph.catalanLaurentPoly_inv`,
  `PaperLib.CellGraph.catalanLaurentPoly_eval_one`, `PaperLib.CellGraph.catalanLaurentPoly_top`:
  Laurent polynomiality, sharp degree bound `6 * g + 3 * n - 6`, reciprocal symmetry,
  Harer--Zagier Euler-characteristic evaluation at `(1, ..., 1)`, and Witten--Kontsevich top
  positive part.

## References

* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math.
  **85** (1986), 457–485.
* G. Chapuy, M. Marcus, and G. Schaeffer, *A bijection for rooted maps on orientable surfaces*,
  SIAM J. Discrete Math. **23** (2009), 1587–1611.
* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorems 3.3 and 5.1.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315, Theorems 1.1
  and 4.4.
-/

public section

open Finset
open scoped Nat

namespace PaperLib.CellGraph

/-! ### 1. Exact Low-Genus Cell-Graph Counts and Explicit Witness Series Coefficients -/

private def finOrbitCount {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  (univ.filter fun x : Fin d ↦ ∀ k : Fin d, x ≤ (σ ^ (k : ℕ)) x).card

private lemma finOrbitCount_eq_orbitCount {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    finOrbitCount σ = TauCeti.orbitCount σ := by
  have hmem : ∀ (x : Fin d) (z : ℤ), ∃ k : Fin d, (σ ^ (k : ℕ)) x = (σ ^ z) x := by
    intro x z
    let p := Function.minimalPeriod σ x
    have hp : 0 < p := by
      dsimp only [p]; rw [← σ.ncard_setOf_sameCycle x]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, Equiv.Perm.SameCycle.refl σ x⟩
    have hfix : Function.IsFixedPt (σ ^ p) x := by
      change (σ ^ p) x = x
      simpa only [Equiv.Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    have hz0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (by positivity)
    have hz_lt : z % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos z (by positivity)
    have hp_le : p ≤ d := by
      dsimp only [p]; rw [← σ.ncard_setOf_sameCycle x]
      simpa using Set.ncard_le_ncard (Set.subset_univ {y | σ.SameCycle x y}) (Set.toFinite _)
    refine ⟨⟨(z % (p : ℤ)).toNat, lt_of_lt_of_le (by omega) hp_le⟩, ?_⟩
    have hdiv : z % (p : ℤ) + (p : ℤ) * (z / (p : ℤ)) = z := Int.emod_add_mul_ediv z p
    have hq : Function.IsFixedPt ((σ ^ p) ^ (z / (p : ℤ))) x := hfix.perm_zpow (z / (p : ℤ))
    calc (σ ^ (z % (p : ℤ)).toNat) x = (σ ^ (z % (p : ℤ))) x := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hz0]
      _ = (σ ^ (z % (p : ℤ))) (((σ ^ p) ^ (z / (p : ℤ))) x) := by rw [hq.eq]
      _ = (σ ^ z) x := by
          rw [← Equiv.Perm.mul_apply, ← zpow_natCast σ p, ← zpow_mul, ← zpow_add, hdiv]
  let S : Finset (Fin d) := univ.filter fun x : Fin d ↦ ∀ k : Fin d, x ≤ (σ ^ (k : ℕ)) x
  let orb (x : Fin d) : Finset (Fin d) := univ.image fun k : Fin d ↦ (σ ^ (k : ℕ)) x
  have horb_ne (x : Fin d) : (orb x).Nonempty :=
    ⟨x, mem_image.mpr ⟨⟨0, x.pos⟩, mem_univ _, by simp⟩⟩
  have horb_sub {x y : Fin d} (hxy : σ.SameCycle x y) : orb x ⊆ orb y := by
    intro w hw; rw [mem_image] at hw ⊢; rcases hw with ⟨k, _, rfl⟩
    have hxk : σ.SameCycle x ((σ ^ (k : ℕ)) x) := ⟨(k : ℕ), by rw [zpow_natCast]⟩
    obtain ⟨z, hz⟩ := hxy.symm.trans hxk
    obtain ⟨k', hk'⟩ := hmem y z; exact ⟨k', mem_univ _, hk'.trans hz⟩
  have hbij : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ S := by
    refine Equiv.ofBijective
      (fun q ↦ ⟨Quotient.liftOn q (fun x ↦ (orb x).min' (horb_ne x)) fun x y hxy ↦ ?_, ?_⟩) ⟨?_, ?_⟩
    · have heq : orb x = orb y := Subset.antisymm (horb_sub hxy) (horb_sub hxy.symm); congr 1
    · induction q using Quotient.inductionOn with
      | _ x =>
        dsimp only [Quotient.liftOn_mk]; rw [mem_filter]; refine ⟨mem_univ _, fun k ↦ ?_⟩
        rcases mem_image.mp (Finset.min'_mem (orb x) (horb_ne x)) with ⟨j, _, hj⟩
        obtain ⟨r, hr⟩ := hmem x (((k : ℕ) + (j : ℕ) : ℕ) : ℤ)
        refine Finset.min'_le (orb x) _ (mem_image.mpr ⟨r, mem_univ r, ?_⟩)
        rw [← hj, ← Equiv.Perm.mul_apply, ← pow_add]; simpa only [zpow_natCast] using hr
    · refine Quotient.ind₂ fun x y heq ↦ ?_
      rcases mem_image.mp (Finset.min'_mem (orb x) (horb_ne x)) with ⟨kx, _, hkx⟩
      rcases mem_image.mp (Finset.min'_mem (orb y) (horb_ne y)) with ⟨ky, _, hky⟩
      have h1 : σ.SameCycle x ((orb x).min' (horb_ne x)) := ⟨(kx : ℕ), by rw [zpow_natCast, hkx]⟩
      have h2 : σ.SameCycle y ((orb y).min' (horb_ne y)) := ⟨(ky : ℕ), by rw [zpow_natCast, hky]⟩
      have heq' : (orb x).min' (horb_ne x) = (orb y).min' (horb_ne y) := congrArg Subtype.val heq
      rw [heq'] at h1; exact Quotient.sound (h1.trans h2.symm)
    · rintro ⟨x, hx⟩; rw [mem_filter] at hx
      refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x, Subtype.ext (le_antisymm
        (Finset.min'_le (orb x) x (mem_image.mpr ⟨⟨0, x.pos⟩, mem_univ _, by simp⟩)) ?_)⟩
      refine Finset.le_min' (orb x) (horb_ne x) x fun y hy ↦ ?_
      rcases mem_image.mp hy with ⟨k, _, rfl⟩; exact hx.2 k
  rw [TauCeti.orbitCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]; rfl

private def oneVertexDecPred (g m : ℕ) (τ : Equiv.Perm (Fin (2 * m))) : Bool :=
  decide ((∀ x, τ x ≠ x) ∧ (∀ x, τ (τ x) = x) ∧
    (1 : ℤ) - (m : ℤ) + (finOrbitCount (finRotate (2 * m) * τ) : ℤ) = 2 - 2 * (g : ℤ))

private lemma cellGraphCount_oneVertex_eq_filter_card (g m : ℕ) (hm : 0 < m) :
    cellGraphCount g ![2 * m] =
      (univ.filter fun τ : Equiv.Perm (Fin (2 * m)) ↦ oneVertexDecPred g m τ = true).card := by
  rw [cellGraphCount_oneVertex_even g m hm]
  have hiff : ∀ τ : Equiv.Perm (Fin (2 * m)),
      ((∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
        (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * τ) : ℤ) = 2 - 2 * (g : ℤ)) ↔
        oneVertexDecPred g m τ = true := fun τ ↦ by
    simp only [oneVertexDecPred, decide_eq_true_eq, finOrbitCount_eq_orbitCount]; tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `C_{0,1}(2) = 1` (`= catalan 1`). -/
@[simp] theorem cellGraphCount_zero_two : cellGraphCount 0 ![2] = 1 := by
  simpa [catalan_one] using cellGraphCount_zero_one_even (m := 1) Nat.one_pos

/-- `C_{0,1}(4) = 2` (`= catalan 2`). -/
@[simp] theorem cellGraphCount_zero_four : cellGraphCount 0 ![4] = 2 := by
  simpa [catalan_two] using cellGraphCount_zero_one_even (m := 2) Nat.two_pos

/-- `C_{0,1}(6) = 5` (`= catalan 3`). -/
@[simp] theorem cellGraphCount_zero_six : cellGraphCount 0 ![6] = 5 := by
  simpa [catalan_three] using cellGraphCount_zero_one_even (m := 3) (by decide)

/-- Agreement of low-degree genus-`0` one-vertex cell-graph counts with `catalan 1, 2, 3`. -/
theorem cellGraphCount_zero_eq_catalan_small :
    cellGraphCount 0 ![2] = catalan 1 ∧ cellGraphCount 0 ![4] = catalan 2 ∧
      cellGraphCount 0 ![6] = catalan 3 := by
  rw [cellGraphCount_zero_two, cellGraphCount_zero_four, cellGraphCount_zero_six,
    catalan_one, catalan_two, catalan_three]; exact ⟨rfl, rfl, rfl⟩

/-- `C_{1,1}(2) = 0`: no genus-`1` cell graph has a single vertex of degree `2`. -/
@[simp] theorem cellGraphCount_one_two : cellGraphCount 1 ![2] = 0 :=
  (cellGraphCount_oneVertex_eq_filter_card 1 1 Nat.one_pos).trans (by decide)

/-- `C_{1,1}(4) = 1`: there is a unique genus-`1` cell graph on one vertex of degree `4`. -/
@[simp] theorem cellGraphCount_one_four : cellGraphCount 1 ![4] = 1 :=
  (cellGraphCount_oneVertex_eq_filter_card 1 2 Nat.two_pos).trans (by decide)

/-- `C_{1,1}(6) = 10`: there are `10` genus-`1` cell graphs on one vertex of degree `6`. -/
@[simp] theorem cellGraphCount_one_six : cellGraphCount 1 ![6] = 10 :=
  (cellGraphCount_oneVertex_eq_filter_card 1 3 (by decide)).trans (by decide)

private def dartEquiv0112 : DartType ![1, 1, 2] ≃ Fin 4 where
  toFun := fun ⟨i, j⟩ ↦
    if i = 0 then 0 else if i = 1 then 1 else ⟨(2 + j.1) % 4, Nat.mod_lt _ (by decide)⟩
  invFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨1, ⟨0, by decide⟩⟩
    | 2 => ⟨2, ⟨0, by decide⟩⟩
    | 3 => ⟨2, ⟨1, by decide⟩⟩
  left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma permCongr_mul_eq {α β : Type*} (e : α ≃ β) (p q : Equiv.Perm α) :
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]

/-- `C_{0,3}(1, 1, 2) = 2`: there are two genus-`0` three-vertex cell graphs of degree profile
`(1, 1, 2)`. -/
@[simp] theorem cellGraphCount_zero_one_one_two : cellGraphCount 0 ![1, 1, 2] = 2 := by
  let E := dartEquiv0112
  have hrot : E.permCongr (vertexRot ![1, 1, 2]) = Equiv.swap 2 3 := by
    apply Equiv.ext; intro k; fin_cases k <;> decide
  let p4 : Equiv.Perm (Fin 4) → Bool := fun σ ↦
    decide ((∀ x, σ x ≠ x) ∧ (∀ x, σ (σ x) = x) ∧ finOrbitCount (Equiv.swap 2 3 * σ) = 1)
  have hiff : ∀ τ : Equiv.Perm (DartType ![1, 1, 2]),
      IsCellGraphMatching 0 ![1, 1, 2] τ ↔ p4 (E.permCongr τ) = true := fun τ ↦ by
    have horb : finOrbitCount (Equiv.swap 2 3 * E.permCongr τ) =
        TauCeti.orbitCount (vertexRot ![1, 1, 2] * τ) := by
      rw [finOrbitCount_eq_orbitCount, ← hrot, ← permCongr_mul_eq E, Equiv.orbitCount_permCongr]
    have hsum : ∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℕ) i = 4 := by decide
    simp only [p4, decide_eq_true_eq, horb]
    refine ⟨fun h ↦ ?_, fun ⟨hfpf, hinv, horb1⟩ ↦ (isCellGraphMatching_iff ..).mpr ?_⟩
    · rw [isCellGraphMatching_iff] at h
      refine ⟨fun x hx ↦ h.2.2.2.1 (E.symm x)
        (by simpa [Equiv.permCongr_apply] using congrArg E.symm hx),
        fun x ↦ by simp [Equiv.permCongr_apply, h.2.2.1], ?_⟩
      have heu := h.2.2.2.2.2; rw [hsum] at heu; omega
    · refine ⟨by decide, by decide,
        fun x ↦ E.injective (by simpa [Equiv.permCongr_apply] using hinv (E x)),
        fun x hx ↦ hfpf (E x) (by simpa [Equiv.permCongr_apply] using congrArg E hx),
        ⟨fun x y ↦ ?_⟩, by rw [hsum, horb1]; norm_num⟩
      have : Nonempty (DartType ![1, 1, 2]) := ⟨E.symm 0⟩
      obtain ⟨z, hz⟩ := (TauCeti.orbitCount_le_one_iff.mp (Nat.le_of_eq horb1)) x y
      exact ⟨⟨(vertexRot ![1, 1, 2] * τ) ^ z, zpow_mem (mul_mem
        (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) z⟩, hz⟩
  have hcard : (univ.filter fun σ : Equiv.Perm (Fin 4) ↦ p4 σ = true).card = 2 := by decide
  rw [cellGraphCount_def,
    Nat.card_congr (Equiv.subtypeEquiv E.permCongr (q := fun σ ↦ p4 σ = true) hiff),
    Nat.card_eq_fintype_card, Fintype.card_subtype, hcard]

/-- Degree-`2` series agreement for `laurentWitness11`:
`coeff (2) = 0 = cellGraphCount 1 ![2] / 2`. -/
theorem laurentWitness11_coeff_two :
    MvPowerSeries.coeff (Finsupp.single 0 2) (evalLaurentInSeries laurentWitness11) =
      MvPowerSeries.coeff (Finsupp.single 0 2) (cellGraphGenSeries 1 1) :=
  congrArg (MvPowerSeries.coeff (Finsupp.single 0 2)) evalLaurentInSeries_laurentWitness11

/-- Degree-`4` series agreement for `laurentWitness11`:
`coeff (4) = 1 / 4 = cellGraphCount 1 ![4] / 4`. -/
theorem laurentWitness11_coeff_four :
    MvPowerSeries.coeff (Finsupp.single 0 4) (evalLaurentInSeries laurentWitness11) =
      MvPowerSeries.coeff (Finsupp.single 0 4) (cellGraphGenSeries 1 1) :=
  congrArg (MvPowerSeries.coeff (Finsupp.single 0 4)) evalLaurentInSeries_laurentWitness11

/-- Degree-`6` series agreement for `laurentWitness11`:
`coeff (6) = 5 / 3 = cellGraphCount 1 ![6] / 6`. -/
theorem laurentWitness11_coeff_six :
    MvPowerSeries.coeff (Finsupp.single 0 6) (evalLaurentInSeries laurentWitness11) =
      MvPowerSeries.coeff (Finsupp.single 0 6) (cellGraphGenSeries 1 1) :=
  congrArg (MvPowerSeries.coeff (Finsupp.single 0 6)) evalLaurentInSeries_laurentWitness11

/-- Degree-`(1, 1, 2)` series agreement for `laurentWitness03`:
`coeff (1, 1, 2) = 1 = cellGraphCount 0 ![1, 1, 2] / (1 * 1 * 2)`. -/
theorem laurentWitness03_coeff_one_one_two :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2)
      (evalLaurentInSeries laurentWitness03) =
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2)
      (cellGraphGenSeries 0 3) :=
  congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2))
    evalLaurentInSeries_laurentWitness03

/-! ### 2. Stability Sharpness and Unconditional Laurent Polynomiality Theorem -/

private lemma coeff_cellGraphGenSeries_fin1 (g : ℕ) {k : ℕ} (hk : 0 < k) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (cellGraphGenSeries g 1) =
      (cellGraphCount g ![k] : ℚ) / (k : ℚ) := by
  rw [coeff_cellGraphGenSeries]
  have hpos : ∀ i : Fin 1, 0 < (Finsupp.single (0 : Fin 1) k) i :=
    fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]; exact hk
  have hfn : (fun i : Fin 1 ↦ (Finsupp.single (0 : Fin 1) k) i) = ![k] :=
    funext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]; rfl
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hpos hc, hfn, Fin.prod_univ_one, Finsupp.single_eq_same]

/-- **Stability-hypothesis sharpness at `(g, n) = (0, 1)`**: when `2 < 2 * g + n` is dropped at
`(g, n) = (0, 1)` (`0 < 1`, `2 * 0 + 1 = 1 ≤ 2`), no `F : LaurentPoly 1` of Laurent degree at most
`6 * 0 + 3 * 1 - 6 = 0` expands under `evalLaurentInSeries` to `cellGraphGenSeries 0 1`. -/
theorem not_exists_catalanLaurentPoly_zero_one :
    ¬ ∃ F : LaurentPoly 1,
      evalLaurentInSeries F = cellGraphGenSeries 0 1 ∧
        HasLaurentDegLE (6 * 0 + 3 * 1 - 6) F := by
  rintro ⟨F, hser, hdeg⟩
  have hF : F = AddMonoidAlgebra.single 0 (F.coeff 0) := by
    ext e; rw [AddMonoidAlgebra.coeff_single]
    by_cases he : e = 0
    · subst he; simp
    · rw [Finsupp.single_eq_of_ne he]
      by_contra hne
      have h0 : expAbsDeg e ≤ 0 := hdeg e (Finsupp.mem_support_iff.mpr hne)
      exact he (Finsupp.ext fun i ↦ by
        rw [Subsingleton.elim i 0]; simpa [expAbsDeg_eq_sum] using h0)
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)) hser
  have hs0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have hev0 : evalLaurentInSeries (n := 1) (AddMonoidAlgebra.single 0 (F.coeff 0)) =
      MvPowerSeries.C (F.coeff 0) := by
    rw [evalLaurentInSeries_single]; simp; rfl
  rw [hF, hev0, MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hs0,
    coeff_cellGraphGenSeries_fin1 0 (by decide), cellGraphCount_zero_two] at hc
  norm_num at hc

/-- **Higher-genus cell-graph Laurent polynomiality, Harer--Zagier specialization, and
Witten--Kontsevich asymptotics**
(J. Harer and D. Zagier, *Invent. Math.* **85** (1986), 457--485;
G. Chapuy, M. Marcus, and G. Schaeffer, *SIAM J. Discrete Math.* **23** (2009), 1587--1611;
M. Mulase and M. Penkava, *Adv. Math.* **230** (2012), 1322--1339, Theorems 3.3 and 5.1;
O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *Contemp. Math.* **593** (2013), 263--315,
Theorems 1.1 and 4.4):
for every `(g, n)` with `0 < n` and `2 < 2 * g + n`, there exists a multivariate Laurent polynomial
`F ∈ ℚ[t_1^{±1}, ..., t_n^{±1}]` whose spectral series expansion equals `cellGraphGenSeries g n`,
whose Laurent `ℓ¹`-degree is at most `6 * g + 3 * n - 6`, which is invariant under
`t_i ↦ t_i⁻¹`, evaluates at `(1, ..., 1)` to `(-1)^n * moduliCurveEulerChar g n`, and has top
positive homogeneous part `wkTopLaurentPoly g n`. -/
theorem exists_catalanLaurentPoly {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n) :
    ∃ F : LaurentPoly n,
      evalLaurentInSeries F = cellGraphGenSeries g n ∧
        HasLaurentDegLE (6 * g + 3 * n - 6) F ∧
        invVarsLaurent n F = F ∧
        evalLaurentAtOne F = (-1 : ℚ) ^ n * moduliCurveEulerChar g n ∧
        topPositivePart (6 * g + 3 * n - 6) F = wkTopLaurentPoly g n := by
  refine ⟨catalanRecPoly g n,
    evalLaurentInSeries_catalanRecPoly hn hstab,
    hasLaurentDegLE_catalanRecPoly hn hstab,
    invVarsLaurent_catalanRecPoly hn hstab,
    ?_,
    topPositivePart_catalanRecPoly_of_permSym
      (fun g' n' hn' hstab' σ ↦ permVarsLaurent_catalanRecPoly hn' hstab' σ) hn hstab⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact evalLaurentAtOne_catalanRecPoly_zero (by omega)
  · refine evalLaurentAtOne_catalanRecPoly_of_one hg hn ?_
    exact evalLaurentAtOne_oneVertex_eq_bernoulli hg
      (evalLaurentInSeries_catalanRecPoly Nat.one_pos (by omega))
      (isOddOrConst_catalanRecPoly g 1 0)
      (evalVar_negOne_catalanRecPoly g 0)
      (invVarsLaurent_catalanRecPoly Nat.one_pos (by omega))

/-- Distinguished multivariate Laurent polynomial $F_{g,n}(t_1, \dots, t_n) \in
\mathbb{Q}[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$ for `0 < n` and `2 < 2 * g + n`. -/
noncomputable def catalanLaurentPoly {g n : ℕ} (hn : 0 < n)
    (hstab : 2 < 2 * g + n) : LaurentPoly n :=
  (exists_catalanLaurentPoly hn hstab).choose

/-- Spectral power-series expansion of `catalanLaurentPoly` in `MvPowerSeries (Fin n) ℚ`. -/
theorem catalanLaurentPoly_series {g n : ℕ} (hn : 0 < n)
    (hstab : 2 < 2 * g + n) :
    evalLaurentInSeries (catalanLaurentPoly hn hstab) = cellGraphGenSeries g n :=
  (exists_catalanLaurentPoly hn hstab).choose_spec.1

/-- Laurent `ℓ¹`-degree bound `HasLaurentDegLE (6 * g + 3 * n - 6)` for `catalanLaurentPoly`. -/
theorem catalanLaurentPoly_deg {g n : ℕ} (hn : 0 < n)
    (hstab : 2 < 2 * g + n) :
    HasLaurentDegLE (6 * g + 3 * n - 6) (catalanLaurentPoly hn hstab) :=
  (exists_catalanLaurentPoly hn hstab).choose_spec.2.1

/-- Reciprocal symmetry $F_{g,n}(t_1^{-1}, \dots, t_n^{-1}) = F_{g,n}(t_1, \dots, t_n)$. -/
theorem catalanLaurentPoly_inv {g n : ℕ} (hn : 0 < n)
    (hstab : 2 < 2 * g + n) :
    invVarsLaurent n (catalanLaurentPoly hn hstab) = catalanLaurentPoly hn hstab :=
  (exists_catalanLaurentPoly hn hstab).choose_spec.2.2.1

/-- Harer--Zagier specialization $F_{g,n}(1, \dots, 1) = (-1)^n \chi(\mathcal{M}_{g,n})$. -/
theorem catalanLaurentPoly_eval_one {g n : ℕ} (hn : 0 < n)
    (hstab : 2 < 2 * g + n) :
    evalLaurentAtOne (catalanLaurentPoly hn hstab) = (-1 : ℚ) ^ n * moduliCurveEulerChar g n :=
  (exists_catalanLaurentPoly hn hstab).choose_spec.2.2.2.1

/-- Witten--Kontsevich highest homogeneous part of `catalanLaurentPoly`. -/
theorem catalanLaurentPoly_top {g n : ℕ} (hn : 0 < n)
    (hstab : 2 < 2 * g + n) :
    topPositivePart (6 * g + 3 * n - 6) (catalanLaurentPoly hn hstab) = wkTopLaurentPoly g n :=
  (exists_catalanLaurentPoly hn hstab).choose_spec.2.2.2.2

end PaperLib.CellGraph
