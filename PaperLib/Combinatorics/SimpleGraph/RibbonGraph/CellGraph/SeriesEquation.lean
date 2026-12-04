module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.SeriesOps

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.EdgeContraction
import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.SeriesBridge

/-!
# Generating-Series Recursion, Laurent Identification, and Symmetries

This module completes the spectral-curve identification between the recursively defined Laurent
polynomials `catalanRecPoly g n` and the higher-genus Catalan cell-graph generating series
`cellGraphGenSeries g n`, under standard Lean axioms.

## Main results

* `PaperLib.CellGraph.mul_eulerDerivSeries_cellGraphGenSeries_rec`: generating-series recursion
  for all stable pairs $(g, n)$.
* `PaperLib.CellGraph.evalLaurentInSeries_laurentWitness11`,
  `PaperLib.CellGraph.evalLaurentInSeries_laurentWitness03`,
  `PaperLib.CellGraph.evalLaurentInSeries_catalanRecPoly`: identification
  $\mathrm{ev}_{\mathrm{Cat}}(F_{g,n}) = \mathcal{F}_{g,n}$.
* `PaperLib.CellGraph.invVarsLaurent_catalanRecPoly`,
  `PaperLib.CellGraph.permVarsLaurent_catalanRecPoly`: reciprocal and permutation symmetries of
  `catalanRecPoly g n`.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorem 3.3.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315, Theorem 1.1.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### 1. Basic Coefficient and Cancellation Helpers -/

private lemma constantCoeff_toMvPowerSeries {n : ℕ} (i : Fin n) (p : PowerSeries ℚ) :
    MvPowerSeries.constantCoeff (p.toMvPowerSeries i) = PowerSeries.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_toMvPowerSeries]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma isUnit_of_constantCoeff_ne_zero {n : ℕ} {f : MvPowerSeries (Fin n) ℚ}
    (h : MvPowerSeries.constantCoeff f ≠ 0) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

private lemma mul_left_cancel_ofNat {n : ℕ} (k : ℕ) (hk : k ≠ 0) {f g : MvPowerSeries (Fin n) ℚ}
    (h : (k : MvPowerSeries (Fin n) ℚ) * f = (k : MvPowerSeries (Fin n) ℚ) * g) : f = g :=
  (isUnit_of_constantCoeff_ne_zero (by simp [hk])).mul_left_cancel h

private lemma natCast_mul_smul_eq {n : ℕ} (k : ℕ) (c : ℚ) (x : MvPowerSeries (Fin n) ℚ) :
    (k : MvPowerSeries (Fin n) ℚ) * (c • x) = ((k : ℚ) * c) • x := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ _), ← map_mul]

private lemma eulerDerivSeries_comm {n : ℕ} (i j : Fin n) (f : MvPowerSeries (Fin n) ℚ) :
    eulerDerivSeries i (eulerDerivSeries j f) = eulerDerivSeries j (eulerDerivSeries i f) := by
  ext e; simp only [coeff_eulerDerivSeries]; ring

private lemma eulerDerivSeries_algebraMap {n : ℕ} (i : Fin n) (c : ℚ) :
    eulerDerivSeries i (algebraMap ℚ (MvPowerSeries (Fin n) ℚ) c) = 0 := by
  ext e; rw [coeff_eulerDerivSeries]
  change (e i : ℚ) * MvPowerSeries.coeff e (MvPowerSeries.C c) = 0
  rw [MvPowerSeries.coeff_C]; split_ifs with h <;> simp [h]

/-! ### 2. Generating-Series Recursion for Stable Pairs -/

/-- **Generating-series recursion for stable cell-graph generating series**:
for every stable pair `(g, m + 1)` with `2 < 2 * g + (m + 1)`, the Euler derivative
`u_0 ∂_{u_0} F_{g, m+1}` satisfies the formal power-series recursion induced by
`cellGraphCount_rec`. -/
theorem mul_eulerDerivSeries_cellGraphGenSeries_rec {g m : ℕ} (hstab : 2 < 2 * g + (m + 1)) :
    (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0) *
      eulerDerivSeries 0 (cellGraphGenSeries g (m + 1)) =
      (match (generalizing := false) m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1),
            mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) +
      (if 1 ≤ g then
        MvPowerSeries.X 0 ^ 2 *
          mapVarsSeries diagMap
            (eulerDerivSeries 0 (eulerDerivSeries 1 (cellGraphGenSeries (g - 1) (m + 2))))
       else 0) +
      MvPowerSeries.X 0 ^ 2 *
        ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
          if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
          else
            mapVarsSeries (subsetEmbedMap I)
              (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
            mapVarsSeries (subsetEmbedMap Iᶜ)
              (eulerDerivSeries 0 (cellGraphGenSeries (g - g₁) (Iᶜ.card + 1))) := by
  set G : MvPowerSeries (Fin (m + 1)) ℚ := eulerDerivSeries 0 (cellGraphGenSeries g (m + 1))
  have hG_zero : ∀ d : Fin (m + 1) →₀ ℕ, d 0 = 0 → MvPowerSeries.coeff d G = 0 := fun d hd ↦
    coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨0, hd⟩
  ext e
  rw [sub_mul, one_mul, map_sub, coeff_two_X_mul_catalanZSeries_mul hG_zero,
    map_add, map_add, Finset.mul_sum (Finset.range (g + 1)), map_sum]
  simp_rw [Finset.mul_sum (Finset.univ : Finset (Finset (Fin m))), map_sum, mul_ite, mul_zero]
  by_cases hpos : ∀ i : Fin (m + 1), 0 < e i
  · have hP_ne : (∏ j : Fin m, (e j.succ : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hpos j.succ).ne'
    have hrec := cellGraphCount_rec g (fun i ↦ e i) hpos
      (by rintro ⟨rfl, rfl, _⟩; omega) (by rintro ⟨rfl, rfl, _⟩; omega)
    have hG_pos : MvPowerSeries.coeff e G =
        (cellGraphCount g (fun i ↦ e i) : ℚ) / ∏ j : Fin m, (e j.succ : ℚ) :=
      coeff_eulerDerivSeries_genSeries_pos hpos
    have hmerge_eq : MvPowerSeries.coeff e
        (match (generalizing := false) m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1),
            mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) =
        (∑ k : Fin m, (e k.succ : ℚ) * (cellGraphCount g (mergeProfile (fun i ↦ e i) k) : ℚ)) /
          ∏ j : Fin m, (e j.succ : ℚ) := by
      cases m with
      | zero => simp
      | succ r =>
        rw [map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ coeff_mergeSeries_genSeries_pos k hpos
    have hdiag_eq : MvPowerSeries.coeff e (if 1 ≤ g then
        MvPowerSeries.X 0 ^ 2 *
          mapVarsSeries diagMap
            (eulerDerivSeries 0 (eulerDerivSeries 1 (cellGraphGenSeries (g - 1) (m + 2))))
       else 0) =
        (if 2 < e 0 ∧ 1 ≤ g then
          ∑ a ∈ Finset.Ico 1 (e 0 - 2),
            (cellGraphCount (g - 1) (splitProfile (fun i ↦ e i) a (e 0 - 2 - a)) : ℚ)
        else 0) / ∏ j : Fin m, (e j.succ : ℚ) := by
      by_cases hg : 1 ≤ g
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h, coeff_X_sq_diag_genSeries_pos hpos]
        by_cases h2 : 2 < e 0
        · simp [hg, h2]
        · simp [hg, h2]
      · simp [hg]
    have hdisc_sum : ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
        MvPowerSeries.coeff e (if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
          else MvPowerSeries.X 0 ^ 2 *
            (mapVarsSeries (subsetEmbedMap I)
              (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
             mapVarsSeries (subsetEmbedMap Iᶜ)
              (eulerDerivSeries 0 (cellGraphGenSeries (g - g₁) (Iᶜ.card + 1))))) =
        if 2 < e 0 then
          (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
            if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
            else ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
              (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) /
            ∏ j : Fin m, (e j.succ : ℚ)
        else 0 := by
      by_cases h2 : 2 < e 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, Finset.sum_div]
        refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        split_ifs
        · simp
        · rw [coeff_X_sq_subsetEmbed_mul_pos I hpos, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun I _ ↦ ?_
        split_ifs
        · simp
        · rw [coeff_X_sq_subsetEmbed_mul_pos I hpos, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    rw [hG_pos, hmerge_eq, hdiag_eq, hdisc_sum]
    by_cases h2 : 2 < e 0
    · simp only [h2, ↓reduceIte, true_and] at hrec ⊢
      have hupd : Function.update (fun i : Fin (m + 1) ↦ e i) 0 (e 0 - 2) =
          fun i : Fin (m + 1) ↦ (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) i := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      have hG_sub2 : MvPowerSeries.coeff (e - Finsupp.single 0 2) G =
          (cellGraphCount g (Function.update (fun i ↦ e i) 0 (e 0 - 2)) : ℚ) /
            ∏ j : Fin m, (e j.succ : ℚ) := by
        have hpos2 : ∀ i : Fin (m + 1), 0 < (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) i :=
          fun i ↦ Fin.cases (by simp; omega) (fun j ↦ by simpa using hpos j.succ) i
        rw [coeff_eulerDerivSeries_genSeries_pos hpos2, hupd]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp
      have hG_suba : ∀ a ∈ Finset.Ico 1 (e 0 - 2),
          MvPowerSeries.coeff (e - Finsupp.single 0 (a + 2)) G =
            (cellGraphCount g (fun i ↦ (e - Finsupp.single (0 : Fin (m + 1)) (a + 2)) i) : ℚ) /
              ∏ j : Fin m, (e j.succ : ℚ) := fun a ha ↦ by
        rw [Finset.mem_Ico] at ha
        have hposa : ∀ i : Fin (m + 1), 0 < (e - Finsupp.single (0 : Fin (m + 1)) (a + 2)) i :=
          fun i ↦ Fin.cases (by simp; omega) (fun j ↦ by simpa using hpos j.succ) i
        rw [coeff_eulerDerivSeries_genSeries_pos hposa]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp
      have hsub_emp : ∀ a : ℕ, cellGraphCount 0 (subProfile (fun i ↦ e i) a ∅) =
          cellGraphCount 0 ![a] := fun a ↦ by
        rw [← cellGraphCount_comp_equiv 0 _
          (finCongr (by simp : (∅ : Finset (Fin m)).card + 1 = 1)).symm]
        congr 1; funext i; rw [Subsingleton.elim i 0]; rfl
      have hsub_univ : ∀ a ∈ Finset.Ico 1 (e 0 - 2),
          cellGraphCount g (subProfile (fun i ↦ e i) (e 0 - 2 - a) Finset.univ) =
          cellGraphCount g (fun i ↦ (e - Finsupp.single (0 : Fin (m + 1)) (a + 2)) i) := by
        intro a ha; rw [Finset.mem_Ico] at ha
        have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
        have hord : ∀ x : Fin (Finset.univ : Finset (Fin m)).card,
            (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl x = finCongr hcard x := by
          have huniq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin m))) rfl
            (f := fun x ↦ finCongr hcard x) (fun _ ↦ Finset.mem_univ _)
            (fun x y hxy ↦ hxy)
          exact fun x ↦ (congrFun huniq x).symm
        rw [← cellGraphCount_comp_equiv g _
          (finCongr (by rw [hcard] : (Finset.univ : Finset (Fin m)).card + 1 = m + 1)).symm]
        congr 1; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · change subProfile (fun k ↦ e k) (e 0 - 2 - a) Finset.univ 0 =
            (e - Finsupp.single (0 : Fin (m + 1)) (a + 2)) 0
          rw [subProfile_zero]; simp; omega
        · change subProfile (fun k ↦ e k) (e 0 - 2 - a) Finset.univ
            (Fin.succ ((finCongr hcard).symm j)) =
            (e - Finsupp.single (0 : Fin (m + 1)) (a + 2)) j.succ
          rw [subProfile_succ, hord, Equiv.apply_symm_apply]; simp
      have hunst_eq : (∑ a ∈ Finset.Ico 1 (e 0 - 2),
          ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
            (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
            (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) =
          (2 * ∑ a ∈ Finset.Ico 1 (e 0 - 2),
            (cellGraphCount 0 ![a] : ℚ) *
            (cellGraphCount g (fun i ↦ (e - Finsupp.single (0 : Fin (m + 1)) (a + 2)) i) : ℚ)) +
          ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
            if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
            else ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
              (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ) := by
        have hswap : (∑ a ∈ Finset.Ico 1 (e 0 - 2),
            ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
              (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
              (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) =
            ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
              ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_comm
        rw [hswap]
        have hsplit : ∀ (g₁ : ℕ) (I : Finset (Fin m)),
            (∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
              (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) =
            (if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then
              ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)
            else 0) +
            (if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
            else ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
              (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) := by
          intro g₁ I; split_ifs <;> ring
        have hsum_split : (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
            ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
              (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) =
            (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
              if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then
                ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                  (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                  (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)
              else 0) +
            ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
              if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
              else ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ) := by
          calc _ = ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
                ((if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then
                  ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                    (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                    (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)
                else 0) +
                (if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
                else ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                  (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                  (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ))) :=
                Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun I _ ↦ hsplit g₁ I
            _ = _ := by simp_rw [Finset.sum_add_distrib]
        rw [hsum_split]; congr 1
        have hne_pair : (0, (∅ : Finset (Fin m))) ≠ (g, Finset.univ) := by
          intro h; have hg0 : 0 = g := congrArg Prod.fst h
          have heq : (∅ : Finset (Fin m)) = Finset.univ := congrArg Prod.snd h
          have hm0 : m = 0 := by
            have hc := congrArg Finset.card heq; simp at hc; exact hc.symm
          omega
        have hsum_prod : (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
            if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then
              ∑ a ∈ Finset.Ico 1 (e 0 - 2),
                (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
                (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)
            else 0) =
            (∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount 0 (subProfile (fun i ↦ e i) a ∅) : ℚ) *
              (cellGraphCount (g - 0) (subProfile (fun i ↦ e i) (e 0 - 2 -
                a) (∅ : Finset (Fin m))ᶜ) :
                ℚ)) +
            (∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount g (subProfile (fun i ↦ e i) a Finset.univ) : ℚ) *
              (cellGraphCount (g - g)
                (subProfile (fun i ↦ e i) (e 0 - 2 - a) (Finset.univ : Finset (Fin m))ᶜ) : ℚ)) := by
          rw [← Finset.sum_product']
          have hmem : {(0, (∅ : Finset (Fin m))), (g, Finset.univ)} ⊆
              Finset.range (g + 1) ×ˢ (Finset.univ : Finset (Finset (Fin m))) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp
          rw [← Finset.sum_subset hmem (fun x _ hx ↦ ?_), Finset.sum_pair hne_pair]
          · simp
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            have hcond : ¬ ((x.1 = 0 ∧ x.2 = ∅) ∨ (x.1 = g ∧ x.2 = Finset.univ)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hx.1 (Prod.ext h1 h2)
              · exact hx.2 (Prod.ext h1 h2)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        rw [hsum_prod, Finset.compl_empty, Finset.compl_univ, Nat.sub_zero, Nat.sub_self]
        have hsym : (∑ a ∈ Finset.Ico 1 (e 0 - 2),
            (cellGraphCount g (subProfile (fun i ↦ e i) a Finset.univ) : ℚ) *
            (cellGraphCount 0 (subProfile (fun i ↦ e i) (e 0 - 2 - a) ∅) : ℚ)) =
            ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount 0 (subProfile (fun i ↦ e i) a ∅) : ℚ) *
              (cellGraphCount g (subProfile (fun i ↦ e i) (e 0 - 2 - a) Finset.univ) : ℚ) :=
          Finset.sum_bij (fun a _ ↦ e 0 - 2 - a)
            (fun a ha ↦ by rw [Finset.mem_Ico] at ha ⊢; omega)
            (fun a₁ ha₁ a₂ ha₂ heq ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
            (fun b hb ↦ ⟨e 0 - 2 - b, by rw [Finset.mem_Ico] at hb ⊢; omega,
              by rw [Finset.mem_Ico] at hb; omega⟩)
            (fun a ha ↦ by
              rw [Finset.mem_Ico] at ha
              rw [show e 0 - 2 - (e 0 - 2 - a) = a by omega, mul_comm])
        rw [hsym, ← two_mul]; congr 1
        refine Finset.sum_congr rfl fun a ha ↦ by rw [hsub_emp a, hsub_univ a ha]
      rw [hG_sub2, Finset.sum_congr rfl fun a ha ↦ by rw [hG_suba a ha, ← mul_div_assoc],
        ← Finset.sum_div]
      have hrecQ : (cellGraphCount g (fun i ↦ e i) : ℚ) =
          (∑ k : Fin m, (e k.succ : ℚ) * (cellGraphCount g (mergeProfile (fun i ↦ e i) k) : ℚ)) +
          2 * (cellGraphCount g (Function.update (fun i ↦ e i) 0 (e 0 - 2)) : ℚ) +
          (if 1 ≤ g then
            ∑ a ∈ Finset.Ico 1 (e 0 - 2),
              (cellGraphCount (g - 1) (splitProfile (fun i ↦ e i) a (e 0 - 2 - a)) : ℚ)
          else 0) +
          ∑ a ∈ Finset.Ico 1 (e 0 - 2), ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
            (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
            (cellGraphCount (g - g₁) (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ) := by
        exact_mod_cast hrec
      rw [hrecQ, hunst_eq]; field_simp [hP_ne]; ring
    · simp only [h2, ↓reduceIte, false_and, add_zero, sub_zero, zero_div] at hrec ⊢
      have hrecQ : (cellGraphCount g (fun i ↦ e i) : ℚ) =
          ∑ k : Fin m, (e k.succ : ℚ) * (cellGraphCount g (mergeProfile (fun i ↦ e i) k) : ℚ) := by
        exact_mod_cast hrec
      rw [hrecQ]
  · push Not at hpos
    rcases hpos with ⟨i, hi⟩
    have hi0 : e i = 0 := by omega
    have hGz : MvPowerSeries.coeff e G = 0 :=
      coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨i, hi0⟩
    have h2z : (if 2 < e 0 then
        2 * MvPowerSeries.coeff (e - Finsupp.single 0 2) G +
        2 * ∑ a ∈ Finset.Ico 1 (e 0 - 2),
          (cellGraphCount 0 ![a] : ℚ) * MvPowerSeries.coeff (e - Finsupp.single 0 (a + 2)) G
        else 0) = 0 := by
      split_ifs with h2
      · have hi_ne : i ≠ 0 := fun h ↦ by subst h; omega
        have hsubz : ∀ k : ℕ, MvPowerSeries.coeff (e - Finsupp.single 0 k) G = 0 := fun k ↦
          coeff_eulerDerivSeries_genSeries_of_exists_zero
            ⟨i, by simp [Finsupp.single_eq_of_ne hi_ne, hi0]⟩
        rw [hsubz 2, mul_zero, zero_add,
          Finset.sum_eq_zero fun a _ ↦ by rw [hsubz (a + 2), mul_zero], mul_zero]
      · rfl
    have hmz : MvPowerSeries.coeff e
        (match (generalizing := false) m with
        | 0 => 0
        | r + 1 => ∑ k : Fin (r + 1),
            mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) = 0 := by
      cases m with
      | zero => simp
      | succ r =>
        rw [map_sum]
        exact Finset.sum_eq_zero fun k _ ↦ coeff_mergeSeries_genSeries_of_exists_zero k ⟨i, hi0⟩
    have hdz : MvPowerSeries.coeff e (if 1 ≤ g then
        MvPowerSeries.X 0 ^ 2 *
          mapVarsSeries diagMap
            (eulerDerivSeries 0 (eulerDerivSeries 1 (cellGraphGenSeries (g - 1) (m + 2))))
       else 0) = 0 := by
      split_ifs
      · exact coeff_X_sq_diag_genSeries_of_exists_zero ⟨i, hi0⟩
      · simp
    have hcz : ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
        MvPowerSeries.coeff e (if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
          else MvPowerSeries.X 0 ^ 2 *
            (mapVarsSeries (subsetEmbedMap I)
              (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
             mapVarsSeries (subsetEmbedMap Iᶜ)
              (eulerDerivSeries 0 (cellGraphGenSeries (g - g₁) (Iᶜ.card + 1))))) = 0 := by
      refine Finset.sum_eq_zero fun g₁ _ ↦ Finset.sum_eq_zero fun I _ ↦ ?_
      split_ifs
      · simp
      · exact coeff_X_sq_subsetEmbed_mul_of_exists_zero I ⟨i, hi0⟩
    rw [hGz, h2z, hmz, hdz, hcz]; ring

/-! ### 3. Base Cases `(g, n) = (1, 1)` and `(g, n) = (0, 3)` -/

/-- Base identification for `(g, n) = (1, 1)`:
`evalLaurentInSeries laurentWitness11 = cellGraphGenSeries 1 1`. -/
theorem evalLaurentInSeries_laurentWitness11 :
    evalLaurentInSeries laurentWitness11 = cellGraphGenSeries 1 1 := by
  refine eq_of_eulerDerivSeries_eq_of_zero ?_
    (fun e he ↦ coeff_evalLaurentInSeries_zero_of_evalVar_negOne
      (by simpa [catalanRecPoly_one_one] using evalVar_negOne_catalanRecPoly 1 0) e he)
    (fun e he ↦ coeff_cellGraphGenSeries_of_exists_zero ⟨0, he⟩)
  refine (isUnit_one_sub_two_X_mul_catalanZSeries 0).mul_left_cancel ?_
  rw [mul_eulerDerivSeries_evalLaurentInSeries,
    mul_eulerDerivSeries_cellGraphGenSeries_rec (by omega : 2 < 2 * 1 + (0 + 1))]
  have hdisc0 : ∑ g₁ ∈ Finset.range 2, ∑ I : Finset (Fin 0),
      (if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = 1 ∧ I = Finset.univ) then (0 : MvPowerSeries (Fin 1) ℚ)
      else mapVarsSeries (subsetEmbedMap I)
          (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
        mapVarsSeries (subsetEmbedMap Iᶜ)
          (eulerDerivSeries 0 (cellGraphGenSeries (1 - g₁) (Iᶜ.card + 1)))) = 0 := by
    refine Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun I _ ↦ ?_
    have hI : I = ∅ ∧ I = Finset.univ := ⟨Subsingleton.elim I ∅, Subsingleton.elim I Finset.univ⟩
    rw [Finset.mem_range] at hg₁
    have hcond : (g₁ = 0 ∧ I = ∅) ∨ (g₁ = 1 ∧ I = Finset.univ) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hg₁ with h0 | h1
      · exact Or.inl ⟨by omega, hI.1⟩
      · exact Or.inr ⟨h1, hI.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  dsimp only
  simp only [hdisc0, mul_zero, add_zero, zero_add, le_refl, ↓reduceIte, Nat.sub_self]
  set t : MvPowerSeries (Fin 1) ℚ :=
    ((catalanTUnit (0 : Fin 1) : (MvPowerSeries (Fin 1) ℚ)ˣ) : MvPowerSeries (Fin 1) ℚ)
  set ti : MvPowerSeries (Fin 1) ℚ :=
    (((catalanTUnit (0 : Fin 1))⁻¹ : (MvPowerSeries (Fin 1) ℚ)ˣ) : MvPowerSeries (Fin 1) ℚ)
  set u : MvPowerSeries (Fin 1) ℚ := MvPowerSeries.X 0
  have hti : t * ti = 1 := (catalanTUnit 0).mul_inv
  have hu : 2 * (t ^ 2 + 1) * u = t ^ 2 - 1 := two_mul_t_sq_add_one_mul_X 0
  set t₀ : MvPowerSeries (Fin 2) ℚ :=
    ((catalanTUnit (0 : Fin 2) : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ)
  set t₁ : MvPowerSeries (Fin 2) ℚ :=
    ((catalanTUnit (1 : Fin 2) : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ)
  set ti₁ : MvPowerSeries (Fin 2) ℚ :=
    (((catalanTUnit (1 : Fin 2))⁻¹ : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ)
  set G02 : MvPowerSeries (Fin 2) ℚ := eulerDerivSeries 0 (cellGraphGenSeries 0 2)
  have ht0_d1 : eulerDerivSeries 1 t₀ = 0 := by
    have h := evalLaurentInSeries_laurentEulerDeriv (1 : Fin 2) (laurentVar (0 : Fin 2))
    rw [laurentEulerDeriv_apply, laurentDeriv_laurentVar,
      ite_eq_right_iff.mpr (by decide), mul_zero, smul_zero, map_zero] at h
    simpa [t₀, evalLaurentInSeries_laurentVar] using h
  have ht1_d1 : eulerDerivSeries 1 t₁ = (1 / 4 : ℚ) • (t₁ ^ 3 - ti₁) := by
    have h := evalLaurentInSeries_laurentEulerDeriv (1 : Fin 2) (laurentVar (1 : Fin 2))
    rw [laurentEulerDeriv_apply, laurentDeriv_laurentVar,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, map_smul, map_sub, map_pow] at h
    simpa [t₁, ti₁, evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar]
      using h
  have hrel02 : 4 * t₀ * (t₀ + t₁) * G02 = (t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1) :=
    mul_eulerDerivSeries_cellGraphGenSeries_zero_two
  have hdiff02 := congrArg (eulerDerivSeries 1) hrel02
  have hdt0_const : eulerDerivSeries 1 (4 * t₀) = 0 := by
    rw [eulerDerivSeries_mul, show (4 : MvPowerSeries (Fin 2) ℚ) = algebraMap ℚ _ 4 by
      rw [map_ofNat], eulerDerivSeries_algebraMap, zero_mul, zero_add, ht0_d1, mul_zero]
  have hdt0_fac : eulerDerivSeries 1 ((t₀ + 1) * (t₀ ^ 2 + 1)) = 0 := by
    have h1 : eulerDerivSeries 1 (1 : MvPowerSeries (Fin 2) ℚ) = 0 := by
      rw [show (1 : MvPowerSeries (Fin 2) ℚ) = algebraMap ℚ _ 1 by rw [map_one],
        eulerDerivSeries_algebraMap]
    rw [eulerDerivSeries_mul, map_add, map_add, h1, ht0_d1, sq, eulerDerivSeries_mul, ht0_d1]
    simp
  rw [eulerDerivSeries_mul, eulerDerivSeries_mul, hdt0_const, zero_mul, zero_add, map_add,
    ht0_d1, zero_add, eulerDerivSeries_mul, hdt0_fac, zero_mul, zero_add, map_add,
    show (1 : MvPowerSeries (Fin 2) ℚ) = algebraMap ℚ _ 1 by rw [map_one],
    eulerDerivSeries_algebraMap, add_zero, ht1_d1] at hdiff02
  have hdiag02 := congrArg (mapVarsSeries diagMap) hrel02
  have hdiagD := congrArg (mapVarsSeries diagMap) hdiff02
  have hd_t0 : mapVarsSeries diagMap t₀ = t := by
    rw [mapVarsSeries_catalanTUnit, diagMap_zero]
  have hd_t1 : mapVarsSeries diagMap t₁ = t := by
    rw [mapVarsSeries_catalanTUnit]
    have h1 : diagMap (1 : Fin 2) = 0 := diagMap_succ 0
    rw [h1]
  have hd_ti1 : mapVarsSeries diagMap ti₁ = ti := by
    rw [mapVarsSeries_catalanTUnit_inv]
    have h1 : diagMap (1 : Fin 2) = 0 := diagMap_succ 0
    rw [h1]
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_smul, hd_t0, hd_t1,
    hd_ti1] at hdiag02 hdiagD
  set dG : MvPowerSeries (Fin 1) ℚ := mapVarsSeries diagMap G02
  set dDG : MvPowerSeries (Fin 1) ℚ := mapVarsSeries diagMap (eulerDerivSeries 1 G02)
  have hcomm : mapVarsSeries diagMap (eulerDerivSeries 0 (eulerDerivSeries 1
      (cellGraphGenSeries 0 2))) = dDG := by
    rw [eulerDerivSeries_comm]
  rw [hcomm]
  have h256_dDG : 256 * t ^ 3 * (u ^ 2 * dDG) = (t ^ 2 - 1) ^ 4 * ti := by
    have h4D : 4 * (4 * t * ((1 / 4 : ℚ) • (t ^ 3 - ti)) * dG + 4 * t * (t + t) * dDG) =
        4 * ((t + 1) * (t ^ 2 + 1) * ((1 / 4 : ℚ) • (t ^ 3 - ti))) :=
      congrArg (4 * ·) hdiagD
    have h4s : (4 : MvPowerSeries (Fin 1) ℚ) * ((1 / 4 : ℚ) • (t ^ 3 - ti)) = t ^ 3 - ti := by
      rw [show (4 : MvPowerSeries (Fin 1) ℚ) = ((4 : ℕ) : _) by norm_num, natCast_mul_smul_eq]
      norm_num
    have hD1 : 4 * t * (t ^ 3 - ti) * dG + 32 * t ^ 2 * dDG =
        (t + 1) * (t ^ 2 + 1) * (t ^ 3 - ti) := by
      linear_combination h4D - 4 * t * dG * h4s + (t + 1) * (t ^ 2 + 1) * h4s
    have hD2 : 64 * t ^ 3 * dDG = (t ^ 2 - 1) * (t ^ 2 + 1) * (t ^ 3 - ti) := by
      linear_combination 2 * t * hD1 - (t ^ 3 - ti) * hdiag02
    have htc : t ^ 3 - ti = (t ^ 2 + 1) * (t ^ 2 - 1) * ti := by
      linear_combination (-t ^ 3) * hti
    have h4u2 : 4 * (t ^ 2 + 1) ^ 2 * u ^ 2 = (t ^ 2 - 1) ^ 2 := by
      calc 4 * (t ^ 2 + 1) ^ 2 * u ^ 2 = (2 * (t ^ 2 + 1) * u) ^ 2 := by ring
        _ = (t ^ 2 - 1) ^ 2 := by rw [hu]
    calc 256 * t ^ 3 * (u ^ 2 * dDG)
        = (4 * u ^ 2) * (64 * t ^ 3 * dDG) := by ring
      _ = (4 * (t ^ 2 + 1) ^ 2 * u ^ 2) * ((t ^ 2 - 1) ^ 2 * ti) := by
          rw [hD2, htc]; ring
      _ = (t ^ 2 - 1) ^ 4 * ti := by rw [h4u2]; ring
  have h256_L : 256 * t ^ 3 *
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
        laurentDeriv 0 laurentWitness11)) = (t ^ 2 - 1) ^ 4 * ti := by
    set w : LaurentPoly 1 := laurentVar 0 + laurentInvVar 0 + 2
    have hdw : laurentDeriv 0 w = 1 - laurentInvVar 0 ^ 2 := by
      have hd2 : laurentDeriv (0 : Fin 1) (2 : LaurentPoly 1) = 0 := by
        rw [show (2 : LaurentPoly 1) = 1 + 1 by norm_num, map_add, laurentDeriv_one, add_zero]
      simp only [w, map_add, hd2, add_zero, laurentDeriv_laurentVar, laurentDeriv_laurentInvVar,
        ↓reduceIte, sub_eq_add_neg]
    have hdw2 : laurentDeriv 0 (w ^ 2) = 2 * w * (1 - laurentInvVar 0 ^ 2) := by
      rw [sq, laurentDeriv_mul, hdw]; ring
    have hdw3 : laurentDeriv 0 (w ^ 3) = 3 * w ^ 2 * (1 - laurentInvVar 0 ^ 2) := by
      rw [pow_succ, laurentDeriv_mul, hdw2, hdw]; ring
    have hd11 : laurentDeriv 0 laurentWitness11 =
        (-1 / 128 : ℚ) • (w ^ 2 * (1 - laurentInvVar 0 ^ 2)) +
          (1 / 32 : ℚ) • (w * (1 - laurentInvVar 0 ^ 2)) := by
      rw [laurentWitness11_eq, map_add, map_smul, map_smul, hdw3, hdw2]
      rw [show (3 : LaurentPoly 1) = algebraMap ℚ _ 3 by rw [map_ofNat],
        show (2 : LaurentPoly 1) = algebraMap ℚ _ 2 by rw [map_ofNat]]
      simp only [← Algebra.smul_def, smul_mul_assoc, smul_smul]; norm_num
    rw [hd11, mul_add, smul_add, map_add, map_smul, map_smul, map_mul, map_mul, map_smul, map_smul,
      mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, mul_add,
      show (256 : MvPowerSeries (Fin 1) ℚ) * t ^ 3 = t ^ 3 * ((256 : ℕ) : _) by norm_num; ring,
      mul_assoc, mul_assoc, natCast_mul_smul_eq, natCast_mul_smul_eq]
    rw [show ((256 : ℕ) : ℚ) * ((-1 / 2 : ℚ) * (-1 / 128 : ℚ)) = 1 by norm_num,
      show ((256 : ℕ) : ℚ) * ((-1 / 2 : ℚ) * (1 / 32 : ℚ)) = -4 by norm_num, one_smul,
      show (-4 : ℚ) • (evalLaurentInSeries (laurentVar 0 ^ 2 - 1) *
        evalLaurentInSeries (w * (1 - laurentInvVar 0 ^ 2))) =
        -4 * (evalLaurentInSeries (laurentVar 0 ^ 2 - 1) *
          evalLaurentInSeries (w * (1 - laurentInvVar 0 ^ 2))) by
        rw [Algebra.smul_def, map_neg, map_ofNat]]
    simp only [w, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar]
    change t ^ 3 * ((t ^ 2 - 1) * ((t + ti + 2) ^ 2 * (1 - ti ^ 2))) +
      t ^ 3 * (-4 * ((t ^ 2 - 1) * ((t + ti + 2) * (1 - ti ^ 2)))) = (t ^ 2 - 1) ^ 4 * ti
    have hfac : t ^ 3 * (1 - ti ^ 2) = (t ^ 2 - 1) * t := by
      calc t ^ 3 * (1 - ti ^ 2) = t ^ 3 - t * (t * ti) ^ 2 := by ring
        _ = (t ^ 2 - 1) * t := by rw [hti]; ring
    have hfac2 : t ^ 2 * ((t + ti + 2) ^ 2 - 4 * (t + ti + 2)) = (t ^ 2 - 1) ^ 2 := by
      calc t ^ 2 * ((t + ti + 2) ^ 2 - 4 * (t + ti + 2))
          = (t ^ 2 + t * ti) ^ 2 - 4 * t ^ 2 := by ring
        _ = (t ^ 2 - 1) ^ 2 := by rw [hti]; ring
    calc t ^ 3 * ((t ^ 2 - 1) * ((t + ti + 2) ^ 2 * (1 - ti ^ 2))) +
          t ^ 3 * (-4 * ((t ^ 2 - 1) * ((t + ti + 2) * (1 - ti ^ 2))))
        = (t ^ 2 - 1) * ((t + ti + 2) ^ 2 - 4 * (t + ti + 2)) * (t ^ 3 * (1 - ti ^ 2)) := by ring
      _ = (t ^ 2 - 1) ^ 2 * (t * ((t + ti + 2) ^ 2 - 4 * (t + ti + 2))) := by rw [hfac]; ring
      _ = (t ^ 2 - 1) ^ 2 * ((t * ti) * (t * ((t + ti + 2) ^ 2 - 4 * (t + ti + 2)))) := by
          rw [hti, one_mul]
      _ = (t ^ 2 - 1) ^ 2 * ti * (t ^ 2 * ((t + ti + 2) ^ 2 - 4 * (t + ti + 2))) := by ring
      _ = (t ^ 2 - 1) ^ 4 * ti := by rw [hfac2]; ring
  have hu256 : IsUnit (256 * t ^ 3) := by
    have htc : MvPowerSeries.constantCoeff t = -1 := by
      simp [t, catalanTUnit_eq_map, constantCoeff_toMvPowerSeries,
        constantCoeff_catalanTUnitUnivar.1]
    exact isUnit_of_constantCoeff_ne_zero (by simp [htc, map_ofNat])
  exact hu256.mul_left_cancel (h256_L.trans h256_dDG.symm)

/-- Base identification for `(g, n) = (0, 3)`:
`evalLaurentInSeries laurentWitness03 = cellGraphGenSeries 0 3`. -/
theorem evalLaurentInSeries_laurentWitness03 :
    evalLaurentInSeries laurentWitness03 = cellGraphGenSeries 0 3 := by
  refine eq_of_eulerDerivSeries_eq_of_zero ?_
    (fun e he ↦ coeff_evalLaurentInSeries_zero_of_evalVar_negOne
      (by simpa [catalanRecPoly_zero_three] using evalVar_negOne_catalanRecPoly 0 2) e he)
    (fun e he ↦ coeff_cellGraphGenSeries_of_exists_zero ⟨0, he⟩)
  refine (isUnit_one_sub_two_X_mul_catalanZSeries 0).mul_left_cancel ?_
  rw [mul_eulerDerivSeries_evalLaurentInSeries,
    mul_eulerDerivSeries_cellGraphGenSeries_rec (by omega : 2 < 2 * 0 + (2 + 1))]
  dsimp only
  rw [ite_eq_right_iff.mpr fun (h : 1 ≤ 0) ↦ absurd h (by decide), add_zero, Fin.sum_univ_two,
    show Finset.range (0 + 1) = {0} by decide, Finset.sum_singleton, Nat.sub_zero]
  have hI03 : ∑ I : Finset (Fin 2),
      (if (0 = 0 ∧ I = ∅) ∨ (0 = 0 ∧ I = Finset.univ) then (0 : MvPowerSeries (Fin 3) ℚ)
      else mapVarsSeries (subsetEmbedMap I)
          (eulerDerivSeries 0 (cellGraphGenSeries 0 (I.card + 1))) *
        mapVarsSeries (subsetEmbedMap Iᶜ)
          (eulerDerivSeries 0 (cellGraphGenSeries 0 (Iᶜ.card + 1)))) =
      2 * (mapVarsSeries (pairZeroSuccMap (0 : Fin 2))
            (eulerDerivSeries 0 (cellGraphGenSeries 0 2)) *
           mapVarsSeries (pairZeroSuccMap (1 : Fin 2))
            (eulerDerivSeries 0 (cellGraphGenSeries 0 2))) := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, Finset.univ, {0}, {1}} := by decide
    have h0c : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
    have h1c : ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    have h0ne : ¬ ((0 = 0 ∧ ({0} : Finset (Fin 2)) = ∅) ∨
        (0 = 0 ∧ ({0} : Finset (Fin 2)) = Finset.univ)) := by decide
    have h1ne : ¬ ((0 = 0 ∧ ({1} : Finset (Fin 2)) = ∅) ∨
        (0 = 0 ∧ ({1} : Finset (Fin 2)) = Finset.univ)) := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨rfl, rfl⟩) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨rfl, rfl⟩) h,
      ite_eq_right_iff.mpr fun h ↦ absurd h h0ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h h1ne,
      zero_add, zero_add, h0c, h1c, mapVarsSeries_subsetEmbed_singleton,
      mapVarsSeries_subsetEmbed_singleton]
    ring
  rw [hI03]
  set t₀ : MvPowerSeries (Fin 3) ℚ :=
    ((catalanTUnit (0 : Fin 3) : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ)
  set ti₀ : MvPowerSeries (Fin 3) ℚ :=
    (((catalanTUnit (0 : Fin 3))⁻¹ : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ)
  set t₁ : MvPowerSeries (Fin 3) ℚ :=
    ((catalanTUnit (1 : Fin 3) : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ)
  set ti₁ : MvPowerSeries (Fin 3) ℚ :=
    (((catalanTUnit (1 : Fin 3))⁻¹ : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ)
  set t₂ : MvPowerSeries (Fin 3) ℚ :=
    ((catalanTUnit (2 : Fin 3) : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ)
  set ti₂ : MvPowerSeries (Fin 3) ℚ :=
    (((catalanTUnit (2 : Fin 3))⁻¹ : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ)
  set u₀ : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 0
  set u₁ : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 1
  set u₂ : MvPowerSeries (Fin 3) ℚ := MvPowerSeries.X 2
  set G02 : MvPowerSeries (Fin 2) ℚ := eulerDerivSeries 0 (cellGraphGenSeries 0 2)
  set G01 : MvPowerSeries (Fin 3) ℚ := mapVarsSeries (pairZeroSuccMap (0 : Fin 2)) G02
  set G02' : MvPowerSeries (Fin 3) ℚ := mapVarsSeries (pairZeroSuccMap (1 : Fin 2)) G02
  set G12 : MvPowerSeries (Fin 3) ℚ := mapVarsSeries (substZeroMap (1 : Fin 3)) G02
  set G21 : MvPowerSeries (Fin 3) ℚ := mapVarsSeries (substZeroMap (2 : Fin 3)) G02
  have hti0 : t₀ * ti₀ = 1 := (catalanTUnit 0).mul_inv
  have hti1 : t₁ * ti₁ = 1 := (catalanTUnit 1).mul_inv
  have hti2 : t₂ * ti₂ = 1 := (catalanTUnit 2).mul_inv
  have hu0 : 2 * (t₀ ^ 2 + 1) * u₀ = t₀ ^ 2 - 1 := two_mul_t_sq_add_one_mul_X 0
  have hu1 : 2 * (t₁ ^ 2 + 1) * u₁ = t₁ ^ 2 - 1 := two_mul_t_sq_add_one_mul_X 1
  have hu2 : 2 * (t₂ ^ 2 + 1) * u₂ = t₂ ^ 2 - 1 := two_mul_t_sq_add_one_mul_X 2
  have hud01 : (t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁) = t₀ ^ 2 - t₁ ^ 2 :=
    mul_left_cancel_ofNat 2 (by decide) (by linear_combination (t₁ ^ 2 + 1) * hu0 - (t₀ ^ 2 +
      1) * hu1)
  have hud02 : (t₀ ^ 2 + 1) * (t₂ ^ 2 + 1) * (u₀ - u₂) = t₀ ^ 2 - t₂ ^ 2 :=
    mul_left_cancel_ofNat 2 (by decide) (by linear_combination (t₂ ^ 2 + 1) * hu0 - (t₀ ^ 2 +
      1) * hu2)
  have hG01 : 4 * t₀ * (t₀ + t₁) * G01 = (t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1) := by
    have h := congrArg (mapVarsSeries (pairZeroSuccMap (0 : Fin 2)))
      mul_eulerDerivSeries_cellGraphGenSeries_zero_two
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat, mapVarsSeries_catalanTUnit,
      pairZeroSuccMap_zero, pairZeroSuccMap_one] at h
    exact h
  have hG02' : 4 * t₀ * (t₀ + t₂) * G02' = (t₀ + 1) * (t₀ ^ 2 + 1) * (t₂ + 1) := by
    have h := congrArg (mapVarsSeries (pairZeroSuccMap (1 : Fin 2)))
      mul_eulerDerivSeries_cellGraphGenSeries_zero_two
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat, mapVarsSeries_catalanTUnit,
      pairZeroSuccMap_zero, pairZeroSuccMap_one] at h
    exact h
  have hG12 : 4 * t₁ * (t₁ + t₂) * G12 = (t₁ + 1) * (t₁ ^ 2 + 1) * (t₂ + 1) := by
    have hs0 : substZeroMap (1 : Fin 3) 0 = 1 := substZeroMap_zero 1
    have hs1 : substZeroMap (1 : Fin 3) 1 = 2 := by
      change substZeroMap (1 : Fin 3) (0 : Fin 1).succ = 2; rw [substZeroMap_succ]; decide
    simpa only [map_mul, map_add, map_pow, map_one, map_ofNat, mapVarsSeries_catalanTUnit,
      hs0, hs1] using
      congrArg (mapVarsSeries (substZeroMap (1 : Fin 3)))
        mul_eulerDerivSeries_cellGraphGenSeries_zero_two
  have hG21 : 4 * t₂ * (t₂ + t₁) * G21 = (t₂ + 1) * (t₂ ^ 2 + 1) * (t₁ + 1) := by
    have hs0 : substZeroMap (2 : Fin 3) 0 = 2 := substZeroMap_zero 2
    have hs1 : substZeroMap (2 : Fin 3) 1 = 1 := by
      change substZeroMap (2 : Fin 3) (0 : Fin 1).succ = 1; rw [substZeroMap_succ]; decide
    simpa only [map_mul, map_add, map_pow, map_one, map_ofNat, mapVarsSeries_catalanTUnit,
      hs0, hs1] using
      congrArg (mapVarsSeries (substZeroMap (2 : Fin 3)))
        mul_eulerDerivSeries_cellGraphGenSeries_zero_two
  have huG01 : 8 * t₀ * (t₀ + t₁) * (u₀ * G01) = (t₀ ^ 2 - 1) * (t₀ + 1) * (t₁ + 1) := by
    linear_combination 2 * u₀ * hG01 + (t₀ + 1) * (t₁ + 1) * hu0
  have huG02' : 8 * t₀ * (t₀ + t₂) * (u₀ * G02') = (t₀ ^ 2 - 1) * (t₀ + 1) * (t₂ + 1) := by
    linear_combination 2 * u₀ * hG02' + (t₀ + 1) * (t₂ + 1) * hu0
  have huG12 : 8 * t₁ * (t₁ + t₂) * (u₁ * G12) = (t₁ ^ 2 - 1) * (t₁ + 1) * (t₂ + 1) := by
    linear_combination 2 * u₁ * hG12 + (t₁ + 1) * (t₂ + 1) * hu1
  have huG21 : 8 * t₂ * (t₂ + t₁) * (u₂ * G21) = (t₂ ^ 2 - 1) * (t₂ + 1) * (t₁ + 1) := by
    linear_combination 2 * u₂ * hG21 + (t₂ + 1) * (t₁ + 1) * hu2
  have hmap_sa0 : mapVarsSeries ((0 : Fin 2).succ.succAbove) G02 = G02' :=
    congrArg (fun f ↦ mapVarsSeries f G02) (funext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, pairZeroSuccMap_zero]; decide
      · simp only [Fin.mk_one, pairZeroSuccMap_one]; decide)
  have hmap_sa1 : mapVarsSeries ((1 : Fin 2).succ.succAbove) G02 = G01 :=
    congrArg (fun f ↦ mapVarsSeries f G02) (funext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, pairZeroSuccMap_zero]; decide
      · simp only [Fin.mk_one, pairZeroSuccMap_one]; decide)
  have hL32 : 32 * t₀ ^ 2 * t₁ * t₂ *
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
        laurentDeriv 0 laurentWitness03)) =
      (t₀ ^ 2 - 1) * (t₁ + 1) * (t₂ + 1) * (t₀ ^ 2 * t₁ * t₂ - 1) := by
    have hd03 : laurentDeriv 0 laurentWitness03 =
        (-1 / 16 : ℚ) • ((laurentVar 1 + 1) * (laurentVar 2 + 1)) +
          (1 / 16 : ℚ) • (laurentInvVar 0 ^ 2 * ((laurentInvVar 1 + 1) * (laurentInvVar 2 +
            1))) := by
      have hd_const1 : laurentDeriv 0 ((laurentVar (1 : Fin 3) + 1) * (laurentVar 2 + 1)) = 0 := by
        rw [laurentDeriv_mul, map_add, map_add, laurentDeriv_laurentVar, laurentDeriv_laurentVar,
          laurentDeriv_one, ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
        simp
      have hd_const2 :
          laurentDeriv 0 ((laurentInvVar (1 : Fin 3) + 1) * (laurentInvVar 2 + 1)) = 0 := by
        rw [laurentDeriv_mul, map_add, map_add, laurentDeriv_laurentInvVar,
          laurentDeriv_laurentInvVar, laurentDeriv_one, ite_eq_right_iff.mpr (by decide),
          ite_eq_right_iff.mpr (by decide)]
        simp
      rw [laurentWitness03_eq, map_add, map_smul, map_smul, mul_assoc, mul_assoc,
        laurentDeriv_mul 0 (laurentVar 0 + 1), laurentDeriv_mul 0 (laurentInvVar 0 + 1),
        hd_const1, hd_const2, mul_zero, mul_zero, add_zero, add_zero,
        map_add, map_add, laurentDeriv_one, add_zero, add_zero, laurentDeriv_laurentVar,
        laurentDeriv_laurentInvVar]
      simp only [↓reduceIte, one_mul, neg_mul, smul_neg, ← neg_smul]
      norm_num
    rw [hd03, mul_add, smul_add, map_add, map_smul, map_smul, map_mul, map_mul, map_smul, map_smul,
      mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
      show (32 : MvPowerSeries (Fin 3) ℚ) * t₀ ^ 2 * t₁ * t₂ =
        (t₀ ^ 2 * t₁ * t₂) * ((32 : ℕ) : _) by norm_num; ring,
      mul_add, mul_assoc (t₀ ^ 2 * t₁ * t₂), mul_assoc (t₀ ^ 2 * t₁ * t₂),
      natCast_mul_smul_eq, natCast_mul_smul_eq,
      show ((32 : ℕ) : ℚ) * ((-1 / 2 : ℚ) * (-1 / 16 : ℚ)) = 1 by norm_num,
      show ((32 : ℕ) : ℚ) * ((-1 / 2 : ℚ) * (1 / 16 : ℚ)) = -1 by norm_num, one_smul, neg_one_smul]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, evalLaurentInSeries_laurentVar,
      evalLaurentInSeries_laurentInvVar]
    change t₀ ^ 2 * t₁ * t₂ * ((t₀ ^ 2 - 1) * ((t₁ + 1) * (t₂ + 1))) +
      t₀ ^ 2 * t₁ * t₂ * -((t₀ ^ 2 - 1) * (ti₀ ^ 2 * ((ti₁ + 1) * (ti₂ + 1)))) = _
    have hp : t₀ ^ 2 * t₁ * t₂ * (ti₀ ^ 2 * ((ti₁ + 1) * (ti₂ + 1))) = (t₁ + 1) * (t₂ + 1) := by
      have h0 : t₀ ^ 2 * ti₀ ^ 2 = 1 := by
        calc t₀ ^ 2 * ti₀ ^ 2 = (t₀ * ti₀) ^ 2 := by ring
          _ = 1 := by rw [hti0]; ring
      have h1 : t₁ * (ti₁ + 1) = t₁ + 1 := by linear_combination hti1
      have h2 : t₂ * (ti₂ + 1) = t₂ + 1 := by linear_combination hti2
      calc t₀ ^ 2 * t₁ * t₂ * (ti₀ ^ 2 * ((ti₁ + 1) * (ti₂ + 1)))
          = (t₀ ^ 2 * ti₀ ^ 2) * (t₁ * (ti₁ + 1)) * (t₂ * (ti₂ + 1)) := by ring
        _ = (t₁ + 1) * (t₂ + 1) := by rw [h0, h1, h2]; ring
    linear_combination -(t₀ ^ 2 - 1) * hp
  set U : MvPowerSeries (Fin 3) ℚ :=
    32 * t₀ ^ 2 * t₁ * t₂ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * (t₂ ^ 2 + 1) * (t₁ + t₂)
  have hmul : (u₀ - u₁) * ((u₀ - u₂) * (U *
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
        laurentDeriv 0 laurentWitness03)))) =
      (u₀ - u₁) * ((u₀ - u₂) * (U *
        (mergeSeries (0 : Fin 2) G02 + mergeSeries (1 : Fin 2) G02 +
          u₀ ^ 2 * (2 * (G01 * G02'))))) := by
    have hLHS : (u₀ - u₁) * ((u₀ - u₂) * (U *
        evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
          laurentDeriv 0 laurentWitness03)))) =
        (t₀ ^ 2 - t₁ ^ 2) * (t₀ ^ 2 - t₂ ^ 2) * (t₁ + t₂) *
          ((t₀ ^ 2 - 1) * (t₁ + 1) * (t₂ + 1) * (t₀ ^ 2 * t₁ * t₂ - 1)) := by
      calc _ = ((t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁)) *
            ((t₀ ^ 2 + 1) * (t₂ ^ 2 + 1) * (u₀ - u₂)) * (t₁ + t₂) *
            (32 * t₀ ^ 2 * t₁ * t₂ * evalLaurentInSeries ((-1 / 2 : ℚ) •
              ((laurentVar 0 ^ 2 - 1) * laurentDeriv 0 laurentWitness03))) := by ring
        _ = _ := by rw [hud01, hud02, hL32]
    have hm0 : (u₀ - u₁) * mergeSeries (0 : Fin 2) G02 = u₀ * u₁ * (u₀ * G02' - u₁ * G12) := by
      have h := mul_sub_X_mergeSeries (0 : Fin 2) G02
      rw [hmap_sa0] at h; exact h
    have hm1 : (u₀ - u₂) * mergeSeries (1 : Fin 2) G02 = u₀ * u₂ * (u₀ * G01 - u₂ * G21) := by
      have h := mul_sub_X_mergeSeries (1 : Fin 2) G02
      rw [hmap_sa1] at h; exact h
    have hM0 : (u₀ - u₁) * ((u₀ - u₂) * (U * mergeSeries (0 : Fin 2) G02)) =
        t₀ * (t₀ - t₂) * (t₀ ^ 2 - 1) * (t₁ ^ 2 - 1) * t₂ * (t₂ + 1) *
          (t₁ * (t₁ + t₂) * (t₀ ^ 2 - 1) * (t₀ + 1) -
            t₀ * (t₀ + t₂) * (t₁ ^ 2 - 1) * (t₁ + 1)) := by
      calc (u₀ - u₁) * ((u₀ - u₂) * (U * mergeSeries (0 : Fin 2) G02))
          = ((t₀ ^ 2 + 1) * (t₂ ^ 2 + 1) * (u₀ - u₂)) *
            (32 * t₀ ^ 2 * t₁ * t₂ * (t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (t₁ + t₂)) *
            ((u₀ - u₁) * mergeSeries (0 : Fin 2) G02) := by ring
        _ = t₀ * (t₀ - t₂) * (2 * (t₀ ^ 2 + 1) * u₀) * (2 * (t₁ ^ 2 + 1) * u₁) * t₂ *
            (t₁ * (t₁ + t₂) * (8 * t₀ * (t₀ + t₂) * (u₀ * G02')) -
              t₀ * (t₀ + t₂) * (8 * t₁ * (t₁ + t₂) * (u₁ * G12))) := by
            rw [hud02, hm0]; ring
        _ = _ := by rw [hu0, hu1, huG02', huG12]; ring
    have hM1 : (u₀ - u₁) * ((u₀ - u₂) * (U * mergeSeries (1 : Fin 2) G02)) =
        t₀ * (t₀ - t₁) * (t₀ ^ 2 - 1) * (t₂ ^ 2 - 1) * t₁ * (t₁ + 1) *
          (t₂ * (t₁ + t₂) * (t₀ ^ 2 - 1) * (t₀ + 1) -
            t₀ * (t₀ + t₁) * (t₂ ^ 2 - 1) * (t₂ + 1)) := by
      calc (u₀ - u₁) * ((u₀ - u₂) * (U * mergeSeries (1 : Fin 2) G02))
          = ((t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁)) *
            (32 * t₀ ^ 2 * t₁ * t₂ * (t₀ ^ 2 + 1) * (t₂ ^ 2 + 1) * (t₁ + t₂)) *
            ((u₀ - u₂) * mergeSeries (1 : Fin 2) G02) := by ring
        _ = t₀ * (t₀ - t₁) * (2 * (t₀ ^ 2 + 1) * u₀) * (2 * (t₂ ^ 2 + 1) * u₂) * t₁ *
            (t₂ * (t₁ + t₂) * (8 * t₀ * (t₀ + t₁) * (u₀ * G01)) -
              t₀ * (t₀ + t₁) * (8 * t₂ * (t₂ + t₁) * (u₂ * G21))) := by
            rw [hud01, hm1]; ring
        _ = _ := by rw [hu0, hu2, huG01, huG21]; ring
    have hSp : (u₀ - u₁) * ((u₀ - u₂) * (U * (u₀ ^ 2 * (2 * (G01 * G02'))))) =
        (t₀ - t₁) * (t₀ - t₂) * (t₁ + t₂) * t₁ * t₂ * (t₀ ^ 2 - 1) ^ 2 *
          (t₀ + 1) ^ 2 * (t₁ + 1) * (t₂ + 1) := by
      calc (u₀ - u₁) * ((u₀ - u₂) * (U * (u₀ ^ 2 * (2 * (G01 * G02')))))
          = ((t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁)) *
            ((t₀ ^ 2 + 1) * (t₂ ^ 2 + 1) * (u₀ - u₂)) * (t₁ + t₂) * t₁ * t₂ *
            (64 * t₀ ^ 2 * (u₀ * G01) * (u₀ * G02')) := by ring
        _ = (t₀ - t₁) * (t₀ - t₂) * (t₁ + t₂) * t₁ * t₂ *
            ((8 * t₀ * (t₀ + t₁) * (u₀ * G01)) * (8 * t₀ * (t₀ + t₂) * (u₀ * G02'))) := by
            rw [hud01, hud02]; ring
        _ = _ := by rw [huG01, huG02']; ring
    have hpoly : (t₀ ^ 2 - t₁ ^ 2) * (t₀ ^ 2 - t₂ ^ 2) * (t₁ + t₂) *
          ((t₀ ^ 2 - 1) * (t₁ + 1) * (t₂ + 1) * (t₀ ^ 2 * t₁ * t₂ - 1)) =
        t₀ * (t₀ - t₂) * (t₀ ^ 2 - 1) * (t₁ ^ 2 - 1) * t₂ * (t₂ + 1) *
          (t₁ * (t₁ + t₂) * (t₀ ^ 2 - 1) * (t₀ + 1) -
            t₀ * (t₀ + t₂) * (t₁ ^ 2 - 1) * (t₁ + 1)) +
        t₀ * (t₀ - t₁) * (t₀ ^ 2 - 1) * (t₂ ^ 2 - 1) * t₁ * (t₁ + 1) *
          (t₂ * (t₁ + t₂) * (t₀ ^ 2 - 1) * (t₀ + 1) -
            t₀ * (t₀ + t₁) * (t₂ ^ 2 - 1) * (t₂ + 1)) +
        (t₀ - t₁) * (t₀ - t₂) * (t₁ + t₂) * t₁ * t₂ * (t₀ ^ 2 - 1) ^ 2 *
          (t₀ + 1) ^ 2 * (t₁ + 1) * (t₂ + 1) := by ring
    linear_combination hLHS + hpoly - hM0 - hM1 - hSp
  have h1 := mul_X_sub_X_cancel (by decide : (0 : Fin 3) ≠ 1) hmul
  have h2 := mul_X_sub_X_cancel (by decide : (0 : Fin 3) ≠ 2) h1
  have huU : IsUnit U := by
    have ht0c : MvPowerSeries.constantCoeff t₀ = -1 := by
      simp [t₀, catalanTUnit_eq_map, constantCoeff_toMvPowerSeries,
        constantCoeff_catalanTUnitUnivar.1]
    have ht1c : MvPowerSeries.constantCoeff t₁ = -1 := by
      simp [t₁, catalanTUnit_eq_map, constantCoeff_toMvPowerSeries,
        constantCoeff_catalanTUnitUnivar.1]
    have ht2c : MvPowerSeries.constantCoeff t₂ = -1 := by
      simp [t₂, catalanTUnit_eq_map, constantCoeff_toMvPowerSeries,
        constantCoeff_catalanTUnitUnivar.1]
    exact isUnit_of_constantCoeff_ne_zero (by simp [U, ht0c, ht1c, ht2c, map_ofNat])
  exact huU.mul_left_cancel h2

/-! ### 4. Inductive Spectral Identification for All Stable `(g, n)` -/

/-- **Main spectral identification theorem**: for every stable pair `(g, n)` with `0 < n` and
`2 < 2 * g + n`, evaluating the recursively constructed Laurent polynomial `catalanRecPoly g n` at
the Catalan spectral coordinates recovers the cell-graph generating series `cellGraphGenSeries g n`.
-/
theorem evalLaurentInSeries_catalanRecPoly :
    ∀ {g n : ℕ} (_ : 0 < n) (_ : 2 < 2 * g + n),
      evalLaurentInSeries (catalanRecPoly g n) = cellGraphGenSeries g n := by
  intro g n
  induction hN : 2 * g + n using Nat.strong_induction_on generalizing g n with
  | ind N ih =>
    intro hn hstab
    rcases n with _ | m
    · omega
    · by_cases hbase : 2 * g + (m + 1) = 3
      · rcases g with _ | _ | g
        · have hm : m = 2 := by omega
          subst hm; rw [catalanRecPoly_zero_three]; exact evalLaurentInSeries_laurentWitness03
        · have hm : m = 0 := by omega
          subst hm; rw [catalanRecPoly_one_one]; exact evalLaurentInSeries_laurentWitness11
        · omega
      · have hgt3 : 3 < 2 * g + (m + 1) := by omega
        refine eq_of_eulerDerivSeries_eq_of_zero ?_
          (fun e he ↦ coeff_evalLaurentInSeries_zero_of_evalVar_negOne
            (evalVar_negOne_catalanRecPoly g m) e he)
          (fun e he ↦ coeff_cellGraphGenSeries_of_exists_zero ⟨0, he⟩)
        refine (isUnit_one_sub_two_X_mul_catalanZSeries 0).mul_left_cancel ?_
        rw [mul_eulerDerivSeries_evalLaurentInSeries, catalanRecPoly_succ_deriv hgt3,
          catalanRecDeriv_eq,
          mul_eulerDerivSeries_cellGraphGenSeries_rec (by omega : 2 < 2 * g + (m + 1))]
        rw [mul_add, mul_add, smul_add, smul_add, map_add, map_add]
        -- Term 1 (merge) + unstable `(0, 2)` splitting terms from Term 3
        have hdiag_term : evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
            (if 1 ≤ g then
              quadPrefactor m *
                diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
             else 0))) =
            if 1 ≤ g then
              MvPowerSeries.X 0 ^ 2 *
                mapVarsSeries diagMap
                  (eulerDerivSeries 0 (eulerDerivSeries 1 (cellGraphGenSeries (g - 1) (m + 2))))
            else 0 := by
          split_ifs with hg
          · rw [evalLaurentInSeries_quadPrefactor_diag,
              ih (2 * (g - 1) + (m + 2)) (by omega) rfl (by omega) (by omega)]
          · simp
        have hstable_split : evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
            (quadPrefactor m *
              ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
                if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
                  subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
                    subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
                else 0))) =
            MvPowerSeries.X 0 ^ 2 *
              ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
                if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
                  mapVarsSeries (subsetEmbedMap I)
                    (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
                  mapVarsSeries (subsetEmbedMap Iᶜ)
                    (eulerDerivSeries 0 (cellGraphGenSeries (g - g₁) (Iᶜ.card + 1)))
                else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
          rw [Finset.mem_range] at hg₁
          rw [Finset.mul_sum, Finset.mul_sum, Finset.smul_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          have hcard_sum : I.card + Iᶜ.card = m := by simp
          split_ifs with hst
          · rw [evalLaurentInSeries_quadPrefactor_subsetEmbed,
              ih (2 * g₁ + (I.card + 1)) (by omega) rfl (by omega) hst.1,
              ih (2 * (g - g₁) + (Iᶜ.card + 1)) (by omega) rfl (by omega) hst.2]
          · simp
        have hmerge_and_02 : evalLaurentInSeries ((-1 / 2 : ℚ) •
            ((laurentVar (0 : Fin (m + 1)) ^ 2 - (1 : LaurentPoly (m + 1))) *
            ((match (generalizing := false) m with
              | 0 => 0
              | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) :
                LaurentPoly (m + 1)))) +
            MvPowerSeries.X 0 ^ 2 *
              ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
                (if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
                  mapVarsSeries (subsetEmbedMap I)
                    (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
                  mapVarsSeries (subsetEmbedMap Iᶜ)
                    (eulerDerivSeries 0 (cellGraphGenSeries (g - g₁) (Iᶜ.card + 1)))
                else 0) =
            (match (generalizing := false) m with
              | 0 => 0
              | r + 1 => ∑ k : Fin (r + 1),
                  mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) +
            MvPowerSeries.X 0 ^ 2 *
              ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
                if (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ) then 0
                else
                  mapVarsSeries (subsetEmbedMap I)
                    (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
                  mapVarsSeries (subsetEmbedMap Iᶜ)
                    (eulerDerivSeries 0 (cellGraphGenSeries (g - g₁) (Iᶜ.card + 1))) := by
          cases m with
          | zero =>
            simp only [mul_zero, smul_zero, map_zero, zero_add]
            congr 1
            refine Finset.sum_congr rfl fun g₁ hg₁ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
            rw [Finset.mem_range] at hg₁
            have hI0 : I = ∅ := Subsingleton.elim I ∅
            subst hI0
            have hIu : (∅ : Finset (Fin 0)) = Finset.univ := Subsingleton.elim ∅ Finset.univ
            have hc1 : (∅ : Finset (Fin 0)).card = 0 := Finset.card_empty
            have hc2 : (∅ : Finset (Fin 0))ᶜ.card = 0 := by simp
            by_cases hc : (g₁ = 0 ∧ (∅ : Finset (Fin 0)) = ∅) ∨
                (g₁ = g ∧ (∅ : Finset (Fin 0)) = Finset.univ)
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
                ite_eq_right_iff.mpr fun h ↦ by omega]
            · have hst : 2 < 2 * g₁ + ((∅ : Finset (Fin 0)).card + 1) ∧
                  2 < 2 * (g - g₁) + ((∅ : Finset (Fin 0))ᶜ.card + 1) := by
                have h1 : g₁ ≠ 0 := fun h ↦ hc (Or.inl ⟨h, rfl⟩)
                have h2 : g₁ ≠ g := fun h ↦ hc (Or.inr ⟨h, hIu⟩)
                omega
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hc]
          | succ r =>
            rw [Finset.mul_sum, Finset.smul_sum, map_sum]
            have hterm : ∀ k : Fin (r + 1),
                evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
                  mergeLaurentOp k (catalanRecPoly g (r + 1)))) =
                mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1))) +
                  2 * MvPowerSeries.X 0 ^ 2 *
                    mapVarsSeries (pairZeroSuccMap k)
                      (eulerDerivSeries 0 (cellGraphGenSeries 0 2)) *
                    mapVarsSeries k.succ.succAbove
                      (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1))) := fun k ↦ by
              rw [evalLaurentInSeries_mergeLaurentOp k (isOddOrConst_catalanRecPoly g (r + 1) 0),
                ih (2 * g + (r + 1)) (by omega) rfl (by omega) (by omega)]
            simp_rw [hterm, Finset.sum_add_distrib]
            refine (add_assoc _ _ _).trans (congrArg (_ + ·) ?_)
            -- Show the `(0, 2)` unstable terms match `∑ k, 2 * X_0^2 * G_{0,2}(u_0,u_{k+1}) *
            -- G_{g,r+1}`.
            have h2sum : (∑ k : Fin (r + 1), 2 * MvPowerSeries.X 0 ^ 2 *
                mapVarsSeries (pairZeroSuccMap k)
                  (eulerDerivSeries 0 (cellGraphGenSeries 0 2)) *
                mapVarsSeries k.succ.succAbove
                  (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) =
                MvPowerSeries.X 0 ^ 2 *
                  (∑ k : Fin (r + 1),
                    (mapVarsSeries (subsetEmbedMap ({k} : Finset (Fin (r + 1))))
                      (eulerDerivSeries 0 (cellGraphGenSeries 0 (({k} : Finset (Fin (r + 1))).card +
                        1))) *
                     mapVarsSeries (subsetEmbedMap ({k}ᶜ : Finset (Fin (r + 1))))
                      (eulerDerivSeries 0 (cellGraphGenSeries g (({k}ᶜ : Finset (Fin (r +
                        1))).card + 1))) +
                     mapVarsSeries (subsetEmbedMap ({k}ᶜ : Finset (Fin (r + 1))))
                      (eulerDerivSeries 0 (cellGraphGenSeries g (({k}ᶜ : Finset (Fin (r +
                        1))).card + 1))) *
                     mapVarsSeries (subsetEmbedMap ({k} : Finset (Fin (r + 1))))
                      (eulerDerivSeries 0 (cellGraphGenSeries 0 (({k} : Finset (Fin (r + 1))).card +
                        1))))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mapVarsSeries_subsetEmbed_singleton k,
                mapVarsSeries_subsetEmbed_compl_singleton k]; ring
            rw [h2sum, ← mul_add]; congr 1
            -- Now partition `(g₁, I)` not in `{(0, ∅), (g, univ)}` into `{(0, {k})}`, `{(g,
            -- {k}ᶜ)}`, and stable pairs.
            let F : ℕ × Finset (Fin (r + 1)) → MvPowerSeries (Fin (r + 2)) ℚ := fun x ↦
              mapVarsSeries (subsetEmbedMap x.2)
                (eulerDerivSeries 0 (cellGraphGenSeries x.1 (x.2.card + 1))) *
              mapVarsSeries (subsetEmbedMap x.2ᶜ)
                (eulerDerivSeries 0 (cellGraphGenSeries (g - x.1) (x.2ᶜ.card + 1)))
            have hLHS_p : (∑ k : Fin (r + 1),
                (mapVarsSeries (subsetEmbedMap ({k} : Finset (Fin (r + 1))))
                  (eulerDerivSeries 0 (cellGraphGenSeries 0 (({k} : Finset (Fin (r + 1))).card +
                    1))) *
                 mapVarsSeries (subsetEmbedMap ({k}ᶜ : Finset (Fin (r + 1))))
                  (eulerDerivSeries 0 (cellGraphGenSeries g (({k}ᶜ : Finset (Fin (r + 1))).card +
                    1))) +
                 mapVarsSeries (subsetEmbedMap ({k}ᶜ : Finset (Fin (r + 1))))
                  (eulerDerivSeries 0 (cellGraphGenSeries g (({k}ᶜ : Finset (Fin (r + 1))).card +
                    1))) *
                 mapVarsSeries (subsetEmbedMap ({k} : Finset (Fin (r + 1))))
                  (eulerDerivSeries 0 (cellGraphGenSeries 0 (({k} : Finset (Fin (r + 1))).card +
                    1))))) =
                ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin (r + 1)),
                  if (g₁ = 0 ∧ I.card = 1) ∨ (g₁ = g ∧ Iᶜ.card = 1) then F (g₁, I) else 0 := by
              rw [← Finset.sum_product']
              let S₁ : Finset (ℕ × Finset (Fin (r + 1))) :=
                Finset.univ.image fun k : Fin (r + 1) ↦ (0, {k})
              let S₂ : Finset (ℕ × Finset (Fin (r + 1))) :=
                Finset.univ.image fun k : Fin (r + 1) ↦ (g, {k}ᶜ)
              have hdisj : Disjoint S₁ S₂ := by
                rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                rcases Finset.mem_image.mp hx₁ with ⟨k₁, _, rfl⟩
                rcases Finset.mem_image.mp hx₂ with ⟨k₂, _, h⟩
                have hg0 : g = 0 := congrArg Prod.fst h
                have hIeq : ({k₂}ᶜ : Finset (Fin (r + 1))) = {k₁} := congrArg Prod.snd h
                have hc := congrArg Finset.card hIeq
                simp [Finset.card_compl] at hc; omega
              have hsub : S₁ ∪ S₂ ⊆ Finset.range (g + 1) ×ˢ
                  (Finset.univ : Finset (Finset (Fin (r + 1)))) := by
                intro x hx; rw [Finset.mem_union] at hx
                rcases hx with hx | hx
                · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; simp
                · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; simp
              rw [← Finset.sum_subset hsub (fun x _ hx ↦ ?_), Finset.sum_union hdisj]
              · have hS1 : ∑ x ∈ S₁, (if (x.1 = 0 ∧ x.2.card = 1) ∨ (x.1 = g ∧ x.2ᶜ.card = 1)
                    then F x else 0) = ∑ k : Fin (r + 1), F (0, {k}) := by
                  rw [Finset.sum_image (fun a _ b _ hab ↦
                    Finset.singleton_injective (congrArg Prod.snd hab))]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp
                have hS2 : ∑ x ∈ S₂, (if (x.1 = 0 ∧ x.2.card = 1) ∨ (x.1 = g ∧ x.2ᶜ.card = 1)
                    then F x else 0) = ∑ k : Fin (r + 1), F (g, {k}ᶜ) := by
                  rw [Finset.sum_image (fun a _ b _ hab ↦
                    Finset.singleton_injective (compl_injective (congrArg Prod.snd hab)))]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp
                rw [hS1, hS2, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                dsimp only [F]
                rw [Nat.sub_zero, Nat.sub_self, compl_compl]
              · rw [Finset.mem_union, not_or] at hx
                have hcond : ¬ ((x.1 = 0 ∧ x.2.card = 1) ∨ (x.1 = g ∧ x.2ᶜ.card = 1)) := by
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · rcases Finset.card_eq_one.mp h2 with ⟨k, hk⟩
                    exact hx.1 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
                      Prod.ext h1.symm hk.symm⟩)
                  · rcases Finset.card_eq_one.mp h2 with ⟨k, hk⟩
                    have hx2 : x.2 = {k}ᶜ := by rw [← compl_compl x.2, hk]
                    exact hx.2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
                      Prod.ext h1.symm hx2.symm⟩)
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
            rw [hLHS_p, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
            rw [Finset.mem_range] at hg₁
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            have hcs : I.card + Iᶜ.card = r + 1 := by simp
            by_cases h01 : (g₁ = 0 ∧ I = ∅) ∨ (g₁ = g ∧ I = Finset.univ)
            · have hna : ¬ ((g₁ = 0 ∧ I.card = 1) ∨ (g₁ = g ∧ Iᶜ.card = 1)) := by
                rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp; omega
                · simp; omega
              have hnb : ¬ (2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1)) := by
                rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp
                · simp
              simp [h01, hna, hnb]
            · by_cases h02 : (g₁ = 0 ∧ I.card = 1) ∨ (g₁ = g ∧ Iᶜ.card = 1)
              · have hnb : ¬ (2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1)) := by
                  rcases h02 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> omega
                simp [h01, h02, hnb, F]
              · have hst : 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) := by
                  have hI0 : g₁ = 0 → I.card ≠ 0 := fun h hc ↦
                    h01 (Or.inl ⟨h, Finset.card_eq_zero.mp hc⟩)
                  have hIc0 : g₁ = g → Iᶜ.card ≠ 0 := fun h hc ↦
                    h01 (Or.inr ⟨h, by rw [← compl_compl I, Finset.card_eq_zero.mp hc,
                      Finset.compl_empty]⟩)
                  have hI1 : g₁ = 0 → I.card ≠ 1 := fun h hc ↦ h02 (Or.inl ⟨h, hc⟩)
                  have hIc1 : g₁ = g → Iᶜ.card ≠ 1 := fun h hc ↦ h02 (Or.inr ⟨h, hc⟩)
                  constructor
                  · by_cases hg1 : g₁ = 0
                    · have := hI0 hg1; have := hI1 hg1; omega
                    · omega
                  · by_cases hg1 : g₁ = g
                    · have := hIc0 hg1; have := hIc1 hg1; omega
                    · omega
                simp [h01, h02, hst]
        rw [hdiag_term, hstable_split]
        linear_combination hmerge_and_02

/-! ### 5. Inversion and Permutation Symmetries of `catalanRecPoly` -/

private noncomputable def signFlipSeries (n : ℕ) :
    MvPowerSeries (Fin n) ℚ →ₐ[ℚ] MvPowerSeries (Fin n) ℚ where
  toFun f := fun e ↦ (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e f
  map_one' := by
    ext e; change (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e 1 = MvPowerSeries.coeff e 1
    by_cases h : e = 0
    · subst h; simp
    · simp [MvPowerSeries.coeff_one, h]
  map_mul' f g := by
    ext e
    let f' : MvPowerSeries (Fin n) ℚ :=
      fun d ↦ (-1 : ℚ) ^ (∑ i : Fin n, d i) * MvPowerSeries.coeff d f
    let g' : MvPowerSeries (Fin n) ℚ :=
      fun d ↦ (-1 : ℚ) ^ (∑ i : Fin n, d i) * MvPowerSeries.coeff d g
    change (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e (f * g) =
      MvPowerSeries.coeff e (f' * g')
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hsum : ∑ i : Fin n, e i = (∑ i : Fin n, p.1 i) + ∑ i : Fin n, p.2 i := by
      rw [← hp, ← Finset.sum_add_distrib]; rfl
    change (-1 : ℚ) ^ (∑ i : Fin n, e i) * (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) =
      ((-1 : ℚ) ^ (∑ i : Fin n, p.1 i) * MvPowerSeries.coeff p.1 f) *
      ((-1 : ℚ) ^ (∑ i : Fin n, p.2 i) * MvPowerSeries.coeff p.2 g)
    rw [hsum, pow_add]; ring
  map_zero' := by ext e; change (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e 0 = 0; simp
  map_add' f g := by
    ext e
    change (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e (f + g) =
      (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e f +
      (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e g
    rw [map_add, mul_add]
  commutes' r := by
    ext e
    change (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e (MvPowerSeries.C r) =
      MvPowerSeries.coeff e (MvPowerSeries.C r)
    by_cases h : e = 0
    · subst h; simp
    · simp [MvPowerSeries.coeff_C, h]

private lemma coeff_signFlipSeries {n : ℕ} (f : MvPowerSeries (Fin n) ℚ) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (signFlipSeries n f) =
      (-1 : ℚ) ^ (∑ i : Fin n, e i) * MvPowerSeries.coeff e f := rfl

private lemma signFlipSeries_cellGraphGenSeries (g n : ℕ) :
    signFlipSeries n (cellGraphGenSeries g n) = cellGraphGenSeries g n := by
  ext e
  rw [coeff_signFlipSeries, coeff_cellGraphGenSeries]
  split_ifs with hpos
  · rcases Nat.even_or_odd (∑ i : Fin n, e i) with hev | hodd
    · rw [hev.neg_one_pow, one_mul]
    · rw [cellGraphCount_of_odd_sum (g := g) (μ := fun i ↦ e i) hodd, Nat.cast_zero, zero_div,
        mul_zero]
  · rw [mul_zero]

private lemma signFlipSeries_catalanZSeries {n : ℕ} (i : Fin n) :
    signFlipSeries n (catalanZSeries i) = -catalanZSeries i := by
  ext e
  rw [coeff_signFlipSeries, map_neg, catalanZSeries_eq_toMvPowerSeries,
    PowerSeries.coeff_toMvPowerSeries]
  split_ifs with h
  · have hsum : ∑ j : Fin n, e j = e i := by
      rw [h]; simp [Finsupp.single_apply]
    rw [hsum]
    rcases Nat.even_or_odd' (e i) with ⟨m, hm | hm⟩
    · rw [hm, coeff_catalanOddSeries_even, mul_zero, neg_zero]
    · rw [hm, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
  · simp

private lemma signFlipSeries_catalanTUnit {n : ℕ} (i : Fin n) :
    signFlipSeries n (catalanTUnit i : MvPowerSeries (Fin n) ℚ) =
      (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) := by
  have h1 := congrArg (signFlipSeries n) (mul_catalanTUnit i)
  rw [map_mul, map_sub, map_neg, map_add, map_one, signFlipSeries_catalanZSeries, sub_neg_eq_add,
    ← sub_eq_add_neg] at h1
  have hu : IsUnit (1 + catalanZSeries i) :=
    isUnit_of_constantCoeff_ne_zero (by
      simp [catalanZSeries_eq_toMvPowerSeries, constantCoeff_toMvPowerSeries])
  exact hu.mul_left_cancel (h1.trans (mul_catalanTUnit_inv i).symm)

private lemma signFlipSeries_evalLaurentInSeries {n : ℕ} (F : LaurentPoly n) :
    signFlipSeries n (evalLaurentInSeries F) = evalLaurentInSeries (invVarsLaurent n F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single e c =>
    rw [invVarsLaurent_single, evalLaurentInSeries_single, evalLaurentInSeries_single,
      map_mul, AlgHom.commutes, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hu : Units.map (signFlipSeries n : MvPowerSeries (Fin n) ℚ →* MvPowerSeries (Fin n) ℚ)
        (catalanTUnit i) = (catalanTUnit i)⁻¹ :=
      Units.ext (signFlipSeries_catalanTUnit i)
    have hpow : signFlipSeries n (((catalanTUnit i ^ e i : (MvPowerSeries (Fin n) ℚ)ˣ) :
        MvPowerSeries (Fin n) ℚ)) =
        ((((catalanTUnit i)⁻¹ ^ e i : (MvPowerSeries (Fin n) ℚ)ˣ) :
          MvPowerSeries (Fin n) ℚ)) := by
      change (Units.map (signFlipSeries n : MvPowerSeries (Fin n) ℚ →* MvPowerSeries (Fin n) ℚ)
        (catalanTUnit i ^ e i) : MvPowerSeries (Fin n) ℚ) = _
      rw [map_zpow, hu]
    rw [hpow, Finsupp.neg_apply, zpow_neg, inv_zpow]

/-- **Inversion symmetry (`t_i ↦ t_i⁻¹`) of `catalanRecPoly`**:
for every stable pair `(g, n)` with `0 < n` and `2 < 2 * g + n`, `catalanRecPoly g n` is
invariant under `invVarsLaurent n`. -/
theorem invVarsLaurent_catalanRecPoly {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n) :
    invVarsLaurent n (catalanRecPoly g n) = catalanRecPoly g n := by
  refine evalLaurentInSeries_injective ?_
  rw [← signFlipSeries_evalLaurentInSeries, evalLaurentInSeries_catalanRecPoly hn hstab,
    signFlipSeries_cellGraphGenSeries]

/-- **Permutation symmetry (`S_n`) of `catalanRecPoly`**:
for every stable pair `(g, n)` with `0 < n` and `2 < 2 * g + n` and every permutation
`σ : Equiv.Perm (Fin n)`, `catalanRecPoly g n` is invariant under `permVarsLaurent σ`. -/
theorem permVarsLaurent_catalanRecPoly {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n)
    (σ : Equiv.Perm (Fin n)) :
    permVarsLaurent σ (catalanRecPoly g n) = catalanRecPoly g n := by
  refine evalLaurentInSeries_injective ?_
  rw [← mapVarsSeries_evalLaurentInSeries_permVarsLaurent,
    evalLaurentInSeries_catalanRecPoly hn hstab, mapVarsSeries_cellGraphGenSeries_equiv σ]

end PaperLib.CellGraph
