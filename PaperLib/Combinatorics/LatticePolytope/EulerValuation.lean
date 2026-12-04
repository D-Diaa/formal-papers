module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart

import Mathlib.Analysis.Convex.Combination

/-!
# Euler Valuations on Compact Convex Sets and Balanced-Circuit Convex-Hull Identities

This module establishes the Hadwiger–Groemer Euler valuation identity on finite families of
compact convex subsets of $\mathbb{R}^\kappa$ ($\kappa$ finite), exhibits sharpness counterexamples
showing that neither convexity nor compactness can be omitted, and derives the inclusion-exclusion
identities for indicator functions and Ehrhart lattice-point counts of vertex-deleted convex hulls
associated with balanced affine dependencies.

## Main declarations

- `LatticePolytope.sum_ite_mem_eq_zero_imp_nonempty`,
  `LatticePolytope.sum_ite_mem_eq_zero_imp_nonempty_int`: if a finite linear combination of
  indicator functions of compact convex sets $K_i \subseteq \mathbb{R}^\kappa$ ($\kappa$ finite)
  vanishes pointwise on $\mathbb{R}^\kappa$, then the same linear combination over the nonempty
  members $K_i \neq \emptyset$ vanishes (over $\mathbb{R}$ and over $\mathbb{Z}$).
- `LatticePolytope.exists_compact_not_convex_sum_ite_ne_zero`,
  `LatticePolytope.exists_convex_not_compact_sum_ite_ne_zero`: one-dimensional three-set
  counterexamples demonstrating that dropping convexity (even for finite compact sets) or dropping
  compactness (even for bounded convex intervals) invalidates the Euler valuation identity.
- `LatticePolytope.sum_pow_neg_one_mem_convexHull_sdiff`: for disjoint nonempty equinumerous
  subsets $A, B \subseteq S$ satisfying $\sum_{a \in A} p(a) = \sum_{b \in B} p(b)$ in
  $\mathbb{R}^\kappa$, the alternating sum $\sum_{T \subseteq A} (-1)^{|T|}
  \mathbf{1}_{\mathrm{conv}(p(S \setminus T))}(x)$ vanishes at every $x \in \mathbb{R}^\kappa$.
- `LatticePolytope.sum_pow_neg_one_ehrCount_convexHull_sdiff`: Ehrhart corollary asserting
  $\sum_{T \subseteq A} (-1)^{|T|} \mathrm{ehr}_{\mathrm{conv}(p(S \setminus T))}(q) = 0$ for every
  integer dilation factor $q \ge 1$ when $\kappa$ is finite.
-/

@[expose] public section

open scoped Pointwise

attribute [local instance 10] Classical.propDecidable

namespace LatticePolytope

/-! ### Hadwiger–Groemer Euler valuation on compact convex sets -/

section EulerValuation

private lemma icc_subset_of_convex {S : Set ℝ} (hconv : Convex ℝ S) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : Set.Icc a b ⊆ S := by
  intro t ⟨hat, htb⟩
  rcases eq_or_lt_of_le (hat.trans htb) with rfl | hab
  · rwa [le_antisymm htb hat]
  · have hpos : 0 < b - a := sub_pos.mpr hab
    have hu : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr htb) hpos.le
    have hv : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr hat) hpos.le
    have huv : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
    have hcomb : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by
      simp only [smul_eq_mul]
      have hne : b - a ≠ 0 := hpos.ne'
      field_simp
      ring
    exact hcomb ▸ hconv ha hb hu hv huv

private lemma sum_ite_mem_eq_zero_imp_nonempty_real {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (S : ι → Set ℝ)
    (hcomp : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (hpt : ∀ t : ℝ, (∑ i : ι, if t ∈ S i then c i else 0) = 0) :
    (∑ i : ι, if (S i).Nonempty then c i else 0) = 0 := by
  classical
  let P : Finset ι := Finset.univ.filter fun i ↦ (S i).Nonempty
  have hgoal_eq : (∑ i : ι, if (S i).Nonempty then c i else 0) = ∑ i ∈ P, c i := by
    rw [← Finset.sum_filter]
  rw [hgoal_eq]
  have hptP : ∀ t : ℝ, (∑ i ∈ P, if t ∈ S i then c i else 0) = 0 := fun t ↦ by
    rw [Finset.sum_subset (Finset.subset_univ P)]
    · exact hpt t
    · intro i _ hiP
      rw [Finset.mem_filter] at hiP
      have hnot : t ∉ S i := fun ht ↦ hiP ⟨Finset.mem_univ i, ⟨t, ht⟩⟩
      simp [hnot]
  let a : ι → ℝ := fun i ↦ sInf (S i)
  let b : ι → ℝ := fun i ↦ sSup (S i)
  have hS_eq : ∀ i ∈ P, S i = Set.Icc (a i) (b i) ∧ a i ≤ b i := by
    intro i hi
    have hne : (S i).Nonempty := (Finset.mem_filter.mp hi).2
    have ha_mem : a i ∈ S i := (hcomp i).sInf_mem hne
    have hb_mem : b i ∈ S i := (hcomp i).sSup_mem hne
    have hab : a i ≤ b i := csInf_le (hcomp i).bddBelow hb_mem
    refine ⟨Set.Subset.antisymm (fun t ht ↦ ⟨csInf_le (hcomp i).bddBelow ht,
      le_csSup (hcomp i).bddAbove ht⟩) (icc_subset_of_convex (hconv i) ha_mem hb_mem), hab⟩
  let E : Finset ℝ := P.image a ∪ P.image b
  have hfiber : ∀ t₀ ∈ P.image a, (∑ i ∈ P with a i = t₀, c i) = 0 := by
    intro t₀ _
    let E_lt : Finset ℝ := E.filter (· < t₀)
    let δ : ℝ :=
      if h : E_lt.Nonempty then (E_lt.image fun r ↦ t₀ - r).min' (h.image _) / 2 else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with h
      · have hmem := Finset.min'_mem (E_lt.image fun r ↦ t₀ - r) (h.image _)
        rcases Finset.mem_image.mp hmem with ⟨r, hr, hr_eq⟩
        have hr_lt : r < t₀ := (Finset.mem_filter.mp hr).2
        linarith
      · norm_num
    have hδ_sep : ∀ r ∈ E, r < t₀ → r < t₀ - δ := by
      intro r hrE hrt
      have hr_lt : r ∈ E_lt := Finset.mem_filter.mpr ⟨hrE, hrt⟩
      have hne : E_lt.Nonempty := ⟨r, hr_lt⟩
      have hδ_eq : δ = (E_lt.image fun u ↦ t₀ - u).min' (hne.image _) / 2 := by simp [δ, hne]
      have hmin_le : (E_lt.image fun u ↦ t₀ - u).min' (hne.image _) ≤ t₀ - r :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr_lt)
      have hmin_mem := Finset.min'_mem (E_lt.image fun u ↦ t₀ - u) (hne.image _)
      rcases Finset.mem_image.mp hmin_mem with ⟨u, hu, hu_eq⟩
      have hu_lt : u < t₀ := (Finset.mem_filter.mp hu).2
      linarith
    have hjump : ∀ i ∈ P,
        (if a i = t₀ then c i else 0) =
          (if t₀ ∈ S i then c i else 0) - (if t₀ - δ ∈ S i then c i else 0) := by
      intro i hiP
      rcases hS_eq i hiP with ⟨hSi, hab⟩
      rw [hSi]
      have haE : a i ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem a hiP)
      have hbE : b i ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem b hiP)
      rcases lt_trichotomy (a i) t₀ with hlt | heq | hgt
      · have ha_sep : a i < t₀ - δ := hδ_sep (a i) haE hlt
        rcases lt_or_ge (b i) t₀ with hblt | hbge
        · have hb_sep : b i < t₀ - δ := hδ_sep (b i) hbE hblt
          have ht₀_not : t₀ ∉ Set.Icc (a i) (b i) := fun h ↦ by linarith [h.2]
          have hδ_not : t₀ - δ ∉ Set.Icc (a i) (b i) := fun h ↦ by linarith [h.2]
          simp [hlt.ne, ht₀_not, hδ_not]
        · have ht₀_mem : t₀ ∈ Set.Icc (a i) (b i) := ⟨hlt.le, hbge⟩
          have hδ_mem : t₀ - δ ∈ Set.Icc (a i) (b i) := ⟨ha_sep.le, by linarith⟩
          simp [hlt.ne, ht₀_mem, hδ_mem]
      · have ht₀_mem : t₀ ∈ Set.Icc (a i) (b i) := ⟨heq.le, heq ▸ hab⟩
        have hδ_not : t₀ - δ ∉ Set.Icc (a i) (b i) := fun h ↦ by linarith [h.1]
        rw [ite_eq_left heq, ite_eq_left ht₀_mem, ite_eq_right hδ_not, sub_zero]
      · have ht₀_not : t₀ ∉ Set.Icc (a i) (b i) := fun h ↦ by linarith [h.1]
        have hδ_not : t₀ - δ ∉ Set.Icc (a i) (b i) := fun h ↦ by linarith [h.1]
        simp [hgt.ne', ht₀_not, hδ_not]
    rw [Finset.sum_filter, Finset.sum_congr rfl hjump, Finset.sum_sub_distrib,
      hptP t₀, hptP (t₀ - δ), sub_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem a hi) c]
  exact Finset.sum_eq_zero hfiber

private lemma sum_ite_mem_eq_zero_imp_nonempty_fin {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∀ (m : ℕ) (K : ι → Set (Fin m → ℝ)),
      (∀ i, IsCompact (K i)) → (∀ i, Convex ℝ (K i)) →
      (∀ x : Fin m → ℝ, (∑ i : ι, if x ∈ K i then c i else 0) = 0) →
      (∑ i : ι, if (K i).Nonempty then c i else 0) = 0
  | 0, K, _, _, hpt => by
      have hne : ∀ i, (K i).Nonempty ↔ (0 : Fin 0 → ℝ) ∈ K i := fun i ↦
        ⟨fun ⟨x, hx⟩ ↦ Subsingleton.elim x 0 ▸ hx, fun h0 ↦ ⟨0, h0⟩⟩
      simpa only [hne] using hpt 0
  | m + 1, K, hcomp, hconv, hpt => by
      let π : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := Fin.init
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_apply j.castSucc
      have hK'_ne : ∀ i, (π '' K i).Nonempty ↔ (K i).Nonempty := fun i ↦ Set.image_nonempty
      rw [show (∑ i : ι, if (K i).Nonempty then c i else 0) =
          ∑ i : ι, if (π '' K i).Nonempty then c i else 0 by simp only [hK'_ne]]
      refine sum_ite_mem_eq_zero_imp_nonempty_fin c m (fun i ↦ π '' K i)
        (fun i ↦ (hcomp i).image hπ_cont) (fun i ↦ (hconv i).linear_image π) ?_
      intro y
      let S : ι → Set ℝ := fun i ↦ {t : ℝ | Fin.snoc y t ∈ K i}
      have hsnoc_cont : Continuous (fun t : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) y t) :=
        continuous_pi <| Fin.lastCases (by simpa using continuous_id')
          (fun _ ↦ by simpa using continuous_const)
      have hS_comp : ∀ i, IsCompact (S i) := fun i ↦
        IsCompact.of_isClosed_subset
          ((hcomp i).image (continuous_apply (Fin.last m)))
          ((hcomp i).isClosed.preimage hsnoc_cont)
          (fun t ht ↦ ⟨Fin.snoc y t, ht, by simp⟩)
      have hS_conv : ∀ i, Convex ℝ (S i) := by
        intro i t₁ ht₁ t₂ ht₂ u v hu hv huv
        have hcomb : Fin.snoc (α := fun _ ↦ ℝ) y (u • t₁ + v • t₂) =
            u • Fin.snoc (α := fun _ ↦ ℝ) y t₁ + v • Fin.snoc (α := fun _ ↦ ℝ) y t₂ := by
          ext k
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp
          · simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← add_mul, huv, one_mul]
        change Fin.snoc (α := fun _ ↦ ℝ) y (u • t₁ + v • t₂) ∈ K i
        rw [hcomb]
        exact hconv i ht₁ ht₂ hu hv huv
      have hS_ne : ∀ i, y ∈ π '' K i ↔ (S i).Nonempty := by
        intro i
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x (Fin.last m), ?_⟩,
          fun ⟨t, ht⟩ ↦ ⟨Fin.snoc y t, ht, by
            ext j; change (Fin.snoc (α := fun _ ↦ ℝ) y t) j.castSucc = y j; simp⟩⟩
        change Fin.snoc (α := fun _ ↦ ℝ) y (x (Fin.last m)) ∈ K i
        have hinit : Fin.init x = y := hxy
        rw [← hinit, Fin.snoc_init_self]
        exact hx
      simpa only [hS_ne] using
        sum_ite_mem_eq_zero_imp_nonempty_real c S hS_comp hS_conv fun t ↦ hpt (Fin.snoc y t)

/-- **Hadwiger–Groemer Euler valuation identity** (real coefficients): if a finite linear
combination $\sum_{i \in \iota} c_i \mathbf{1}_{K_i}$ of indicator functions of compact convex sets
$K_i \subseteq \mathbb{R}^\kappa$ ($\kappa$ finite) vanishes pointwise on $\mathbb{R}^\kappa$, then
$\sum_{K_i \neq \emptyset} c_i = 0$. -/
theorem sum_ite_mem_eq_zero_imp_nonempty {ι κ : Type*} [Fintype ι] [Finite κ]
    (c : ι → ℝ) (K : ι → Set (κ → ℝ))
    (hcomp : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i))
    (hpt : ∀ x : κ → ℝ, (∑ i : ι, if x ∈ K i then c i else 0) = 0) :
    (∑ i : ι, if (K i).Nonempty then c i else 0) = 0 := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let L : (Fin m → ℝ) ≃ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun y k ↦ y (e k)
      invFun := fun x j ↦ x (e.symm j)
      left_inv := fun y ↦ funext fun j ↦ by simp
      right_inv := fun x ↦ funext fun k ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hLsymm_cont : Continuous L.symm := continuous_pi fun j ↦ continuous_apply (e.symm j)
  let K' : ι → Set (Fin m → ℝ) := fun i ↦ L.symm '' K i
  have hne : ∀ i, (K' i).Nonempty ↔ (K i).Nonempty := fun _ ↦ Set.image_nonempty
  have hmem : ∀ (y : Fin m → ℝ) (i : ι), y ∈ K' i ↔ L y ∈ K i := fun y i ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, L.apply_symm_apply],
      fun hy ↦ ⟨L y, hy, L.symm_apply_apply y⟩⟩
  rw [show (∑ i : ι, if (K i).Nonempty then c i else 0) =
      ∑ i : ι, if (K' i).Nonempty then c i else 0 by simp only [hne]]
  exact sum_ite_mem_eq_zero_imp_nonempty_fin c m K'
    (fun i ↦ (hcomp i).image hLsymm_cont)
    (fun i ↦ (hconv i).linear_image L.symm.toLinearMap)
    (fun y ↦ by simpa only [hmem] using hpt (L y))

/-- **Hadwiger–Groemer Euler valuation identity** (integer coefficients): if an integer-weighted
linear combination $\sum_{i \in \iota} c_i \mathbf{1}_{K_i}$ of indicator functions of compact
convex sets $K_i \subseteq \mathbb{R}^\kappa$ ($\kappa$ finite) vanishes pointwise on
$\mathbb{R}^\kappa$, then $\sum_{K_i \neq \emptyset} c_i = 0$. -/
theorem sum_ite_mem_eq_zero_imp_nonempty_int {ι κ : Type*} [Fintype ι] [Finite κ]
    (c : ι → ℤ) (K : ι → Set (κ → ℝ))
    (hcomp : ∀ i, IsCompact (K i)) (hconv : ∀ i, Convex ℝ (K i))
    (hpt : ∀ x : κ → ℝ, (∑ i : ι, if x ∈ K i then c i else 0) = 0) :
    (∑ i : ι, if (K i).Nonempty then c i else 0) = 0 := by
  have hreal : (∑ i : ι, if (K i).Nonempty then (c i : ℝ) else 0) = 0 := by
    refine sum_ite_mem_eq_zero_imp_nonempty (fun i ↦ (c i : ℝ)) K hcomp hconv fun x ↦ ?_
    have hx := congrArg (Int.cast (R := ℝ)) (hpt x)
    simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_zero] using hx
  have hcast : ((∑ i : ι, if (K i).Nonempty then c i else 0 : ℤ) : ℝ) = 0 := by
    simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_zero] using hreal
  exact Int.cast_eq_zero.mp hcast

end EulerValuation

/-! ### Sharpness counterexamples -/

section Sharpness

/-- Convexity cannot be omitted in `LatticePolytope.sum_ite_mem_eq_zero_imp_nonempty_int`: on
$\mathbb{R}^1$, the compact sets $K_0 = \{0, 1\}$, $K_1 = \{0\}$, $K_2 = \{1\}$ with weights
$c = (1, -1, -1)$ satisfy $\sum_i c_i \mathbf{1}_{K_i} = 0$ pointwise, yet
$\sum_{K_i \neq \emptyset} c_i = -1 \neq 0$. -/
theorem exists_compact_not_convex_sum_ite_ne_zero :
    ∃ (c : Fin 3 → ℤ) (K : Fin 3 → Set (Fin 1 → ℝ)),
      (∀ i, IsCompact (K i)) ∧
      ¬ (∀ i, Convex ℝ (K i)) ∧
      (∀ x : Fin 1 → ℝ, (∑ i : Fin 3, if x ∈ K i then c i else 0) = 0) ∧
      (∑ i : Fin 3, if (K i).Nonempty then c i else 0) ≠ 0 := by
  classical
  let c : Fin 3 → ℤ := ![1, -1, -1]
  let K : Fin 3 → Set (Fin 1 → ℝ) := ![{0, 1}, {0}, {1}]
  have h01 : (0 : Fin 1 → ℝ) ≠ (1 : Fin 1 → ℝ) := fun h ↦
    zero_ne_one (congrFun h 0)
  have hcomp : ∀ i, IsCompact (K i) := by
    intro i
    fin_cases i
    · exact isCompact_singleton.insert 0
    · exact isCompact_singleton
    · exact isCompact_singleton
  have hpt : ∀ x : Fin 1 → ℝ, (∑ i : Fin 3, if x ∈ K i then c i else 0) = 0 := by
    intro x
    rw [Fin.sum_univ_three]
    simp only [c, K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hx0 : x = 0
    · simp [hx0, h01]
    · by_cases hx1 : x = 1
      · simp [hx1]
      · simp [hx0, hx1]
  have hne_sum : (∑ i : Fin 3, if (K i).Nonempty then c i else 0) = -1 := by
    rw [Fin.sum_univ_three]
    have h0 : (K 0).Nonempty := ⟨0, by simp [K]⟩
    have h1 : (K 1).Nonempty := ⟨0, by simp [K]⟩
    have h2 : (K 2).Nonempty := ⟨1, by simp [K]⟩
    simp [h0, h1, h2, c]
  have hne_zero : (∑ i : Fin 3, if (K i).Nonempty then c i else 0) ≠ 0 := by
    omega
  refine ⟨c, K, hcomp, fun hconv ↦ hne_zero
    (sum_ite_mem_eq_zero_imp_nonempty_int c K hcomp hconv hpt), hpt, hne_zero⟩

/-- Compactness cannot be omitted in `LatticePolytope.sum_ite_mem_eq_zero_imp_nonempty_int`: on
$\mathbb{R}^1$, the bounded convex sets $K_0 = [0, 1]$, $K_1 = \{0\}$, $K_2 = (0, 1]$ with weights
$c = (1, -1, -1)$ satisfy $\sum_i c_i \mathbf{1}_{K_i} = 0$ pointwise, yet
$\sum_{K_i \neq \emptyset} c_i = -1 \neq 0$. -/
theorem exists_convex_not_compact_sum_ite_ne_zero :
    ∃ (c : Fin 3 → ℤ) (K : Fin 3 → Set (Fin 1 → ℝ)),
      (∀ i, Convex ℝ (K i)) ∧
      (∀ i, Bornology.IsBounded (K i)) ∧
      ¬ (∀ i, IsCompact (K i)) ∧
      (∀ x : Fin 1 → ℝ, (∑ i : Fin 3, if x ∈ K i then c i else 0) = 0) ∧
      (∑ i : Fin 3, if (K i).Nonempty then c i else 0) ≠ 0 := by
  classical
  let c : Fin 3 → ℤ := ![1, -1, -1]
  let K : Fin 3 → Set (Fin 1 → ℝ) :=
    ![{x | x 0 ∈ Set.Icc (0 : ℝ) 1}, {0}, {x | x 0 ∈ Set.Ioc (0 : ℝ) 1}]
  have hconv : ∀ i, Convex ℝ (K i) := by
    intro i
    fin_cases i
    · exact fun _ hx _ hy _ _ ha hb hab ↦ convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    · exact convex_singleton 0
    · exact fun _ hx _ hy _ _ ha hb hab ↦ convex_Ioc (0 : ℝ) 1 hx hy ha hb hab
  have hbdd0 : Bornology.IsBounded (K 0) :=
    (isCompact_univ_pi fun _ : Fin 1 ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).isBounded.subset
      fun x hx j _ ↦ by rw [Fin.eq_zero j]; exact hx
  have hbdd : ∀ i, Bornology.IsBounded (K i) := by
    intro i
    fin_cases i
    · exact hbdd0
    · exact hbdd0.subset fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨le_rfl, zero_le_one⟩
    · exact hbdd0.subset fun x hx ↦ ⟨hx.1.le, hx.2⟩
  have hpt : ∀ x : Fin 1 → ℝ, (∑ i : Fin 3, if x ∈ K i then c i else 0) = 0 := by
    intro x
    have hx0_iff : x = 0 ↔ x 0 = 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun j ↦ by rw [Fin.eq_zero j]; exact h⟩
    rw [Fin.sum_univ_three]
    simp only [c, K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Set.mem_singleton_iff, hx0_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
    by_cases ht0 : x 0 = 0
    · simp [ht0]
    · by_cases htoc : 0 < x 0 ∧ x 0 ≤ 1
      · have hcc : 0 ≤ x 0 ∧ x 0 ≤ 1 := ⟨htoc.1.le, htoc.2⟩
        simp [ht0, htoc, hcc]
      · have hncc : ¬ (0 ≤ x 0 ∧ x 0 ≤ 1) := fun ⟨hge, hle⟩ ↦
          htoc ⟨lt_of_le_of_ne hge (Ne.symm ht0), hle⟩
        simp [ht0, htoc, hncc]
  have hne_sum : (∑ i : Fin 3, if (K i).Nonempty then c i else 0) = -1 := by
    rw [Fin.sum_univ_three]
    have h0 : (K 0).Nonempty := ⟨0, by simp [K]⟩
    have h1 : (K 1).Nonempty := ⟨0, by simp [K]⟩
    have h2 : (K 2).Nonempty := ⟨1, by simp [K]⟩
    simp [h0, h1, h2, c]
  have hne_zero : (∑ i : Fin 3, if (K i).Nonempty then c i else 0) ≠ 0 := by
    omega
  refine ⟨c, K, hconv, hbdd, fun hcomp ↦ hne_zero
    (sum_ite_mem_eq_zero_imp_nonempty_int c K hcomp hconv hpt), hpt, hne_zero⟩

end Sharpness

/-! ### Balanced-circuit convex-hull inclusion-exclusion and Ehrhart corollary -/

section BalancedCircuit

private lemma barycentricFiber_nonempty_iff_mem_convexHull {α κ : Type*} [DecidableEq α]
    {S : Finset α} (p : α → (κ → ℝ)) (T : Finset α) (x : κ → ℝ) :
    ({w : ↥S → ℝ |
      (∀ s : ↥S, 0 ≤ w s) ∧
      (∀ s : ↥S, s.1 ∈ T → w s = 0) ∧
      (∑ s : ↥S, w s) = 1 ∧
      (∑ s : ↥S, w s • p s.1) = x}).Nonempty ↔
      x ∈ convexHull ℝ (p '' ((S \ T : Finset α) : Set α)) := by
  classical
  let F : (κ → ℝ) → Set (↥S → ℝ) := fun y ↦
    {w : ↥S → ℝ |
      (∀ s : ↥S, 0 ≤ w s) ∧
      (∀ s : ↥S, s.1 ∈ T → w s = 0) ∧
      (∑ s : ↥S, w s) = 1 ∧
      (∑ s : ↥S, w s • p s.1) = y}
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, hw0, hwT, hw1, hwx⟩
    let U : Finset ↥S := Finset.univ.filter fun s ↦ s.1 ∉ T
    have hwU_zero : ∀ s : ↥S, s ∉ U → w s = 0 := by
      intro s hsU
      rw [Finset.mem_filter] at hsU
      push Not at hsU
      exact hwT s (hsU (Finset.mem_univ s))
    have hsum1 : ∑ s ∈ U, w s = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ U) (fun s _ hsU ↦ hwU_zero s hsU)]
      exact hw1
    have hsumx : ∑ s ∈ U, w s • p s.1 = x := by
      rw [Finset.sum_subset (Finset.subset_univ U)
        (fun s _ hsU ↦ by rw [hwU_zero s hsU, zero_smul])]
      exact hwx
    rw [← hsumx]
    refine (convex_convexHull ℝ (p '' ((S \ T : Finset α) : Set α))).sum_mem
      (fun s _ ↦ hw0 s) hsum1 fun s hsU ↦ subset_convexHull ℝ _ ?_
    have hs_not : s.1 ∉ T := (Finset.mem_filter.mp hsU).2
    exact ⟨s.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨s.2, hs_not⟩), rfl⟩
  · have hsub : p '' ((S \ T : Finset α) : Set α) ⊆ {y : κ → ℝ | (F y).Nonempty} := by
      rintro _ ⟨u, hu, rfl⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hu) with ⟨huS, huT⟩
      let s₀ : ↥S := ⟨u, huS⟩
      refine ⟨fun s ↦ if s = s₀ then 1 else 0,
        fun s ↦ by dsimp only; split_ifs <;> norm_num,
        fun s hsT ↦ ite_eq_right fun hss : s = s₀ ↦ by
          have hsu : s.1 = u := congrArg Subtype.val hss
          exact huT (hsu ▸ hsT),
        by simp,
        by simp [s₀, ite_smul]⟩
    have hconv_set : Convex ℝ {y : κ → ℝ | (F y).Nonempty} := by
      rintro y₁ ⟨w₁, hw₁0, hw₁T, hw₁1, rfl⟩ y₂ ⟨w₂, hw₂0, hw₂T, hw₂1, rfl⟩ a b ha hb hab
      refine ⟨a • w₁ + b • w₂,
        fun s ↦ add_nonneg (mul_nonneg ha (hw₁0 s)) (mul_nonneg hb (hw₂0 s)),
        fun s hsT ↦ by simp [hw₁T s hsT, hw₂T s hsT],
        ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv_set hx

/-- **Balanced-circuit convex-hull inclusion-exclusion**: let $A, B \subseteq S$ be disjoint
nonempty finite subsets of equal cardinality $|A| = |B|$ satisfying the balanced vector sum
$\sum_{a \in A} p(a) = \sum_{b \in B} p(b)$ in $\mathbb{R}^\kappa$. Then for every point
$x \in \mathbb{R}^\kappa$,
$$\sum_{T \subseteq A} (-1)^{|T|} \mathbf{1}_{\mathrm{conv}(p(S \setminus T))}(x) = 0.$$ -/
theorem sum_pow_neg_one_mem_convexHull_sdiff {α κ : Type*} [DecidableEq α]
    {S A B : Finset α} (p : α → (κ → ℝ))
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hcard : A.card = B.card)
    (hsum : ∑ a ∈ A, p a = ∑ b ∈ B, p b) (x : κ → ℝ) :
    (∑ T ∈ A.powerset,
      (-1 : ℤ) ^ T.card *
        (if x ∈ convexHull ℝ (p '' ((S \ T : Finset α) : Set α)) then 1 else 0)) = 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hAne
  let s₀ : ↥S := ⟨a₀, hAS ha₀⟩
  let d : ↥S → ℝ := fun s ↦ (if s.1 ∈ A then (1 : ℝ) else 0) - (if s.1 ∈ B then (1 : ℝ) else 0)
  have hd_A : ∀ a (ha : a ∈ A), d ⟨a, hAS ha⟩ = 1 := by
    intro a ha
    have haB : a ∉ B := Finset.disjoint_left.mp hAB ha
    simp [d, ha, haB]
  have hd_notA_nonpos : ∀ s : ↥S, s.1 ∉ A → d s ≤ 0 := by
    intro s hsA
    simp only [d, ite_eq_right hsA, zero_sub, Left.neg_nonpos_iff]
    split_ifs <;> norm_num
  have hSA : S.filter (· ∈ A) = A := by
    ext u
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hAS h, h⟩⟩
  have hSB : S.filter (· ∈ B) = B := by
    ext u
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hBS h, h⟩⟩
  have hd_sum : ∑ s : ↥S, d s = 0 := by
    have h1 : (∑ s : ↥S, d s) =
        ∑ u ∈ S, ((if u ∈ A then (1 : ℝ) else 0) - (if u ∈ B then (1 : ℝ) else 0)) :=
      S.sum_coe_sort fun u ↦ (if u ∈ A then (1 : ℝ) else 0) - (if u ∈ B then (1 : ℝ) else 0)
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hSA, hSB,
      Finset.sum_const, Finset.sum_const, nsmul_one, nsmul_one, hcard, sub_self]
  have hd_psum : ∑ s : ↥S, d s • p s.1 = 0 := by
    have h1 : (∑ s : ↥S, d s • p s.1) =
        ∑ u ∈ S, ((if u ∈ A then (1 : ℝ) else 0) - (if u ∈ B then (1 : ℝ) else 0)) • p u :=
      S.sum_coe_sort fun u ↦
        ((if u ∈ A then (1 : ℝ) else 0) - (if u ∈ B then (1 : ℝ) else 0)) • p u
    rw [h1]
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter, ← Finset.sum_filter, hSA, hSB, hsum, sub_self]
  let π_d : (↥S → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun w ↦ w - w s₀ • d
      map_add' := fun w₁ w₂ ↦ by ext s; simp [add_smul]; ring
      map_smul' := fun r w ↦ by ext s; simp [mul_smul]; ring }
  have hπ_cont : Continuous π_d :=
    continuous_id.sub ((continuous_apply s₀).smul continuous_const)
  have hπ_d_self : π_d d = 0 := by
    ext s
    change d s - d s₀ * d s = 0
    rw [hd_A a₀ ha₀, one_mul, sub_self]
  let F : Finset α → Set (↥S → ℝ) := fun T ↦
    {w : ↥S → ℝ |
      (∀ s : ↥S, 0 ≤ w s) ∧
      (∀ s : ↥S, s.1 ∈ T → w s = 0) ∧
      (∑ s : ↥S, w s) = 1 ∧
      (∑ s : ↥S, w s • p s.1) = x}
  have hF_comp : ∀ T, IsCompact (F T) := by
    intro T
    have hbox : IsCompact (Set.pi Set.univ fun _ : ↥S ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed (F T) := by
      have hfeq : F T =
          (⋂ s : ↥S, {w : ↥S → ℝ | 0 ≤ w s}) ∩
          ((⋂ (s : ↥S) (_ : s.1 ∈ T), {w : ↥S → ℝ | w s = 0}) ∩
          ({w : ↥S → ℝ | (∑ s : ↥S, w s) = 1} ∩
           {w : ↥S → ℝ | (∑ s : ↥S, w s • p s.1) = x})) := by
        ext w
        simp [F]
      have hcont1 : Continuous (fun w : ↥S → ℝ ↦ ∑ s : ↥S, w s) :=
        Finset.univ.induction_on (by simpa only [Finset.sum_empty] using continuous_const)
          fun s U hs ih ↦ by
            have hadd : Continuous (fun w : ↥S → ℝ ↦ w s + ∑ r ∈ U, w r) :=
              (continuous_apply s).add ih
            simpa only [Finset.sum_insert hs] using hadd
      have hcont2 : Continuous (fun w : ↥S → ℝ ↦ ∑ s : ↥S, w s • p s.1) :=
        Finset.univ.induction_on (by simpa only [Finset.sum_empty] using continuous_const)
          fun s U hs ih ↦ by
            have hadd : Continuous (fun w : ↥S → ℝ ↦ w s • p s.1 + ∑ r ∈ U, w r • p r.1) :=
              ((continuous_apply s).smul continuous_const).add ih
            simpa only [Finset.sum_insert hs] using hadd
      rw [hfeq]
      refine (isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)).inter ?_
      refine (isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply s) continuous_const).inter ?_
      exact (isClosed_eq hcont1 continuous_const).inter (isClosed_eq hcont2 continuous_const)
    refine IsCompact.of_isClosed_subset hbox hclosed fun w ⟨hw0, _, hw1, _⟩ s _ ↦
      ⟨hw0 s, ?_⟩
    rw [← hw1]
    exact Finset.single_le_sum (fun r _ ↦ hw0 r) (Finset.mem_univ s)
  have hF_conv : ∀ T, Convex ℝ (F T) := by
    intro T w₁ ⟨hw₁0, hw₁T, hw₁1, hw₁x⟩ w₂ ⟨hw₂0, hw₂T, hw₂1, hw₂x⟩ u v hu hv huv
    refine ⟨fun s ↦ add_nonneg (mul_nonneg hu (hw₁0 s)) (mul_nonneg hv (hw₂0 s)),
      fun s hsT ↦ by simp [hw₁T s hsT, hw₂T s hsT], ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁1, hw₂1, mul_one, huv]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, hw₁x, hw₂x]
      rw [← add_smul, huv, one_smul]
  let K : Finset α → Set (↥S → ℝ) := fun T ↦ π_d '' F T
  have hK_anti : ∀ ⦃T₁ T₂ : Finset α⦄, T₁ ⊆ T₂ → K T₂ ⊆ K T₁ := fun T₁ T₂ hsub ↦
    Set.image_mono fun w ⟨hw0, hwT, hw1, hwx⟩ ↦ ⟨hw0, fun s hs ↦ hwT s (hsub hs), hw1, hwx⟩
  have hK_empty : ∀ u : ↥S → ℝ, u ∈ K ∅ → ∃ a ∈ A, u ∈ K {a} := by
    rintro u ⟨w, ⟨hw0, -, hw1, hwx⟩, rfl⟩
    obtain ⟨⟨a_star, ha_star⟩, -, hmin⟩ :=
      A.attach.exists_min_image (fun a ↦ w ⟨a.1, hAS a.2⟩)
        (Finset.attach_nonempty_iff.mpr ⟨a₀, ha₀⟩)
    let t_min : ℝ := w ⟨a_star, hAS ha_star⟩
    have ht_nonneg : 0 ≤ t_min := hw0 ⟨a_star, hAS ha_star⟩
    let w' : ↥S → ℝ := w - t_min • d
    refine ⟨a_star, ha_star, w', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s
      change 0 ≤ w s - t_min * d s
      by_cases hsA : s.1 ∈ A
      · have hs_eq : (⟨s.1, hAS hsA⟩ : ↥S) = s := Subtype.ext rfl
        have hd_s : d s = 1 := hs_eq ▸ hd_A s.1 hsA
        have hle : t_min ≤ w s := hs_eq ▸ hmin ⟨s.1, hsA⟩ (Finset.mem_attach _ _)
        rw [hd_s, mul_one]
        exact sub_nonneg.mpr hle
      · have hd_le : d s ≤ 0 := hd_notA_nonpos s hsA
        have hmul_le : t_min * d s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hd_le
        linarith [hw0 s]
    · intro s hs_mem
      have hs_eq : s = ⟨a_star, hAS ha_star⟩ :=
        Subtype.ext (Finset.mem_singleton.mp hs_mem)
      subst hs_eq
      change t_min - t_min * d ⟨a_star, hAS ha_star⟩ = 0
      rw [hd_A a_star ha_star, mul_one, sub_self]
    · simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hd_sum, mul_zero, sub_zero, hw1]
    · simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
        Finset.sum_sub_distrib, ← Finset.smul_sum, hd_psum, smul_zero, sub_zero, hwx]
    · rw [map_sub, map_smul, hπ_d_self, smul_zero, sub_zero]
  have hK_inter : ∀ {T : Finset α}, T ⊆ A → T.Nonempty → ∀ u : ↥S → ℝ,
      (∀ a ∈ T, u ∈ K {a}) → u ∈ K T := by
    intro T hTA ⟨a₁, ha₁⟩ u hall
    rcases hall a₁ ha₁ with ⟨w₁, ⟨hw₁0, hw₁a₁, hw₁1, hw₁x⟩, rfl⟩
    refine ⟨w₁, ⟨hw₁0, ?_, hw₁1, hw₁x⟩, rfl⟩
    intro s hsT
    rcases hall s.1 hsT with ⟨w₂, ⟨hw₂0, hw₂s, -, -⟩, hπeq⟩
    have hdiff : ∀ r : ↥S, w₁ r - w₂ r = (w₁ s₀ - w₂ s₀) * d r := by
      intro r
      have hr := congrFun hπeq r
      simp only [π_d, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hr
      linarith
    let r₁ : ↥S := ⟨a₁, hAS (hTA ha₁)⟩
    have hr₁_eq : w₁ r₁ - w₂ r₁ = (w₁ s₀ - w₂ s₀) * d r₁ := hdiff r₁
    have hs_eq_diff : w₁ s - w₂ s = (w₁ s₀ - w₂ s₀) * d s := hdiff s
    have hdr₁ : d r₁ = 1 := hd_A a₁ (hTA ha₁)
    have hds : d s = 1 := by
      have hseq : (⟨s.1, hAS (hTA hsT)⟩ : ↥S) = s := Subtype.ext rfl
      exact hseq ▸ hd_A s.1 (hTA hsT)
    rw [hdr₁, mul_one] at hr₁_eq
    rw [hds, mul_one] at hs_eq_diff
    have hw₁_r₁ : w₁ r₁ = 0 := hw₁a₁ r₁ (Finset.mem_singleton_self a₁)
    have hw₂_s : w₂ s = 0 := hw₂s s (Finset.mem_singleton_self s.1)
    have hnonneg₁ : 0 ≤ w₁ s := hw₁0 s
    have hnonneg₂ : 0 ≤ w₂ r₁ := hw₂0 r₁
    linarith
  have hpt : ∀ u : ↥S → ℝ,
      (∑ T : ↥A.powerset, if u ∈ K T.1 then (-1 : ℤ) ^ T.1.card else 0) = 0 := by
    intro u
    rw [A.powerset.sum_coe_sort fun T ↦ if u ∈ K T then (-1 : ℤ) ^ T.card else 0]
    by_cases hu0 : u ∈ K ∅
    · let M : Finset α := A.filter fun a ↦ u ∈ K {a}
      have hMA : M ⊆ A := Finset.filter_subset _ A
      rcases hK_empty u hu0 with ⟨a_star, ha_star, hu_star⟩
      have hMne : M.Nonempty := ⟨a_star, Finset.mem_filter.mpr ⟨ha_star, hu_star⟩⟩
      have hmem_iff : ∀ T ∈ A.powerset, u ∈ K T ↔ T ∈ M.powerset := by
        intro T hTA_pow
        have hTA : T ⊆ A := Finset.mem_powerset.mp hTA_pow
        rw [Finset.mem_powerset]
        rcases T.eq_empty_or_nonempty with rfl | hTne
        · simp [hu0]
        · refine ⟨fun huT a haT ↦ Finset.mem_filter.mpr ⟨hTA haT,
            hK_anti (Finset.singleton_subset_iff.mpr haT) huT⟩,
            fun hTM ↦ hK_inter hTA hTne u fun a haT ↦ (Finset.mem_filter.mp (hTM haT)).2⟩
      have hcongr : (∑ T ∈ A.powerset, if u ∈ K T then (-1 : ℤ) ^ T.card else 0) =
          ∑ T ∈ M.powerset, (-1 : ℤ) ^ T.card := by
        rw [← Finset.sum_subset (Finset.powerset_mono.mpr hMA)
          (fun T hTA hTM ↦ ite_eq_right fun huT ↦ hTM ((hmem_iff T hTA).mp huT))]
        exact Finset.sum_congr rfl fun T hTM ↦
          ite_eq_left ((hmem_iff T (Finset.powerset_mono.mpr hMA hTM)).mpr hTM)
      rw [hcongr]
      simpa [Finset.prod_const, zero_pow (Finset.card_ne_zero.mpr hMne)] using
        (Finset.prod_one_add (f := fun _ ↦ (-1 : ℤ)) M).symm
    · refine Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun huT ↦
        hu0 (hK_anti (Finset.empty_subset T) huT)
  have heuler := sum_ite_mem_eq_zero_imp_nonempty_int
    (fun T : ↥A.powerset ↦ (-1 : ℤ) ^ T.1.card)
    (fun T : ↥A.powerset ↦ K T.1)
    (fun T ↦ (hF_comp T.1).image hπ_cont)
    (fun T ↦ (hF_conv T.1).linear_image π_d)
    hpt
  rw [A.powerset.sum_coe_sort fun T ↦
    if (K T).Nonempty then (-1 : ℤ) ^ T.card else 0] at heuler
  refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans heuler
  by_cases hmem : x ∈ convexHull ℝ (p '' ((S \ T : Finset α) : Set α))
  · have hne : (K T).Nonempty := by
      dsimp only [K, F]
      rw [Set.image_nonempty]
      exact (barycentricFiber_nonempty_iff_mem_convexHull p T x).mpr hmem
    rw [ite_eq_left hmem, ite_eq_left hne, mul_one]
  · have hne : ¬ (K T).Nonempty := by
      dsimp only [K, F]
      rw [Set.image_nonempty]
      exact fun h ↦ hmem ((barycentricFiber_nonempty_iff_mem_convexHull p T x).mp h)
    rw [ite_eq_right hmem, ite_eq_right hne, mul_zero]

/-- **Balanced-circuit Ehrhart inclusion-exclusion**: for a finite coordinate type $\kappa$ and
disjoint nonempty finite subsets $A, B \subseteq S$ with $|A| = |B|$ and
$\sum_{a \in A} p(a) = \sum_{b \in B} p(b)$ in $\mathbb{R}^\kappa$, every integer dilation factor
$q \ge 1$ satisfies
$$\sum_{T \subseteq A} (-1)^{|T|} \mathrm{ehr}_{\mathrm{conv}(p(S \setminus T))}(q) = 0.$$ -/
theorem sum_pow_neg_one_ehrCount_convexHull_sdiff {α κ : Type*} [DecidableEq α] [Finite κ]
    {S A B : Finset α} (p : α → (κ → ℝ))
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hcard : A.card = B.card)
    (hsum : ∑ a ∈ A, p a = ∑ b ∈ B, p b) {q : ℕ} (hq : 1 ≤ q) :
    (∑ T ∈ A.powerset,
      (-1 : ℤ) ^ T.card *
        (ehrCount (convexHull ℝ (p '' ((S \ T : Finset α) : Set α))) q : ℤ)) = 0 := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let P₀ : Set (κ → ℝ) := convexHull ℝ (p '' (S : Set α))
  let R : ℝ := ∑ u ∈ S, ∑ k : κ, |p u k|
  let Box : Set (κ → ℝ) := Set.pi Set.univ fun _ : κ ↦ Set.Icc (-R) R
  have hbox_conv : Convex ℝ Box := convex_pi fun _ _ ↦ convex_Icc (-R) R
  have hsub_box : p '' (S : Set α) ⊆ Box := by
    rintro _ ⟨u, hu, rfl⟩ k _
    have huS : u ∈ S := Finset.mem_coe.mp hu
    have hle1 : |p u k| ≤ ∑ j : κ, |p u j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (p u j)) (Finset.mem_univ k)
    have hle2 : (∑ j : κ, |p u j|) ≤ R :=
      Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (p v j)) huS
    exact abs_le.mp (hle1.trans hle2)
  have hP₀_bdd : Bornology.IsBounded P₀ :=
    (isCompact_univ_pi fun _ : κ ↦ isCompact_Icc (a := -R) (b := R)).isBounded.subset
      (convexHull_min hsub_box hbox_conv)
  have hLfin : (latticeSet P₀ q).Finite := finite_latticeSet_of_isBounded hP₀_bdd q
  let L : Finset (κ → ℤ) := hLfin.toFinset
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hmem_lat : ∀ (P : Set (κ → ℝ)) (z : κ → ℤ),
      z ∈ latticeSet P q ↔ (fun k ↦ (z k : ℝ) / (q : ℝ)) ∈ P := by
    intro P z
    rw [mem_latticeSet, Set.mem_smul_set]
    refine ⟨fun ⟨y, hy, hqy⟩ ↦ ?_, fun hz ↦ ⟨fun k ↦ (z k : ℝ) / (q : ℝ), hz, ?_⟩⟩
    · have hy_eq : (fun k ↦ (z k : ℝ) / (q : ℝ)) = y := by
        ext k
        have hk : (q : ℝ) * y k = (z k : ℝ) := congrFun hqy k
        rw [← hk, mul_div_cancel_left₀ _ hq_ne]
      exact hy_eq ▸ hy
    · ext k
      exact mul_div_cancel₀ _ hq_ne
  have hehr_eq : ∀ T : Finset α,
      (ehrCount (convexHull ℝ (p '' ((S \ T : Finset α) : Set α))) q : ℤ) =
        ∑ z ∈ L, if (fun k ↦ (z k : ℝ) / (q : ℝ)) ∈
          convexHull ℝ (p '' ((S \ T : Finset α) : Set α)) then (1 : ℤ) else 0 := by
    intro T
    let PT : Set (κ → ℝ) := convexHull ℝ (p '' ((S \ T : Finset α) : Set α))
    have hPT_sub : PT ⊆ P₀ :=
      convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.sdiff_subset))
    have hlat_sub : latticeSet PT q ⊆ latticeSet P₀ q := fun z hz ↦ by
      rw [mem_latticeSet] at hz ⊢
      exact Set.smul_set_mono hPT_sub hz
    have hTfin : (latticeSet PT q).Finite := hLfin.subset hlat_sub
    have hfin_sub : hTfin.toFinset ⊆ L := fun z hz ↦
      hLfin.mem_toFinset.mpr (hlat_sub (hTfin.mem_toFinset.mp hz))
    rw [ehrCount_def, Set.ncard_eq_toFinset_card _ hTfin, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    have hsum_L : (∑ _z ∈ hTfin.toFinset, (1 : ℤ)) =
        ∑ z ∈ L, if z ∈ latticeSet PT q then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext z
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun hz ↦ ⟨hfin_sub (hTfin.mem_toFinset.mpr hz), hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
    rw [hsum_L]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hmem_lat PT z]
  have hrewrite : (∑ T ∈ A.powerset,
      (-1 : ℤ) ^ T.card *
        (ehrCount (convexHull ℝ (p '' ((S \ T : Finset α) : Set α))) q : ℤ)) =
      ∑ T ∈ A.powerset, ∑ z ∈ L,
        (-1 : ℤ) ^ T.card *
          (if (fun k ↦ (z k : ℝ) / (q : ℝ)) ∈
            convexHull ℝ (p '' ((S \ T : Finset α) : Set α)) then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun T _ ↦ by rw [hehr_eq T, Finset.mul_sum]
  rw [hrewrite, Finset.sum_comm]
  exact Finset.sum_eq_zero fun z _ ↦
    sum_pow_neg_one_mem_convexHull_sdiff p hAS hBS hAB hAne hcard hsum
      (fun k ↦ (z k : ℝ) / (q : ℝ))

end BalancedCircuit

end LatticePolytope
