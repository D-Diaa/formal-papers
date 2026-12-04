module

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Rough Sieve Sets, Real-Cutoff Density Calculus, and Small-Abundancy Lower Density

Develops real-cutoff bridges and set-operation/dilation laws for upper and lower asymptotic natural
density, periodic sieve counting on the `y`-rough set `Nat.roughSet y` with density
`Nat.roughDensity y`, and first-moment Markov estimates on `Nat.tailPrimePredSum` yielding positive
lower asymptotic density for `y₀`-rough (and coprime-to-`6`) integers with `I(m) < 1 + ε`.

## Main declarations

* Real-cutoff bridges & density calculus: `PaperLib.Dynamics.limsup_prefixCardIcc_floor_div`,
  `PaperLib.ProbabilityTheory.liminf_prefixCardIcc_floor_div`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_floor_div`,
  `PaperLib.Dynamics.upperNaturalDensity_union_le`,
  `PaperLib.ProbabilityTheory.lowerAsymptoticDensity_sdiff_ge`,
  `PaperLib.Dynamics.upperNaturalDensity_add_lowerAsymptoticDensity_le`,
  `PaperLib.ProbabilityTheory.lowerAsymptoticDensity_image_mul`,
  `PaperLib.Dynamics.upperNaturalDensity_image_mul`,
  `PaperLib.ProbabilityTheory.HasAsymptoticDensity.image_mul`.
* Primorials, rough sets & periodic counting: `PaperLib.Nat.prod_nth_prime_range_primeCounting`,
  `PaperLib.Nat.roughSet`, `PaperLib.Nat.roughDensity`,
  `PaperLib.Nat.abs_card_coprime_primorial_Icc_sub_le`,
  `PaperLib.Nat.hasAsymptoticDensity_roughSet`, `PaperLib.Nat.card_roughSet_dvd_Icc`,
  `PaperLib.Nat.abs_card_roughSet_dvd_Icc_sub_le`.
* Tail prime reciprocal sum & Markov small-abundancy lower density: `PaperLib.Nat.tailPrimePredSum`,
  `PaperLib.Nat.summable_prime_one_div_mul_pred`,
  `PaperLib.Nat.tendsto_tsum_prime_gt_one_div_mul_pred`,
  `PaperLib.Nat.log_abundancyIndex_le_tailPrimePredSum`,
  `PaperLib.Finset.mul_card_filter_ge_le_sum`, `PaperLib.Nat.sum_Icc_roughSet_tailPrimePredSum_eq`,
  `PaperLib.Nat.tendsto_sum_Icc_roughSet_tailPrimePredSum_div`,
  `PaperLib.Nat.exists_pos_lowerAsymptoticDensity_roughSet_abundancy_lt`,
  `PaperLib.Nat.exists_pos_lowerAsymptoticDensity_coprime_six_abundancy_lt`.

## References

* P. Erdős, *On the density of the abundant numbers*, J. London Math. Soc. 9 (1934), 278–282,
  `doi:10.1112/jlms/s1-9.4.278`.
* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90, Cambridge University
  Press, 1988, `doi:10.1017/cbo9780511566004`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

namespace PaperLib

open Filter Set
open scoped Topology

/-! ### Part 1: Real-cutoff asymptotic density bridges and density calculus -/

section RealCutoffHelpers

private lemma prefixCardIcc_floor_div_nonneg (S : Set ℕ) (x : ℝ) :
    0 ≤ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [Nat.floor_of_nonpos hx]
  · exact div_nonneg (Nat.cast_nonneg _) hx.le

private lemma prefixCardIcc_floor_div_le_one (S : Set ℕ) (x : ℝ) :
    (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx; · simp [Nat.floor_of_nonpos hx]
  exact (div_le_one hx).mpr
    ((Nat.cast_le.mpr (Dynamics.prefixCardIcc_le S ⌊x⌋₊)).trans (Nat.floor_le hx.le))

private lemma one_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ⌊x⌋₊ :=
  (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)

private lemma tendsto_natFloor_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n ↦ eventually_atTop.mpr ⟨(n : ℝ), fun _ hx ↦
    (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hx)).mpr hx⟩

private lemma map_natFloor_atTop :
    Filter.map (Nat.floor : ℝ → ℕ) Filter.atTop = Filter.atTop := by
  refine le_antisymm tendsto_natFloor_atTop fun s hs ↦ ?_
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs)
  exact Filter.mem_atTop_sets.mpr ⟨⌈R⌉₊, fun n hn ↦ by
    simpa using hR (n : ℝ) ((Nat.le_ceil R).trans (Nat.cast_le.mpr hn))⟩

private lemma limsup_le_of_unit_tendsto_sub_zero {u v : ℝ → ℝ}
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
    (hdiff : Tendsto (fun x ↦ u x - v x) atTop (𝓝 0)) :
    Filter.limsup u atTop ≤ Filter.limsup v atTop := by
  have heq : v + (fun x ↦ u x - v x) = u := by funext x; simp
  have hle := limsup_add_le (f := atTop)
    (Filter.isBoundedUnder_of ⟨0, hv0⟩) (Filter.isBoundedUnder_of ⟨1, hv1⟩)
    hdiff.isCoboundedUnder_le hdiff.isBoundedUnder_le
  rwa [heq, hdiff.limsup_eq, add_zero] at hle

private lemma limsup_eq_of_unit_tendsto_sub_zero {u v : ℝ → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1)
    (hv0 : ∀ x, 0 ≤ v x) (hv1 : ∀ x, v x ≤ 1)
    (hdiff : Tendsto (fun x ↦ u x - v x) atTop (𝓝 0)) :
    Filter.limsup u atTop = Filter.limsup v atTop :=
  le_antisymm (limsup_le_of_unit_tendsto_sub_zero hv0 hv1 hdiff)
    (limsup_le_of_unit_tendsto_sub_zero hu0 hu1
      (by simpa only [neg_sub, neg_zero] using hdiff.neg))

private lemma prefixCardIcc_add_compl (S : Set ℕ) (N : ℕ) :
    Dynamics.prefixCardIcc S N + Dynamics.prefixCardIcc Sᶜ N = N := by
  have hdisj : Disjoint (S ∩ Set.Icc 1 N) (Sᶜ ∩ Set.Icc 1 N) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hunion : (S ∩ Set.Icc 1 N) ∪ (Sᶜ ∩ Set.Icc 1 N) = Set.Icc 1 N := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, ← Set.ncard_union_eq hdisj
    ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
    ((Set.finite_Icc 1 N).subset Set.inter_subset_right), hunion,
    ← Set.univ_inter (Set.Icc 1 N), ← Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_univ]

private lemma mul_mem_Icc_floor_iff {k m : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ k * m ∧ k * m ≤ ⌊x⌋₊ ↔ 1 ≤ m ∧ m ≤ ⌊x / (k : ℝ)⌋₊ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨fun ⟨h1, hle⟩ ↦ ⟨Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at h1, ?_⟩,
    fun ⟨hm1, hm_hi⟩ ↦ ⟨Nat.mul_pos hk hm1, ?_⟩⟩
  · rw [Nat.le_floor_iff (div_nonneg hx hk_pos.le), le_div_iff₀' hk_pos]
    exact_mod_cast (Nat.le_floor_iff hx).mp hle
  · rw [Nat.le_floor_iff hx]
    exact_mod_cast (le_div_iff₀' hk_pos).mp
      ((Nat.le_floor_iff (div_nonneg hx hk_pos.le)).mp hm_hi)

private lemma prefixCardIcc_image_mul_floor (S : Set ℕ) {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : 0 ≤ x) :
    Dynamics.prefixCardIcc ((fun m ↦ k * m) '' S) ⌊x⌋₊ =
      Dynamics.prefixCardIcc S ⌊x / (k : ℝ)⌋₊ := by
  have hset : ((fun m ↦ k * m) '' S) ∩ Set.Icc 1 ⌊x⌋₊ =
      (fun m ↦ k * m) '' (S ∩ Set.Icc 1 ⌊x / (k : ℝ)⌋₊) := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨⟨m, hmS, h⟩, hI⟩ ↦ ⟨m, ⟨hmS, (mul_mem_Icc_floor_iff hk hx).mp (h ▸ hI)⟩, h⟩,
      fun ⟨m, ⟨hmS, hI⟩, h⟩ ↦ ⟨⟨m, hmS, h⟩, h ▸ (mul_mem_Icc_floor_iff hk hx).mpr hI⟩⟩
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, hset,
    Set.ncard_image_of_injective _ (mul_right_injective₀ hk.ne')]

private lemma eventually_prefixCardIcc_image_mul_floor_div (S : Set ℕ) {k : ℕ} (hk : 0 < k) :
    (fun x : ℝ ↦ (Dynamics.prefixCardIcc ((fun m ↦ k * m) '' S) ⌊x⌋₊ : ℝ) / x) =ᶠ[atTop]
      fun x : ℝ ↦ ((Dynamics.prefixCardIcc S ⌊x / (k : ℝ)⌋₊ : ℝ) / (x / (k : ℝ))) / (k : ℝ) := by
  have hc : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [prefixCardIcc_image_mul_floor S hk (by linarith), div_div, div_mul_cancel₀ _ hc.ne']

private lemma map_div_pos_atTop {c : ℝ} (hc : 0 < c) :
    Filter.map (fun x : ℝ ↦ x / c) Filter.atTop = Filter.atTop := by
  refine le_antisymm (tendsto_id.atTop_div_const hc) fun s hs ↦ ?_
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs)
  refine Filter.mem_atTop_sets.mpr ⟨R / c, fun y hy ↦ ?_⟩
  have hmem : (y * c) / c ∈ s := hR (y * c) ((div_le_iff₀ hc).mp hy)
  rwa [mul_div_cancel_right₀ y hc.ne'] at hmem

private lemma tendsto_one_div_real_atTop :
    Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

end RealCutoffHelpers

namespace Dynamics

/-- Upper-boundedness guard for `Filter.limsup` of `|S ∩ {1, ..., ⌊x⌋₊}| / x`. -/
theorem isBoundedUnder_le_prefixCardIcc_floor_div (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x) :=
  Filter.isBoundedUnder_of ⟨1, prefixCardIcc_floor_div_le_one S⟩

/-- Coboundedness guard for `Filter.limsup` of `|S ∩ {1, ..., ⌊x⌋₊}| / x`. -/
theorem isCoboundedUnder_le_prefixCardIcc_floor_div (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (prefixCardIcc_floor_div_nonneg S)

/-- Real-cutoff `limsup` bridge:
$\limsup_{x \to \infty} |S \cap \{1, \dots, \lfloor x \rfloor_+\}| / x = \overline{d}(S)$. -/
theorem limsup_prefixCardIcc_floor_div (S : Set ℕ) :
    Filter.limsup (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop =
      Dynamics.upperNaturalDensity S := by
  let f : ℝ → ℝ := fun x ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x
  let g : ℝ → ℝ := fun x ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)
  have hdiff : Tendsto (fun x ↦ f x - g x) atTop (𝓝 0) := by
    suffices h : Tendsto (fun x ↦ g x - f x) atTop (𝓝 0) by
      simpa only [neg_sub, neg_zero] using h.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_real_atTop ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (one_le_floor_of_one_le hx)) (Nat.floor_le (by linarith)))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hfl : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (one_le_floor_of_one_le hx)
      have hx_pos : 0 < x := by linarith
      have hrew : g x - f x = g x * ((x - (⌊x⌋₊ : ℝ)) / x) := by
        dsimp only [f, g]; field_simp [hfl.ne', hx_pos.ne']
      have hsub_nn : 0 ≤ (x - (⌊x⌋₊ : ℝ)) / x :=
        div_nonneg (sub_nonneg.mpr (Nat.floor_le hx_pos.le)) hx_pos.le
      have hsub_le : (x - (⌊x⌋₊ : ℝ)) / x ≤ 1 / x :=
        div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hx_pos.le
      rw [hrew]; linarith [mul_le_mul_of_nonneg_right
        (Dynamics.prefixCardIcc_div_le_one S ⌊x⌋₊) hsub_nn]
  rw [limsup_eq_of_unit_tendsto_sub_zero (prefixCardIcc_floor_div_nonneg S)
    (prefixCardIcc_floor_div_le_one S) (fun x ↦ Dynamics.prefixCardIcc_div_nonneg S ⌊x⌋₊)
    (fun x ↦ Dynamics.prefixCardIcc_div_le_one S ⌊x⌋₊) hdiff]
  change Filter.limsSup
    (Filter.map ((fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) ∘ Nat.floor) atTop) = _
  rw [← Filter.map_map, map_natFloor_atTop, Dynamics.upperNaturalDensity_def]; rfl

/-- Finite-union subadditivity of upper natural density:
$\overline{d}(A \cup B) \le \overline{d}(A) + \overline{d}(B)$. -/
theorem upperNaturalDensity_union_le (A B : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∪ B) ≤
      Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B := by
  let u : Set ℕ → ℕ → ℝ := fun S N ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)
  have hle : ∀ N : ℕ, u (A ∪ B) N ≤ (u A + u B) N := fun N ↦ by
    change (Dynamics.prefixCardIcc (A ∪ B) N : ℝ) / (N : ℝ) ≤
      (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) + (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have hnat : Dynamics.prefixCardIcc (A ∪ B) N ≤
        Dynamics.prefixCardIcc A N + Dynamics.prefixCardIcc B N := by
      rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def,
        Set.union_inter_distrib_right]
      exact Set.ncard_union_le _ _
    exact_mod_cast hnat
  rw [Dynamics.upperNaturalDensity_def, Dynamics.upperNaturalDensity_def,
    Dynamics.upperNaturalDensity_def]
  exact (Filter.limsup_le_limsup (Eventually.of_forall hle)
    (Dynamics.isCoboundedUnder_prefixCardIcc_div (A ∪ B))
    (Filter.isBoundedUnder_le_add (Dynamics.isBoundedUnder_prefixCardIcc_div A)
      (Dynamics.isBoundedUnder_prefixCardIcc_div B))).trans
    (limsup_add_le (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg A⟩)
      (Dynamics.isBoundedUnder_prefixCardIcc_div A)
      (Dynamics.isCoboundedUnder_prefixCardIcc_div B)
      (Dynamics.isBoundedUnder_prefixCardIcc_div B))

/-- Disjoint superadditivity mixing upper and lower natural density: if $A$ and $B$ are disjoint
and $A \cup B \subseteq C$, then $\overline{d}(A) + \underline{d}(B) \le \overline{d}(C)$. -/
theorem upperNaturalDensity_add_lowerAsymptoticDensity_le {A B C : Set ℕ}
    (hdisj : Disjoint A B) (hsub : A ∪ B ⊆ C) :
    Dynamics.upperNaturalDensity A + ProbabilityTheory.lowerAsymptoticDensity B ≤
      Dynamics.upperNaturalDensity C := by
  rw [ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity A,
    ProbabilityTheory.lowerAsymptoticDensity_def,
    ProbabilityTheory.upperNaturalDensity_eq_limsup_natInitialDensity C]
  refine (le_limsup_add (ProbabilityTheory.isBoundedUnder_le_natInitialDensity A)
    (ProbabilityTheory.isCoboundedUnder_le_natInitialDensity A)
    (ProbabilityTheory.isBoundedUnder_le_natInitialDensity B)
    (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity B)).trans ?_
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ add_nonneg
      (ProbabilityTheory.natInitialDensity_nonneg A n)
      (ProbabilityTheory.natInitialDensity_nonneg B n))
    (ProbabilityTheory.isBoundedUnder_le_natInitialDensity C)
  change ProbabilityTheory.natInitialDensity A n + ProbabilityTheory.natInitialDensity B n ≤
    ProbabilityTheory.natInitialDensity C n
  rw [← ProbabilityTheory.natInitialDensity_union_disjoint hdisj n]
  exact ProbabilityTheory.natInitialDensity_mono_set hsub n

/-- If $A$ and $B$ are disjoint with $A \cup B \subseteq C$ and $d(C) = d_C$,
then $\overline{d}(A) + \underline{d}(B) \le d_C$. -/
theorem upperNaturalDensity_add_lowerAsymptoticDensity_le_of_hasAsymptoticDensity {A B C : Set ℕ}
    {dC : ℝ} (hdisj : Disjoint A B) (hsub : A ∪ B ⊆ C)
    (hC : ProbabilityTheory.HasAsymptoticDensity C dC) :
    Dynamics.upperNaturalDensity A + ProbabilityTheory.lowerAsymptoticDensity B ≤ dC :=
  hC.upperNaturalDensity_eq ▸ upperNaturalDensity_add_lowerAsymptoticDensity_le hdisj hsub

/-- Multiplicative dilation law for upper natural density: for $k > 0$,
$\overline{d}(k \cdot S) = \overline{d}(S) / k$. -/
theorem upperNaturalDensity_image_mul {S : Set ℕ} {k : ℕ} (hk : 0 < k) :
    Dynamics.upperNaturalDensity ((fun m ↦ k * m) '' S) =
      Dynamics.upperNaturalDensity S / (k : ℝ) := by
  let f : Set ℕ → ℝ → ℝ := fun T x ↦ (Dynamics.prefixCardIcc T ⌊x⌋₊ : ℝ) / x
  have hc : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← limsup_prefixCardIcc_floor_div, ← limsup_prefixCardIcc_floor_div S,
    Filter.limsup_congr (eventually_prefixCardIcc_image_mul_floor_div S hk)]
  have hmap : Filter.limsup (fun x ↦ f S (x / (k : ℝ)) / (k : ℝ)) atTop =
      Filter.limsup (fun x ↦ f S x / (k : ℝ)) atTop := by
    change Filter.limsSup (Filter.map ((fun x ↦ f S x / (k : ℝ)) ∘ (· / (k : ℝ))) atTop) = _
    rw [← Filter.map_map, map_div_pos_atTop hc]; rfl
  rw [hmap]
  exact (Monotone.map_limsSup_of_continuousAt (F := Filter.map (f S) atTop)
    (f := (· / (k : ℝ))) (fun _ _ h ↦ div_le_div_of_nonneg_right h hc.le)
    (continuous_id.div_const (k : ℝ)).continuousAt (isBoundedUnder_le_prefixCardIcc_floor_div S)
    (isCoboundedUnder_le_prefixCardIcc_floor_div S)).symm

end Dynamics

namespace ProbabilityTheory

open _root_.ProbabilityTheory

/-- Lower-boundedness guard for `Filter.liminf` of `|S ∩ {1, ..., ⌊x⌋₊}| / x`. -/
theorem isBoundedUnder_ge_prefixCardIcc_floor_div (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x) :=
  Filter.isBoundedUnder_of ⟨0, prefixCardIcc_floor_div_nonneg S⟩

/-- Coboundedness guard for `Filter.liminf` of `|S ∩ {1, ..., ⌊x⌋₊}| / x`. -/
theorem isCoboundedUnder_ge_prefixCardIcc_floor_div (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (prefixCardIcc_floor_div_le_one S)

/-- Real-cutoff `liminf` bridge:
$\liminf_{x \to \infty} |S \cap \{1, \dots, \lfloor x \rfloor_+\}| / x = \underline{d}(S)$. -/
theorem liminf_prefixCardIcc_floor_div (S : Set ℕ) :
    Filter.liminf (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x) Filter.atTop =
      ProbabilityTheory.lowerAsymptoticDensity S := by
  let f : Set ℕ → ℝ → ℝ := fun T x ↦ (Dynamics.prefixCardIcc T ⌊x⌋₊ : ℝ) / x
  have hev : (fun x ↦ (1 - f S x) - f Sᶜ x) =ᶠ[atTop] fun x ↦ (x - (⌊x⌋₊ : ℝ)) / x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsum : (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) +
        (Dynamics.prefixCardIcc Sᶜ ⌊x⌋₊ : ℝ) = (⌊x⌋₊ : ℝ) := by
      exact_mod_cast prefixCardIcc_add_compl S ⌊x⌋₊
    dsimp only [f]; field_simp [hx_pos.ne']; linarith
  have hdiff : Tendsto (fun x ↦ (1 - f S x) - f Sᶜ x) atTop (𝓝 0) := by
    rw [tendsto_congr' hev]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_real_atTop ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith))) (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) (by linarith)
  have heq := limsup_eq_of_unit_tendsto_sub_zero
    (fun x ↦ sub_nonneg.mpr (prefixCardIcc_floor_div_le_one S x))
    (fun x ↦ sub_le_self 1 (prefixCardIcc_floor_div_nonneg S x))
    (prefixCardIcc_floor_div_nonneg Sᶜ) (prefixCardIcc_floor_div_le_one Sᶜ) hdiff
  rw [limsup_const_sub atTop (f S) 1 (isCoboundedUnder_ge_prefixCardIcc_floor_div S)
    (isBoundedUnder_ge_prefixCardIcc_floor_div S), Dynamics.limsup_prefixCardIcc_floor_div Sᶜ,
    upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity S] at heq
  linarith

/-- Real-cutoff asymptotic density characterization: $S$ has asymptotic density $d$ if and only if
$|S \cap \{1, \dots, \lfloor x \rfloor_+\}| / x \to d$ as $x \to +\infty$. -/
theorem hasAsymptoticDensity_iff_tendsto_prefixCardIcc_floor_div {S : Set ℕ} {d : ℝ} :
    ProbabilityTheory.HasAsymptoticDensity S d ↔
      Filter.Tendsto (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x)
        Filter.atTop (nhds d) := by
  rw [hasAsymptoticDensity_iff_lower_eq_upper, ← liminf_prefixCardIcc_floor_div S,
    ← Dynamics.limsup_prefixCardIcc_floor_div S]
  exact ⟨fun ⟨hl, hu⟩ ↦ tendsto_of_le_liminf_of_limsup_le hl.symm.le hu.le
      (Dynamics.isBoundedUnder_le_prefixCardIcc_floor_div S)
      (isBoundedUnder_ge_prefixCardIcc_floor_div S),
    fun h ↦ ⟨h.liminf_eq, h.limsup_eq⟩⟩

/-- Set-difference lower bound for lower asymptotic density:
$\underline{d}(A) - \overline{d}(B) \le \underline{d}(A \setminus B)$. -/
theorem lowerAsymptoticDensity_sdiff_ge (A B : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity A - Dynamics.upperNaturalDensity B ≤
      ProbabilityTheory.lowerAsymptoticDensity (A \ B) := by
  have hcompl : (A \ B)ᶜ = Aᶜ ∪ B := by ext n; simp [or_iff_not_imp_left]
  have hle : Dynamics.upperNaturalDensity (A \ B)ᶜ ≤
      Dynamics.upperNaturalDensity Aᶜ + Dynamics.upperNaturalDensity B :=
    hcompl ▸ Dynamics.upperNaturalDensity_union_le Aᶜ B
  linarith [upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity (A \ B),
    upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity A]

/-- Multiplicative dilation law for lower asymptotic density: for $k > 0$,
$\underline{d}(k \cdot S) = \underline{d}(S) / k$. -/
theorem lowerAsymptoticDensity_image_mul {S : Set ℕ} {k : ℕ} (hk : 0 < k) :
    ProbabilityTheory.lowerAsymptoticDensity ((fun m ↦ k * m) '' S) =
      ProbabilityTheory.lowerAsymptoticDensity S / (k : ℝ) := by
  let f : Set ℕ → ℝ → ℝ := fun T x ↦ (Dynamics.prefixCardIcc T ⌊x⌋₊ : ℝ) / x
  have hc : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← liminf_prefixCardIcc_floor_div, ← liminf_prefixCardIcc_floor_div S,
    Filter.liminf_congr (eventually_prefixCardIcc_image_mul_floor_div S hk)]
  have hmap : Filter.liminf (fun x ↦ f S (x / (k : ℝ)) / (k : ℝ)) atTop =
      Filter.liminf (fun x ↦ f S x / (k : ℝ)) atTop := by
    change Filter.limsInf (Filter.map ((fun x ↦ f S x / (k : ℝ)) ∘ (· / (k : ℝ))) atTop) = _
    rw [← Filter.map_map, map_div_pos_atTop hc]; rfl
  rw [hmap]
  exact (Monotone.map_limsInf_of_continuousAt (F := Filter.map (f S) atTop)
    (f := (· / (k : ℝ))) (fun _ _ h ↦ div_le_div_of_nonneg_right h hc.le)
    (continuous_id.div_const (k : ℝ)).continuousAt (isCoboundedUnder_ge_prefixCardIcc_floor_div S)
    (isBoundedUnder_ge_prefixCardIcc_floor_div S)).symm

/-- Multiplicative dilation law for `HasAsymptoticDensity`: if $S$ has asymptotic density $d$ and
$k > 0$, then $k \cdot S$ has asymptotic density $d / k$. -/
theorem HasAsymptoticDensity.image_mul {S : Set ℕ} {d : ℝ} {k : ℕ} (hk : 0 < k)
    (hS : ProbabilityTheory.HasAsymptoticDensity S d) :
    ProbabilityTheory.HasAsymptoticDensity ((fun m ↦ k * m) '' S) (d / (k : ℝ)) := by
  rw [hasAsymptoticDensity_iff_lower_eq_upper] at hS ⊢
  exact ⟨by rw [lowerAsymptoticDensity_image_mul hk, hS.1],
    by rw [Dynamics.upperNaturalDensity_image_mul hk, hS.2]⟩

end ProbabilityTheory

/-! ### Part 2: Primorials, rough sets `Nat.roughSet`, and periodic counting -/

namespace Nat

open _root_.Nat

private lemma floor_lt_iff_of_pos {y : ℝ} {p : ℕ} (hp : 0 < p) : ⌊y⌋₊ < p ↔ y < (p : ℝ) := by
  rcases lt_or_ge y 0 with hy | hy
  · simp [Nat.floor_of_nonpos hy.le, hp, hy.trans (Nat.cast_pos.mpr hp)]
  · exact Nat.floor_lt hy

private lemma coprime_primorial_floor_of_prime_gt {y : ℝ} {p : ℕ} (hp : p.Prime)
    (hyp : y < (p : ℝ)) : p.Coprime (primorial ⌊y⌋₊) := by
  rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff, not_le]
  exact (floor_lt_iff_of_pos hp.pos).mpr hyp

private lemma prime_term_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

/-- The product of the first $\pi(n)$ primes enumerated via `Nat.nth Nat.Prime` equals $n\#$. -/
theorem prod_nth_prime_range_primeCounting (n : ℕ) :
    ∏ i ∈ Finset.range n.primeCounting, Nat.nth Nat.Prime i = primorial n := by
  have himg : (Finset.range n.primeCounting).image (Nat.nth Nat.Prime) = Nat.primesLE n := by
    ext p; simp only [Finset.mem_image, Finset.mem_range, Nat.mem_primesLE]
    exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ ⟨Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hi),
        Nat.prime_nth_prime i⟩,
      fun ⟨hpn, hp⟩ ↦ ⟨Nat.count Nat.Prime p, Nat.count_strict_mono hp (Nat.lt_succ_of_le hpn),
        Nat.nth_count hp⟩⟩
  rw [primorial_eq_prod_primesLE, ← himg, Finset.prod_image]
  exact fun _ _ _ _ h ↦ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h

/-- The $y$-rough set of positive integers coprime to the primorial $\lfloor y \rfloor_+\#$. -/
def roughSet (y : ℝ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ m.Coprime (primorial ⌊y⌋₊)}

/-- Decidability of membership in `Nat.roughSet y`. -/
noncomputable instance instDecidableMemRoughSet (y : ℝ) (m : ℕ) : Decidable (m ∈ Nat.roughSet y) :=
  inferInstanceAs (Decidable (1 ≤ m ∧ m.Coprime (primorial ⌊y⌋₊)))

/-- Definitional unfolding of `Nat.roughSet`. -/
theorem roughSet_def (y : ℝ) : Nat.roughSet y = {m : ℕ | 1 ≤ m ∧ m.Coprime (primorial ⌊y⌋₊)} := by
  rfl

/-- Membership characterization for `Nat.roughSet`. -/
@[simp, grind =]
theorem mem_roughSet {y : ℝ} {m : ℕ} :
    m ∈ Nat.roughSet y ↔ 1 ≤ m ∧ m.Coprime (primorial ⌊y⌋₊) := by rfl

/-- When $3 \le y$, every element of `Nat.roughSet y` is coprime to $6$. -/
theorem coprime_six_of_mem_roughSet {y : ℝ} (hy : 3 ≤ y) {m : ℕ} (hm : m ∈ Nat.roughSet y) :
    m.Coprime 6 := by
  have h3 : 3 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hy)
  have h6 : 6 ∣ primorial ⌊y⌋₊ := by
    simpa only [show primorial 3 = 6 by decide] using primorial_dvd_primorial h3
  exact hm.2.coprime_dvd_right h6

/-- Euler product density $\prod_{p \le \lfloor y \rfloor_+} (1 - 1 / p)$ of `Nat.roughSet y`. -/
noncomputable def roughDensity (y : ℝ) : ℝ := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))

/-- Definitional unfolding of `Nat.roughDensity`. -/
theorem roughDensity_def (y : ℝ) :
    Nat.roughDensity y = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) := by rfl

/-- For every $y \in \mathbb{R}$, `Nat.roughDensity y` is strictly positive. -/
theorem roughDensity_pos (y : ℝ) : 0 < Nat.roughDensity y :=
  Finset.prod_pos fun p hp ↦ sub_pos.mpr (by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast two_le_of_mem_primesLE hp
    exact (div_lt_one (by linarith)).mpr (by linarith))

/-- For every $y \in \mathbb{R}$, `Nat.roughDensity y` is at most $1$. -/
theorem roughDensity_le_one (y : ℝ) : Nat.roughDensity y ≤ 1 :=
  Finset.prod_le_one₀ (fun p hp ↦ sub_nonneg.mpr (by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast two_le_of_mem_primesLE hp
    exact (div_le_one (by linarith)).mpr (by linarith)))
    (fun _ _ ↦ sub_le_self 1 (by positivity))

/-- `Nat.roughDensity y` equals $\varphi(P) / P$ for $P = \lfloor y \rfloor_+\#$. -/
theorem roughDensity_eq_totient_div (y : ℝ) :
    Nat.roughDensity y = ((primorial ⌊y⌋₊).totient : ℝ) / (primorial ⌊y⌋₊ : ℝ) := by
  have hP0 : (primorial ⌊y⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primorial_ne_zero ⌊y⌋₊)
  have htot : ((primorial ⌊y⌋₊).totient : ℝ) =
      (primorial ⌊y⌋₊ : ℝ) * ∏ p ∈ (primorial ⌊y⌋₊).primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors _)
  rw [roughDensity_def, ← primeFactors_primorial ⌊y⌋₊, htot, mul_div_cancel_left₀ _ hP0]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [one_div]

private lemma card_filter_coprime_Ico_add (P a : ℕ) :
    ((Finset.Ico a (a + P)).filter (fun u ↦ u.Coprime P)).card = P.totient := by
  rw [Finset.filter_congr fun _ _ ↦ Nat.coprime_comm, Nat.filter_coprime_Ico_eq_totient]

private lemma card_filter_coprime_Ico_mul (P q : ℕ) :
    ((Finset.Ico 1 (1 + P * q)).filter (fun u ↦ u.Coprime P)).card = q * P.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico 1 (1 + P * (q + 1)) =
        Finset.Ico 1 (1 + P * q) ∪ Finset.Ico (1 + P * q) (1 + P * q + P) := by
      rw [mul_add, mul_one, ← add_assoc]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj := Finset.Ico_disjoint_Ico_consecutive 1 (1 + P * q) (1 + P * q + P)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih,
      card_filter_coprime_Ico_add, Nat.succ_mul]

/-- Periodic coprime counting bound: for $X \ge 0$, the count of integers in
$\{1, \dots, \lfloor X \rfloor_+\}$ coprime to $P = \lfloor y \rfloor_+\#$ differs from
`Nat.roughDensity y * X` by at most $P$. -/
theorem abs_card_coprime_primorial_Icc_sub_le (y X : ℝ) (hX : 0 ≤ X) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter fun u ↦ u.Coprime (primorial ⌊y⌋₊)).card : ℝ) -
        Nat.roughDensity y * X| ≤ (primorial ⌊y⌋₊ : ℝ) := by
  set P := primorial ⌊y⌋₊
  have hP_pos : 0 < P := primorial_pos ⌊y⌋₊
  have hPR_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  set N := ⌊X⌋₊; set q := N / P; set r := N % P
  have hdiv : P * q + r = N := Nat.div_add_mod N P
  have hr_lt : r < P := Nat.mod_lt N hP_pos
  have hIcc : Finset.Icc 1 N =
      Finset.Ico 1 (1 + P * q) ∪ Finset.Ico (1 + P * q) (1 + P * q + r) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj := Finset.Ico_disjoint_Ico_consecutive 1 (1 + P * q) (1 + P * q + r)
  set rem := ((Finset.Ico (1 + P * q) (1 + P * q + r)).filter (fun u ↦ u.Coprime P)).card
  have hrem_le : rem ≤ P.totient :=
    (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Ico_subset_Ico_right (by omega)))).trans_eq
      (card_filter_coprime_Ico_add P (1 + P * q))
  have hcard : ((Finset.Icc 1 N).filter (fun u ↦ u.Coprime P)).card = q * P.totient + rem := by
    rw [hIcc, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      card_filter_coprime_Ico_mul]
  have hX_lo : (P : ℝ) * (q : ℝ) ≤ X :=
    (by exact_mod_cast (by omega : P * q ≤ N) : (P : ℝ) * (q : ℝ) ≤ (N : ℝ)).trans
      (Nat.floor_le hX)
  have hX_hi : X ≤ (P : ℝ) * ((q : ℝ) + 1) :=
    (Nat.lt_floor_add_one X).le.trans
      (by exact_mod_cast (by rw [mul_add, mul_one]; omega : N + 1 ≤ P * (q + 1)))
  have hmain_lo : (q : ℝ) * (P.totient : ℝ) ≤ Nat.roughDensity y * X := by
    rw [roughDensity_eq_totient_div]
    calc (q : ℝ) * (P.totient : ℝ)
        = ((P.totient : ℝ) / (P : ℝ)) * ((P : ℝ) * (q : ℝ)) := by field_simp [hPR_pos.ne']
      _ ≤ ((P.totient : ℝ) / (P : ℝ)) * X := mul_le_mul_of_nonneg_left hX_lo (by positivity)
  have hmain_hi : Nat.roughDensity y * X ≤ (q : ℝ) * (P.totient : ℝ) + (P.totient : ℝ) := by
    rw [roughDensity_eq_totient_div]
    calc ((P.totient : ℝ) / (P : ℝ)) * X
        ≤ ((P.totient : ℝ) / (P : ℝ)) * ((P : ℝ) * ((q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hX_hi (by positivity)
      _ = (q : ℝ) * (P.totient : ℝ) + (P.totient : ℝ) := by field_simp [hPR_pos.ne']
  have hC_lo : (q : ℝ) * (P.totient : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun u ↦ u.Coprime P)).card : ℝ) := by
    rw [hcard]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) rem]
  have hC_hi : (((Finset.Icc 1 N).filter (fun u ↦ u.Coprime P)).card : ℝ) ≤
      (q : ℝ) * (P.totient : ℝ) + (P.totient : ℝ) := by
    rw [hcard]; push_cast; linarith [show (rem : ℝ) ≤ (P.totient : ℝ) by exact_mod_cast hrem_le]
  have htot_le : (P.totient : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The $y$-rough set `Nat.roughSet y` has asymptotic natural density `Nat.roughDensity y`. -/
theorem hasAsymptoticDensity_roughSet (y : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity (Nat.roughSet y) (Nat.roughDensity y) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_floor_div]
  have herr : Tendsto (fun x : ℝ ↦ (primorial ⌊y⌋₊ : ℝ) / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (primorial ⌊y⌋₊ : ℝ))).mul tendsto_inv_atTop_zero
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), herr.eventually (gt_mem_nhds hε)] with x hx hlt
  have hx_pos : 0 < x := by linarith
  have hcard : Dynamics.prefixCardIcc (Nat.roughSet y) ⌊x⌋₊ =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun u ↦ u.Coprime (primorial ⌊y⌋₊)).card := by
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun u hu ↦ by simp [(Finset.mem_Icc.mp hu).1])
  rw [Real.dist_eq, hcard]
  have hrew : (((Finset.Icc 1 ⌊x⌋₊).filter fun u ↦ u.Coprime (primorial ⌊y⌋₊)).card : ℝ) /
      x - Nat.roughDensity y =
      ((((Finset.Icc 1 ⌊x⌋₊).filter fun u ↦ u.Coprime (primorial ⌊y⌋₊)).card : ℝ) -
        Nat.roughDensity y * x) / x := by field_simp [hx_pos.ne']
  rw [hrew, abs_div, abs_of_pos hx_pos]
  exact (div_le_div_of_nonneg_right (abs_card_coprime_primorial_Icc_sub_le y x hx_pos.le)
    hx_pos.le).trans_lt hlt

/-- Exact rescaling identity for $p$-divisible elements of `Nat.roughSet y` in
$\{1, \dots, \lfloor x \rfloor_+\}$ when $p > y$ is prime. -/
theorem card_roughSet_dvd_Icc (y x : ℝ) {p : ℕ} (hp : p.Prime) (hyp : y < (p : ℝ)) :
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card =
      ((Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).filter fun u ↦ u.Coprime (primorial ⌊y⌋₊)).card := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rcases lt_or_ge x 0 with hx | hx
  · rw [Nat.floor_of_nonpos hx.le, Nat.floor_of_nonpos (div_neg_of_neg_of_pos hx hp_pos).le]; simp
  · have hcop_p : p.Coprime (primorial ⌊y⌋₊) := coprime_primorial_floor_of_prime_gt hp hyp
    symm
    refine Finset.card_nbij (fun u ↦ p * u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦
      mul_right_injective₀ hp.ne_zero h) (fun m hm ↦ ?_)
    · rcases Finset.mem_filter.mp hu with ⟨hu_Icc, hu_cop⟩
      have hpu := (mul_mem_Icc_floor_iff hp.pos hx).mpr (Finset.mem_Icc.mp hu_Icc)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hpu,
        ⟨hpu.1, hcop_p.mul_left hu_cop⟩, dvd_mul_right p u⟩
    · rcases Finset.mem_filter.mp hm with ⟨hm_Icc, ⟨_, hm_cop⟩, ⟨u, rfl⟩⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ((mul_mem_Icc_floor_iff hp.pos hx).mp (Finset.mem_Icc.mp hm_Icc)),
        (Nat.coprime_mul_iff_left.mp hm_cop).2⟩, rfl⟩

/-- Periodic counting error bound for $p$-divisible elements of `Nat.roughSet y` in
$\{1, \dots, \lfloor x \rfloor_+\}$ when $x \ge 0$ and $p > y$ is prime. -/
theorem abs_card_roughSet_dvd_Icc_sub_le (y x : ℝ) (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime)
    (hyp : y < (p : ℝ)) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card : ℝ) -
        Nat.roughDensity y * (x / (p : ℝ))| ≤ (primorial ⌊y⌋₊ : ℝ) := by
  rw [card_roughSet_dvd_Icc y x hp hyp]
  exact abs_card_coprime_primorial_Icc_sub_le y (x / (p : ℝ)) (div_nonneg hx (Nat.cast_nonneg p))

end Nat

/-! ### Part 3: Tail prime reciprocal sum and Markov small-abundancy lower density -/

/-- Finite Markov inequality: for any nonnegative real function $F$ on a finite set $E$ and
threshold $\eta > 0$, $\eta \cdot |\{u \in E \mid \eta \le F(u)\}| \le \sum_{u \in E} F(u)$. -/
theorem Finset.mul_card_filter_ge_le_sum {α : Type*} (E : Finset α) (F : α → ℝ)
    (hF : ∀ u ∈ E, 0 ≤ F u) {η : ℝ} (hη : 0 < η) :
    η * ((E.filter fun u ↦ η ≤ F u).card : ℝ) ≤ ∑ u ∈ E, F u := by
  rw [mul_comm, ← le_div_iff₀ hη, div_eq_mul_inv, Finset.sum_mul]
  calc ((E.filter fun u ↦ η ≤ F u).card : ℝ)
      = ∑ _u ∈ E.filter (fun u ↦ η ≤ F u), (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ E.filter (fun u ↦ η ≤ F u), F u * η⁻¹ := Finset.sum_le_sum fun u hu ↦ by
        rw [← div_eq_mul_inv]; exact (one_le_div hη).mpr (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u ∈ E, F u * η⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ E)
        fun u hu _ ↦ mul_nonneg (hF u hu) (inv_nonneg.mpr hη.le)

namespace Nat

open _root_.Nat

/-- The tail prime reciprocal sum $G_y(n) = \sum_{p \mid n,\, p > y} 1 / (p - 1)$. -/
noncomputable def tailPrimePredSum (y : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)), (1 : ℝ) / ((p : ℝ) - 1)

/-- Definitional unfolding of `Nat.tailPrimePredSum`. -/
theorem tailPrimePredSum_def (y : ℝ) (n : ℕ) :
    Nat.tailPrimePredSum y n =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)), (1 : ℝ) / ((p : ℝ) - 1) := by rfl

/-- `Nat.tailPrimePredSum y 0 = 0` for every $y \in \mathbb{R}$. -/
@[simp, grind =]
theorem tailPrimePredSum_zero (y : ℝ) : Nat.tailPrimePredSum y 0 = 0 := by simp [tailPrimePredSum]

/-- `Nat.tailPrimePredSum y 1 = 0` for every $y \in \mathbb{R}$. -/
@[simp, grind =]
theorem tailPrimePredSum_one (y : ℝ) : Nat.tailPrimePredSum y 1 = 0 := by simp [tailPrimePredSum]

/-- `Nat.tailPrimePredSum y n` is nonnegative for all $y \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tailPrimePredSum_nonneg (y : ℝ) (n : ℕ) : 0 ≤ Nat.tailPrimePredSum y n :=
  Finset.sum_nonneg fun p hp ↦ div_nonneg zero_le_one (by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).two_le
    linarith)

/-- On `Nat.roughSet y`, every prime factor strictly exceeds $y$, so `Nat.tailPrimePredSum y m`
coincides with the full sum $\sum_{p \mid m} 1 / (p - 1)$. -/
theorem tailPrimePredSum_eq_sum_primeFactors_of_mem_roughSet {y : ℝ} {m : ℕ}
    (hm : m ∈ Nat.roughSet y) :
    Nat.tailPrimePredSum y m = ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
  rw [tailPrimePredSum_def]
  refine Finset.sum_congr (Finset.filter_eq_self.mpr fun p hp ↦ ?_) fun _ _ ↦ rfl
  have hpr : p.Prime := prime_of_mem_primeFactors hp
  rw [← floor_lt_iff_of_pos hpr.pos]
  by_contra! hle
  exact hpr.not_dvd_one
    (hm.2 ▸ Nat.dvd_gcd (dvd_of_mem_primeFactors hp) (hpr.dvd_primorial_iff.mpr hle))

/-- Convergence of the series $\sum_{p \text{ prime}} \frac{1}{p(p - 1)}$. -/
theorem summable_prime_one_div_mul_pred :
    Summable (fun p : ℕ ↦ if p.Prime then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
  let g : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else (1 : ℝ) / ((k : ℝ) - 1)
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    dsimp only [g]; split_ifs with hk; · exact zero_le_one
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    exact div_nonneg zero_le_one (by linarith)
  have hstep_nn : ∀ k : ℕ, 0 ≤ g k - g (k + 1) := fun k ↦ by
    rcases k with _ | _ | m; · norm_num [g]
    · norm_num [g]
    · dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (g k - g (k + 1)) ≤ 1 := fun N ↦ by
    rw [Finset.sum_range_sub' g N]
    linarith [show g 0 = 1 by simp [g], hg_nn N]
  refine (summable_of_sum_range_le hstep_nn hsum_le).of_nonneg_of_le
    (fun p ↦ by split_ifs with hp <;> [exact prime_term_nonneg hp; exact le_rfl]) (fun p ↦ ?_)
  split_ifs with hp
  · have hp_ge : 2 ≤ p := hp.two_le
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    refine le_of_eq ?_
    dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
  · exact hstep_nn p

/-- Convergence of the tail series $\sum_{p > y} \frac{1}{p(p - 1)}$ for all $y \in \mathbb{R}$. -/
theorem summable_prime_gt_one_div_mul_pred (y : ℝ) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      else 0) :=
  summable_prime_one_div_mul_pred.of_nonneg_of_le
    (fun p ↦ by split_ifs with h <;> [exact prime_term_nonneg h.1; exact le_rfl])
    (fun p ↦ by
      by_cases hp : p.Prime
      · by_cases hyp : y < (p : ℝ)
        · simp [hp, hyp]
        · simp only [hp, hyp, and_false, ↓reduceIte]; exact prime_term_nonneg hp
      · simp [hp])

/-- As $y \to +\infty$, the tail series $\sum_{p > y} \frac{1}{p(p - 1)}$ tends to $0$. -/
theorem tendsto_tsum_prime_gt_one_div_mul_pred :
    Filter.Tendsto
      (fun y : ℝ ↦ ∑' p : ℕ,
        if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0)
      Filter.atTop (nhds 0) := by
  let a : ℕ → ℝ := fun p ↦ if p.Prime then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have ha_nn : ∀ p : ℕ, 0 ≤ a p := fun p ↦ by
    dsimp only [a]; split_ifs with hp <;> [exact prime_term_nonneg hp; exact le_rfl]
  have ha_sum : Summable a := summable_prime_one_div_mul_pred
  have hpart : Tendsto (fun y : ℝ ↦ (∑' p, a p) - ∑ p ∈ Finset.range (⌊y⌋₊ + 1), a p)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' p, a p)).sub (ha_sum.hasSum.tendsto_sum_nat.comp
      (((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).comp tendsto_natFloor_atTop))
    rwa [sub_self] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpart
    (Eventually.of_forall fun _ ↦ tsum_nonneg fun p ↦ by
      split_ifs with h <;> [exact prime_term_nonneg h.1; exact le_rfl]) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y _
  let N := ⌊y⌋₊ + 1
  let head : ℕ → ℝ := fun p ↦ if p < N then a p else 0
  let tail : ℕ → ℝ := fun p ↦ if N ≤ p then a p else 0
  have hhead_sum : Summable head := summable_of_ne_finset_zero (s := Finset.range N) fun p hp ↦ by
    simp [head, Finset.mem_range.not.mp hp]
  have htail_sum : Summable tail :=
    ha_sum.of_nonneg_of_le (fun p ↦ by dsimp [tail]; split_ifs <;> [exact ha_nn p; exact le_rfl])
      (fun p ↦ by dsimp [tail]; split_ifs <;> [exact le_rfl; exact ha_nn p])
  have hsplit_a : (∑' p, a p) = (∑ p ∈ Finset.range N, a p) + ∑' p, tail p := by
    have hhead_eq : (∑' p, head p) = ∑ p ∈ Finset.range N, a p := by
      rw [tsum_eq_sum (s := Finset.range N) fun p hp ↦ by simp [head, Finset.mem_range.not.mp hp]]
      exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left (Finset.mem_range.mp hp)
    rw [← hhead_eq, ← hhead_sum.tsum_add htail_sum]
    refine tsum_congr fun p ↦ ?_; dsimp only [head, tail]
    by_cases hp : p < N <;> [simp [hp, Nat.not_le.mpr hp]; simp [hp, Nat.le_of_not_lt hp]]
  have hle_tail : (∑' p : ℕ,
      if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) ≤
      ∑' p, tail p :=
    (summable_prime_gt_one_div_mul_pred y).tsum_le_tsum (fun p ↦ by
      split_ifs with h
      · have hpN : N ≤ p := Nat.succ_le_of_lt ((floor_lt_iff_of_pos h.1.pos).mpr h.2)
        dsimp only [tail, a]; rw [ite_eq_left hpN, ite_eq_left h.1]
      · dsimp only [tail]; split_ifs <;> [exact ha_nn p; exact le_rfl]) htail_sum
  linarith

/-- Logarithmic upper bound on `Nat.abundancyIndex`: for nonzero $n \in \mathbb{N}$,
$\log I(n) \le \sum_{p \mid n} 1 / (p - 1)$. -/
theorem log_abundancyIndex_le_sum_primeFactors_inv_pred {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.abundancyIndex : ℝ) ≤ ∑ p ∈ n.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
  have hab_pos : (0 : ℝ) < (n.abundancyIndex : ℝ) := by
    exact_mod_cast abundancyIndex_pos (Nat.pos_of_ne_zero hn)
  have hlog_le := Real.log_le_log hab_pos (abundancyIndex_le_abundancyEulerProd n)
  rw [abundancyEulerProd_def, Real.log_prod fun p hp ↦
    (zero_lt_one.trans (one_lt_prime_div_pred (prime_of_mem_primeFactors hp))).ne'] at hlog_le
  refine hlog_le.trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hpr : p.Prime := prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have h1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans (one_lt_prime_div_pred hpr))
  have hsub : (p : ℝ) / ((p : ℝ) - 1) - 1 = (1 : ℝ) / ((p : ℝ) - 1) := by
    field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
  linarith

/-- For every $m \in \mathrm{roughSet}(y)$, $\log I(m) \le G_y(m)$. -/
theorem log_abundancyIndex_le_tailPrimePredSum {y : ℝ} {m : ℕ} (hm : m ∈ Nat.roughSet y) :
    Real.log (m.abundancyIndex : ℝ) ≤ Nat.tailPrimePredSum y m := by
  rw [tailPrimePredSum_eq_sum_primeFactors_of_mem_roughSet hm]
  exact log_abundancyIndex_le_sum_primeFactors_inv_pred (by have := hm.1; omega)

/-- Double-counting identity summing `Nat.tailPrimePredSum y` over elements of `Nat.roughSet y` in
$\{1, \dots, \lfloor x \rfloor_+\}$. -/
theorem sum_Icc_roughSet_tailPrimePredSum_eq (y x : ℝ) :
    ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Nat.roughSet y), Nat.tailPrimePredSum y m =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ)),
        ((1 : ℝ) / ((p : ℝ) - 1)) *
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card : ℝ) := by
  let Pset := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ))
  have hterm : ∀ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Nat.roughSet y), Nat.tailPrimePredSum y m =
      ∑ p ∈ Pset, if p ∣ m then (1 : ℝ) / ((p : ℝ) - 1) else 0 := fun m hm ↦ by
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmx⟩
    rw [tailPrimePredSum_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; dsimp only [Pset]; simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨hp, hd, _⟩, hyp⟩ ↦ ⟨⟨⟨(Nat.le_of_dvd hm1 hd).trans hmx, hp⟩, hyp⟩, hd⟩,
      fun ⟨⟨⟨_, hp⟩, hyp⟩, hd⟩ ↦ ⟨⟨hp, hd, by omega⟩, hyp⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]

private lemma sum_Icc_one_div_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith

private lemma sum_primesLE_one_div_pred_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (N : ℝ) + 1 := by
  have himg : (Nat.primesLE N).image (fun p : ℕ ↦ p - 1) ⊆ Finset.Icc 1 N := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have := two_le_of_mem_primesLE hp; have := le_of_mem_primesLE hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE N : Set ℕ) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have := two_le_of_mem_primesLE hp₁; have := two_le_of_mem_primesLE hp₂
    dsimp only at heq; omega
  have heq : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ k ∈ (Nat.primesLE N).image (fun p : ℕ ↦ p - 1), (1 : ℝ) / (k : ℝ) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Nat.cast_sub (one_lt_of_mem_primesLE hp).le, Nat.cast_one]
  rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans
    (sum_Icc_one_div_le_log_add_one hN)

private lemma tendsto_log_div_self_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ ↦ (4 : ℝ) / Real.log x) atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    rw [mul_zero] at hmul; exact hmul.congr fun x ↦ (div_eq_mul_inv (4 : ℝ) (Real.log x)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hhalf : Real.log x / 2 ≤ Real.exp (Real.log x / 2) := by
      linarith [Real.add_one_le_exp (Real.log x / 2)]
    have hsq : (Real.log x / 2) * (Real.log x / 2) ≤ x :=
      (mul_le_mul hhalf hhalf (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add, add_halves, Real.exp_log hx_pos])
    rw [div_le_div_iff₀ hx_pos hlog_pos]; linarith

/-- First-moment asymptotic formula: as $x \to +\infty$,
$\frac{1}{x} \sum_{m \le x,\, m \in \mathrm{roughSet}(y)} G_y(m) \to
\mathrm{roughDensity}(y) \sum_{p > y} \frac{1}{p(p - 1)}$. -/
theorem tendsto_sum_Icc_roughSet_tailPrimePredSum_div (y : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦
      (∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Nat.roughSet y), Nat.tailPrimePredSum y m) / x)
      Filter.atTop (nhds (Nat.roughDensity y *
        ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0)) := by
  let a : ℕ → ℝ := fun p ↦
    if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  let Smain : ℝ → ℝ := fun x ↦ Nat.roughDensity y * ∑ p ∈ Finset.range (⌊x⌋₊ + 1), a p
  let F : ℝ → ℝ := fun x ↦
    (∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ Nat.roughSet y), Nat.tailPrimePredSum y m) / x
  have hmain : Tendsto Smain atTop (𝓝 (Nat.roughDensity y * ∑' p, a p)) :=
    ((summable_prime_gt_one_div_mul_pred y).hasSum.tendsto_sum_nat.comp
      (((tendsto_add_atTop_iff_nat 1).mpr tendsto_id).comp tendsto_natFloor_atTop)).const_mul _
  have herr_bound : Tendsto
      (fun x : ℝ ↦ (primorial ⌊y⌋₊ : ℝ) * (Real.log x / x + (1 : ℝ) / x)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := (primorial ⌊y⌋₊ : ℝ))).mul
      (tendsto_log_div_self_atTop.add tendsto_one_div_real_atTop)
  have hdiff : Tendsto (fun x ↦ F x - Smain x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), herr_bound.eventually (gt_mem_nhds hε)]
      with x hx hlt
    have hx_pos : 0 < x := by linarith
    have hfl1 : 1 ≤ ⌊x⌋₊ := one_le_floor_of_one_le hx
    let Pset := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ y < (p : ℝ))
    have hSmain_eq : Smain x =
        ∑ p ∈ Pset, ((1 : ℝ) / ((p : ℝ) - 1)) * (Nat.roughDensity y / (p : ℝ)) := by
      dsimp only [Smain, a]; rw [← Finset.sum_filter, Finset.mul_sum]
      have hflt : (Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ p.Prime ∧ y < (p : ℝ)) = Pset := by
        dsimp only [Pset]; rw [← Finset.filter_filter, ← primesLE_eq_filter_range]
      rw [hflt]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hF_eq : F x =
        ∑ p ∈ Pset, ((1 : ℝ) / ((p : ℝ) - 1)) *
          ((((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card : ℝ) / x) := by
      dsimp only [F, Pset]
      rw [sum_Icc_roughSet_tailPrimePredSum_eq y x, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Real.dist_eq, sub_zero, hF_eq, hSmain_eq, ← Finset.sum_sub_distrib]
    have habs_le : |∑ p ∈ Pset,
          (((1 : ℝ) / ((p : ℝ) - 1)) *
            ((((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card : ℝ) / x) -
          ((1 : ℝ) / ((p : ℝ) - 1)) * (Nat.roughDensity y / (p : ℝ)))| ≤
        ∑ p ∈ Pset, ((1 : ℝ) / ((p : ℝ) - 1)) * ((primorial ⌊y⌋₊ : ℝ) / x) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      rcases Finset.mem_filter.mp hp with ⟨hp_le, hyp⟩
      have hpr : p.Prime := prime_of_mem_primesLE hp_le
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hp1_nn : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      rw [← mul_sub, abs_mul, abs_of_nonneg hp1_nn]
      refine mul_le_mul_of_nonneg_left ?_ hp1_nn
      have hrew : ((((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card : ℝ) /
          x) - Nat.roughDensity y / (p : ℝ) =
          ((((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ m ∈ Nat.roughSet y ∧ p ∣ m)).card : ℝ) -
            Nat.roughDensity y * (x / (p : ℝ))) / x := by field_simp [hx_pos.ne']
      rw [hrew, abs_div, abs_of_pos hx_pos]
      exact div_le_div_of_nonneg_right
        (abs_card_roughSet_dvd_Icc_sub_le y x hx_pos.le hpr hyp) hx_pos.le
    have hsum_le : ∑ p ∈ Pset, ((1 : ℝ) / ((p : ℝ) - 1)) * ((primorial ⌊y⌋₊ : ℝ) / x) ≤
        (primorial ⌊y⌋₊ : ℝ) * (Real.log x / x + (1 : ℝ) / x) := by
      rw [← Finset.sum_mul]
      have hsub_sum : ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log x + 1 := by
        have h1 : ∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) - 1) ≤
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ ↦ by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast two_le_of_mem_primesLE hq
            exact div_nonneg zero_le_one (by linarith)
        linarith [sum_primesLE_one_div_pred_le hfl1,
          Real.log_le_log (Nat.cast_pos.mpr hfl1) (Nat.floor_le hx_pos.le)]
      calc (∑ p ∈ Pset, (1 : ℝ) / ((p : ℝ) - 1)) * ((primorial ⌊y⌋₊ : ℝ) / x)
          ≤ (Real.log x + 1) * ((primorial ⌊y⌋₊ : ℝ) / x) :=
            mul_le_mul_of_nonneg_right hsub_sum (by positivity)
        _ = (primorial ⌊y⌋₊ : ℝ) * (Real.log x / x + (1 : ℝ) / x) := by field_simp [hx_pos.ne']
    exact (habs_le.trans hsum_le).trans_lt hlt
  simpa only [add_sub_cancel, add_zero] using hmain.add hdiff

/-- **Markov Small-Abundancy Lower Density Theorem**: for every roughness threshold
$y_0 \in \mathbb{R}$ and every $\varepsilon > 0$, the set of $y_0$-rough integers $m$ with
$I(m) < 1 + \varepsilon$ has strictly positive lower asymptotic density. -/
theorem exists_pos_lowerAsymptoticDensity_roughSet_abundancy_lt (y₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {m : ℕ | m ∈ Nat.roughSet y₀ ∧ (m.abundancyIndex : ℝ) < 1 + ε} := by
  set η := Real.log (1 + ε)
  have hη : 0 < η := Real.log_pos (by linarith)
  let T : ℝ → ℝ := fun y ↦
    ∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    (tendsto_tsum_prime_gt_one_div_mul_pred.eventually (gt_mem_nhds (half_pos hη)))
  set y := max y₀ Y
  have hy₀ : y₀ ≤ y := le_max_left y₀ Y
  have hTy : T y < η / 2 := hY y (le_max_right y₀ Y)
  let A : Set ℕ := {m : ℕ | m ∈ Nat.roughSet y ∧ η ≤ Nat.tailPrimePredSum y m}
  let u : ℕ → ℝ := fun N ↦
    ((∑ m ∈ (Finset.Icc 1 ⌊(N : ℝ)⌋₊).filter (· ∈ Nat.roughSet y),
      Nat.tailPrimePredSum y m) / (N : ℝ)) / η
  have hu_tendsto : Tendsto u atTop (𝓝 ((Nat.roughDensity y * T y) / η)) :=
    ((tendsto_sum_Icc_roughSet_tailPrimePredSum_div y).comp tendsto_natCast_atTop_atTop).div_const η
  have hA_upper : Dynamics.upperNaturalDensity A ≤ (Nat.roughDensity y * T y) / η := by
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_limsup hu_tendsto.isBoundedUnder_le
      hu_tendsto.limsup_eq.le ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let E := (Finset.Icc 1 N).filter (· ∈ Nat.roughSet y)
    have hcard : Dynamics.prefixCardIcc A N =
        (E.filter fun m ↦ η ≤ Nat.tailPrimePredSum y m).card := by
      classical rw [Dynamics.prefixCardIcc_eq_card_filter, Finset.filter_filter]; rfl
    have hmarkov := hcard ▸ Finset.mul_card_filter_ge_le_sum E (Nat.tailPrimePredSum y)
      (fun m _ ↦ tailPrimePredSum_nonneg y m) hη
    dsimp only [u]; rw [Nat.floor_natCast, div_le_div_iff₀ hN_pos hη]
    calc (Dynamics.prefixCardIcc A N : ℝ) * η = η * (Dynamics.prefixCardIcc A N : ℝ) := mul_comm _ _
      _ ≤ ∑ m ∈ E, Nat.tailPrimePredSum y m := hmarkov
      _ = ((∑ m ∈ E, Nat.tailPrimePredSum y m) / (N : ℝ)) * (N : ℝ) := by field_simp [hN_pos.ne']
  have hA_lt : Dynamics.upperNaturalDensity A < Nat.roughDensity y / 2 :=
    hA_upper.trans_lt (((div_lt_div_iff_of_pos_right hη).mpr
      (mul_lt_mul_of_pos_left hTy (roughDensity_pos y))).trans_eq (by field_simp [hη.ne']))
  have hsub : Nat.roughSet y \ A ⊆
      {m : ℕ | m ∈ Nat.roughSet y₀ ∧ (m.abundancyIndex : ℝ) < 1 + ε} := fun m ⟨hm_r, hm_nA⟩ ↦ by
    have hlt_η : Nat.tailPrimePredSum y m < η := lt_of_not_ge fun hge ↦ hm_nA ⟨hm_r, hge⟩
    refine ⟨⟨hm_r.1, hm_r.2.coprime_dvd_right (primorial_dvd_primorial (Nat.floor_mono hy₀))⟩, ?_⟩
    by_contra! hge
    linarith [Real.log_le_log (by linarith) hge, log_abundancyIndex_le_tailPrimePredSum hm_r]
  have hdiff_ge := ProbabilityTheory.lowerAsymptoticDensity_sdiff_ge (Nat.roughSet y) A
  rw [(hasAsymptoticDensity_roughSet y).lowerAsymptoticDensity_eq] at hdiff_ge
  linarith [ProbabilityTheory.lowerAsymptoticDensity_mono hsub, roughDensity_pos y]

/-- For every $\varepsilon > 0$, the set of positive integers $m$ coprime to $6$ with
$I(m) < 1 + \varepsilon$ has strictly positive lower asymptotic density. -/
theorem exists_pos_lowerAsymptoticDensity_coprime_six_abundancy_lt {ε : ℝ} (hε : 0 < ε) :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧ Nat.Coprime m 6 ∧ (m.abundancyIndex : ℝ) < 1 + ε} :=
  (exists_pos_lowerAsymptoticDensity_roughSet_abundancy_lt 3 hε).trans_le
    (ProbabilityTheory.lowerAsymptoticDensity_mono fun _ ⟨hm, hab⟩ ↦
      ⟨hm.1, coprime_six_of_mem_roughSet le_rfl hm, hab⟩)

/-! ### Concrete witnesses -/

/-- $1$ belongs to `Nat.roughSet y` for every $y \in \mathbb{R}$. -/
theorem one_mem_roughSet (y : ℝ) : 1 ∈ Nat.roughSet y := ⟨le_rfl, Nat.coprime_one_left _⟩

/-- $6$ does not belong to `Nat.roughSet 3`. -/
theorem not_six_mem_roughSet_three : 6 ∉ Nat.roughSet 3 := fun h ↦
  absurd (coprime_six_of_mem_roughSet le_rfl h) (by decide)

/-- Concrete evaluation witness: `Nat.tailPrimePredSum 3 5 = 1 / 4`. -/
theorem tailPrimePredSum_three_five : Nat.tailPrimePredSum 3 5 = 1 / 4 := by
  rw [tailPrimePredSum_def, Nat.prime_five.primeFactors, Finset.filter_eq_self.mpr
    (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; norm_num), Finset.sum_singleton]
  norm_num

end Nat

end PaperLib
