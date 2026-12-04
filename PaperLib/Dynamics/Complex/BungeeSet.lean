module

public import PaperLib.Dynamics.Complex.ClassK
public import PaperLib.Dynamics.Complex.GreenFunction

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Bungee Sets, Planar-to-Spherical Bridge, and Fatou Component Dichotomy

This module develops the planar dynamical partition of $\mathbb{C}$ into the filled Julia set
$K(f)$, the escaping set $I(f)$, and the bungee set $BU(f) := K(f)^c \cap I(f)^c$ for self-maps
$f : \mathbb{C} \to \mathbb{C}$, establishes complete invariance, continuous iterate invariance,
and affine conjugacy invariance, evaluates $BU$ on constant maps, all complex polynomials, and
the rational witness $z \mapsto (z^2)^{-1}$, bridges planar Fatou/Julia sets to spherical
Fatou/Julia sets on `OnePoint ℂ` via `TauCeti.hurwitz`, proves the Osborne--Sixsmith Fatou
component dichotomy for bungee sets, and establishes the compact Fatou orbit-closure lemma for
commuting entire maps.

## Main declarations

- `Dynamics.filledJuliaSet`, `Dynamics.escapingSet`, `Dynamics.bungeeSet`: the bounded-orbit,
  escaping, and bungee loci of $f : \mathbb{C} \to \mathbb{C}$, with `_def`, `_iff`,
  subsequential characterizations, pairwise disjointness, and planar partition.
- `Dynamics.preimage_filledJuliaSet_eq`, `Dynamics.preimage_escapingSet_eq`,
  `Dynamics.preimage_bungeeSet_eq`, `Dynamics.filledJuliaSet_iterate_of_continuous`,
  `Dynamics.escapingSet_iterate_of_continuous`, `Dynamics.bungeeSet_iterate_of_continuous`,
  `Dynamics.filledJuliaSet_affine_conj`, `Dynamics.escapingSet_affine_conj`,
  `Dynamics.bungeeSet_affine_conj`: complete invariance, iterate invariance, and affine conjugacy.
- `Dynamics.filledJuliaSet_const`, `Dynamics.escapingSet_const`, `Dynamics.bungeeSet_const`,
  `Dynamics.filledJuliaSet_polynomial_eval`, `Dynamics.bungeeSet_polynomial_eval`,
  `Dynamics.escapingSet_polynomial_eval`, `Dynamics.filledJuliaSet_pow`,
  `Dynamics.escapingSet_pow`, `Dynamics.bungeeSet_pow`, `Dynamics.bungeeSet_inv_sq`,
  `Dynamics.one_half_mem_bungeeSet_inv_sq`: base-case calculations (constants, complex polynomials,
  monomials $z \mapsto z^d$) and nontrivial bungee witness.
- `Dynamics.onePointSome_preimage_sphereFatouSet_eq`,
  `Dynamics.onePointSome_preimage_sphereJuliaSet_eq`: equivalence between planar Fatou/Julia sets
  and spherical Fatou/Julia sets relative to $\{\infty\}$.
- `Dynamics.IsOscillatoryWanderingDomain`, `Dynamics.subset_bungeeSet_of_inter_bungeeSet_nonempty`,
  `Dynamics.isOscillatoryWanderingDomain_of_inter_bungeeSet_nonempty`,
  `Dynamics.bungeeSet_subset_juliaSet_of_no_oscillatoryWanderingDomain`: oscillatory wandering
  domains and the Osborne--Sixsmith Fatou-component dichotomy.
- `Dynamics.exists_nhds_uniform_norm_iterate_le_of_mem_fatouSet_inter_filledJuliaSet`,
  `Dynamics.filledJuliaSet_inter_subset_comp_of_closure_subset_fatouSet`: uniform local orbit
  boundedness on $\mathcal{F}(f) \cap K(f)$ and compact orbit-closure preservation for commuting
  maps.
-/

@[expose] public section

namespace Dynamics

open Filter Metric Polynomial Set Topology
open scoped OnePoint

/-! ### Planar Dynamical Partition -/

section Definitions

/-- The **filled Julia set** $K(f)$ of a planar map $f : \mathbb{C} \to \mathbb{C}$, consisting
of all points $z \in \mathbb{C}$ whose forward orbit $\{f^{[n]}(z) \mid n \in \mathbb{N}\}$ is
bounded in $\mathbb{C}$. -/
def filledJuliaSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z)}

/-- Definitional unfolding of `Dynamics.filledJuliaSet`. -/
theorem filledJuliaSet_def (f : ℂ → ℂ) :
    filledJuliaSet f = {z : ℂ | Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z)} := rfl

/-- Membership characterization for `Dynamics.filledJuliaSet`. -/
@[simp, grind =]
theorem mem_filledJuliaSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ filledJuliaSet f ↔ Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] z) := Iff.rfl

/-- Norm-bound characterization of `Dynamics.filledJuliaSet`. -/
theorem mem_filledJuliaSet_iff_exists_norm_le {f : ℂ → ℂ} {z : ℂ} :
    z ∈ filledJuliaSet f ↔ ∃ R : ℝ, ∀ n : ℕ, ‖f^[n] z‖ ≤ R := by
  rw [mem_filledJuliaSet_iff, isBounded_iff_forall_norm_le]
  exact ⟨fun ⟨R, hR⟩ ↦ ⟨R, fun n ↦ hR _ ⟨n, rfl⟩⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, by rintro _ ⟨n, rfl⟩; exact hR n⟩⟩

/-- The **escaping set** $I(f)$ of a planar map $f : \mathbb{C} \to \mathbb{C}$, consisting of
all points $z \in \mathbb{C}$ whose forward iterates $f^{[n]}(z)$ tend to infinity along the
cobounded filter. -/
def escapingSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | Tendsto (fun n : ℕ ↦ f^[n] z) atTop (Bornology.cobounded ℂ)}

/-- Definitional unfolding of `Dynamics.escapingSet`. -/
theorem escapingSet_def (f : ℂ → ℂ) :
    escapingSet f = {z : ℂ | Tendsto (fun n : ℕ ↦ f^[n] z) atTop (Bornology.cobounded ℂ)} := rfl

/-- Membership characterization for `Dynamics.escapingSet`. -/
@[simp, grind =]
theorem mem_escapingSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ escapingSet f ↔ Tendsto (fun n : ℕ ↦ f^[n] z) atTop (Bornology.cobounded ℂ) := Iff.rfl

/-- Norm divergence characterization of `Dynamics.escapingSet`. -/
theorem mem_escapingSet_iff_tendsto_norm_atTop {f : ℂ → ℂ} {z : ℂ} :
    z ∈ escapingSet f ↔ Tendsto (fun n : ℕ ↦ ‖f^[n] z‖) atTop atTop :=
  tendsto_norm_atTop_iff_cobounded.symm

/-- The **bungee set** $BU(f) := K(f)^c \cap I(f)^c$ of $f : \mathbb{C} \to \mathbb{C}$,
consisting of points whose forward orbits are neither bounded nor escaping to infinity. -/
def bungeeSet (f : ℂ → ℂ) : Set ℂ := (filledJuliaSet f)ᶜ ∩ (escapingSet f)ᶜ

/-- Definitional unfolding of `Dynamics.bungeeSet`. -/
theorem bungeeSet_def (f : ℂ → ℂ) :
    bungeeSet f = (filledJuliaSet f)ᶜ ∩ (escapingSet f)ᶜ := rfl

/-- Membership characterization for `Dynamics.bungeeSet`. -/
@[simp, grind =]
theorem mem_bungeeSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ bungeeSet f ↔ z ∉ filledJuliaSet f ∧ z ∉ escapingSet f := Iff.rfl

/-- The bungee set equals the complement of $I(f) \cup K(f)$. -/
theorem bungeeSet_eq_compl_union (f : ℂ → ℂ) :
    bungeeSet f = (escapingSet f ∪ filledJuliaSet f)ᶜ := by
  rw [bungeeSet_def, compl_union, inter_comm]

/-- **Subsequential characterization of the bungee set**: $z \in BU(f)$ if and only if $z$ has
both a bounded subsequence of iterates and a subsequence escaping to infinity. -/
theorem mem_bungeeSet_iff_exists_subseq {f : ℂ → ℂ} {z : ℂ} :
    z ∈ bungeeSet f ↔
      (∃ R : ℝ, ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k, ‖f^[m k] z‖ ≤ R) ∧
      (∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k ↦ ‖f^[n k] z‖) atTop atTop) := by
  rw [mem_bungeeSet_iff]
  constructor
  · rintro ⟨hzK, hzI⟩
    refine ⟨?_, ?_⟩
    · simp only [mem_escapingSet_iff_tendsto_norm_atTop, Filter.tendsto_atTop,
        eventually_atTop] at hzI
      push Not at hzI; obtain ⟨R, hR⟩ := hzI
      have hinf : {j : ℕ | ‖f^[j] z‖ ≤ R}.Infinite :=
        Set.infinite_iff_exists_gt.mpr fun N ↦
          let ⟨j, hjN, hjR⟩ := hR (N + 1); ⟨j, hjR.le, Nat.lt_of_succ_le hjN⟩
      exact ⟨R, Nat.nth (fun j ↦ ‖f^[j] z‖ ≤ R), Nat.nth_strictMono hinf,
        fun k ↦ Nat.nth_mem_of_infinite hinf k⟩
    · rw [mem_filledJuliaSet_iff_exists_norm_le] at hzK; push Not at hzK
      have hstep : ∀ M : ℕ, ∀ C : ℝ, ∃ j : ℕ, M < j ∧ C < ‖f^[j] z‖ := fun M C ↦ by
        by_contra hnone; push Not at hnone
        let B : ℝ := max C (Finset.sup' (Finset.range (M + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩ fun j ↦ ‖f^[j] z‖)
        obtain ⟨j, hj⟩ := hzK B
        have hj_le : ‖f^[j] z‖ ≤ B := by
          rcases le_or_gt j M with hjM | hjM
          · exact (Finset.le_sup' (fun i ↦ ‖f^[i] z‖)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hjM))).trans (le_max_right _ _)
          · exact (hnone j hjM).trans (le_max_left _ _)
        exact hj.not_ge hj_le
      choose next hnext using hstep
      let g : ℕ → ℕ := Nat.rec 0 fun k prev ↦ next prev (k : ℝ)
      let n : ℕ → ℕ := fun k ↦ g (k + 1)
      exact ⟨n, strictMono_nat_of_lt_succ fun k ↦ (hnext (g (k + 1)) (k + 1 : ℕ)).1,
        tendsto_atTop_mono (fun k ↦ (hnext (g k) (k : ℝ)).2.le) tendsto_natCast_atTop_atTop⟩
  · rintro ⟨⟨R, m, hm, hm_le⟩, ⟨n, _, hn_top⟩⟩
    refine ⟨fun hzK ↦ ?_, fun hzI ↦ ?_⟩
    · obtain ⟨C, hC⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hzK
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hn_top (C + 1)).exists
      linarith [hC (n k)]
    · have ht := (mem_escapingSet_iff_tendsto_norm_atTop.mp hzI).comp hm.tendsto_atTop
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht (R + 1)).exists
      dsimp only [Function.comp_def] at hk; linarith [hm_le k]

/-- **Bounded-range subsequential characterization of the bungee set**: $z \in BU(f)$ if and only if
the forward orbit of $z$ admits both a subsequence with bounded range in $\mathbb{C}$ and a
subsequence diverging in norm to infinity. -/
theorem mem_bungeeSet_iff_exists_isBounded_subseq {f : ℂ → ℂ} {z : ℂ} :
    z ∈ bungeeSet f ↔
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Bornology.IsBounded (Set.range fun k : ℕ ↦ f^[φ k] z)) ∧
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k : ℕ ↦ ‖f^[ψ k] z‖) atTop atTop) := by
  rw [mem_bungeeSet_iff_exists_subseq]
  refine and_congr_left' ⟨fun ⟨R, φ, hφ, hR⟩ ↦
    ⟨φ, hφ, isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨k, rfl⟩; exact hR k⟩⟩,
    fun ⟨φ, hφ, hbdd⟩ ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  exact ⟨R, φ, hφ, fun k ↦ hR _ ⟨k, rfl⟩⟩

/-- The filled Julia set $K(f)$ and escaping set $I(f)$ are disjoint. -/
theorem disjoint_filledJuliaSet_escapingSet (f : ℂ → ℂ) :
    Disjoint (filledJuliaSet f) (escapingSet f) := by
  rw [Set.disjoint_left]; intro z hzK hzI
  obtain ⟨R, hR⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hzK
  obtain ⟨n, hn⟩ :=
    (Filter.tendsto_atTop.mp (mem_escapingSet_iff_tendsto_norm_atTop.mp hzI) (R + 1)).exists
  linarith [hR n]

/-- The filled Julia set $K(f)$ and bungee set $BU(f)$ are disjoint. -/
theorem disjoint_filledJuliaSet_bungeeSet (f : ℂ → ℂ) :
    Disjoint (filledJuliaSet f) (bungeeSet f) :=
  Set.disjoint_left.mpr fun _ hzK hzB ↦ hzB.1 hzK

/-- The escaping set $I(f)$ and bungee set $BU(f)$ are disjoint. -/
theorem disjoint_escapingSet_bungeeSet (f : ℂ → ℂ) :
    Disjoint (escapingSet f) (bungeeSet f) :=
  Set.disjoint_left.mpr fun _ hzI hzB ↦ hzB.2 hzI

/-- The filled Julia set, escaping set, and bungee set partition $\mathbb{C}$. -/
@[simp]
theorem filledJuliaSet_union_escapingSet_union_bungeeSet (f : ℂ → ℂ) :
    filledJuliaSet f ∪ escapingSet f ∪ bungeeSet f = Set.univ := by
  ext z; simp only [mem_union, mem_bungeeSet_iff, mem_univ, iff_true]; tauto

end Definitions

/-! ### Complete Invariance, Iterate Invariance, and Affine Conjugacy -/

section InvarianceAndConjugacy

/-- **Complete invariance of `Dynamics.filledJuliaSet`**: $f^{-1}(K(f)) = K(f)$ for every map
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem preimage_filledJuliaSet_eq (f : ℂ → ℂ) :
    f ⁻¹' filledJuliaSet f = filledJuliaSet f := by
  ext z; simp only [mem_preimage, mem_filledJuliaSet_iff]
  refine ⟨fun hfz ↦ ((Bornology.isBounded_singleton (x := z)).union hfz).subset ?_,
    fun hz ↦ hz.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply ..⟩)⟩
  rintro _ ⟨_ | n, rfl⟩
  exacts [Or.inl rfl, Or.inr ⟨n, (Function.iterate_succ_apply f n z).symm⟩]

/-- **Complete invariance of `Dynamics.escapingSet`**: $f^{-1}(I(f)) = I(f)$ for every map
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem preimage_escapingSet_eq (f : ℂ → ℂ) :
    f ⁻¹' escapingSet f = escapingSet f := by
  ext z; simp only [mem_preimage, mem_escapingSet_iff_tendsto_norm_atTop]
  have heq : (fun n : ℕ ↦ ‖f^[n] (f z)‖) = fun n : ℕ ↦ ‖f^[n + 1] z‖ := by
    funext n; rw [← Function.iterate_succ_apply]
  rw [heq]; exact tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ ‖f^[n] z‖) 1

/-- **Complete invariance of `Dynamics.bungeeSet`**: $f^{-1}(BU(f)) = BU(f)$ for every map
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem preimage_bungeeSet_eq (f : ℂ → ℂ) :
    f ⁻¹' bungeeSet f = bungeeSet f := by
  rw [bungeeSet_def, preimage_inter, preimage_compl, preimage_compl,
    preimage_filledJuliaSet_eq, preimage_escapingSet_eq]

/-- **Iterate invariance of `Dynamics.filledJuliaSet`**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous and $m > 0$, then $K(f^{[m]}) = K(f)$. -/
theorem filledJuliaSet_iterate_of_continuous {f : ℂ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) : filledJuliaSet (f^[m]) = filledJuliaSet f := by
  ext z; simp only [mem_filledJuliaSet_iff]
  refine ⟨fun hsub ↦ ?_, fun hfull ↦ hfull.subset
    (by rintro _ ⟨q, rfl⟩; exact ⟨m * q, congrFun (Function.iterate_mul f m q) z⟩)⟩
  obtain ⟨C, hC⟩ := hsub.subset_closedBall 0
  refine ((Bornology.isBounded_biUnion_finset (Finset.range m)).mpr fun r _ ↦
    ((isCompact_closedBall (0 : ℂ) C).image (hf.iterate r)).isBounded).subset ?_
  rintro _ ⟨n, rfl⟩; dsimp only
  rw [(Nat.mod_add_div n m).symm, Function.iterate_add_apply, Function.iterate_mul]
  exact mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt n hm))
    (mem_image_of_mem _ (hC ⟨n / m, rfl⟩))

/-- **Iterate invariance of `Dynamics.escapingSet`**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous and $m > 0$, then $I(f^{[m]}) = I(f)$. -/
theorem escapingSet_iterate_of_continuous {f : ℂ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) : escapingSet (f^[m]) = escapingSet f := by
  ext z; simp only [mem_escapingSet_iff_tendsto_norm_atTop]
  refine ⟨fun hm_esc ↦ Filter.tendsto_atTop.mpr fun M ↦ ?_, fun hfull ↦ ?_⟩
  · have hbdd : Bornology.IsBounded (⋃ r ∈ Finset.range m, f^[m - r] '' closedBall (0 : ℂ) M) :=
      (Bornology.isBounded_biUnion_finset (Finset.range m)).mpr fun r _ ↦
        ((isCompact_closedBall (0 : ℂ) M).image (hf.iterate (m - r))).isBounded
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hm_esc (C + 1))
    refine eventually_atTop.mpr ⟨m * Q, fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let r : ℕ := n % m; let q : ℕ := n / m
    have hr : r < m := Nat.mod_lt n hm
    have hq : Q ≤ q + 1 :=
      (Nat.le_div_iff_mul_le hm |>.mpr (by simpa [mul_comm] using hn)).trans (Nat.le_succ _)
    have hstep : f^[m - r] (f^[n] z) = (f^[m])^[q + 1] z := by
      rw [← Function.iterate_add_apply, ← Function.iterate_mul]
      have hidx : m - r + n = m * (q + 1) := by
        have hdiv : m * q + r = n := Nat.div_add_mod n m
        rw [mul_add, mul_one]; omega
      rw [hidx]
    have hle_C : ‖(f^[m])^[q + 1] z‖ ≤ C := by
      rw [← hstep]
      exact hC _ (mem_biUnion (Finset.mem_range.mpr hr)
        (mem_image_of_mem _ (by simpa [mem_closedBall, dist_zero_right] using hlt.le)))
    linarith [hQ (q + 1) hq]
  · have heq : (fun q : ℕ ↦ ‖(f^[m])^[q] z‖) = fun q : ℕ ↦ ‖f^[m * q] z‖ := by
      funext q; rw [← Function.iterate_mul]
    rw [heq]
    exact hfull.comp (StrictMono.tendsto_atTop fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab hm)

/-- **Iterate invariance of `Dynamics.bungeeSet`**: if $f : \mathbb{C} \to \mathbb{C}$ is
continuous and $m > 0$, then $BU(f^{[m]}) = BU(f)$. -/
theorem bungeeSet_iterate_of_continuous {f : ℂ → ℂ} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) : bungeeSet (f^[m]) = bungeeSet f := by
  rw [bungeeSet_def, bungeeSet_def, filledJuliaSet_iterate_of_continuous hf hm,
    escapingSet_iterate_of_continuous hf hm]

private lemma affine_conj_iterate {f g : ℂ → ℂ} {a b : ℂ}
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) (n : ℕ) (z : ℂ) :
    g^[n] (a * z + b) = a * f^[n] z + b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← hconj, Function.iterate_succ_apply']

/-- **Affine conjugacy invariance of `Dynamics.filledJuliaSet`**: if $a \neq 0$ and
$a f(z) + b = g(a z + b)$ for all $z$, then $(z \mapsto a z + b)^{-1}(K(g)) = K(f)$. -/
theorem filledJuliaSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' filledJuliaSet g = filledJuliaSet f := by
  ext z; simp only [mem_preimage, mem_filledJuliaSet_iff_exists_norm_le, affine_conj_iterate hconj]
  constructor
  · rintro ⟨R, hR⟩; refine ⟨(R + ‖b‖) / ‖a‖, fun n ↦ ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.mpr ha)]
    have htri : ‖a * f^[n] z‖ ≤ ‖a * f^[n] z + b‖ + ‖b‖ := by
      simpa using norm_add_le (a * f^[n] z + b) (-b)
    rw [norm_mul, mul_comm ‖a‖] at htri; linarith [hR n]
  · rintro ⟨R, hR⟩; refine ⟨‖a‖ * R + ‖b‖, fun n ↦ ?_⟩
    exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exact hR n)

/-- **Affine conjugacy invariance of `Dynamics.escapingSet`**: if $a \neq 0$ and
$a f(z) + b = g(a z + b)$ for all $z$, then $(z \mapsto a z + b)^{-1}(I(g)) = I(f)$. -/
theorem escapingSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' escapingSet g = escapingSet f := by
  ext z; simp only [mem_preimage, mem_escapingSet_iff_tendsto_norm_atTop, affine_conj_iterate hconj]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  constructor
  · intro hg; rw [Filter.tendsto_atTop] at hg ⊢; intro M
    filter_upwards [hg (‖a‖ * M + ‖b‖)] with n hn
    have htri : ‖a * f^[n] z + b‖ ≤ ‖a‖ * ‖f^[n] z‖ + ‖b‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    exact le_of_mul_le_mul_left (by linarith) ha_pos
  · intro hf; rw [Filter.tendsto_atTop] at hf ⊢; intro M
    filter_upwards [hf ((M + ‖b‖) / ‖a‖)] with n hn
    have hmul : M + ‖b‖ ≤ ‖a‖ * ‖f^[n] z‖ := by rw [mul_comm]; exact (div_le_iff₀ ha_pos).mp hn
    have htri : ‖a‖ * ‖f^[n] z‖ ≤ ‖a * f^[n] z + b‖ + ‖b‖ := by
      rw [← norm_mul]; simpa using norm_add_le (a * f^[n] z + b) (-b)
    linarith

/-- **Affine conjugacy invariance of `Dynamics.bungeeSet`**: if $a \neq 0$ and
$a f(z) + b = g(a z + b)$ for all $z$, then $(z \mapsto a z + b)^{-1}(BU(g)) = BU(f)$. -/
theorem bungeeSet_affine_conj {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    (fun z : ℂ ↦ a * z + b) ⁻¹' bungeeSet g = bungeeSet f := by
  rw [bungeeSet_def, preimage_inter, preimage_compl, preimage_compl,
    filledJuliaSet_affine_conj ha hconj, escapingSet_affine_conj ha hconj, bungeeSet_def]

end InvarianceAndConjugacy

/-! ### Base-Case Calculations and Nontrivial Bungee Witnesses -/

section Examples

private lemma const_iterate_apply (c z : ℂ) :
    ∀ n : ℕ, (fun _ : ℂ ↦ c)^[n] z = if n = 0 then z else c
  | 0 => rfl
  | _ + 1 => by rw [Function.iterate_succ_apply']; simp

/-- Every constant map $z \mapsto c$ has filled Julia set $\mathbb{C}$. -/
@[simp]
theorem filledJuliaSet_const (c : ℂ) : filledJuliaSet (fun _ : ℂ ↦ c) = Set.univ := by
  refine eq_univ_of_forall fun z ↦ mem_filledJuliaSet_iff_exists_norm_le.mpr
    ⟨max ‖z‖ ‖c‖, fun n ↦ ?_⟩
  rw [const_iterate_apply]; split_ifs <;> simp

/-- Every constant map $z \mapsto c$ has empty escaping set. -/
@[simp]
theorem escapingSet_const (c : ℂ) : escapingSet (fun _ : ℂ ↦ c) = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦
    (disjoint_filledJuliaSet_escapingSet (fun _ : ℂ ↦ c)).notMem_of_mem_left (by simp) hz

/-- Every constant map $z \mapsto c$ has empty bungee set. -/
@[simp]
theorem bungeeSet_const (c : ℂ) : bungeeSet (fun _ : ℂ ↦ c) = ∅ := by
  rw [bungeeSet_def, filledJuliaSet_const, compl_univ, empty_inter]

/-- `Dynamics.filledJuliaSet` of a polynomial evaluation map agrees with
`Polynomial.filledJuliaSet`. -/
theorem filledJuliaSet_polynomial_eval (P : ℂ[X]) :
    filledJuliaSet (fun z ↦ P.eval z) = P.filledJuliaSet := by
  ext z; rw [mem_filledJuliaSet_iff, Polynomial.mem_filledJuliaSet_iff]

private lemma affine_iterate_one_add (b z : ℂ) (n : ℕ) :
    (fun w : ℂ ↦ 1 * w + b)^[n] z = z + (n : ℂ) * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, one_mul]; push_cast; ring

private lemma affine_iterate_fix (a b w₀ z : ℂ) (hw₀ : a * w₀ + b = w₀) (n : ℕ) :
    (fun w : ℂ ↦ a * w + b)^[n] z = w₀ + a ^ n * (z - w₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    calc a * (w₀ + a ^ n * (z - w₀)) + b = (a * w₀ + b) + a * a ^ n * (z - w₀) := by ring
      _ = w₀ + a * a ^ n * (z - w₀) := by rw [hw₀]

private lemma escapingSet_of_bungeeSet_eq_empty {f : ℂ → ℂ} (hb : bungeeSet f = ∅) :
    escapingSet f = (filledJuliaSet f)ᶜ := by
  refine Subset.antisymm (disjoint_filledJuliaSet_escapingSet f).subset_compl_left fun z hz ↦ ?_
  by_contra hne; have hzB : z ∈ bungeeSet f := mem_bungeeSet_iff.mpr ⟨hz, hne⟩
  rw [hb] at hzB; exact hzB

/-- **Polynomial maps have empty bungee sets**: for every $P \in \mathbb{C}[X]$,
$BU(P) = \emptyset$. -/
@[simp]
theorem bungeeSet_polynomial_eval (P : ℂ[X]) : bungeeSet (fun z ↦ P.eval z) = ∅ := by
  rcases Nat.lt_trichotomy P.natDegree 1 with hdeg0 | hdeg1 | hdeg2
  · have hP : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hdeg0)
    have heval : (fun z : ℂ ↦ P.eval z) = fun _ : ℂ ↦ P.coeff 0 := by
      funext z; conv_lhs => rw [hP]; exact Polynomial.eval_C
    rw [heval, bungeeSet_const]
  · obtain ⟨a, b, hP⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg1.le
    have heval : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ a * z + b := by funext z; rw [hP]; simp
    rw [heval]; refine eq_empty_of_forall_notMem fun z hz ↦ ?_; rw [mem_bungeeSet_iff] at hz
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hb0 : b = 0
      · refine hz.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖z‖, fun n ↦ ?_⟩)
        rw [affine_iterate_one_add, hb0, mul_zero, add_zero]
      · refine hz.2 (mem_escapingSet_iff_tendsto_norm_atTop.mpr ?_)
        simp_rw [affine_iterate_one_add]
        have ht_lin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖b‖ - ‖z‖) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const
            (norm_pos_iff.mpr hb0)).atTop_add tendsto_const_nhds
        refine tendsto_atTop_mono (fun n ↦ ?_) ht_lin
        have htri := norm_add_le (z + (n : ℂ) * b) (-z)
        have heq_sub : z + (n : ℂ) * b + -z = (n : ℂ) * b := by ring
        rw [heq_sub, norm_neg, norm_mul, Complex.norm_natCast] at htri; linarith
    · let w₀ : ℂ := b / (1 - a)
      have hw₀ : a * w₀ + b = w₀ := by
        have hne : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        dsimp [w₀]; field_simp [hne]; ring
      rcases le_or_gt ‖a‖ 1 with ha_le | ha_gt
      · refine hz.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖w₀‖ + ‖z - w₀‖, fun n ↦ ?_⟩)
        rw [affine_iterate_fix a b w₀ z hw₀ n]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        have hpow := mul_le_of_le_one_left (norm_nonneg (z - w₀))
          (pow_le_one₀ (n := n) (norm_nonneg a) ha_le)
        linarith
      · by_cases hzw : z = w₀
        · refine hz.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨‖w₀‖, fun n ↦ ?_⟩)
          rw [affine_iterate_fix a b w₀ z hw₀ n, hzw, sub_self, mul_zero, add_zero]
        · refine hz.2 (mem_escapingSet_iff_tendsto_norm_atTop.mpr ?_)
          simp_rw [affine_iterate_fix a b w₀ z hw₀]
          have ht_pow : Tendsto (fun n : ℕ ↦ ‖a‖ ^ n * ‖z - w₀‖ - ‖w₀‖) atTop atTop :=
            ((tendsto_pow_atTop_atTop_of_one_lt ha_gt).atTop_mul_const
              (norm_pos_iff.mpr (sub_ne_zero.mpr hzw))).atTop_add tendsto_const_nhds
          refine tendsto_atTop_mono (fun n ↦ ?_) ht_pow
          have htri := norm_add_le (w₀ + a ^ n * (z - w₀)) (-w₀)
          have heq_sub : w₀ + a ^ n * (z - w₀) + -w₀ = a ^ n * (z - w₀) := by ring
          rw [heq_sub, norm_neg, norm_mul, norm_pow] at htri; linarith
  · ext z; simp only [mem_bungeeSet_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hzK; rw [filledJuliaSet_polynomial_eval] at hzK
    exact mem_escapingSet_iff_tendsto_norm_atTop.mpr
      ((P.mem_escapingSet_iff_tendsto_norm_atTop hdeg2).mp hzK)

/-- `Dynamics.escapingSet` of a polynomial evaluation map agrees with `Polynomial.escapingSet`. -/
theorem escapingSet_polynomial_eval (P : ℂ[X]) :
    escapingSet (fun z ↦ P.eval z) = P.escapingSet := by
  rw [escapingSet_of_bungeeSet_eq_empty (bungeeSet_polynomial_eval P),
    filledJuliaSet_polynomial_eval, P.compl_filledJuliaSet]

/-- For a degree-$d$ monomial $z \mapsto z^d$ ($d \ge 2$), the filled Julia set is the closed unit
disk $\overline{B}(0, 1)$. -/
theorem filledJuliaSet_pow {d : ℕ} (hd : 2 ≤ d) :
    filledJuliaSet (fun z : ℂ ↦ z ^ d) = closedBall (0 : ℂ) 1 := by
  have hpoly : (fun z : ℂ ↦ z ^ d) = fun z : ℂ ↦ (X ^ d : ℂ[X]).eval z := by
    funext z; simp
  rw [hpoly, filledJuliaSet_polynomial_eval, Polynomial.filledJuliaSet_X_pow hd]

/-- For a degree-$d$ monomial $z \mapsto z^d$ ($d \ge 2$), the escaping set is the exterior
$\{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$. -/
theorem escapingSet_pow {d : ℕ} (hd : 2 ≤ d) :
    escapingSet (fun z : ℂ ↦ z ^ d) = {z : ℂ | 1 < ‖z‖} := by
  have hpoly : (fun z : ℂ ↦ z ^ d) = fun z : ℂ ↦ (X ^ d : ℂ[X]).eval z := by
    funext z; simp
  rw [hpoly, escapingSet_polynomial_eval, Polynomial.escapingSet_X_pow hd]

/-- For every monomial $z \mapsto z^d$ ($d \in \mathbb{N}$), the bungee set is empty. -/
@[simp]
theorem bungeeSet_pow (d : ℕ) : bungeeSet (fun z : ℂ ↦ z ^ d) = ∅ := by
  have hpoly : (fun z : ℂ ↦ z ^ d) = fun z : ℂ ↦ (X ^ d : ℂ[X]).eval z := by
    funext z; simp
  rw [hpoly, bungeeSet_polynomial_eval]

private lemma inv_sq_iterate_even (z : ℂ) (k : ℕ) :
    (fun w : ℂ ↦ (w ^ 2)⁻¹)^[2 * k] z = z ^ (4 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm (2 * k) 2, Function.iterate_add_apply, ih,
      Function.iterate_succ_apply', Function.iterate_one, inv_pow, inv_inv, ← pow_mul, pow_succ]
    ring_nf

private lemma inv_sq_iterate_odd (z : ℂ) (k : ℕ) :
    (fun w : ℂ ↦ (w ^ 2)⁻¹)^[2 * k + 1] z = (z ^ (2 * 4 ^ k))⁻¹ := by
  rw [Function.iterate_succ_apply', inv_sq_iterate_even, ← pow_mul, mul_comm (4 ^ k) 2]

/-- **Nontrivial bungee-set computation**: for $f(z) = (z^2)^{-1}$ (with $0 \mapsto 0$),
$BU(f) = \{z \in \mathbb{C} \mid 0 < \lVert z \rVert < 1 \text{ or } 1 < \lVert z \rVert\}$. -/
theorem bungeeSet_inv_sq :
    bungeeSet (fun z : ℂ ↦ (z ^ 2)⁻¹) = {z : ℂ | (0 < ‖z‖ ∧ ‖z‖ < 1) ∨ 1 < ‖z‖} := by
  let f : ℂ → ℂ := fun z ↦ (z ^ 2)⁻¹
  have h2m : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab two_pos
  have h2p1m : StrictMono (fun k : ℕ ↦ 2 * k + 1) :=
    fun _ _ hab ↦ Nat.add_lt_add_right (h2m hab) 1
  have h4 : Tendsto (fun k : ℕ ↦ 4 ^ k) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
      ⟨N, fun k hk ↦ hk.trans (Nat.lt_pow_self (by omega : 1 < 4)).le⟩
  ext z; rw [mem_ofPred_eq]
  rcases eq_or_ne z 0 with rfl | hz0
  · refine iff_of_false (fun h ↦ h.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨0, fun n ↦ ?_⟩)) ?_
    · induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', norm_le_zero_iff.mp ih]; simp
    · rintro (⟨h0, _⟩ | h1) <;> [simp at h0; (simp at h1; norm_num at h1)]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · refine iff_of_true ?_ (Or.inl ⟨hz_pos, hlt⟩)
      change z ∈ bungeeSet f; rw [mem_bungeeSet_iff_exists_subseq]
      refine ⟨⟨1, fun k ↦ 2 * k, h2m, fun k ↦ ?_⟩, ⟨fun k ↦ 2 * k + 1, h2p1m, ?_⟩⟩
      · rw [inv_sq_iterate_even, norm_pow]; exact pow_le_one₀ hz_pos.le hlt.le
      · have heq_norm : (fun k : ℕ ↦ ‖f^[2 * k + 1] z‖) =
            fun k : ℕ ↦ (‖z‖⁻¹) ^ (2 * 4 ^ k) := by
          funext k; rw [inv_sq_iterate_odd, norm_inv, norm_pow, inv_pow]
        rw [heq_norm]
        exact (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hz_pos).mpr hlt)).comp
          (StrictMono.tendsto_atTop fun _ _ hab ↦
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hab) two_pos)
    · refine iff_of_false (fun h ↦ h.1 (mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨1, fun n ↦ ?_⟩))
        (by rintro (⟨_, _⟩ | _) <;> linarith)
      have hnorm1 : ∀ k : ℕ, ‖f^[k] z‖ = 1 := fun k ↦ by
        induction k with
        | zero => simpa using heq
        | succ k ih => rw [Function.iterate_succ_apply']; simp [f, ih]
      rw [hnorm1 n]
    · refine iff_of_true ?_ (Or.inr hgt)
      change z ∈ bungeeSet f; rw [mem_bungeeSet_iff_exists_subseq]
      refine ⟨⟨1, fun k ↦ 2 * k + 1, h2p1m, fun k ↦ ?_⟩, ⟨fun k ↦ 2 * k, h2m, ?_⟩⟩
      · rw [inv_sq_iterate_odd, norm_inv, norm_pow, inv_le_one_iff₀]
        exact Or.inr (one_le_pow₀ hgt.le)
      · have heq_norm : (fun k : ℕ ↦ ‖f^[2 * k] z‖) = fun k : ℕ ↦ ‖z‖ ^ (4 ^ k) := by
          funext k; rw [inv_sq_iterate_even, norm_pow]
        rw [heq_norm]; exact (tendsto_pow_atTop_atTop_of_one_lt hgt).comp h4

/-- Concrete witness that $1 / 2$ belongs to the bungee set of $z \mapsto (z^2)^{-1}$. -/
theorem one_half_mem_bungeeSet_inv_sq : (1 / 2 : ℂ) ∈ bungeeSet (fun z : ℂ ↦ (z ^ 2)⁻¹) := by
  rw [bungeeSet_inv_sq, mem_ofPred_eq]; left; norm_num

end Examples

/-! ### Planar-to-Spherical Fatou/Julia Bridge -/

section SphericalBridge

private lemma onePointExtend_iterate_coe (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (onePointExtend f)^[n] (z : OnePoint ℂ) = (f^[n] z : OnePoint ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, onePointExtend_coe,
      Function.iterate_succ_apply']

private lemma continuousOn_comp_tendstoLocallyUniformlyOn
    {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    {F : ℕ → X → Y} {g : X → Y} {φ : Y → Z} {s : Set X} {t : Set Y}
    (ht : IsOpen t) (hφ : ContinuousOn φ t)
    (hF : TendstoLocallyUniformlyOn F g atTop s) (hg_cont : ContinuousOn g s)
    (hgs : MapsTo g s t) :
    TendstoLocallyUniformlyOn (fun k ↦ φ ∘ F k) (φ ∘ g) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hF ⊢
  intro x hx
  have h1 : Tendsto (fun p : ℕ × X ↦ g p.2) (atTop ×ˢ 𝓝[s] x) (𝓝 (g x)) :=
    (hg_cont x hx).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun p : ℕ × X ↦ dist (g p.2) (F p.1 p.2)) (atTop ×ˢ 𝓝[s] x) (𝓝 0) :=
    tendsto_uniformity_iff_dist_tendsto_zero.mp (hF x hx)
  have hF_lim : Tendsto (fun p : ℕ × X ↦ F p.1 p.2) (atTop ×ˢ 𝓝[s] x) (𝓝 (g x)) := by
    rw [Metric.tendsto_nhds] at h1 ⊢; intro ε hε
    filter_upwards [h1 (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)] with p hp1 hp2
    have htri := dist_triangle (F p.1 p.2) (g p.2) (g x)
    rw [dist_comm (F p.1 p.2) (g p.2)] at htri
    have hp2' : dist (g p.2) (F p.1 p.2) < ε / 2 := by simpa using hp2
    linarith
  have hφ_at : ContinuousAt φ (g x) := (hφ (g x) (hgs hx)).continuousAt (ht.mem_nhds (hgs hx))
  exact ((hφ_at.tendsto.comp h1).prodMk_nhds (hφ_at.tendsto.comp hF_lim)).mono_right
    (nhds_le_uniformity (φ (g x)))

private lemma tendstoLocallyUniformlyOn_chart_comp
    (c : OpenPartialHomeomorph (OnePoint ℂ) ℂ) {F : ℕ → ℂ → ℂ} {H : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hF : TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (F k z : OnePoint ℂ))
      (riemannSphereEquiv ∘ H) atTop U)
    (hH_cont : ContinuousOn H U) (hH_src : MapsTo H U c.source) :
    TendstoLocallyUniformlyOn (fun k z ↦ c (F k z : OnePoint ℂ)) (c ∘ H) atTop U := by
  have hφ_cont : ContinuousOn (c ∘ riemannSphereEquiv.symm) (riemannSphereEquiv '' c.source) :=
    c.continuousOn_toFun.comp riemannSphereEquiv.symm.continuous.continuousOn
      fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ by simpa using hx
  have hcomp := continuousOn_comp_tendstoLocallyUniformlyOn
    (riemannSphereEquiv.isOpenMap _ c.open_source) hφ_cont hF
    (riemannSphereEquiv.continuous.comp_continuousOn hH_cont) fun z hz ↦ ⟨H z, hH_src hz, rfl⟩
  exact (hcomp.congr fun k z _ ↦ by simp [Function.comp_apply]).congr_right fun z _ ↦ by
    simp [Function.comp_apply]

private lemma tendsto_riemannSphere_coe_infty :
    Tendsto (fun z : ℂ ↦ riemannSphereEquiv (z : OnePoint ℂ)) (Bornology.cobounded ℂ)
      (𝓝 (riemannSphereEquiv ∞)) := by
  refine riemannSphereEquiv.continuous.continuousAt.tendsto.comp ?_
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

private lemma tendstoLocallyUniformlyOn_riemannSphere_infty_of_cobounded
    {F : ℕ → ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hesc : TendstoLocallyUniformlyCoboundedOn F U) :
    TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (F k z : OnePoint ℂ))
      (fun _ ↦ riemannSphereEquiv ∞) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
  intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mp
    ((Metric.tendsto_nhds.mp tendsto_riemannSphere_coe_infty) ε hε)
  filter_upwards [(tendstoLocallyUniformlyCoboundedOn_iff.mp hesc) K hKU hK R] with k hk z hz
  rw [dist_comm]; exact hR (by simpa [mem_ball, dist_zero_right, not_lt] using hk z hz)

private lemma tendstoLocallyUniformlyCoboundedOn_of_riemannSphere_infty
    {F : ℕ → ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (F k z : OnePoint ℂ))
      (fun _ ↦ riemannSphereEquiv ∞) atTop U) :
    TendstoLocallyUniformlyCoboundedOn F U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open] at hconv
  intro K hKU hK M
  let S := (riemannSphereEquiv ∘ OnePoint.some) '' closedBall (0 : ℂ) (max M 0)
  have hS_cl : IsClosed S :=
    ((isCompact_closedBall (0 : ℂ) (max M 0)).image
      (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe)).isClosed
  have hinf_notS : riemannSphereEquiv ∞ ∉ S := by
    rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w (riemannSphereEquiv.injective hw)
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hS_cl.isOpen_compl _ hinf_notS
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv K hKU hK)) ε hε] with k hk z hz
  have hnotS : riemannSphereEquiv (F k z : OnePoint ℂ) ∉ S :=
    hball_ε (by simpa [Metric.mem_ball, dist_comm] using hk z hz)
  by_contra hlt; push Not at hlt
  refine hnotS ⟨F k z, ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right]; exact hlt.le.trans (le_max_left M 0)

private lemma hurwitz_sphereLimit_dichotomy {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {ψ : ℕ → ℕ} {h : OnePoint ℂ → OnePoint ℂ}
    (hh_cont : ContinuousOn h (OnePoint.some '' U))
    (hconv : TendstoLocallyUniformlyOn
      (fun k ↦ riemannSphereEquiv ∘ (onePointExtend f)^[ψ k])
      (riemannSphereEquiv ∘ h) atTop (OnePoint.some '' U)) :
    (∀ z ∈ U, h (z : OnePoint ℂ) = ∞) ∨ (∀ z ∈ U, h (z : OnePoint ℂ) ≠ ∞) := by
  let H : ℂ → OnePoint ℂ := h ∘ OnePoint.some
  have hH_cont : ContinuousOn H U :=
    hh_cont.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)
  have hconv_C : TendstoLocallyUniformlyOn
      (fun k z ↦ riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ))
      (riemannSphereEquiv ∘ H) atTop U :=
    (hconv.comp OnePoint.some (mapsTo_image _ _) OnePoint.continuous_coe.continuousOn).congr
      fun k z _ ↦ by simp [onePointExtend_iterate_coe]
  let S_inf : Set ℂ := {z ∈ U | H z = ∞}
  let S_fin : Set ℂ := {z ∈ U | H z ≠ ∞}
  have hS_fin_open : IsOpen S_fin :=
    hH_cont.isOpen_inter_preimage hU_open OnePoint.isClosed_infty.isOpen_compl
  have hS_inf_open : IsOpen S_inf := by
    rw [isOpen_iff_mem_nhds]; intro z₀ ⟨hz₀U, hz₀_inf⟩
    let N : Set (OnePoint ℂ) := (OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ
    have hN_open : IsOpen N :=
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hN_src : N ⊆ OnePoint.invChart.source := by
      rw [OnePoint.invChart_source]; intro x hx h0
      exact hx ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
    have hz₀_N : H z₀ ∈ N := by
      rw [hz₀_inf]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    obtain ⟨r, hr, hball_r⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
      (hU_open.mem_nhds hz₀U) (((hH_cont z₀ hz₀U).continuousAt
        (hU_open.mem_nhds hz₀U)).preimage_mem_nhds (hN_open.mem_nhds hz₀_N)))
    let K₀ := (riemannSphereEquiv ∘ OnePoint.some) '' closedBall (0 : ℂ) 1
    have hK₀_cl : IsClosed K₀ :=
      ((isCompact_closedBall (0 : ℂ) 1).image
        (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe)).isClosed
    have hpt : ∀ w : closedBall z₀ r, ∃ δ : ℝ, 0 < δ ∧
        ball (riemannSphereEquiv (H w.1)) (2 * δ) ⊆ K₀ᶜ := fun w ↦ by
      have hnot : riemannSphereEquiv (H w.1) ∉ K₀ := by
        rintro ⟨u, hu, hu_eq⟩
        exact (hball_r w.2).2 ((riemannSphereEquiv.injective hu_eq.symm) ▸ ⟨u, hu, rfl⟩)
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hK₀_cl.isOpen_compl _ hnot
      exact ⟨η / 2, half_pos hη, by simpa [two_mul, add_halves] using hη_sub⟩
    choose δ hδ_pos hδ_sub using hpt
    let W (w : closedBall z₀ r) : Set ℂ :=
      U ∩ (riemannSphereEquiv ∘ H) ⁻¹' ball (riemannSphereEquiv (H w.1)) (δ w)
    obtain ⟨t, ht⟩ := (isCompact_closedBall z₀ r).elim_finite_subcover W
      (fun _ ↦ (riemannSphereEquiv.continuous.comp_continuousOn hH_cont).isOpen_inter_preimage
        hU_open isOpen_ball)
      fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, (hball_r hw).1, mem_ball_self (hδ_pos ⟨w, hw⟩)⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨_, hw_t, _⟩ := mem_iUnion₂.mp (ht (mem_closedBall_self hr.le)); exact ⟨_, hw_t⟩
    let ε : ℝ := t.inf' ht_ne δ
    have hε : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun w _ ↦ hδ_pos w
    have hconv_cb := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hconv_C
      (closedBall z₀ r) (fun z hz ↦ (hball_r hz).1) (isCompact_closedBall z₀ r)
    have hfar : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, 1 < ‖f^[ψ k] z‖ := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv_cb) ε hε] with k hk z hz
      by_contra hle; push Not at hle
      obtain ⟨w, hw_t, hz_Ww⟩ := mem_iUnion₂.mp (ht (ball_subset_closedBall hz))
      have hdist₁ : dist (riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ))
          (riemannSphereEquiv (H z)) < δ w := by
        rw [dist_comm]; exact (hk z (ball_subset_closedBall hz)).trans_le (Finset.inf'_le δ hw_t)
      have hball_mem : riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ) ∈
          ball (riemannSphereEquiv (H w.1)) (2 * δ w) := by
        rw [Metric.mem_ball, two_mul]
        exact (dist_triangle _ _ _).trans_lt (add_lt_add hdist₁ hz_Ww.2)
      exact hδ_sub w hball_mem
        ⟨f^[ψ k] z, by simpa [mem_closedBall, dist_zero_right] using hle, rfl⟩
    let G : ℕ → ℂ → ℂ := fun k z ↦ (f^[ψ k] z)⁻¹
    have hfar' : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, f^[ψ k] z ≠ 0 :=
      hfar.mono fun k hk z hz ↦ norm_pos_iff.mp (zero_lt_one.trans (hk z hz))
    have hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball z₀ r) :=
      hfar'.mono fun k hk z hz ↦ ((hf.iterate (ψ k) z).inv (hk z hz)).differentiableWithinAt
    have hG_hne : ∃ᶠ k in atTop, ∀ z ∈ ball z₀ r, G k z ≠ 0 :=
      (hfar'.mono fun k hk z hz ↦ inv_ne_zero (hk z hz)).frequently
    have hG_conv : TendstoLocallyUniformlyOn G (OnePoint.invChart ∘ H) atTop (ball z₀ r) := by
      have hcomp := tendstoLocallyUniformlyOn_chart_comp OnePoint.invChart
        (hconv_C.mono (ball_subset_closedBall.trans fun z hz ↦ (hball_r hz).1))
        (hH_cont.mono (ball_subset_closedBall.trans fun z hz ↦ (hball_r hz).1))
        fun z hz ↦ hN_src ((hball_r (ball_subset_closedBall hz)).2)
      exact hcomp.congr fun k z _ ↦ by simp [G, OnePoint.invChart_coe]
    have hzero : ∀ z ∈ ball z₀ r, OnePoint.invChart (H z) = 0 :=
      (TauCeti.hurwitz isOpen_ball (convex_ball z₀ r).isPreconnected
        hG_diff hG_conv hG_hne).resolve_left fun hne ↦ by
        simpa [hz₀_inf, OnePoint.invChart_infty] using hne z₀ (mem_ball_self hr)
    refine _root_.mem_nhds_iff.mpr ⟨ball z₀ r, fun z hz ↦ ⟨(hball_r (ball_subset_closedBall hz)).1,
      ?_⟩, isOpen_ball, mem_ball_self hr⟩
    have hz_N : H z ∈ N := (hball_r (ball_subset_closedBall hz)).2
    rcases eq_or_ne (H z) ∞ with hinf | hne_inf
    · exact hinf
    · exfalso; obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
      have hw0 : w ≠ 0 := fun h0 ↦ hz_N ⟨0, mem_closedBall_self zero_le_one, by rw [← h0, hw]⟩
      have hinv0 := hzero z hz
      rw [← hw, OnePoint.invChart_coe, inv_eq_zero] at hinv0; exact hw0 hinv0
  by_cases hne : (U ∩ S_inf).Nonempty
  · left
    have hsub : U ⊆ S_inf ∪ S_fin := fun z hz ↦
      by_cases (fun h : H z = ∞ ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩)
    have hdisj : Disjoint S_inf S_fin := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    exact fun z hz ↦
      (hU_conn.subset_left_of_subset_union hS_inf_open hS_fin_open hdisj hsub hne hz).2
  · right; intro z hz hinf; exact hne ⟨z, hz, hz, hinf⟩

private lemma not_riemannSphere_infty_of_bounded {f : ℂ → ℂ} {ψ : ℕ → ℕ}
    {h : OnePoint ℂ → OnePoint ℂ} {w : ℂ} {R : ℝ}
    (hconv : Tendsto (fun k ↦ riemannSphereEquiv ((onePointExtend f)^[ψ k] (w : OnePoint ℂ)))
      atTop (𝓝 (riemannSphereEquiv (h (w : OnePoint ℂ)))))
    (hbdd : ∀ k : ℕ, ‖f^[ψ k] w‖ ≤ R) :
    h (w : OnePoint ℂ) ≠ ∞ := by
  let S := (riemannSphereEquiv ∘ OnePoint.some) '' closedBall (0 : ℂ) R
  have hS_cl : IsClosed S :=
    ((isCompact_closedBall (0 : ℂ) R).image
      (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe)).isClosed
  have hmem : riemannSphereEquiv (h (w : OnePoint ℂ)) ∈ S :=
    hS_cl.mem_of_tendsto hconv (Eventually.of_forall fun k ↦ by
      rw [onePointExtend_iterate_coe]
      exact ⟨f^[ψ k] w, by simpa [mem_closedBall, dist_zero_right] using hbdd k, rfl⟩)
  rintro hinf; obtain ⟨u, -, hu⟩ := hinf ▸ hmem
  exact OnePoint.coe_ne_infty u (riemannSphereEquiv.injective hu)

private lemma riemannSphere_infty_of_tendsto_norm {f : ℂ → ℂ} {ψ : ℕ → ℕ}
    {h : OnePoint ℂ → OnePoint ℂ} {w : ℂ}
    (hconv : Tendsto (fun k ↦ riemannSphereEquiv ((onePointExtend f)^[ψ k] (w : OnePoint ℂ)))
      atTop (𝓝 (riemannSphereEquiv (h (w : OnePoint ℂ)))))
    (htop : Tendsto (fun k ↦ ‖f^[ψ k] w‖) atTop atTop) :
    h (w : OnePoint ℂ) = ∞ := by
  have hlim_inf : Tendsto (fun k ↦ riemannSphereEquiv ((onePointExtend f)^[ψ k] (w : OnePoint ℂ)))
      atTop (𝓝 (riemannSphereEquiv ∞)) :=
    (tendsto_riemannSphere_coe_infty.comp (tendsto_norm_atTop_iff_cobounded.mp htop)).congr
      fun k ↦ by simp [onePointExtend_iterate_coe]
  exact riemannSphereEquiv.injective (tendsto_nhds_unique hconv hlim_inf)

private lemma tendstoLocallyUniformlyOn_onePointImage {f : ℂ → ℂ} {ψ : ℕ → ℕ} {V : Set ℂ}
    {g : ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hF : TendstoLocallyUniformlyOn (fun k z ↦ riemannSphereEquiv (f^[ψ k] z : OnePoint ℂ))
      g atTop V) :
    TendstoLocallyUniformlyOn (fun k ↦ riemannSphereEquiv ∘ (onePointExtend f)^[ψ k])
      (g ∘ OnePoint.affineChart) atTop (OnePoint.some '' V) := by
  have hV'_src : OnePoint.some '' V ⊆ OnePoint.affineChart.source := by
    rw [OnePoint.affineChart_source]; rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z
  have hmaps : MapsTo OnePoint.affineChart (OnePoint.some '' V) V := by
    rintro _ ⟨z, hz, rfl⟩; rwa [OnePoint.affineChart_coe]
  refine (hF.comp OnePoint.affineChart hmaps
    (OnePoint.affineChart.continuousOn_toFun.mono hV'_src)).congr fun l x ⟨z, _, hzx⟩ ↦ by
    subst hzx; simp [Function.comp_apply, OnePoint.affineChart_coe, onePointExtend_iterate_coe]

/-- **Planar-to-spherical Fatou bridge**: for every entire map $f : \mathbb{C} \to \mathbb{C}$,
the preimage of `sphereFatouSet {(∞)} (onePointExtend f)` under `OnePoint.some` equals
`fatouSet f`. -/
theorem onePointSome_preimage_sphereFatouSet_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    OnePoint.some ⁻¹' sphereFatouSet {(∞ : OnePoint ℂ)} (onePointExtend f) = fatouSet f := by
  ext z₀
  rw [mem_preimage, mem_sphereFatouSet_iff, mem_fatouSet_iff, isExtendedNormalAt_iff]
  constructor
  · rintro ⟨W, hWo, hWN, hz₀W⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hWo.preimage OnePoint.continuous_coe) z₀ hz₀W
    let V : Set ℂ := ball z₀ r
    have hV_conn : IsConnected V := (convex_ball z₀ r).isConnected ⟨z₀, mem_ball_self hr⟩
    have hVN : IsNormalIterateOn {(∞ : OnePoint ℂ)} (onePointExtend f) (OnePoint.some '' V) :=
      hWN.mono (image_subset_iff.mpr hball)
    refine ⟨V, isOpen_ball, hV_conn, mem_ball_self hr, fun g hg ↦ ?_⟩
    choose k hk using hg
    obtain ⟨φ, h, hφ, hh_cont, hconv⟩ := hVN.exists_tendstoLocallyUniformlyOn
      (OnePoint.isOpenEmbedding_coe.isOpenMap V isOpen_ball) k
    have hconv_C : TendstoLocallyUniformlyOn
        (fun l z ↦ riemannSphereEquiv (g (φ l) z : OnePoint ℂ))
        (riemannSphereEquiv ∘ (h ∘ OnePoint.some)) atTop V :=
      (hconv.comp OnePoint.some (mapsTo_image _ _) OnePoint.continuous_coe.continuousOn).congr
        fun l z _ ↦ by simp [onePointExtend_iterate_coe, ← hk (φ l)]
    rcases hurwitz_sphereLimit_dichotomy hf isOpen_ball hV_conn.isPreconnected hh_cont hconv with
      hinf | hfin
    · refine ⟨φ, hφ, Or.inr (tendstoLocallyUniformlyCoboundedOn_of_riemannSphere_infty
        isOpen_ball (hconv_C.congr_right fun z hz ↦ by simp [hinf z hz]))⟩
    · let h₀ : ℂ → ℂ := OnePoint.affineChart ∘ h ∘ OnePoint.some
      have hconv_h₀ : TendstoLocallyUniformlyOn (fun l ↦ g (φ l)) h₀ atTop V := by
        have hcomp := tendstoLocallyUniformlyOn_chart_comp OnePoint.affineChart hconv_C
          (hh_cont.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _))
          fun z hz ↦ by rw [OnePoint.affineChart_source]; exact hfin z hz
        exact hcomp.congr fun l z _ ↦ by simp [OnePoint.affineChart_coe]
      have hdiff_h₀ : DifferentiableOn ℂ h₀ V :=
        _root_.TendstoLocallyUniformlyOn.differentiableOn hconv_h₀ (Eventually.of_forall fun l ↦ by
          rw [← hk (φ l)]; exact (hf.iterate (k (φ l))).differentiableOn) isOpen_ball
      exact ⟨φ, hφ, Or.inl ⟨h₀, hdiff_h₀, hconv_h₀⟩⟩
  · rintro ⟨V, hVo, _, hz₀V, hVext⟩
    let V' : Set (OnePoint ℂ) := OnePoint.some '' V
    have hV'_open : IsOpen V' := OnePoint.isOpenEmbedding_coe.isOpenMap V hVo
    have hV'_src : V' ⊆ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]; rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z
    have hmaps : MapsTo OnePoint.affineChart V' V := by
      rintro _ ⟨z, hz, rfl⟩; rwa [OnePoint.affineChart_coe]
    have haff_cont : ContinuousOn OnePoint.affineChart V' :=
      OnePoint.affineChart.continuousOn_toFun.mono hV'_src
    refine ⟨V', hV'_open, ?_, ⟨z₀, hz₀V, rfl⟩⟩
    refine isNormalIterateOn_of_subseq_tendstoLocallyUniformlyOn
      (by rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z)
      (fun n x ⟨z, _, hzx⟩ ↦ by
        subst hzx; rw [onePointExtend_iterate_coe]; exact OnePoint.coe_ne_infty _)
      (fun n ↦ ?_) (fun ψ _ ↦ ?_)
    · refine (OnePoint.continuous_coe.continuousOn.comp
        ((hf.continuous.iterate n).continuousOn.comp haff_cont (mapsTo_univ _ _))
        (mapsTo_univ _ _)).congr ?_
      rintro _ ⟨z, -, rfl⟩; simp [onePointExtend_iterate_coe, OnePoint.affineChart_coe]
    · obtain ⟨φ, hφ, ⟨h₀, hh₀_diff, hh₀_conv⟩ | hesc⟩ :=
        hVext (fun j ↦ f^[ψ j]) (fun j ↦ ⟨ψ j, rfl⟩)
      · let h : OnePoint ℂ → OnePoint ℂ := onePointExtend h₀
        have hh_cont : ContinuousOn h V' := by
          refine (OnePoint.continuous_coe.continuousOn.comp
            (hh₀_diff.continuousOn.comp haff_cont hmaps) (mapsTo_univ _ _)).congr ?_
          rintro _ ⟨z, -, rfl⟩; simp [h, onePointExtend_coe, OnePoint.affineChart_coe]
        have hconv_C : TendstoLocallyUniformlyOn
            (fun l z ↦ riemannSphereEquiv (f^[ψ (φ l)] z : OnePoint ℂ))
            (riemannSphereEquiv ∘ OnePoint.some ∘ h₀) atTop V :=
          continuousOn_comp_tendstoLocallyUniformlyOn (Y := ℂ)
            (φ := fun z : ℂ ↦ riemannSphereEquiv (z : OnePoint ℂ)) isOpen_univ
            (riemannSphereEquiv.continuous.comp OnePoint.continuous_coe).continuousOn
            hh₀_conv hh₀_diff.continuousOn (mapsTo_univ _ _)
        refine ⟨φ, h, hφ, hh_cont, (tendstoLocallyUniformlyOn_onePointImage hconv_C).congr_right
          fun x ⟨z, _, hzx⟩ ↦ by subst hzx; simp [h, onePointExtend_coe, OnePoint.affineChart_coe]⟩
      · exact ⟨φ, fun _ ↦ ∞, hφ, continuousOn_const, tendstoLocallyUniformlyOn_onePointImage
          (tendstoLocallyUniformlyOn_riemannSphere_infty_of_cobounded hVo hesc)⟩

/-- **Planar-to-spherical Julia bridge**: for every entire map $f : \mathbb{C} \to \mathbb{C}$,
the preimage of `sphereJuliaSet {(∞)} (onePointExtend f)` under `OnePoint.some` equals
`juliaSet f`. -/
theorem onePointSome_preimage_sphereJuliaSet_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    OnePoint.some ⁻¹' sphereJuliaSet {(∞ : OnePoint ℂ)} (onePointExtend f) = juliaSet f := by
  rw [sphereJuliaSet_def, preimage_compl, onePointSome_preimage_sphereFatouSet_eq hf, juliaSet_def]

end SphericalBridge

/-! ### Oscillatory Wandering Domains and Osborne--Sixsmith Dichotomy -/

section OscillatoryWanderingDomains

/-- An **oscillatory wandering domain** of $f : \mathbb{C} \to \mathbb{C}$ is a Fatou component
$U$ of $\mathcal{F}(f)$ contained in the bungee set $BU(f)$. -/
def IsOscillatoryWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) ∧ U ⊆ bungeeSet f

/-- Definitional unfolding of `Dynamics.IsOscillatoryWanderingDomain`. -/
theorem isOscillatoryWanderingDomain_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsOscillatoryWanderingDomain f U =
      ((∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) ∧ U ⊆ bungeeSet f) := rfl

/-- Characterization of `Dynamics.IsOscillatoryWanderingDomain`. -/
@[simp, grind =]
theorem isOscillatoryWanderingDomain_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsOscillatoryWanderingDomain f U ↔
      (∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) ∧ U ⊆ bungeeSet f := Iff.rfl

/-- **Osborne--Sixsmith Fatou-component dichotomy**: if a planar Fatou component of an entire map
$f : \mathbb{C} \to \mathbb{C}$ intersects the bungee set $BU(f)$, then the entire Fatou component
is contained in $BU(f)$. -/
theorem subset_bungeeSet_of_inter_bungeeSet_nonempty {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ fatouSet f)
    (hne : (connectedComponentIn (fatouSet f) z₀ ∩ bungeeSet f).Nonempty) :
    connectedComponentIn (fatouSet f) z₀ ⊆ bungeeSet f := by
  let U : Set ℂ := connectedComponentIn (fatouSet f) z₀
  have hU_open : IsOpen U := (isOpen_fatouSet f).connectedComponentIn
  have hU_conn : IsConnected U :=
    ⟨⟨z₀, mem_connectedComponentIn hz₀⟩, isPreconnected_connectedComponentIn⟩
  have hU_sph : OnePoint.some '' U ⊆ sphereFatouSet {(∞ : OnePoint ℂ)} (onePointExtend f) := by
    rintro _ ⟨z, hzU, rfl⟩
    have hzF : z ∈ fatouSet f := connectedComponentIn_subset _ _ hzU
    rwa [← onePointSome_preimage_sphereFatouSet_eq hf] at hzF
  have hN : IsNormalIterateOn {(∞ : OnePoint ℂ)} (onePointExtend f) (OnePoint.some '' U) :=
    (isNormalIterateOn_sphereFatouSet {(∞ : OnePoint ℂ)} (onePointExtend f)).mono hU_sph
  have hU'_open : IsOpen (OnePoint.some '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U hU_open
  obtain ⟨w₀, hw₀U, hw₀B⟩ := hne
  obtain ⟨⟨R, m, hm, hm_le⟩, ⟨n, hn, hn_top⟩⟩ := mem_bungeeSet_iff_exists_subseq.mp hw₀B
  intro z hzU; refine mem_bungeeSet_iff.mpr ⟨fun hzK ↦ ?_, fun hzI ↦ ?_⟩
  · obtain ⟨C, hC⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hzK
    obtain ⟨φ, h, hφ, hh_cont, hconv⟩ := hN.exists_tendstoLocallyUniformlyOn hU'_open n
    rcases hurwitz_sphereLimit_dichotomy hf hU_open hU_conn.isPreconnected hh_cont hconv with
      hinf | hfin
    · exact not_riemannSphere_infty_of_bounded (hconv.tendsto_at ⟨z, hzU, rfl⟩)
        (fun k ↦ hC (n (φ k))) (hinf z hzU)
    · exact hfin w₀ hw₀U (riemannSphere_infty_of_tendsto_norm
        (hconv.tendsto_at ⟨w₀, hw₀U, rfl⟩) (hn_top.comp hφ.tendsto_atTop))
  · have hz_top := mem_escapingSet_iff_tendsto_norm_atTop.mp hzI
    obtain ⟨φ, h, hφ, hh_cont, hconv⟩ := hN.exists_tendstoLocallyUniformlyOn hU'_open m
    rcases hurwitz_sphereLimit_dichotomy hf hU_open hU_conn.isPreconnected hh_cont hconv with
      hinf | hfin
    · exact not_riemannSphere_infty_of_bounded (hconv.tendsto_at ⟨w₀, hw₀U, rfl⟩)
        (fun k ↦ hm_le (φ k)) (hinf w₀ hw₀U)
    · exact hfin z hzU (riemannSphere_infty_of_tendsto_norm
        (hconv.tendsto_at ⟨z, hzU, rfl⟩) (hz_top.comp (hm.comp hφ).tendsto_atTop))

/-- If a Fatou component of an entire map $f$ intersects $BU(f)$, then it is an oscillatory
wandering domain. -/
theorem isOscillatoryWanderingDomain_of_inter_bungeeSet_nonempty {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ∈ fatouSet f)
    (hne : (connectedComponentIn (fatouSet f) z₀ ∩ bungeeSet f).Nonempty) :
    IsOscillatoryWanderingDomain f (connectedComponentIn (fatouSet f) z₀) :=
  ⟨⟨z₀, hz₀, rfl⟩, subset_bungeeSet_of_inter_bungeeSet_nonempty hf hz₀ hne⟩

/-- **Bungee-in-Julia criterion**: if an entire map $f : \mathbb{C} \to \mathbb{C}$ admits no
oscillatory wandering domains, then $BU(f) \subseteq \mathcal{J}(f)$. -/
theorem bungeeSet_subset_juliaSet_of_no_oscillatoryWanderingDomain {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hno : ∀ U : Set ℂ, ¬ IsOscillatoryWanderingDomain f U) :
    bungeeSet f ⊆ juliaSet f := by
  intro z₀ hz₀B; by_contra hz₀J; rw [mem_juliaSet_iff, not_not] at hz₀J
  exact hno _ (isOscillatoryWanderingDomain_of_inter_bungeeSet_nonempty hf hz₀J
    ⟨z₀, mem_connectedComponentIn hz₀J, hz₀B⟩)

end OscillatoryWanderingDomains

/-! ### Compact Fatou Orbit-Closure Lemma -/

section CompactOrbitClosure

/-- **Uniform local boundedness on $\mathcal{F}(f) \cap K(f)$**: for an entire map
$f : \mathbb{C} \to \mathbb{C}$, every point $z_0 \in \mathcal{F}(f) \cap K(f)$ admits a
neighborhood $U \in \mathcal{N}(z_0)$ on which all forward iterates $f^{[n]}$ are uniformly
bounded. -/
theorem exists_nhds_uniform_norm_iterate_le_of_mem_fatouSet_inter_filledJuliaSet
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ∈ fatouSet f ∩ filledJuliaSet f) :
    ∃ U ∈ 𝓝 z₀, ∃ C : ℝ, ∀ n : ℕ, ∀ z ∈ U, ‖f^[n] z‖ ≤ C := by
  obtain ⟨hz₀F, hz₀K⟩ := hz₀
  obtain ⟨V, hVo, _, hz₀V, hVext⟩ := isExtendedNormalAt_iff.mp (mem_fatouSet_iff.mp hz₀F)
  obtain ⟨R, hR⟩ := mem_filledJuliaSet_iff_exists_norm_le.mp hz₀K
  have hnorm : IsNormalFamilyOn (Set.range fun n : ℕ ↦ f^[n]) V := fun g hg ↦ by
    obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ := (isExtendedNormalOn_iff.mp hVext) g hg
    · exact ⟨φ, h, hφ, hh_diff, hh_conv⟩
    · exfalso
      obtain ⟨l, hl⟩ := ((tendstoLocallyUniformlyCoboundedOn_iff.mp hesc) {z₀}
        (singleton_subset_iff.mpr hz₀V) isCompact_singleton (R + 1)).exists
      obtain ⟨n, hn⟩ := hg (φ l)
      have hle : R + 1 ≤ ‖g (φ l) z₀‖ := hl z₀ (mem_singleton z₀)
      rw [← hn] at hle; linarith [hR n]
  have hbdd := (isNormalFamilyOn_iff_isLocallyBoundedOn hVo
    (by rintro _ ⟨n, rfl⟩; exact (hf.iterate n).differentiableOn)).mp hnorm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo z₀ hz₀V
  obtain ⟨C, hC⟩ := (TauCeti.isLocallyBoundedOn_def.mp hbdd) (closedBall z₀ (r / 2))
    ((closedBall_subset_ball (half_lt_self hr)).trans hball) (isCompact_closedBall z₀ (r / 2))
  exact ⟨ball z₀ (r / 2), ball_mem_nhds z₀ (half_pos hr), C, fun n z hz ↦
    hC ⟨f^[n], ⟨n, rfl⟩⟩ z (ball_subset_closedBall hz)⟩

/-- **Compact Fatou orbit-closure lemma**: if $f, g : \mathbb{C} \to \mathbb{C}$ commute, $f$ is
entire, $z_0 \in K(g)$, and $\overline{\{g^{[n]}(z_0) \mid n \in \mathbb{N}\}} \subseteq
\mathcal{F}(f) \cap K(f)$, then $z_0 \in K(f \circ g)$. -/
theorem filledJuliaSet_inter_subset_comp_of_closure_subset_fatouSet
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hcomm : Function.Commute f g)
    {z₀ : ℂ} (hg : z₀ ∈ filledJuliaSet g)
    (hcls : closure (Set.range fun n : ℕ ↦ g^[n] z₀) ⊆ fatouSet f ∩ filledJuliaSet f) :
    z₀ ∈ filledJuliaSet (f ∘ g) := by
  let K : Set ℂ := closure (Set.range fun n : ℕ ↦ g^[n] z₀)
  have hK_cpt : IsCompact K := (mem_filledJuliaSet_iff.mp hg).isCompact_closure
  have hcov_pt : ∀ w ∈ K, ∃ U : Set ℂ, IsOpen U ∧ w ∈ U ∧ ∃ C : ℝ,
      ∀ n : ℕ, ∀ x ∈ U, ‖f^[n] x‖ ≤ C := fun w hw ↦ by
    obtain ⟨U₀, hU₀, C, hC⟩ :=
      exists_nhds_uniform_norm_iterate_le_of_mem_fatouSet_inter_filledJuliaSet hf (hcls hw)
    obtain ⟨U, hUU₀, hUo, hwU⟩ := _root_.mem_nhds_iff.mp hU₀
    exact ⟨U, hUo, hwU, C, fun n x hx ↦ hC n x (hUU₀ hx)⟩
  choose U hUo hwU C hC using fun w : K ↦ hcov_pt w.1 w.2
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover U (fun w ↦ hUo w)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hwU ⟨z, hz⟩⟩
  have hs_ne : s.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    simpa [hne] using hs (subset_closure ⟨0, rfl⟩)
  let B : ℝ := s.sup' hs_ne C
  refine mem_filledJuliaSet_iff_exists_norm_le.mpr ⟨B, fun n ↦ ?_⟩
  rw [hcomm.comp_iterate n, Function.comp_apply]
  obtain ⟨w, hw_s, hgn_Uw⟩ := mem_iUnion₂.mp (hs (subset_closure ⟨n, rfl⟩))
  exact (hC w n _ hgn_Uw).trans (Finset.le_sup' C hw_s)

end CompactOrbitClosure

end Dynamics
