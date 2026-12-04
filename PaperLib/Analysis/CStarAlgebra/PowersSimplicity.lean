module

public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive

/-!
# Powers' Conjugate-Averaging Property, Bounded-Overlap Contraction, and $C^*$-Simplicity

This module formalizes Powers' conjugate-averaging property for discrete groups $G$, proves the
generalized bounded-overlap operator-norm contraction estimate on $\ell^2(G, \mathbb{C})$, and
derives Powers' simplicity and unique-trace theorem for the reduced group $C^*$-algebra
$C^*_r(G)$ under standard Lean axioms, together with isomorphism invariance, the trivial-group
base case, and central and finite nontrivial sharpness obstructions.

## Main declarations

* `Group.HasPowersProperty`, `Group.hasPowersProperty_def`, `Group.hasPowersProperty_iff`,
  `Group.hasPowersProperty_iff_one_le`, `Group.hasPowersProperty_iff_leftRegularCLM`,
  `MulEquiv.hasPowersProperty_iff`: Powers' conjugate-averaging property on $C^*_r(G)$ and its
  equivalent formulations and isomorphism invariance.
* `Group.norm_average_leftRegularCLM_le_of_bounded_overlap`,
  `Group.norm_average_leftRegular_le_of_bounded_overlap`: generalized bounded-overlap contraction
  bound $\bigl\lVert N^{-1} \sum_{j=1}^N \lambda(u_j) \bigr\rVert \le (\sqrt{M} + 1) / \sqrt{N}$.
* `Group.HasPowersProperty.isSimpleCStarAlgebra_reducedGroupCStar`,
  `Group.HasPowersProperty.eq_canonicalGroupTrace_of_tracial`,
  `Group.HasPowersProperty.eq_canonicalGroupTracePositive_of_isTracialState`: Powers' simplicity
  and unique-trace theorem for $C^*_r(G)$.
* `Group.hasPowersProperty_of_subsingleton`, `Group.hasPowersProperty_punit`,
  `Group.not_hasPowersProperty_of_mem_center_ne_one`,
  `Group.not_hasPowersProperty_of_commGroup`,
  `Group.not_hasPowersProperty_of_finite_nontrivial`,
  `Group.not_hasPowersProperty_zmod_two`: trivial-group base cases and central, abelian, and
  finite nontrivial sharpness counterexamples.
-/

public section

open scoped InnerProductSpace ComplexOrder

universe u v

namespace Group

/-! ### 1. Powers' Conjugate-Averaging Property and Isomorphism Invariance -/

/-- A discrete group $G$ has *Powers' property* if for every finite subset
$F \subseteq G \setminus \{1\}$ and every $\varepsilon > 0$, there exist $m \in \mathbb{N}$ and
group elements $s_0, \dots, s_m \in G$ such that the uniform conjugate average
$\frac{1}{m + 1} \sum_{j=0}^m \lambda_G(s_j g s_j^{-1})$ in $C^*_r(G)$ has operator norm
strictly less than $\varepsilon$ simultaneously for all $g \in F$. -/
def HasPowersProperty (G : Type u) [Group G] : Prop :=
  ∀ (F : Finset G), (1 : G) ∉ F → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (s : Fin (m + 1) → G),
      ∀ g ∈ F,
        ‖((m : ℂ) + 1)⁻¹ •
          ∑ j : Fin (m + 1), PaperLib.leftRegular G (s j * g * (s j)⁻¹)‖ < ε

theorem hasPowersProperty_def (G : Type u) [Group G] :
    HasPowersProperty G =
      (∀ (F : Finset G), (1 : G) ∉ F → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (s : Fin (m + 1) → G),
          ∀ g ∈ F,
            ‖((m : ℂ) + 1)⁻¹ •
              ∑ j : Fin (m + 1), PaperLib.leftRegular G (s j * g * (s j)⁻¹)‖ < ε) := by
  rfl

@[simp, grind =] theorem hasPowersProperty_iff (G : Type u) [Group G] :
    HasPowersProperty G ↔
      ∀ (F : Finset G), (1 : G) ∉ F → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (s : Fin (m + 1) → G),
          ∀ g ∈ F,
            ‖((m : ℂ) + 1)⁻¹ •
              ∑ j : Fin (m + 1), PaperLib.leftRegular G (s j * g * (s j)⁻¹)‖ < ε := by
  rfl

private lemma coe_smul_sum_leftRegular {G : Type u} [Group G] {N : ℕ} (c : ℂ) (u : Fin N → G) :
    ((c • ∑ j : Fin N, PaperLib.leftRegular G (u j) : PaperLib.ReducedGroupCStar G) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      c • ∑ j : Fin N, PaperLib.leftRegularCLM G (u j) := by
  change (PaperLib.reducedGroupCStarSubalgebra G).subtype
    (c • ∑ j : Fin N, PaperLib.leftRegular G (u j)) = _
  rw [map_smul, map_sum]
  rfl

private lemma norm_smul_sum_leftRegular {G : Type u} [Group G] {N : ℕ} (c : ℂ) (u : Fin N → G) :
    ‖c • ∑ j : Fin N, PaperLib.leftRegular G (u j)‖ =
      ‖c • ∑ j : Fin N, PaperLib.leftRegularCLM G (u j)‖ := by
  change ‖((c • ∑ j : Fin N, PaperLib.leftRegular G (u j) : PaperLib.ReducedGroupCStar G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)‖ = _
  rw [coe_smul_sum_leftRegular]

/-- Characterization of `HasPowersProperty` indexed by positive sample sizes $N \ge 1$. -/
theorem hasPowersProperty_iff_one_le (G : Type u) [Group G] :
    HasPowersProperty G ↔
      ∀ (F : Finset G), (1 : G) ∉ F → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧ ∃ s : Fin N → G,
          ∀ g ∈ F,
            ‖(N : ℂ)⁻¹ • ∑ j : Fin N, PaperLib.leftRegular G (s j * g * (s j)⁻¹)‖ < ε := by
  rw [hasPowersProperty_iff]
  constructor
  · intro hG F h1F ε hε
    obtain ⟨m, s, hs⟩ := hG F h1F ε hε
    refine ⟨m + 1, Nat.le_add_left 1 m, s, fun g hg ↦ ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hs g hg
  · intro hG F h1F ε hε
    obtain ⟨N, hN, s, hs⟩ := hG F h1F ε hε
    have hNm : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    refine ⟨N - 1, fun j ↦ s (Fin.cast hNm j), fun g hg ↦ ?_⟩
    have hcastC : ((N - 1 : ℕ) : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hNm
    have hsum : (∑ j : Fin ((N - 1) + 1),
          PaperLib.leftRegular G (s (Fin.cast hNm j) * g * (s (Fin.cast hNm j))⁻¹)) =
        ∑ k : Fin N, PaperLib.leftRegular G (s k * g * (s k)⁻¹) :=
      Equiv.sum_comp (Fin.castOrderIso hNm).toEquiv
        (fun k ↦ PaperLib.leftRegular G (s k * g * (s k)⁻¹))
    rw [hcastC, hsum]
    exact hs g hg

/-- Characterization of `HasPowersProperty` in terms of operator norms in
$\mathcal{B}(\ell^2(G, \mathbb{C}))$. -/
theorem hasPowersProperty_iff_leftRegularCLM (G : Type u) [Group G] :
    HasPowersProperty G ↔
      ∀ (F : Finset G), (1 : G) ∉ F → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (s : Fin (m + 1) → G),
          ∀ g ∈ F,
            ‖((m : ℂ) + 1)⁻¹ •
              ∑ j : Fin (m + 1), PaperLib.leftRegularCLM G (s j * g * (s j)⁻¹)‖ < ε := by
  simp only [hasPowersProperty_iff, norm_smul_sum_leftRegular]

private noncomputable def lpReindexCLM {α : Type u} {β : Type v} (σ : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : β ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun y ↦ f (σ.symm y),
        memℓp_gen (σ.symm.summable_iff.mpr ((lp.memℓp f).summable (by norm_num)))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      exact le_of_eq (congrArg (· ^ (1 / (2 : ENNReal).toReal))
        (σ.symm.tsum_eq fun x ↦ ‖f x‖ ^ (2 : ENNReal).toReal))

private lemma lpReindexCLM_apply {α : Type u} {β : Type v} (σ : α ≃ β)
    (f : lp (fun _ : α ↦ ℂ) 2) (y : β) :
    lpReindexCLM σ f y = f (σ.symm y) := rfl

private lemma norm_lpReindexCLM_apply {α : Type u} {β : Type v} (σ : α ≃ β)
    (f : lp (fun _ : α ↦ ℂ) 2) :
    ‖lpReindexCLM σ f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
    (σ.symm.tsum_eq fun x ↦ ‖f x‖ ^ (2 : ENNReal).toReal)

private lemma lpReindexCLM_conj_leftRegularCLM {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (g : G) :
    lpReindexCLM e.toEquiv ∘L PaperLib.leftRegularCLM G g ∘L lpReindexCLM e.symm.toEquiv =
      PaperLib.leftRegularCLM H (e g) := by
  ext η h
  change η (e (g⁻¹ * e.symm h)) = η ((e g)⁻¹ * h)
  rw [map_mul, map_inv, e.apply_symm_apply]

private theorem HasPowersProperty.map {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : HasPowersProperty G) (e : G ≃* H) : HasPowersProperty H := by
  rw [hasPowersProperty_iff_leftRegularCLM] at hG ⊢
  intro F h1F ε hε
  let F' : Finset G := F.map e.symm.toEquiv.toEmbedding
  have h1F' : (1 : G) ∉ F' := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hxF, hx1⟩
    have hx : x = 1 := by
      simpa using congrArg e hx1
    exact h1F (hx ▸ hxF)
  obtain ⟨m, s, hs⟩ := hG F' h1F' ε hε
  refine ⟨m, fun j ↦ e (s j), fun h hhF ↦ ?_⟩
  let g : G := e.symm h
  have hgF' : g ∈ F' := Finset.mem_map.mpr ⟨h, hhF, rfl⟩
  let T := ((m : ℂ) + 1)⁻¹ • ∑ j : Fin (m + 1), PaperLib.leftRegularCLM G (s j * g * (s j)⁻¹)
  let T' := ((m : ℂ) + 1)⁻¹ •
    ∑ j : Fin (m + 1), PaperLib.leftRegularCLM H (e (s j) * h * (e (s j))⁻¹)
  have hTT' : ∀ η : lp (fun _ : H ↦ ℂ) 2,
      T' η = lpReindexCLM e.toEquiv (T (lpReindexCLM e.symm.toEquiv η)) := fun η ↦ by
    simp only [T, T', smul_apply, sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : e (s j * g * (s j)⁻¹) = e (s j) * h * (e (s j))⁻¹ := by
      simp [g, map_mul, map_inv]
    rw [← heq, ← lpReindexCLM_conj_leftRegularCLM]
    rfl
  have hnorm : ‖T'‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun η ↦ ?_
    rw [hTT', norm_lpReindexCLM_apply]
    calc ‖T (lpReindexCLM e.symm.toEquiv η)‖
        ≤ ‖T‖ * ‖lpReindexCLM e.symm.toEquiv η‖ := T.le_opNorm _
      _ = ‖T‖ * ‖η‖ := by rw [norm_lpReindexCLM_apply]
  exact lt_of_le_of_lt hnorm (hs g hgF')

/-! ### 2. Generalized Bounded-Overlap Contraction Estimate -/

private noncomputable def lpRestrict {G : Type u} (S : Set G) [DecidablePred (· ∈ S)]
    (ξ : lp (fun _ : G ↦ ℂ) 2) : lp (fun _ : G ↦ ℂ) 2 :=
  ⟨fun x ↦ if x ∈ S then ξ x else 0,
    memℓp_gen (((lp.memℓp ξ).summable (by norm_num)).of_nonneg_of_le
      (fun _ ↦ by positivity)
      (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]))⟩

private lemma lpRestrict_apply {G : Type u} (S : Set G) [DecidablePred (· ∈ S)]
    (ξ : lp (fun _ : G ↦ ℂ) 2) (x : G) :
    lpRestrict S ξ x = if x ∈ S then ξ x else 0 := rfl

private lemma lpRestrict_add_compl {G : Type u} (S : Set G) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ Sᶜ)] (ξ : lp (fun _ : G ↦ ℂ) 2) :
    lpRestrict S ξ + lpRestrict Sᶜ ξ = ξ := by
  ext x
  change (if x ∈ S then ξ x else 0) + (if x ∈ Sᶜ then ξ x else 0) = ξ x
  by_cases hx : x ∈ S <;> simp [hx]

private lemma norm_sq_lp_eq_tsum {G : Type u} (v : lp (fun _ : G ↦ ℂ) 2) :
    ‖v‖ ^ 2 = ∑' x : G, ‖v x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  have hp : (2 : ENNReal).toReal = 2 := by norm_num
  rw [hp, Real.rpow_two] at h
  simpa only [Real.rpow_two] using h

private lemma summable_norm_sq_lp {G : Type u} (v : lp (fun _ : G ↦ ℂ) 2) :
    Summable (fun x : G ↦ ‖v x‖ ^ 2) := by
  have h := (lp.memℓp v).summable (by norm_num)
  have hp : (2 : ENNReal).toReal = 2 := by norm_num
  rw [hp] at h
  simpa only [Real.rpow_two] using h

private lemma norm_lpRestrict_le {G : Type u} (S : Set G) [DecidablePred (· ∈ S)]
    (ξ : lp (fun _ : G ↦ ℂ) 2) :
    ‖lpRestrict S ξ‖ ≤ ‖ξ‖ := by
  have hsq : ‖lpRestrict S ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum]
    refine (summable_norm_sq_lp _).tsum_le_tsum (fun x ↦ ?_) (summable_norm_sq_lp ξ)
    rw [lpRestrict_apply]
    by_cases hx : x ∈ S <;> simp [hx]
  nlinarith [norm_nonneg (lpRestrict S ξ), norm_nonneg ξ]

private lemma norm_sum_sq_of_pairwise_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} (s : Finset ι) (v : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have hinner : ⟪v a, ∑ j ∈ t, v j⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ horth a (Finset.mem_insert_self a t) j
        (Finset.mem_insert_of_mem hj) (fun haj ↦ hat (haj ▸ hj))
    have hadd := @norm_add_sq ℂ H _ _ _ (v a) (∑ j ∈ t, v j)
    rw [hinner, map_zero, mul_zero, add_zero,
      ih (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)] at hadd
    linarith

/-- Generalized bounded-overlap contraction estimate in $\mathcal{B}(\ell^2(G, \mathbb{C}))$: if
$u_1, \dots, u_N \in G$ map each complement $G \setminus C_j$ into pairwise disjoint target sets
$D_j \subseteq G$ and every $x \in G$ belongs to at most $M$ of the exceptional sets $C_j$, then
$\bigl\lVert N^{-1} \sum_{j=1}^N \lambda_G(u_j) \bigr\rVert \le (\sqrt{M} + 1) / \sqrt{N}$. -/
theorem norm_average_leftRegularCLM_le_of_bounded_overlap {G : Type u} [Group G] {N M : ℕ}
    (hN : 1 ≤ N) (u : Fin N → G) (C D : Fin N → Set G)
    (hmap : ∀ (j : Fin N) (x : G), x ∉ C j → u j * x ∈ D j)
    (hoverlap : ∀ x : G, ({j : Fin N | x ∈ C j}).ncard ≤ M)
    (hdisj : Pairwise fun i j : Fin N ↦ Disjoint (D i) (D j)) :
    ‖(N : ℂ)⁻¹ • ∑ j : Fin N, PaperLib.leftRegularCLM G (u j)‖ ≤
      (Real.sqrt M + 1) / Real.sqrt N := by
  classical
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  let p : Fin N → lp (fun _ : G ↦ ℂ) 2 := fun j ↦ lpRestrict (C j) ξ
  let q : Fin N → lp (fun _ : G ↦ ℂ) 2 := fun j ↦ lpRestrict (C j)ᶜ ξ
  let v : Fin N → lp (fun _ : G ↦ ℂ) 2 := fun j ↦ PaperLib.leftRegularCLM G (u j) (q j)
  have hsplit : (∑ j : Fin N, PaperLib.leftRegularCLM G (u j) ξ) =
      (∑ j : Fin N, PaperLib.leftRegularCLM G (u j) (p j)) + ∑ j : Fin N, v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_add, lpRestrict_add_compl (C j) ξ]
  -- First sum: Cauchy-Schwarz and bounded overlap M
  have hfirst_sq : ∑ j : Fin N, ‖p j‖ ^ 2 ≤ (M : ℝ) * ‖ξ‖ ^ 2 := by
    simp only [norm_sq_lp_eq_tsum]
    rw [← Summable.tsum_finsetSum (fun j _ ↦ summable_norm_sq_lp (p j))]
    have hpt : ∀ x : G, ∑ j : Fin N, ‖p j x‖ ^ 2 ≤ (M : ℝ) * ‖ξ x‖ ^ 2 := fun x ↦ by
      have hrew : (∑ j : Fin N, ‖p j x‖ ^ 2) =
          ((Finset.univ.filter fun j : Fin N ↦ x ∈ C j).card : ℝ) * ‖ξ x‖ ^ 2 := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [p, lpRestrict_apply]
        by_cases hx : x ∈ C j <;> simp [hx]
      have hcard : (Finset.univ.filter fun j : Fin N ↦ x ∈ C j).card ≤ M := by
        have heq : ({j : Fin N | x ∈ C j}).ncard =
            (Finset.univ.filter fun j : Fin N ↦ x ∈ C j).card := by
          rw [Set.ncard_eq_toFinset_card']
          congr 1; ext j; simp
        exact heq ▸ hoverlap x
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    have hsum_le := (summable_sum fun j _ ↦ summable_norm_sq_lp (p j)).tsum_le_tsum hpt
      ((summable_norm_sq_lp ξ).mul_left (M : ℝ))
    rwa [tsum_mul_left] at hsum_le
  have hfirst : ‖∑ j : Fin N, PaperLib.leftRegularCLM G (u j) (p j)‖ ≤
      Real.sqrt M * Real.sqrt N * ‖ξ‖ := by
    have hcs_sq : (∑ j : Fin N, ‖p j‖) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, ‖p j‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
        (fun j : Fin N ↦ ‖p j‖)
      simpa using hcs
    have hbound_sq : (∑ j : Fin N, ‖p j‖) ^ 2 ≤ (Real.sqrt M * Real.sqrt N * ‖ξ‖) ^ 2 := by
      calc (∑ j : Fin N, ‖p j‖) ^ 2
          ≤ (N : ℝ) * ∑ j : Fin N, ‖p j‖ ^ 2 := hcs_sq
        _ ≤ (N : ℝ) * ((M : ℝ) * ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hfirst_sq (Nat.cast_nonneg N)
        _ = (Real.sqrt M * Real.sqrt N * ‖ξ‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M),
              Real.sq_sqrt (Nat.cast_nonneg N)]
            ring
    have hsum_le : ∑ j : Fin N, ‖p j‖ ≤ Real.sqrt M * Real.sqrt N * ‖ξ‖ := by
      have h0 : 0 ≤ Real.sqrt M * Real.sqrt N * ‖ξ‖ := by positivity
      nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (p j))]
    calc ‖∑ j : Fin N, PaperLib.leftRegularCLM G (u j) (p j)‖
        ≤ ∑ j : Fin N, ‖PaperLib.leftRegularCLM G (u j) (p j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, ‖p j‖ := by simp [PaperLib.norm_leftRegularCLM_apply]
      _ ≤ Real.sqrt M * Real.sqrt N * ‖ξ‖ := hsum_le
  -- Second sum: pairwise orthogonality on disjoint target sets D j
  have hv_supp : ∀ (j : Fin N) (y : G), y ∉ D j → v j y = 0 := fun j y hyD ↦ by
    simp only [v, q, PaperLib.leftRegularCLM_apply, lpRestrict_apply, Set.mem_compl_iff]
    by_cases hxc : (u j)⁻¹ * y ∈ C j
    · simp [hxc]
    · exfalso
      exact hyD (by simpa using hmap j ((u j)⁻¹ * y) hxc)
  have hv_orth : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
      i ≠ j → ⟪v i, v j⟫_ℂ = 0 := fun i _ j _ hij ↦ by
    rw [lp.inner_eq_tsum]
    have hzero : ∀ y : G, ⟪v i y, v j y⟫_ℂ = 0 := fun y ↦ by
      by_cases hyi : y ∈ D i
      · simp [hv_supp j y (Set.disjoint_left.mp (hdisj hij) hyi)]
      · simp [hv_supp i y hyi]
    simp only [hzero, tsum_zero]
  have hsecond : ‖∑ j : Fin N, v j‖ ≤ Real.sqrt N * ‖ξ‖ := by
    have hpyth : ‖∑ j : Fin N, v j‖ ^ 2 ≤ (Real.sqrt N * ‖ξ‖) ^ 2 := by
      rw [norm_sum_sq_of_pairwise_orthogonal Finset.univ v hv_orth]
      calc ∑ j : Fin N, ‖v j‖ ^ 2
          ≤ ∑ _ : Fin N, ‖ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hvj : ‖v j‖ ≤ ‖ξ‖ := by
              rw [PaperLib.norm_leftRegularCLM_apply]
              exact norm_lpRestrict_le (C j)ᶜ ξ
            nlinarith [norm_nonneg (v j), norm_nonneg ξ]
        _ = (N : ℝ) * ‖ξ‖ ^ 2 := by simp
        _ = (Real.sqrt N * ‖ξ‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have h0 : 0 ≤ Real.sqrt N * ‖ξ‖ := by positivity
    nlinarith [norm_nonneg (∑ j : Fin N, v j)]
  -- Combine both bounds and normalize by N = (Real.sqrt N) ^ 2
  have htotal : ‖∑ j : Fin N, PaperLib.leftRegularCLM G (u j) ξ‖ ≤
      (Real.sqrt M + 1) * Real.sqrt N * ‖ξ‖ := by
    rw [hsplit]
    calc ‖(∑ j : Fin N, PaperLib.leftRegularCLM G (u j) (p j)) + ∑ j : Fin N, v j‖
        ≤ ‖∑ j : Fin N, PaperLib.leftRegularCLM G (u j) (p j)‖ + ‖∑ j : Fin N, v j‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt M * Real.sqrt N * ‖ξ‖ + Real.sqrt N * ‖ξ‖ := add_le_add hfirst hsecond
      _ = (Real.sqrt M + 1) * Real.sqrt N * ‖ξ‖ := by ring
  simp only [smul_apply, sum_apply, norm_smul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, PaperLib.leftRegularCLM G (u j) ξ‖
      ≤ (N : ℝ)⁻¹ * ((Real.sqrt M + 1) * Real.sqrt N * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (Real.sqrt M + 1) / Real.sqrt N * ‖ξ‖ := by
        have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
        have hsqrt_ne : Real.sqrt N ≠ 0 := ne_of_gt hsqrtN_pos
        field_simp [hN_ne, hsqrt_ne]
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Generalized bounded-overlap contraction estimate in the reduced group $C^*$-algebra
$C^*_r(G)$. -/
theorem norm_average_leftRegular_le_of_bounded_overlap {G : Type u} [Group G] {N M : ℕ}
    (hN : 1 ≤ N) (u : Fin N → G) (C D : Fin N → Set G)
    (hmap : ∀ (j : Fin N) (x : G), x ∉ C j → u j * x ∈ D j)
    (hoverlap : ∀ x : G, ({j : Fin N | x ∈ C j}).ncard ≤ M)
    (hdisj : Pairwise fun i j : Fin N ↦ Disjoint (D i) (D j)) :
    ‖(N : ℂ)⁻¹ • ∑ j : Fin N, PaperLib.leftRegular G (u j)‖ ≤
      (Real.sqrt M + 1) / Real.sqrt N := by
  rw [norm_smul_sum_leftRegular]
  exact norm_average_leftRegularCLM_le_of_bounded_overlap hN u C D hmap hoverlap hdisj

/-! ### 3. Powers' Simplicity and Unique-Trace Theorem -/

private lemma adjoin_leftRegularCLM_le_span (G : Type u) [Group G] :
    (StarAlgebra.adjoin ℂ (Set.range (PaperLib.leftRegularCLM G)) :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) ⊆
      (Submodule.span ℂ (Set.range (PaperLib.leftRegularCLM G)) :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) := by
  let S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    { carrier := Submodule.span ℂ (Set.range (PaperLib.leftRegularCLM G))
      add_mem' := Submodule.add_mem _
      one_mem' := Submodule.subset_span ⟨1, PaperLib.leftRegularCLM_one G⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) ha
        subst hg
        refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hb
        subst hk
        exact PaperLib.leftRegularCLM_mul g k ▸ Submodule.subset_span ⟨g * k, rfl⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, PaperLib.leftRegularCLM_one G⟩)
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [star_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hx) ha
        subst hg; rw [PaperLib.star_leftRegularCLM]
        exact Submodule.subset_span ⟨g⁻¹, rfl⟩ }
  exact StarAlgebra.adjoin_le (S := S) (fun _ hx ↦ Submodule.subset_span hx)

private lemma exists_finset_sum_leftRegular_approx {G : Type u} [Group G]
    (a : PaperLib.ReducedGroupCStar G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset G) (c : G → ℂ),
      (1 : G) ∈ S ∧ ‖a - ∑ g ∈ S, c g • PaperLib.leftRegular G g‖ < δ := by
  classical
  have ha_cl : a.1 ∈ closure
      (StarAlgebra.adjoin ℂ (Set.range (PaperLib.leftRegularCLM G)) :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) := a.2
  obtain ⟨y, hy_adj, hy_dist⟩ := Metric.mem_closure_iff.mp ha_cl δ hδ
  have hy_span := adjoin_leftRegularCLM_le_span G hy_adj
  obtain ⟨c₀, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
  let S : Finset G := insert 1 c₀.support
  refine ⟨S, c₀, Finset.mem_insert_self 1 c₀.support, ?_⟩
  have hcoe : ((a - ∑ g ∈ S, c₀ g • PaperLib.leftRegular G g : PaperLib.ReducedGroupCStar G) :
      lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      a.1 - c₀.sum (fun g z ↦ z • PaperLib.leftRegularCLM G g) := by
    change a.1 - (PaperLib.reducedGroupCStarSubalgebra G).subtype
      (∑ g ∈ S, c₀ g • PaperLib.leftRegular G g) = _
    rw [map_sum, Finsupp.sum]
    congr 1
    dsimp only [S]
    by_cases h1 : (1 : G) ∈ c₀.support
    · rw [Finset.insert_eq_of_mem h1]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul]; rfl
    · rw [Finset.sum_insert h1, map_smul, Finsupp.notMem_support_iff.mp h1, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul]; rfl
  have hnorm_eq : ‖a - ∑ g ∈ S, c₀ g • PaperLib.leftRegular G g‖ =
      ‖a.1 - c₀.sum (fun g z ↦ z • PaperLib.leftRegularCLM G g)‖ := by
    change ‖((a - ∑ g ∈ S, c₀ g • PaperLib.leftRegular G g : PaperLib.ReducedGroupCStar G) :
      lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)‖ = _
    rw [hcoe]
  rw [hnorm_eq, ← dist_eq_norm]
  exact hy_dist

private lemma norm_canonicalGroupTrace_le {G : Type u} [Group G]
    (z : PaperLib.ReducedGroupCStar G) :
    ‖PaperLib.canonicalGroupTrace G z‖ ≤ ‖z‖ := by
  rw [PaperLib.canonicalGroupTrace_apply]
  calc ‖⟪PaperLib.ell2Basis G 1, z.1 (PaperLib.ell2Basis G 1)⟫_ℂ‖
      ≤ ‖PaperLib.ell2Basis G 1‖ * ‖z.1 (PaperLib.ell2Basis G 1)‖ := norm_inner_le_norm _ _
    _ ≤ ‖PaperLib.ell2Basis G 1‖ * (‖z.1‖ * ‖PaperLib.ell2Basis G 1‖) :=
        mul_le_mul_of_nonneg_left (z.1.le_opNorm _) (norm_nonneg _)
    _ = ‖z‖ := by rw [PaperLib.norm_ell2Basis, one_mul, mul_one]; rfl

private lemma norm_leftRegular_le_one {G : Type u} [Group G] (g : G) :
    ‖PaperLib.leftRegular G g‖ ≤ 1 := by
  change ‖PaperLib.leftRegularCLM G g‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul, PaperLib.norm_leftRegularCLM_apply]

private noncomputable def conjAvg {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G)
    (z : PaperLib.ReducedGroupCStar G) : PaperLib.ReducedGroupCStar G :=
  ((m : ℂ) + 1)⁻¹ •
    ∑ j : Fin (m + 1),
      PaperLib.leftRegular G (s j) * z * star (PaperLib.leftRegular G (s j))

private lemma conjAvg_one {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G) :
    conjAvg s (1 : PaperLib.ReducedGroupCStar G) = 1 := by
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hunit : ∀ j : Fin (m + 1),
      PaperLib.leftRegular G (s j) * 1 * star (PaperLib.leftRegular G (s j)) = 1 := fun j ↦ by
    rw [mul_one, PaperLib.star_leftRegular, ← PaperLib.leftRegular_mul, mul_inv_cancel,
      PaperLib.leftRegular_one]
  simp only [conjAvg, hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hm,
    one_smul]

private lemma conjAvg_add {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G)
    (x y : PaperLib.ReducedGroupCStar G) :
    conjAvg s (x + y) = conjAvg s x + conjAvg s y := by
  simp only [conjAvg, mul_add, add_mul, Finset.sum_add_distrib, smul_add]

private lemma conjAvg_sub {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G)
    (x y : PaperLib.ReducedGroupCStar G) :
    conjAvg s (x - y) = conjAvg s x - conjAvg s y := by
  simp only [conjAvg, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]

private lemma conjAvg_smul {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G)
    (c : ℂ) (x : PaperLib.ReducedGroupCStar G) :
    conjAvg s (c • x) = c • conjAvg s x := by
  simp only [conjAvg, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  rw [smul_comm]

private lemma conjAvg_leftRegular {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G) (g : G) :
    conjAvg s (PaperLib.leftRegular G g) =
      ((m : ℂ) + 1)⁻¹ • ∑ j : Fin (m + 1), PaperLib.leftRegular G (s j * g * (s j)⁻¹) := by
  simp only [conjAvg, PaperLib.star_leftRegular, ← PaperLib.leftRegular_mul]

private lemma norm_conjAvg_le {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G)
    (z : PaperLib.ReducedGroupCStar G) :
    ‖conjAvg s z‖ ≤ ‖z‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnorm_c : ‖((m : ℂ) + 1)⁻¹‖ = ((m : ℝ) + 1)⁻¹ := by
    have hcast : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [norm_inv, hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [conjAvg, norm_smul, hnorm_c]
  have hsum : ‖∑ j : Fin (m + 1),
        PaperLib.leftRegular G (s j) * z * star (PaperLib.leftRegular G (s j))‖ ≤
      ((m : ℝ) + 1) * ‖z‖ := by
    calc ‖∑ j : Fin (m + 1),
            PaperLib.leftRegular G (s j) * z * star (PaperLib.leftRegular G (s j))‖
        ≤ ∑ j : Fin (m + 1),
            ‖PaperLib.leftRegular G (s j) * z * star (PaperLib.leftRegular G (s j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin (m + 1), ‖z‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [PaperLib.star_leftRegular]
          calc ‖PaperLib.leftRegular G (s j) * z * PaperLib.leftRegular G (s j)⁻¹‖
              ≤ ‖PaperLib.leftRegular G (s j) * z‖ * ‖PaperLib.leftRegular G (s j)⁻¹‖ :=
                norm_mul_le _ _
            _ ≤ (‖PaperLib.leftRegular G (s j)‖ * ‖z‖) * 1 :=
                mul_le_mul (norm_mul_le _ _) (norm_leftRegular_le_one _) (norm_nonneg _)
                  (by positivity)
            _ ≤ (1 * ‖z‖) * 1 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (norm_leftRegular_le_one _) (norm_nonneg z))
                  zero_le_one
            _ = ‖z‖ := by ring
      _ = ((m : ℝ) + 1) * ‖z‖ := by simp [Nat.cast_add, Nat.cast_one]
  calc ((m : ℝ) + 1)⁻¹ *
        ‖∑ j : Fin (m + 1),
          PaperLib.leftRegular G (s j) * z * star (PaperLib.leftRegular G (s j))‖
      ≤ ((m : ℝ) + 1)⁻¹ * (((m : ℝ) + 1) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖z‖ := inv_mul_cancel_left₀ (ne_of_gt hm_pos) ‖z‖

private lemma smul_mem_twoSidedIdeal {A : Type*} [CStarAlgebra A] (I : TwoSidedIdeal A)
    (c : ℂ) {x : A} (hx : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left (algebraMap ℂ A c) x hx

private lemma conjAvg_mem_twoSidedIdeal {G : Type u} [Group G] {m : ℕ} (s : Fin (m + 1) → G)
    (I : TwoSidedIdeal (PaperLib.ReducedGroupCStar G)) {a : PaperLib.ReducedGroupCStar G}
    (ha : a ∈ I) : conjAvg s a ∈ I := by
  refine smul_mem_twoSidedIdeal I _ ?_
  exact sum_mem fun j _ ↦ I.mul_mem_right _ _ (I.mul_mem_left _ _ ha)

/-- **Powers' simplicity theorem**: if a discrete group $G$ satisfies `HasPowersProperty G`, then
its reduced group $C^*$-algebra $C^*_r(G)$ is a simple $C^*$-algebra. -/
theorem HasPowersProperty.isSimpleCStarAlgebra_reducedGroupCStar {G : Type u} [Group G]
    (hG : HasPowersProperty G) :
    CStarAlgebra.IsSimpleCStarAlgebra (PaperLib.ReducedGroupCStar G) := by
  classical
  rw [CStarAlgebra.isSimpleCStarAlgebra_iff]
  have hnt : Nontrivial (PaperLib.ReducedGroupCStar G) :=
    ⟨0, 1, fun h01 ↦ zero_ne_one (α := ℂ) (by
      simpa using congrArg (PaperLib.canonicalGroupTrace G) h01)⟩
  refine ⟨hnt, fun I _ ↦ (eq_or_ne I ⊥).imp_right fun hI ↦ ?_⟩
  have ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h; push Not at h
    exact hI (TwoSidedIdeal.ext fun y ↦ ⟨fun hy ↦ by simp [h y hy], fun hy ↦ by
      rw [TwoSidedIdeal.mem_bot] at hy; exact hy.symm ▸ I.zero_mem⟩)
  let t : ℂ := PaperLib.canonicalGroupTrace G (star x * x)
  have ht0 : t ≠ 0 := fun ht ↦ hx0 (PaperLib.canonicalGroupTrace_star_mul_self_eq_zero_iff.mp ht)
  let a : PaperLib.ReducedGroupCStar G := t⁻¹ • (star x * x)
  have haI : a ∈ I := smul_mem_twoSidedIdeal I t⁻¹ (I.mul_mem_left (star x) x hxI)
  have htr_a : PaperLib.canonicalGroupTrace G a = 1 := by
    simp [a, t, smul_eq_mul, inv_mul_cancel₀ ht0]
  obtain ⟨S, c, h1S, ha_approx⟩ :=
    exists_finset_sum_leftRegular_approx a (show (0 : ℝ) < 1 / 3 by norm_num)
  let F : Finset G := S.erase 1
  let a₀ : PaperLib.ReducedGroupCStar G := ∑ g ∈ S, c g • PaperLib.leftRegular G g
  have ha₀_split : a₀ = c 1 • 1 + ∑ g ∈ F, c g • PaperLib.leftRegular G g := by
    dsimp [a₀, F]
    rw [← Finset.add_sum_erase S _ h1S, PaperLib.leftRegular_one]
  have htr_a₀ : PaperLib.canonicalGroupTrace G a₀ = c 1 := by
    rw [ha₀_split, map_add, map_smul, PaperLib.canonicalGroupTrace_one, smul_eq_mul, mul_one,
      map_sum]
    suffices ∑ g ∈ F, PaperLib.canonicalGroupTrace G (c g • PaperLib.leftRegular G g) = 0 by
      rw [this, add_zero]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [map_smul, PaperLib.canonicalGroupTrace_leftRegular_of_ne (Finset.ne_of_mem_erase hg),
      smul_zero]
  have hc1_sub : ‖(1 : ℂ) - c 1‖ < 1 / 3 := by
    have hdiff : (1 : ℂ) - c 1 = PaperLib.canonicalGroupTrace G (a - a₀) := by
      rw [map_sub, htr_a, htr_a₀]
    rw [hdiff]
    exact lt_of_le_of_lt (norm_canonicalGroupTrace_le (a - a₀)) ha_approx
  have hc1_gt : (2 : ℝ) / 3 < ‖c 1‖ := by
    have hrev : ‖(1 : ℂ)‖ - ‖c 1‖ ≤ ‖(1 : ℂ) - c 1‖ := norm_sub_norm_le 1 (c 1)
    rw [norm_one] at hrev
    linarith
  have hc1_ne : c 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let K : ℝ := 1 + ∑ g ∈ F, ‖c g‖
  have hK_pos : 0 < K := by
    have hsum_nn : 0 ≤ ∑ g ∈ F, ‖c g‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  obtain ⟨m, s, hs⟩ := hG F (Finset.notMem_erase 1 S) (1 / (6 * K)) (by positivity)
  have hconj_a₀ : ‖conjAvg s a₀ - c 1 • 1‖ ≤ 1 / 6 := by
    have hrew : conjAvg s a₀ - c 1 • 1 =
        ∑ g ∈ F, c g • conjAvg s (PaperLib.leftRegular G g) := by
      rw [ha₀_split, conjAvg_add, conjAvg_smul, conjAvg_one, add_sub_cancel_left]
      induction F using Finset.induction_on with
      | empty =>
        simp [conjAvg]
      | insert g T hgT ih =>
        rw [Finset.sum_insert hgT, Finset.sum_insert hgT, conjAvg_add, conjAvg_smul, ih]
    rw [hrew]
    calc ‖∑ g ∈ F, c g • conjAvg s (PaperLib.leftRegular G g)‖
        ≤ ∑ g ∈ F, ‖c g • conjAvg s (PaperLib.leftRegular G g)‖ := norm_sum_le _ _
      _ = ∑ g ∈ F, ‖c g‖ * ‖conjAvg s (PaperLib.leftRegular G g)‖ := by simp [norm_smul]
      _ ≤ ∑ g ∈ F, ‖c g‖ * (1 / (6 * K)) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          rw [conjAvg_leftRegular]
          exact mul_le_mul_of_nonneg_left (le_of_lt (hs g hg)) (norm_nonneg _)
      _ = (∑ g ∈ F, ‖c g‖) * (1 / (6 * K)) := (Finset.sum_mul _ _ _).symm
      _ ≤ K * (1 / (6 * K)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [K]; linarith
      _ = 1 / 6 := by field_simp [ne_of_gt hK_pos]
  have hconj_a : ‖conjAvg s a - c 1 • 1‖ < 1 / 2 := by
    have hsplit_a : conjAvg s a - c 1 • 1 =
        conjAvg s (a - a₀) + (conjAvg s a₀ - c 1 • 1) := by
      rw [conjAvg_sub, sub_add_sub_cancel]
    rw [hsplit_a]
    calc ‖conjAvg s (a - a₀) + (conjAvg s a₀ - c 1 • 1)‖
        ≤ ‖conjAvg s (a - a₀)‖ + ‖conjAvg s a₀ - c 1 • 1‖ := norm_add_le _ _
      _ ≤ ‖a - a₀‖ + 1 / 6 := add_le_add (norm_conjAvg_le s (a - a₀)) hconj_a₀
      _ < 1 / 3 + 1 / 6 := by linarith
      _ = 1 / 2 := by norm_num
  let w : PaperLib.ReducedGroupCStar G := (c 1)⁻¹ • conjAvg s a
  have hwI : w ∈ I := smul_mem_twoSidedIdeal I (c 1)⁻¹ (conjAvg_mem_twoSidedIdeal s I haI)
  have hw_lt_one : ‖1 - w‖ < 1 := by
    have h1w : 1 - w = -((c 1)⁻¹ • (conjAvg s a - c 1 • 1)) := by
      dsimp [w]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc1_ne, one_smul, neg_sub]
    rw [h1w, norm_neg, norm_smul, norm_inv]
    have hinv_lt : ‖c 1‖⁻¹ < 3 / 2 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]
      linarith
    calc ‖c 1‖⁻¹ * ‖conjAvg s a - c 1 • 1‖
        ≤ ‖c 1‖⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left (le_of_lt hconj_a) (by positivity)
      _ < (3 / 2) * (1 / 2) := by linarith
      _ = 3 / 4 := by norm_num
      _ < 1 := by norm_num
  have hw_unit : IsUnit w := by
    simpa [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hw_lt_one
  rcases hw_unit with ⟨u, hu⟩
  have h1I : (1 : PaperLib.ReducedGroupCStar G) ∈ I := by
    have hmul : (↑u⁻¹ : PaperLib.ReducedGroupCStar G) * w = 1 := by
      rw [← hu, Units.inv_mul]
    rw [← hmul]
    exact I.mul_mem_left (↑u⁻¹) w hwI
  exact TwoSidedIdeal.ext fun z ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left z 1 h1I⟩

/-- **Powers' unique-trace theorem**: if a discrete group $G$ satisfies `HasPowersProperty G`,
then every continuous tracial linear functional $\varphi : C^*_r(G) \to \mathbb{C}$ with
$\varphi(1) = 1$ equals `PaperLib.canonicalGroupTrace G`. -/
theorem HasPowersProperty.eq_canonicalGroupTrace_of_tracial {G : Type u} [Group G]
    (hG : HasPowersProperty G) (φ : PaperLib.ReducedGroupCStar G →L[ℂ] ℂ)
    (h1 : φ 1 = 1) (htr : ∀ x y, φ (x * y) = φ (y * x)) :
    φ = PaperLib.canonicalGroupTrace G := by
  have hgen : ∀ g : G,
      φ (PaperLib.leftRegular G g) = PaperLib.canonicalGroupTrace G (PaperLib.leftRegular G g) := by
    intro g
    by_cases hg1 : g = 1
    · subst hg1
      rw [PaperLib.leftRegular_one, h1, PaperLib.canonicalGroupTrace_one]
    · rw [PaperLib.canonicalGroupTrace_leftRegular_of_ne hg1]
      have hconj : ∀ k : G,
          φ (PaperLib.leftRegular G (k * g * k⁻¹)) = φ (PaperLib.leftRegular G g) := fun k ↦ by
        rw [PaperLib.leftRegular_mul, PaperLib.leftRegular_mul, htr, ← mul_assoc,
          ← PaperLib.leftRegular_mul, inv_mul_cancel, PaperLib.leftRegular_one, one_mul]
      by_contra hne
      have hpos : 0 < ‖φ (PaperLib.leftRegular G g)‖ := norm_pos_iff.mpr hne
      let ε : ℝ := ‖φ (PaperLib.leftRegular G g)‖ / (‖φ‖ + 1)
      have hε : 0 < ε := div_pos hpos (by positivity)
      have h1_notMem : (1 : G) ∉ ({g} : Finset G) := by simp [Ne.symm hg1]
      obtain ⟨m, s, hs⟩ := hG {g} h1_notMem ε hε
      let avg := ((m : ℂ) + 1)⁻¹ • ∑ j : Fin (m + 1), PaperLib.leftRegular G (s j * g * (s j)⁻¹)
      have hφ_avg : φ avg = φ (PaperLib.leftRegular G g) := by
        have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        simp only [avg, map_smul, map_sum, hconj, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one, smul_smul,
          inv_mul_cancel₀ hm, one_smul]
      have hle : ‖φ (PaperLib.leftRegular G g)‖ ≤ ‖φ‖ * ε := by
        calc ‖φ (PaperLib.leftRegular G g)‖
            = ‖φ avg‖ := by rw [hφ_avg]
          _ ≤ ‖φ‖ * ‖avg‖ := φ.le_opNorm avg
          _ ≤ ‖φ‖ * ε :=
              mul_le_mul_of_nonneg_left (le_of_lt (hs g (Finset.mem_singleton_self g)))
                (norm_nonneg φ)
      have hlt : ‖φ‖ * ε < ‖φ (PaperLib.leftRegular G g)‖ := by
        dsimp [ε]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      linarith
  ext x
  let ψ : PaperLib.ReducedGroupCStar G →L[ℂ] ℂ := φ - PaperLib.canonicalGroupTrace G
  suffices ψ x = 0 by exact sub_eq_zero.mp this
  by_contra hx0
  have hpos : 0 < ‖ψ x‖ := norm_pos_iff.mpr hx0
  let δ : ℝ := ‖ψ x‖ / (‖ψ‖ + 1)
  have hδ : 0 < δ := div_pos hpos (by positivity)
  obtain ⟨S, c, _, happrox⟩ := exists_finset_sum_leftRegular_approx x hδ
  have hψ_sum : ψ (∑ g ∈ S, c g • PaperLib.leftRegular G g) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    simp [ψ, hgen g]
  have hle : ‖ψ x‖ ≤ ‖ψ‖ * δ := by
    calc ‖ψ x‖
        = ‖ψ (x - ∑ g ∈ S, c g • PaperLib.leftRegular G g)‖ := by
          rw [map_sub, hψ_sum, sub_zero]
      _ ≤ ‖ψ‖ * ‖x - ∑ g ∈ S, c g • PaperLib.leftRegular G g‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * δ := mul_le_mul_of_nonneg_left (le_of_lt happrox) (norm_nonneg ψ)
  have hlt : ‖ψ‖ * δ < ‖ψ x‖ := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- If a discrete group $G$ satisfies `HasPowersProperty G`, then
`PaperLib.canonicalGroupTracePositive G` is the unique tracial state on $C^*_r(G)$. -/
theorem HasPowersProperty.eq_canonicalGroupTracePositive_of_isTracialState {G : Type u} [Group G]
    (hG : HasPowersProperty G) (τ : PaperLib.ReducedGroupCStar G →ₚ[ℂ] ℂ)
    (hτ : τ.IsTracialState) :
    τ = PaperLib.canonicalGroupTracePositive G := by
  let φ : PaperLib.ReducedGroupCStar G →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
  have hφ : φ = PaperLib.canonicalGroupTrace G :=
    hG.eq_canonicalGroupTrace_of_tracial φ hτ.1 hτ.2
  ext x
  exact DFunLike.congr_fun hφ x

/-! ### 4. Base Cases and Sharpness Obstructions -/

/-- Every trivial group satisfies `HasPowersProperty` vacuously. -/
theorem hasPowersProperty_of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    HasPowersProperty G := by
  rw [hasPowersProperty_iff]
  intro F h1F _ _
  refine ⟨0, fun _ ↦ 1, fun g hg ↦ ?_⟩
  exact False.elim (h1F (Subsingleton.elim g 1 ▸ hg))

/-- The trivial group `PUnit` satisfies `HasPowersProperty`. -/
theorem hasPowersProperty_punit : HasPowersProperty PUnit.{u + 1} :=
  hasPowersProperty_of_subsingleton

/-- No group possessing a nontrivial central element $z \in Z(G) \setminus \{1\}$ satisfies
`HasPowersProperty`. -/
theorem not_hasPowersProperty_of_mem_center_ne_one {G : Type u} [Group G] {z : G}
    (hz_center : z ∈ Subgroup.center G) (hz_ne : z ≠ 1) :
    ¬ HasPowersProperty G := by
  intro hG
  have h1_notMem : (1 : G) ∉ ({z} : Finset G) := by simp [hz_ne.symm]
  obtain ⟨m, s, hs⟩ := hG {z} h1_notMem (1 / 2) (by norm_num)
  have hlt := hs z (Finset.mem_singleton_self z)
  have hconj : ∀ j : Fin (m + 1), s j * z * (s j)⁻¹ = z := fun j ↦ by
    rw [Subgroup.mem_center_iff.mp hz_center (s j), mul_inv_cancel_right]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have havg : ((m : ℂ) + 1)⁻¹ •
      ∑ j : Fin (m + 1), PaperLib.leftRegular G (s j * z * (s j)⁻¹) =
      PaperLib.leftRegular G z := by
    simp only [hconj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hm,
      one_smul]
  rw [havg] at hlt
  have hnorm_ge : (1 : ℝ) ≤ ‖PaperLib.leftRegular G z‖ := by
    change (1 : ℝ) ≤ ‖PaperLib.leftRegularCLM G z‖
    have h1 := (PaperLib.leftRegularCLM G z).le_opNorm (PaperLib.ell2Basis G 1)
    rw [PaperLib.norm_leftRegularCLM_apply, PaperLib.norm_ell2Basis, mul_one] at h1
    exact h1
  linarith

/-- No nontrivial abelian group satisfies `HasPowersProperty`. -/
theorem not_hasPowersProperty_of_commGroup {G : Type u} [CommGroup G] [Nontrivial G] :
    ¬ HasPowersProperty G := by
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  exact not_hasPowersProperty_of_mem_center_ne_one
    (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g z) hz

/-- No finite nontrivial group satisfies `HasPowersProperty`, witnessed by the $\lambda_G$-fixed
constant vector $\sum_{x \in G} \delta_x \in \ell^2(G, \mathbb{C})$. -/
theorem not_hasPowersProperty_of_finite_nontrivial {G : Type u} [Group G] [Finite G]
    [Nontrivial G] :
    ¬ HasPowersProperty G := by
  cases nonempty_fintype G
  intro hG
  obtain ⟨g, hg_ne⟩ := exists_ne (1 : G)
  have h1_notMem : (1 : G) ∉ ({g} : Finset G) := by simp [hg_ne.symm]
  obtain ⟨m, s, hs⟩ := hG {g} h1_notMem (1 / 2) (by norm_num)
  have hlt := hs g (Finset.mem_singleton_self g)
  rw [norm_smul_sum_leftRegular] at hlt
  let v : lp (fun _ : G ↦ ℂ) 2 := ∑ x : G, PaperLib.ell2Basis G x
  have hv_inner : ⟪PaperLib.ell2Basis G 1, v⟫_ℂ = 1 := by
    classical
    rw [PaperLib.inner_ell2Basis_left]
    change (∑ x : G, PaperLib.ell2Basis G x) 1 = 1
    rw [lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single (1 : G)
        (fun x _ hx1 ↦ PaperLib.ell2Basis_apply_of_ne hx1.symm)
        (fun h1 ↦ False.elim (h1 (Finset.mem_univ 1))),
      PaperLib.ell2Basis_apply_self]
  have hv_norm_pos : 0 < ‖v‖ := by
    have h1 : (1 : ℝ) ≤ ‖v‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖⟪PaperLib.ell2Basis G 1, v⟫_ℂ‖ := by rw [hv_inner]
        _ ≤ ‖PaperLib.ell2Basis G 1‖ * ‖v‖ := norm_inner_le_norm _ _
        _ = ‖v‖ := by rw [PaperLib.norm_ell2Basis, one_mul]
    linarith
  have hv_fixed : ∀ k : G, PaperLib.leftRegularCLM G k v = v := fun k ↦ by
    dsimp [v]
    rw [map_sum]
    simp only [PaperLib.leftRegularCLM_ell2Basis]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun x ↦ PaperLib.ell2Basis G x)
  let T := ((m : ℂ) + 1)⁻¹ • ∑ j : Fin (m + 1), PaperLib.leftRegularCLM G (s j * g * (s j)⁻¹)
  have hTv : T v = v := by
    have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [T, smul_apply, sum_apply, hv_fixed,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one, smul_smul, inv_mul_cancel₀ hm,
      one_smul]
  have hnorm_ge : 1 ≤ ‖T‖ := by
    have hle : ‖v‖ ≤ ‖T‖ * ‖v‖ := by
      calc ‖v‖ = ‖T v‖ := by rw [hTv]
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    exact (le_mul_iff_one_le_left hv_norm_pos).mp hle
  linarith

/-- Sharpness counterexample: the two-element group $\mathbb{Z}/2\mathbb{Z}$ does not satisfy
`HasPowersProperty`. -/
theorem not_hasPowersProperty_zmod_two : ¬ HasPowersProperty (Multiplicative (ZMod 2)) :=
  not_hasPowersProperty_of_finite_nontrivial

end Group

namespace MulEquiv

/-- Multiplicative group isomorphisms preserve `Group.HasPowersProperty`. -/
theorem hasPowersProperty_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    Group.HasPowersProperty G ↔ Group.HasPowersProperty H :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

end MulEquiv
