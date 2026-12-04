module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackKernel

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Orthogonality of Symmetric Jack Functions

For $\theta > 0$, this module proves the orthogonality of the stable symmetric Jack functions
$P_\lambda(\cdot; \theta)$ under `TauCeti.stableJackInner θ` and
`TauCeti.SymmetricFunction.jackInner θ`.

Starting from Sahi's Cherednik symmetry `TauCeti.cherednikOp_omegaKernel_swapXY` of the
nonsymmetric Cauchy kernel $\Omega_\theta^{(N)}(x; y)$, we:
1. Diagonalize the degree-$n$ slice of $\Omega_\theta^{(N)}$ in the nonsymmetric Jack basis
   $\{E_\eta(x; \theta)\}$.
2. Symmetrize in $x$ and $y$, truncate $x_k = y_k = 0$ for $k \ge n$, and take $N \to \infty$
   to show that the Cauchy kernel $\Pi_{\theta, n}^{(n)}$ has zero off-diagonal coordinates in
   $\{P_\lambda \otimes P_\mu\}_{\lambda \ne \mu}$.
3. Invert the coordinate matrix against the Gram matrix of `TauCeti.stableJackInner θ n`.

## Main declarations

- `TauCeti.stableJackInner_stableJackP_eq_zero`: $\langle P_\lambda, P_\mu \rangle_\theta = 0$
  for $\theta > 0$ and $\lambda \ne \mu$ in `n.Partition`.
- `TauCeti.SymmetricFunction.jackInner_stableJackP_eq_zero`: graded orthogonality on
  `TauCeti.SymmetricFunction ℝ`.
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial
open PaperLib (stableJackInner stableJackInner_apply)

/-! ### 3. Diagonalization and Orthogonality via $N \to \infty$ -/

section Orthogonality

private abbrev CompDeg (N n : ℕ) := (univ : Finset (Fin N)).finsuppAntidiag n

private lemma sum_compDeg {N n : ℕ} (m : Fin N →₀ ℕ) (hm : m ∈ CompDeg N n) :
    ∑ i : Fin N, (⇑m) i = n := by
  have h := (Finset.mem_finsuppAntidiag.mp hm).1
  simpa [Finsupp.sum_fintype] using h

private lemma exists_nonsymmJack_decomp {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    (f : MvPolynomial (Fin N) ℝ) (hf : f.IsHomogeneous n) :
    ∃ c : CompDeg N n → ℝ,
      f = ∑ η : CompDeg N n, c η • nonsymmJack N θ (⇑η.1) := by
  classical
  let S : Submodule ℝ (MvPolynomial (Fin N) ℝ) :=
    Submodule.span ℝ (Set.range fun η : CompDeg N n ↦ nonsymmJack N θ (⇑η.1))
  suffices hmem : f ∈ S by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨fun η ↦ c η, by simpa [Finsupp.sum_fintype] using hc.symm⟩
  have haux : ∀ (k : ℕ) (g : MvPolynomial (Fin N) ℝ), g.IsHomogeneous n →
      k = ((CompDeg N n).filter fun m : Fin N →₀ ℕ ↦
        ∃ μ ∈ g.support, compLe (⇑m) (⇑μ)).card → g ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro g hg hk
      by_cases hg0 : g = 0
      · subst hg0; exact zero_mem S
      · have hsupp : g.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hg0)
        obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_maximal_compLe g.support hsupp
        have hm₀_deg : m₀.degree = n := by
          have := hg (mem_support_iff.mp hm₀_mem)
          rwa [Finsupp.degree_eq_weight_one]
        have hm₀_comp : m₀ ∈ CompDeg N n := Finset.mem_finsuppAntidiag.mpr
          ⟨by simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hm₀_deg,
            fun _ _ ↦ mem_univ _⟩
        let η₀ : CompDeg N n := ⟨m₀, hm₀_comp⟩
        let g' := g - g.coeff m₀ • nonsymmJack N θ (⇑m₀)
        have hg'_hom : g'.IsHomogeneous n := by
          have hE := isHomogeneous_nonsymmJack N θ (⇑m₀)
          rw [sum_compDeg m₀ hm₀_comp] at hE
          exact hg.sub (hE.C_mul _ |> fun h ↦ by simpa [smul_eq_C_mul] using h)
        have hdom_sub : ((CompDeg N n).filter fun m : Fin N →₀ ℕ ↦
              ∃ μ ∈ g'.support, compLe (⇑m) (⇑μ)) ⊆
            ((CompDeg N n).filter fun m : Fin N →₀ ℕ ↦
              ∃ μ ∈ g.support, compLe (⇑m) (⇑μ)) := by
          intro m hm
          obtain ⟨hmC, μ, hμ, hle⟩ := mem_filter.mp hm
          refine mem_filter.mpr ⟨hmC, ?_⟩
          have hμ_ne : g.coeff μ - g.coeff m₀ * (nonsymmJack N θ (⇑m₀)).coeff μ ≠ 0 := by
            simpa [g', coeff_sub, coeff_smul, smul_eq_mul] using mem_support_iff.mp hμ
          by_cases h1 : g.coeff μ ≠ 0
          · exact ⟨μ, mem_support_iff.mpr h1, hle⟩
          · push Not at h1
            have h2 : (nonsymmJack N θ (⇑m₀)).coeff μ ≠ 0 := fun h0 ↦ hμ_ne (by simp [h1, h0])
            exact ⟨m₀, hm₀_mem, compLe_trans hle (mem_support_nonsymmJack_compLe hθ (⇑m₀)
              (mem_support_iff.mpr h2))⟩
        have hm₀_not : m₀ ∉ (CompDeg N n).filter fun m : Fin N →₀ ℕ ↦
            ∃ μ ∈ g'.support, compLe (⇑m) (⇑μ) := by
          intro hm
          obtain ⟨_, μ, hμ, hle⟩ := mem_filter.mp hm
          have hμ_le : ∃ ν ∈ g.support, compLe (⇑μ) (⇑ν) := by
            have hμ_ne : g.coeff μ - g.coeff m₀ * (nonsymmJack N θ (⇑m₀)).coeff μ ≠ 0 := by
              simpa [g', coeff_sub, coeff_smul, smul_eq_mul] using mem_support_iff.mp hμ
            by_cases h1 : g.coeff μ ≠ 0
            · exact ⟨μ, mem_support_iff.mpr h1, compLe_refl _⟩
            · push Not at h1
              have h2 : (nonsymmJack N θ (⇑m₀)).coeff μ ≠ 0 := fun h0 ↦ hμ_ne (by simp [h1, h0])
              exact ⟨m₀, hm₀_mem, mem_support_nonsymmJack_compLe hθ (⇑m₀) (mem_support_iff.mpr h2)⟩
          obtain ⟨ν, hν, hμν⟩ := hμ_le
          have hν_eq : ν = m₀ := hm₀_max ν hν (compLe_trans hle hμν)
          subst hν_eq
          have hμ_eq : μ = ν := DFunLike.coe_injective (compLe_antisymm hμν hle)
          subst hμ_eq
          have hself : (nonsymmJack N θ (⇑μ)).coeff μ = 1 := by
            have hm_eq : Finsupp.equivFunOnFinite.symm (⇑μ) = μ := by ext i; rfl
            simpa [hm_eq] using coeff_nonsymmJack_self hθ (⇑μ)
          exact (mem_support_iff.mp hμ) (by simp [g', smul_eq_mul, hself])
        have hm₀_in : m₀ ∈ (CompDeg N n).filter fun m : Fin N →₀ ℕ ↦
            ∃ μ ∈ g.support, compLe (⇑m) (⇑μ) :=
          mem_filter.mpr ⟨hm₀_comp, m₀, hm₀_mem, compLe_refl _⟩
        have hlt : ((CompDeg N n).filter fun m : Fin N →₀ ℕ ↦
            ∃ μ ∈ g'.support, compLe (⇑m) (⇑μ)).card < k :=
          hk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hdom_sub, fun heq ↦ hm₀_not (heq ▸ hm₀_in)⟩)
        have hg'_mem : g' ∈ S := ih _ hlt g' hg'_hom rfl
        have hE_mem : g.coeff m₀ • nonsymmJack N θ (⇑m₀) ∈ S :=
          S.smul_mem _ (Submodule.subset_span ⟨η₀, rfl⟩)
        rw [show g = g' + g.coeff m₀ • nonsymmJack N θ (⇑m₀) by simp [g']]
        exact S.add_mem hg'_mem hE_mem
  exact haux _ f hf rfl

private lemma linearIndependent_nonsymmJack {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    LinearIndependent ℝ (fun η : CompDeg N n ↦ nonsymmJack N θ (⇑η.1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let supp : Finset (Fin N →₀ ℕ) :=
    (univ.filter fun η : CompDeg N n ↦ c η ≠ 0).image Subtype.val
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨η, hη⟩ := hne
    exact ⟨η.1, mem_image.mpr ⟨η, mem_filter.mpr ⟨mem_univ _, hη⟩, rfl⟩⟩
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_maximal_compLe supp hsupp_ne
  obtain ⟨η₀, hη₀_f, hm₀_eq⟩ := mem_image.mp hm₀_mem
  have hcη₀ : c η₀ ≠ 0 := (mem_filter.mp hη₀_f).2
  have hcoeff := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff m₀) hc
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hsingle : ∑ η : CompDeg N n, (c η • nonsymmJack N θ (⇑η.1)).coeff m₀ = c η₀ := by
    rw [Finset.sum_eq_single η₀]
    · have hm_eq : Finsupp.equivFunOnFinite.symm (⇑η₀.1) = η₀.1 := by ext i; rfl
      rw [coeff_smul, smul_eq_mul, ← hm₀_eq]
      have hself : (nonsymmJack N θ (⇑η₀.1)).coeff η₀.1 = 1 := by
        simpa [hm_eq] using coeff_nonsymmJack_self hθ (⇑η₀.1)
      rw [hself, mul_one]
    · intro η _ hne_η
      rw [coeff_smul, smul_eq_mul]
      by_cases hcη : c η = 0
      · rw [hcη, zero_mul]
      · suffices h0 : (nonsymmJack N θ (⇑η.1)).coeff m₀ = 0 by rw [h0, mul_zero]
        by_contra hnz
        have hle := mem_support_nonsymmJack_compLe hθ (⇑η.1) (mem_support_iff.mpr hnz)
        have hmem_η : η.1 ∈ supp := mem_image.mpr ⟨η, mem_filter.mpr ⟨mem_univ _, hcη⟩, rfl⟩
        exact hne_η (Subtype.ext ((hm₀_max _ hmem_η hle).trans hm₀_eq.symm))
    · intro h; exact absurd (mem_univ η₀) h
  rw [hsingle] at hcoeff
  exact hcη₀ hcoeff

private lemma omegaKernel_coeff_diag {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∃ c : CompDeg N n → ℝ,
      PowerSeries.coeff n (omegaKernel N θ) =
        ∑ η : CompDeg N n,
          c η • (MvPolynomial.map MvPolynomial.C (nonsymmJack N θ (⇑η.1)) *
            MvPolynomial.C (nonsymmJack N θ (⇑η.1))) := by
  classical
  set Ωn : BivPoly N := PowerSeries.coeff n (omegaKernel N θ)
  have hhom_xy : ∀ m β : Fin N →₀ ℕ,
      (Ωn.coeff m).coeff β ≠ 0 → m.degree = n ∧ β.degree = n := by
    have hprod_deg : ∀ {ι : Type} (s : Finset ι) (a b : ι → Fin N) (α : ι → ℝ) (k : ℕ)
        (m' β' : Fin N →₀ ℕ),
        ((PowerSeries.coeff k (∏ j ∈ s, negBinomSeries (α j) (varX (a j) * varY (b j)))).coeff
          m').coeff β' ≠ 0 → m'.degree = k ∧ β'.degree = k := by
      intro ι s a b α
      induction s using Finset.induction_on with
      | empty =>
        intro k m' β' h
        rw [Finset.prod_empty, PowerSeries.coeff_one] at h
        split_ifs at h with hk
        · subst hk
          have hm0 : m' = 0 := by
            by_contra hm'
            rw [coeff_one, ite_eq_right (Ne.symm hm'), AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply] at h
            exact h rfl
          subst hm0
          have hβ0 : β' = 0 := by
            by_contra hβ'
            rw [coeff_one, ite_eq_left rfl, coeff_one, ite_eq_right (Ne.symm hβ')] at h
            exact h rfl
          subst hβ0; simp
        · simp at h
      | insert j s hj ih =>
        intro k m' β' h
        rw [Finset.prod_insert hj, PowerSeries.coeff_mul, coeff_sum, coeff_sum] at h
        obtain ⟨q, hq, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        rw [coeff_negBinomSeries, Algebra.smul_mul_assoc, bivSmul_eq, coeff_C_mul, coeff_C_mul]
          at hq_ne
        have hmul_ne := right_ne_zero_of_mul hq_ne
        rw [mul_pow, varX_def, varY_def, ← map_pow, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, mul_assoc] at hmul_ne
        have hcoeff_eq :
            ((MvPolynomial.monomial (Finsupp.single (a j) q.1) (1 : MvPolynomial (Fin N) ℝ) *
              (MvPolynomial.C (MvPolynomial.monomial (Finsupp.single (b j) q.1) (1 : ℝ)) *
                PowerSeries.coeff q.2
                  (∏ x ∈ s, negBinomSeries (α x) (varX (a x) * varY (b x))))).coeff m') =
              MvPolynomial.monomial (Finsupp.single (b j) q.1) (1 : ℝ) *
                (if Finsupp.single (a j) q.1 ≤ m' then
                  (PowerSeries.coeff q.2
                    (∏ x ∈ s, negBinomSeries (α x) (varX (a x) * varY (b x)))).coeff
                    (m' - Finsupp.single (a j) q.1)
                else 0) := by
          rw [mul_left_comm (MvPolynomial.monomial _ _), MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_monomial_mul', one_mul]
        rw [hcoeff_eq] at hmul_ne
        split_ifs at hmul_ne with hle_m
        · rw [MvPolynomial.coeff_monomial_mul', one_mul] at hmul_ne
          split_ifs at hmul_ne with hle_β
          · obtain ⟨hm2, hβ2⟩ := ih q.2 _ _ hmul_ne
            have hq_sum : q.1 + q.2 = k := Finset.mem_antidiagonal.mp hq
            have hm_deg : m'.degree = q.1 + (m' - Finsupp.single (a j) q.1).degree := by
              conv_lhs => rw [← tsub_add_cancel_of_le hle_m]
              rw [map_add, Finsupp.degree_single, add_comm]
            have hβ_deg : β'.degree = q.1 + (β' - Finsupp.single (b j) q.1).degree := by
              conv_lhs => rw [← tsub_add_cancel_of_le hle_β]
              rw [map_add, Finsupp.degree_single, add_comm]
            omega
          · exact absurd rfl hmul_ne
        · simp at hmul_ne
    intro m β hne
    have hΩn : Ωn = PowerSeries.coeff n (kernelK N * kernelPi N θ) := by
      dsimp [Ωn]; rw [omegaKernel_def]
    rw [hΩn, PowerSeries.coeff_mul, coeff_sum, coeff_sum] at hne
    obtain ⟨q, hq, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_mul, coeff_sum] at hq_ne
    obtain ⟨r, hr, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_ne
    rw [MvPolynomial.coeff_mul] at hr_ne
    obtain ⟨s, hs, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_ne
    have hK_ne : ((PowerSeries.coeff q.1
        (∏ j ∈ (univ : Finset (Fin N)),
          negBinomSeries (1 : ℝ) (varX j * varY j))).coeff r.1).coeff s.1 ≠ 0 := by
      rw [← kernelK_def]; exact left_ne_zero_of_mul hs_ne
    have hPi_ne : ((PowerSeries.coeff q.2
        (∏ p ∈ (univ : Finset (Fin N × Fin N)),
          negBinomSeries θ (varX p.1 * varY p.2))).coeff r.2).coeff s.2 ≠ 0 := by
      rw [← kernelPi_def]; exact right_ne_zero_of_mul hs_ne
    have h1 := hprod_deg (ι := Fin N) univ id id (fun _ ↦ 1) q.1 r.1 s.1 hK_ne
    have h2 := hprod_deg (ι := Fin N × Fin N) univ Prod.fst Prod.snd (fun _ ↦ θ) q.2 r.2 s.2
      hPi_ne
    have hq_sum := Finset.mem_antidiagonal.mp hq
    have hr_sum := Finset.mem_antidiagonal.mp hr
    have hs_sum := Finset.mem_antidiagonal.mp hs
    exact ⟨by rw [← hr_sum, map_add, h1.1, h2.1, hq_sum],
      by rw [← hs_sum, map_add, h1.2, h2.2, hq_sum]⟩
  let sliceX (β : Fin N →₀ ℕ) : MvPolynomial (Fin N) ℝ :=
    ∑ m ∈ Ωn.support, MvPolynomial.monomial m ((Ωn.coeff m).coeff β)
  have hslice_coeff : ∀ β m, (sliceX β).coeff m = (Ωn.coeff m).coeff β := fun β m ↦ by
    simp only [sliceX, coeff_sum, coeff_monomial]
    by_cases hm : m ∈ Ωn.support
    · rw [Finset.sum_eq_single m (fun a _ ha ↦ ite_eq_right ha) (fun h ↦ absurd hm h),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun a ha ↦ ite_eq_right (fun (h : a = m) ↦ hm (h.symm ▸ ha)),
        notMem_support_iff.mp hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hslice_hom : ∀ β, (sliceX β).IsHomogeneous n := fun β m hm ↦ by
    rw [hslice_coeff] at hm
    have h := (hhom_xy m β hm).1
    rwa [Finsupp.degree_eq_weight_one] at h
  let Bβ : Finset (Fin N →₀ ℕ) := Ωn.support.biUnion fun m ↦ (Ωn.coeff m).support
  have hslice_zero : ∀ β ∉ Bβ, sliceX β = 0 := fun β hβ ↦ by
    ext m; rw [hslice_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm : m ∈ Ωn.support
    · exact notMem_support_iff.mp fun h ↦ hβ (mem_biUnion.mpr ⟨m, hm, h⟩)
    · rw [notMem_support_iff.mp hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  let coeffFun (β : Fin N →₀ ℕ) : CompDeg N n → ℝ :=
    (exists_nonsymmJack_decomp hθ n (sliceX β) (hslice_hom β)).choose
  have hcoeffFun : ∀ β, sliceX β = ∑ η : CompDeg N n, coeffFun β η • nonsymmJack N θ (⇑η.1) :=
    fun β ↦ (exists_nonsymmJack_decomp hθ n (sliceX β) (hslice_hom β)).choose_spec
  let g (η : CompDeg N n) : MvPolynomial (Fin N) ℝ :=
    ∑ β ∈ Bβ, MvPolynomial.monomial β (coeffFun β η)
  have hΩ_decomp : Ωn = ∑ η : CompDeg N n,
      MvPolynomial.map MvPolynomial.C (nonsymmJack N θ (⇑η.1)) * MvPolynomial.C (g η) := by
    refine MvPolynomial.ext _ _ fun m ↦ MvPolynomial.ext _ _ fun β ↦ ?_
    rw [← hslice_coeff β m]
    conv_rhs => rw [coeff_sum, coeff_sum]
    have hterm : ∑ η : CompDeg N n,
        ((MvPolynomial.map MvPolynomial.C (nonsymmJack N θ (⇑η.1)) * MvPolynomial.C (g η)).coeff
          m).coeff β =
        ∑ η : CompDeg N n, (nonsymmJack N θ (⇑η.1)).coeff m * (g η).coeff β :=
      Finset.sum_congr rfl fun η _ ↦ by
        rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_map, mul_comm, coeff_C_mul]
    rw [hterm]
    by_cases hβ : β ∈ Bβ
    · have hg_coeff : ∀ η, (g η).coeff β = coeffFun β η := fun η ↦ by
        simp only [g, coeff_sum, coeff_monomial]
        rw [Finset.sum_eq_single β (fun a _ ha ↦ ite_eq_right ha) (fun h ↦ absurd hβ h),
          ite_eq_left rfl]
      simp_rw [hg_coeff]
      rw [hcoeffFun β, coeff_sum]
      exact Finset.sum_congr rfl fun η _ ↦ by rw [coeff_smul, smul_eq_mul, mul_comm]
    · rw [hslice_zero β hβ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      symm; refine Finset.sum_eq_zero fun η _ ↦ ?_
      have hg0 : (g η).coeff β = 0 := by
        simp only [g, coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun a ha ↦ ite_eq_right (fun (h : a = β) ↦ hβ (h ▸ ha))
      rw [hg0, mul_zero]
  have hcher_map : ∀ (i : Fin N) (p q : MvPolynomial (Fin N) ℝ),
      cherednikOp (R := MvPolynomial (Fin N) ℝ) N (MvPolynomial.C θ) i
        (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) =
      MvPolynomial.map MvPolynomial.C (cherednikOp N θ i p) * MvPolynomial.C q := fun i p q ↦ by
    rw [mul_comm, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul, mul_comm]
    congr 1
    have hpd : MvPolynomial.pderiv i
        (MvPolynomial.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin N) ℝ) p) =
        MvPolynomial.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin N) ℝ)
          (MvPolynomial.pderiv i p) := by
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a k ha =>
        simp only [map_mul, map_add, MvPolynomial.map_X, Derivation.leibniz, MvPolynomial.pderiv_X,
          smul_eq_mul, ha, Pi.single_apply]
        split_ifs <;> simp
    have hdd : ∀ j : Fin N,
        divDiff (R := MvPolynomial (Fin N) ℝ) i j (MvPolynomial.map MvPolynomial.C p) =
          MvPolynomial.map MvPolynomial.C (divDiff i j p) := fun j ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · refine (eq_divDiff_of_mul_eq hij ?_).symm
        have h := congrArg (MvPolynomial.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin N) ℝ))
          (mul_divDiff i j p)
        simp only [map_mul, map_sub, MvPolynomial.map_X] at h
        rw [h]
        congr 1
        simp only [swapVar_apply, MvPolynomial.map_rename]
    rw [cherednikOp_apply, cherednikOp_apply]
    simp only [map_add, map_sub, map_mul, map_sum, MvPolynomial.map_X, MvPolynomial.map_C,
      hpd, hdd, map_natCast]
  have hg_eig : ∀ (η : CompDeg N n) (i : Fin N),
      cherednikOp N θ i (g η) = cherednikEigenvalue θ (⇑η.1) i • g η := by
    intro η₀ i
    have hsym_n := congrArg (PowerSeries.coeff n) (cherednikOp_omegaKernel_swapXY θ i)
    simp only [coeff_mapSeriesLinear, PowerSeries.coeff_map, LinearMap.coe_restrictScalars]
      at hsym_n
    have hLHS : cherednikOp (R := MvPolynomial (Fin N) ℝ) N (MvPolynomial.C θ) i Ωn =
        ∑ η : CompDeg N n,
          MvPolynomial.map MvPolynomial.C (nonsymmJack N θ (⇑η.1)) *
            MvPolynomial.C (cherednikEigenvalue θ (⇑η.1) i • g η) := by
      conv_lhs => rw [hΩ_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [hcher_map, cherednikOp_nonsymmJack hθ (⇑η.1) i, smul_eq_C_mul, smul_eq_C_mul,
        map_mul, map_mul, MvPolynomial.map_C]
      ring
    have hΩ_swap : swapXYHom N Ωn = Ωn := by
      have h := congrArg (PowerSeries.coeff n) (swapXY_omegaKernel N θ)
      rw [PowerSeries.coeff_map] at h
      exact h
    have hRHS : swapXYHom N (cherednikOp (R := MvPolynomial (Fin N) ℝ) N (MvPolynomial.C θ) i Ωn) =
        ∑ η : CompDeg N n,
          MvPolynomial.map MvPolynomial.C (nonsymmJack N θ (⇑η.1)) *
            MvPolynomial.C (cherednikOp N θ i (g η)) := by
      have hΩ2 : Ωn = ∑ η : CompDeg N n,
          MvPolynomial.map MvPolynomial.C (g η) * MvPolynomial.C (nonsymmJack N θ (⇑η.1)) := by
        rw [← hΩ_swap, hΩ_decomp, map_sum]
        exact Finset.sum_congr rfl fun η _ ↦ swapXYHom_mapC_mul_C _ _
      conv_lhs => rw [hΩ2]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [hcher_map, swapXYHom_mapC_mul_C]
    have hsym_eq : cherednikOp (R := MvPolynomial (Fin N) ℝ) N (MvPolynomial.C θ) i Ωn =
        swapXYHom N (cherednikOp (R := MvPolynomial (Fin N) ℝ) N (MvPolynomial.C θ) i Ωn) := hsym_n
    have hsym_n := hLHS.symm.trans (hsym_eq.trans hRHS)
    ext β
    have hlin : ∑ η : CompDeg N n,
        ((cherednikEigenvalue θ (⇑η.1) i • g η).coeff β - (cherednikOp N θ i (g η)).coeff β) •
          nonsymmJack N θ (⇑η.1) = 0 := by
      ext m
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hmb := congrArg (fun p : BivPoly N ↦ (p.coeff m).coeff β) hsym_n
      simp only [coeff_sum] at hmb
      have hterm : ∀ (p q : MvPolynomial (Fin N) ℝ),
          ((MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q).coeff m).coeff β =
            p.coeff m * q.coeff β := fun p q ↦ by
        rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_map, mul_comm, coeff_C_mul]
      simp_rw [hterm] at hmb
      have hsub : ∑ η : CompDeg N n,
          ((cherednikEigenvalue θ (⇑η.1) i • g η).coeff β - (cherednikOp N θ i (g η)).coeff β) *
            (nonsymmJack N θ (⇑η.1)).coeff m = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm _ ((nonsymmJack N θ _).coeff m)]
        exact sub_eq_zero.mpr hmb
      simpa only [coeff_smul, smul_eq_mul] using hsub
    have hzero := (Fintype.linearIndependent_iff.mp (linearIndependent_nonsymmJack hθ n)) _ hlin η₀
    exact (sub_eq_zero.mp hzero).symm
  have hg_eq : ∀ η : CompDeg N n,
      g η = (g η).coeff η.1 • nonsymmJack N θ (⇑η.1) := fun η ↦ by
    set c := (g η).coeff η.1
    have hsym_eq : Finsupp.equivFunOnFinite.symm (⇑η.1) = η.1 := by ext k; rfl
    by_cases hc : c = 0
    · have h1 : g η + nonsymmJack N θ (⇑η.1) = nonsymmJack N θ (⇑η.1) :=
        eq_nonsymmJack_of_cherednikOp_eq hθ (⇑η.1)
          (fun k ↦ by rw [map_add, hg_eig η k, cherednikOp_nonsymmJack hθ (⇑η.1) k, smul_add])
          (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsym_eq,
            show (g η).coeff η.1 = c from rfl, hc,
            show (nonsymmJack N θ (⇑η.1)).coeff η.1 = 1 by
              simpa [hsym_eq] using coeff_nonsymmJack_self hθ (⇑η.1), zero_add])
      have h0 : g η = 0 := add_eq_right.mp h1
      rw [h0, hc, zero_smul]
    · have h1 : c⁻¹ • g η = nonsymmJack N θ (⇑η.1) :=
        eq_nonsymmJack_of_cherednikOp_eq hθ (⇑η.1)
          (fun k ↦ by rw [map_smul, hg_eig η k, smul_comm])
          (by rw [hsym_eq, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc])
      calc g η = c • (c⁻¹ • g η) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        _ = c • nonsymmJack N θ (⇑η.1) := by rw [h1]
  refine ⟨fun η ↦ (g η).coeff η.1, ?_⟩
  rw [hΩ_decomp]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [hg_eq η, smul_eq_C_mul, map_mul, bivSmul_eq]
  ring

private noncomputable def truncVar (n N : ℕ) :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun i : Fin N ↦ if hi : i.1 < n then MvPolynomial.X ⟨i.1, hi⟩ else 0

private lemma truncVar_jackPolyPart {n N : ℕ} (hnN : n ≤ N) {θ : ℝ} (hθ : 0 < θ)
    (lam : n.Partition) :
    truncVar n N (jackPolyPart N θ lam) = jackPolyPart n θ lam := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  induction k with
  | zero =>
    have h : truncVar n n = AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [truncVar]
    simp [h]
  | succ k ih =>
    have hcomp : truncVar n (n + k + 1) =
        (truncVar n (n + k)).comp
          (MvPolynomial.aeval
            (Fin.snoc (MvPolynomial.X : Fin (n + k) → MvPolynomial (Fin (n + k)) ℝ) 0)) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [truncVar, Fin.snoc_last]
      · simp [Fin.snoc_castSucc, truncVar]
    rw [show n + (k + 1) = n + k + 1 from rfl, hcomp, AlgHom.comp_apply,
      aeval_snoc_zero_jackPolyPart hθ lam, ih (Nat.le_add_right n k)]

private noncomputable def truncBiv (n N : ℕ) : BivPoly N →ₐ[ℝ] BivPoly n :=
  AlgHom.mk' (MvPolynomial.eval₂Hom
    ((MvPolynomial.C : MvPolynomial (Fin n) ℝ →+* BivPoly n).comp (truncVar n N).toRingHom)
    (fun i : Fin N ↦ if hi : i.1 < n then varX ⟨i.1, hi⟩ else 0)) fun r f ↦ by
      rw [bivSmul_eq, bivSmul_eq, map_mul]
      congr 1
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (MvPolynomial.C r)) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change MvPolynomial.C (truncVar n N (algebraMap ℝ _ r)) = _
      rw [AlgHom.commutes]; rfl

private lemma truncBiv_varX {n N : ℕ} (i : Fin N) :
    truncBiv n N (varX i) = if hi : i.1 < n then varX ⟨i.1, hi⟩ else 0 := by
  rw [varX_def]
  exact MvPolynomial.eval₂Hom_X'
    ((MvPolynomial.C : MvPolynomial (Fin n) ℝ →+* BivPoly n).comp (truncVar n N).toRingHom)
    (fun j : Fin N ↦ if hj : j.1 < n then varX ⟨j.1, hj⟩ else 0) i

private lemma truncBiv_varY {n N : ℕ} (j : Fin N) :
    truncBiv n N (varY j) = if hj : j.1 < n then varY ⟨j.1, hj⟩ else 0 := by
  rw [varY_def]
  change MvPolynomial.eval₂Hom
    ((MvPolynomial.C : MvPolynomial (Fin n) ℝ →+* BivPoly n).comp (truncVar n N).toRingHom)
    (fun i : Fin N ↦ if hi : i.1 < n then varX ⟨i.1, hi⟩ else 0)
    (MvPolynomial.C (MvPolynomial.X j)) = _
  rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    truncVar, MvPolynomial.aeval_X]
  split_ifs <;> simp [varY_def]

private lemma truncBiv_C {n N : ℕ} (q : MvPolynomial (Fin N) ℝ) :
    truncBiv n N (MvPolynomial.C q) = MvPolynomial.C (truncVar n N q) := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C q) = _
  rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private lemma truncBiv_mapC_mul_C {n N : ℕ} (p q : MvPolynomial (Fin N) ℝ) :
    truncBiv n N (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) =
      MvPolynomial.map MvPolynomial.C (truncVar n N p) * MvPolynomial.C (truncVar n N q) := by
  have h1 : ∀ r : MvPolynomial (Fin N) ℝ,
      truncBiv n N (MvPolynomial.map MvPolynomial.C r) =
        MvPolynomial.map MvPolynomial.C (truncVar n N r) := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C, truncBiv_C]
      change MvPolynomial.C (truncVar n N (algebraMap ℝ _ a)) =
        MvPolynomial.map MvPolynomial.C (truncVar n N (algebraMap ℝ _ a))
      rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (MvPolynomial.C a) = _
      rw [MvPolynomial.map_C]
    | add a b ha hb => simp [ha, hb]
    | mul_X a k ha =>
      rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, ha, ← varX_def, truncBiv_varX]
      have hX : truncVar n N (X k) = if hi : k.1 < n then X ⟨k.1, hi⟩ else 0 :=
        MvPolynomial.aeval_X _ k
      rw [hX]
      split_ifs <;> simp [varX_def]
  rw [map_mul, h1 p, truncBiv_C]

private noncomputable def symX (N : ℕ) : BivPoly N →ₗ[ℝ] BivPoly N :=
  ((N.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin N),
    ((MvPolynomial.rename σ : BivPoly N →ₐ[MvPolynomial (Fin N) ℝ] BivPoly N).restrictScalars
      ℝ).toLinearMap

private lemma symX_mapC_mul_C {N : ℕ} (p q : MvPolynomial (Fin N) ℝ) :
    symX N (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) =
      MvPolynomial.map MvPolynomial.C (symmetrizePoly N p) * MvPolynomial.C q := by
  rw [symX, symmetrizePoly_def, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_sum, ← bivSmul_eq,
    Algebra.smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change MvPolynomial.rename σ (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) = _
  rw [map_mul, MvPolynomial.rename_C, MvPolynomial.map_rename]

private noncomputable def partOfAntitoneTuple {N n : ℕ} (f : Fin N → ℕ)
    (hsum : ∑ i : Fin N, f i = n) : n.Partition where
  parts := (univ.filter fun j : Fin N ↦ 0 < f j).val.map f
  parts_pos {a} ha := by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_filter.mp (Finset.mem_def.mpr hj)).2
  parts_sum := by
    rw [← Finset.sum_eq_multiset_sum, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    by_cases h : 0 < f j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; omega

private lemma card_partOfAntitoneTuple_le {N n : ℕ} (f : Fin N → ℕ)
    (hsum : ∑ i : Fin N, f i = n) :
    (partOfAntitoneTuple f hsum).parts.card ≤ N := by
  simp only [partOfAntitoneTuple, Multiset.card_map, Finset.card_val]
  exact (Finset.card_le_univ _).trans (by simp)

private lemma partTuple_partOfAntitoneTuple {N n : ℕ} {f : Fin N → ℕ} (hf : Antitone f)
    (hsum : ∑ i : Fin N, f i = n) :
    partTuple N (partOfAntitoneTuple f hsum) = f := by
  ext i; rw [partTuple_def]
  have hsort : (partOfAntitoneTuple f hsum).parts.sort (· ≥ ·) =
      (List.ofFn f).filter (· ≠ 0) := by
    have hperm : List.Perm ((partOfAntitoneTuple f hsum).parts.sort (· ≥ ·))
        ((List.ofFn f).filter (· ≠ 0)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      change (univ.filter fun j : Fin N ↦ 0 < f j).val.map f = ↑((List.ofFn f).filter (· ≠ 0))
      rw [List.ofFn_eq_map, List.filter_map, ← Multiset.map_coe]
      congr 1
      change Multiset.filter (fun j : Fin N ↦ 0 < f j) (↑(List.finRange N)) = _
      rw [Multiset.filter_coe]
      congr 1
      refine List.filter_congr fun j _ ↦ ?_
      simp [Nat.pos_iff_ne_zero]
    have hp2 : ((List.ofFn f).filter (· ≠ 0)).Pairwise (· ≥ ·) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro a b _ _ hab
      simp only [List.getElem_ofFn]; exact hf (Fin.le_def.mpr hab.le)
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp2
  rw [hsort]
  have hprefix : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ j : ℕ,
      (l.filter (· ≠ 0)).getD j 0 = l.getD j 0 := by
    intro l hl
    induction l with
    | nil => intro j; simp
    | cons x xs ih =>
      rw [List.pairwise_cons] at hl
      intro j
      by_cases hx : x = 0
      · subst hx
        have hxs : ∀ y ∈ xs, y = 0 := fun y hy ↦ Nat.eq_zero_of_le_zero (hl.1 y hy)
        have hfilt : (0 :: xs).filter (· ≠ 0) = [] := by
          rw [List.filter_eq_nil_iff]; rintro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simp
          · simp [hxs _ hy]
        rw [hfilt, List.getD_nil]
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getD_cons_succ]
          by_cases hj : j < xs.length
          · rw [List.getD_eq_getElem _ _ hj, hxs _ (List.getElem_mem hj)]
          · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
      · simp only [List.filter_cons, decide_eq_true_eq.mpr hx, ↓reduceIte]
        cases j with
        | zero => simp
        | succ j => simp only [List.getD_cons_succ]; exact ih hl.2 j
  have hpw : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b _ _ hab
    simp only [List.getElem_ofFn]; exact hf (Fin.le_def.mpr hab.le)
  rw [hprefix _ hpw i.1, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

private noncomputable def polyOfMap {n : ℕ} (θ : ℝ) (f : Fin n → Option (Fin n)) : BivPoly n :=
  PowerSeries.coeff n
    ((∏ a : Fin n, negBinomSeries (1 : ℝ)
        ((match f a with | some b => varX b | none => 0) * varY a)) *
      kernelPi n θ)

private lemma polyOfMap_none {n : ℕ} (θ : ℝ) :
    polyOfMap θ (fun _ : Fin n ↦ none) = PowerSeries.coeff n (kernelPi n θ) := by
  simp [polyOfMap, negBinomSeries_zero_arg]

private def mapOfPerm (n N : ℕ) (σ : Equiv.Perm (Fin N)) (a : Fin n) : Option (Fin n) :=
  if ha : a.1 < N then
    if h : (σ ⟨a.1, ha⟩).1 < n then some ⟨(σ ⟨a.1, ha⟩).1, h⟩ else none
  else none

private lemma truncBiv_symX_omegaKernel {n N : ℕ} (θ : ℝ) (hnN : n ≤ N) :
    truncBiv n N (symX N (swapXYHom N (symX N (swapXYHom N
      (PowerSeries.coeff n (omegaKernel N θ)))))) =
    ((N.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), polyOfMap θ (mapOfPerm n N σ) := by
  have hPi_renX : ∀ σ : Equiv.Perm (Fin N),
      PowerSeries.map ((MvPolynomial.rename σ :
        BivPoly N →ₐ[MvPolynomial (Fin N) ℝ] BivPoly N).toRingHom) (kernelPi N θ) =
        kernelPi N θ := fun σ ↦ by
    rw [kernelPi_def, map_prod]
    refine Finset.prod_bij (fun p _ ↦ (σ p.1, p.2)) (fun _ _ ↦ mem_univ _)
      (fun a _ b _ h ↦ by
        cases a; cases b; simp only [Prod.mk.injEq] at h
        exact Prod.ext (σ.injective h.1) h.2)
      (fun q _ ↦ ⟨(σ.symm q.1, q.2), mem_univ _, by simp⟩) fun p _ ↦ ?_
    refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_map, coeff_negBinomSeries, coeff_negBinomSeries, bivSmul_eq,
      bivSmul_eq, map_mul, map_pow, map_mul, varX_def, varY_def]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
      MvPolynomial.rename_X, varX_def]
  have hK_renXY : ∀ σ τ : Equiv.Perm (Fin N),
      PowerSeries.map ((MvPolynomial.rename σ :
        BivPoly N →ₐ[MvPolynomial (Fin N) ℝ] BivPoly N).toRingHom)
        (PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N)
          (PowerSeries.map ((MvPolynomial.rename τ :
            BivPoly N →ₐ[MvPolynomial (Fin N) ℝ] BivPoly N).toRingHom)
            (PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N) (omegaKernel N θ)))) =
      (∏ a : Fin N, negBinomSeries (1 : ℝ) (varX ((σ * τ⁻¹) a) * varY a)) * kernelPi N θ := by
    intro σ τ
    rw [omegaKernel_def, map_mul, map_mul, map_mul, map_mul, swapXY_kernelPi, hPi_renX τ,
      swapXY_kernelPi, hPi_renX σ]
    congr 1
    rw [swapXY_kernelK, kernelK_def, map_prod, map_prod, map_prod]
    have hstep : ∀ a : Fin N,
        PowerSeries.map ((MvPolynomial.rename σ :
          BivPoly N →ₐ[MvPolynomial (Fin N) ℝ] BivPoly N).toRingHom)
          (PowerSeries.map (swapXYHom N : BivPoly N →+* BivPoly N)
            (PowerSeries.map ((MvPolynomial.rename τ :
              BivPoly N →ₐ[MvPolynomial (Fin N) ℝ] BivPoly N).toRingHom)
              (negBinomSeries (1 : ℝ) (varX a * varY a)))) =
        negBinomSeries (1 : ℝ) (varX (σ a) * varY (τ a)) := fun a ↦ by
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
        negBinomSeries_one_coeff, negBinomSeries_one_coeff, map_pow, map_pow, map_pow,
        map_mul, map_mul, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [varX_def, varY_def, MvPolynomial.rename_X, MvPolynomial.rename_C,
        ← varX_def, ← varY_def, swapXYHom_varX, swapXYHom_varY,
        varX_def, varY_def, MvPolynomial.rename_C, MvPolynomial.rename_X,
        ← varX_def, ← varY_def, mul_comm]
    simp_rw [hstep]
    refine Finset.prod_bij (fun a _ ↦ τ a) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ τ.injective h) (fun b _ ↦ ⟨τ⁻¹ b, mem_univ _, by simp⟩) fun a _ ↦ ?_
    simp [Equiv.Perm.mul_apply]
  have htrunc_prod : ∀ σ : Equiv.Perm (Fin N),
      truncBiv n N (PowerSeries.coeff n
        ((∏ a : Fin N, negBinomSeries (1 : ℝ) (varX (σ a) * varY a)) * kernelPi N θ)) =
      polyOfMap θ (mapOfPerm n N σ) := fun σ ↦ by
    change (truncBiv n N : BivPoly N →+* BivPoly n) (PowerSeries.coeff n _) = _
    rw [← PowerSeries.coeff_map, map_mul]
    have hPi_trunc : PowerSeries.map (truncBiv n N : BivPoly N →+* BivPoly n)
        (kernelPi N θ) = kernelPi n θ := by
      rw [kernelPi_def, map_prod, kernelPi_def]
      let inc : Fin n × Fin n → Fin N × Fin N :=
        fun p ↦ (⟨p.1.1, lt_of_lt_of_le p.1.isLt hnN⟩, ⟨p.2.1, lt_of_lt_of_le p.2.isLt hnN⟩)
      have hinc_inj : Function.Injective inc := fun a b h ↦
        Prod.ext (Fin.ext (by simpa [inc] using congrArg (fun p : Fin N × Fin N ↦ p.1.1) h))
          (Fin.ext (by simpa [inc] using congrArg (fun p : Fin N × Fin N ↦ p.2.1) h))
      rw [← Finset.prod_subset (Finset.subset_univ (univ.image inc))]
      · rw [Finset.prod_image (fun a _ b _ h ↦ hinc_inj h)]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [map_negBinomSeries, map_mul, truncBiv_varX, truncBiv_varY]
        simp [inc, p.1.isLt, p.2.isLt]
      · intro p _ hp
        rw [map_negBinomSeries, map_mul, truncBiv_varX, truncBiv_varY]
        by_cases h1 : p.1.1 < n
        · by_cases h2 : p.2.1 < n
          · exfalso; exact hp (mem_image.mpr ⟨(⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩), mem_univ _,
              Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
          · simp [h1, h2, negBinomSeries_zero_arg]
        · simp [h1, negBinomSeries_zero_arg]
    have hK_trunc : PowerSeries.map (truncBiv n N : BivPoly N →+* BivPoly n)
        (∏ a : Fin N, negBinomSeries (1 : ℝ) (varX (σ a) * varY a)) =
        ∏ a : Fin n, negBinomSeries (1 : ℝ)
          ((match mapOfPerm n N σ a with | some b => varX b | none => 0) * varY a) := by
      rw [map_prod]
      let inc : Fin n → Fin N := fun a ↦ ⟨a.1, lt_of_lt_of_le a.isLt hnN⟩
      have hinc_inj : Function.Injective inc := fun a b h ↦
        Fin.ext (by simpa [inc] using congrArg Fin.val h)
      rw [← Finset.prod_subset (Finset.subset_univ (univ.image inc))]
      · rw [Finset.prod_image (fun a _ b _ h ↦ hinc_inj h)]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [map_negBinomSeries, map_mul, truncBiv_varX, truncBiv_varY, dite_eq_left a.isLt]
        simp only [mapOfPerm, inc, dite_eq_left (lt_of_lt_of_le a.isLt hnN)]
        split_ifs <;> rfl
      · intro a _ ha
        rw [map_negBinomSeries, map_mul, truncBiv_varY]
        by_cases h1 : a.1 < n
        · exfalso; exact ha (mem_image.mpr ⟨⟨a.1, h1⟩, mem_univ _, Fin.ext rfl⟩)
        · simp [h1, negBinomSeries_zero_arg]
    rw [hPi_trunc, hK_trunc]; rfl
  simp only [symX, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    AlgHom.coe_restrictScalars', map_smul, map_sum, ← Finset.smul_sum, smul_smul]
  have hrew : ∀ σ τ : Equiv.Perm (Fin N),
      truncBiv n N (MvPolynomial.rename σ (swapXYHom N (MvPolynomial.rename τ
        (swapXYHom N (PowerSeries.coeff n (omegaKernel N θ)))))) =
      polyOfMap θ (mapOfPerm n N (σ * τ⁻¹)) := fun σ τ ↦ by
    have h := congrArg (PowerSeries.coeff n) (hK_renXY σ τ)
    simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [← htrunc_prod]
    exact congrArg (truncBiv n N) h
  have hsum_eq : ∑ τ : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
        truncBiv n N (MvPolynomial.rename σ (swapXYHom N (MvPolynomial.rename τ
          (swapXYHom N (PowerSeries.coeff n (omegaKernel N θ)))))) =
      ∑ _τ : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin N), polyOfMap θ (mapOfPerm n N ρ) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    calc ∑ σ : Equiv.Perm (Fin N), _
        = ∑ σ : Equiv.Perm (Fin N), polyOfMap θ (mapOfPerm n N (σ * τ⁻¹)) :=
          Finset.sum_congr rfl fun σ _ ↦ hrew σ τ
      _ = ∑ ρ : Equiv.Perm (Fin N), polyOfMap θ (mapOfPerm n N ρ) :=
          Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun _ ↦ rfl
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  congr 1; field_simp [hfac]

private lemma card_perm_apply_eq {N : ℕ} (x y : Fin N) :
    (univ.filter fun σ : Equiv.Perm (Fin N) ↦ σ x = y).card = (N - 1).factorial := by
  classical
  let τ : Equiv.Perm (Fin N) := Equiv.swap x y
  have hbij : (univ.filter fun σ : Equiv.Perm (Fin N) ↦ σ x = y).card =
      (univ.filter fun σ : Equiv.Perm (Fin N) ↦ σ x = x).card := by
    refine Finset.card_bij (fun σ _ ↦ τ * σ)
      (fun σ hσ ↦ by simp only [mem_filter, mem_univ, true_and] at hσ ⊢; simp [τ, hσ])
      (fun a _ b _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨τ * σ, by
        simp only [mem_filter, mem_univ, true_and] at hσ ⊢; simp [τ, hσ],
        by simp [τ, ← mul_assoc]⟩)
  rw [hbij]
  have hcard_sub : Fintype.card {z : Fin N // z ≠ x} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e_fix : {σ : Equiv.Perm (Fin N) // σ x = x} ≃ Equiv.Perm {z : Fin N // z ≠ x} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        { toFun := fun ⟨z, hz⟩ ↦ ⟨σ z, fun h ↦ hz (σ.injective (h.trans hσ.symm))⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨σ.symm z, fun h ↦ hz (by
            have := congrArg σ h; simpa [hσ] using this)⟩
          left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (σ.symm_apply_apply z)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (σ.apply_symm_apply z) }
      invFun := fun ρ ↦
        ⟨{ toFun := fun z ↦ if hz : z = x then x else (ρ ⟨z, hz⟩).1
           invFun := fun z ↦ if hz : z = x then x else (ρ.symm ⟨z, hz⟩).1
           left_inv := fun z ↦ by
             by_cases hz : z = x
             · simp [hz]
             · simp [hz, (ρ ⟨z, hz⟩).2]
           right_inv := fun z ↦ by
             by_cases hz : z = x
             · simp [hz]
             · simp [hz, (ρ.symm ⟨z, hz⟩).2] },
          by simp⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by ext z; by_cases hz : z = x <;> simp [hz, hσ]
      right_inv := fun ρ ↦ by ext ⟨z, hz⟩; simp [hz] }
  rw [← Fintype.card_subtype, Fintype.card_congr e_fix, Fintype.card_perm, hcard_sub]

private lemma card_bad_mapOfPerm_le {n N : ℕ} (hnN : n ≤ N)
    [DecidableEq (Fin n → Option (Fin n))] :
    (univ.filter fun σ : Equiv.Perm (Fin N) ↦ mapOfPerm n N σ ≠ fun _ ↦ none).card ≤
      n * n * (N - 1).factorial := by
  let cover : Finset (Equiv.Perm (Fin N)) :=
    (univ : Finset (Fin n × Fin n)).biUnion fun p ↦
      univ.filter fun σ : Equiv.Perm (Fin N) ↦
        σ ⟨p.1.1, lt_of_lt_of_le p.1.isLt hnN⟩ = ⟨p.2.1, lt_of_lt_of_le p.2.isLt hnN⟩
  have hsub : (univ.filter fun σ : Equiv.Perm (Fin N) ↦ mapOfPerm n N σ ≠ fun _ ↦ none) ⊆
      cover := by
    intro σ hσ
    have hne_none : mapOfPerm n N σ ≠ fun _ ↦ none := (mem_filter.mp hσ).2
    have hex : ∃ a : Fin n, mapOfPerm n N σ a ≠ none := by
      by_contra hall; push Not at hall; exact hne_none (funext hall)
    obtain ⟨a, ha⟩ := hex
    have haN : a.1 < N := lt_of_lt_of_le a.isLt hnN
    have hlt : (σ ⟨a.1, haN⟩).1 < n := by
      by_contra hge; exact ha (by simp [mapOfPerm, haN, hge])
    exact mem_biUnion.mpr ⟨(a, ⟨(σ ⟨a.1, haN⟩).1, hlt⟩), mem_univ _,
      mem_filter.mpr ⟨mem_univ _, Fin.ext rfl⟩⟩
  calc (univ.filter fun σ : Equiv.Perm (Fin N) ↦ mapOfPerm n N σ ≠ fun _ ↦ none).card
      ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin n × Fin n,
          (univ.filter fun σ : Equiv.Perm (Fin N) ↦
            σ ⟨p.1.1, lt_of_lt_of_le p.1.isLt hnN⟩ =
              ⟨p.2.1, lt_of_lt_of_le p.2.isLt hnN⟩).card := Finset.card_biUnion_le
    _ = ∑ _p : Fin n × Fin n, (N - 1).factorial :=
          Finset.sum_congr rfl fun _ _ ↦ card_perm_apply_eq _ _
    _ = n * n * (N - 1).factorial := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

private lemma eq_zero_of_perm_avg_zero {n : ℕ} (w : (Fin n → Option (Fin n)) → ℝ)
    (havg : ∀ N : ℕ, n ≤ N → ∑ σ : Equiv.Perm (Fin N), w (mapOfPerm n N σ) = 0) :
    w (fun _ ↦ none) = 0 := by
  classical
  let M : ℝ := ∑ f : Fin n → Option (Fin n), |w f|
  have hM_bound : ∀ f : Fin n → Option (Fin n), |w f| ≤ M := fun f ↦
    Finset.single_le_sum (f := fun g ↦ |w g|) (fun _ _ ↦ abs_nonneg _) (mem_univ f)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set val₀ : ℝ := w (fun _ ↦ none)
  have herr : ∀ N : ℕ, n + 1 ≤ N → |val₀| ≤ ((n * n : ℕ) : ℝ) / (N : ℝ) * (M + |val₀|) := by
    intro N hN
    have hnN : n ≤ N := by omega
    have hsum0 := havg N hnN
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    let bad : Finset (Equiv.Perm (Fin N)) :=
      univ.filter fun σ ↦ mapOfPerm n N σ ≠ fun _ ↦ none
    have hsplit : ∑ σ : Equiv.Perm (Fin N), (w (mapOfPerm n N σ) - val₀) =
        -(N.factorial : ℝ) * val₀ := by
      rw [Finset.sum_sub_distrib, hsum0, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_bad : ∑ σ ∈ bad, (w (mapOfPerm n N σ) - val₀) = -(N.factorial : ℝ) * val₀ := by
      rw [← hsplit]
      exact Finset.sum_subset (Finset.subset_univ bad) fun σ _ hσ ↦ by
        have h : mapOfPerm n N σ = fun _ ↦ none := by simpa [bad] using hσ
        rw [h]; exact sub_self val₀
    have habs_le : (N.factorial : ℝ) * |val₀| ≤ (bad.card : ℝ) * (M + |val₀|) := by
      have h1 : (N.factorial : ℝ) * |val₀| = |-(N.factorial : ℝ) * val₀| := by
        rw [abs_mul, abs_neg, abs_of_pos hfac_pos]
      rw [h1, ← hsum_bad]
      have hle1 := Finset.abs_sum_le_sum_abs (fun σ ↦ w (mapOfPerm n N σ) - val₀) bad
      have hle2 : ∑ σ ∈ bad, |w (mapOfPerm n N σ) - val₀| ≤ ∑ _σ ∈ bad, (M + |val₀|) :=
        Finset.sum_le_sum fun σ _ ↦
          (abs_sub _ _).trans (add_le_add_left (hM_bound (mapOfPerm n N σ)) _)
      have hle3 : (∑ _σ ∈ bad, (M + |val₀|)) = (bad.card : ℝ) * (M + |val₀|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      exact hle1.trans (hle2.trans hle3.le)
    have hbad_card : bad.card ≤ n * n * (N - 1).factorial := card_bad_mapOfPerm_le hnN
    have hbad_ratio : (bad.card : ℝ) / (N.factorial : ℝ) ≤ ((n * n : ℕ) : ℝ) / (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac_nat : N.factorial = N * (N - 1).factorial := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (N - 1) + 1 = N by omega]
      have hfac_eq : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
        exact_mod_cast hfac_nat
      have hcast : (bad.card : ℝ) ≤ ((n * n : ℕ) : ℝ) * ((N - 1).factorial : ℝ) := by
        exact_mod_cast hbad_card
      rw [div_le_div_iff₀ hfac_pos hN_pos, hfac_eq]; nlinarith
    have hdiv := (le_div_iff₀' hfac_pos).mpr habs_le
    have hnonneg : 0 ≤ M + |val₀| := add_nonneg hM_nonneg (abs_nonneg _)
    have hdiv' : |val₀| ≤ (bad.card : ℝ) / (N.factorial : ℝ) * (M + |val₀|) := by
      rwa [mul_div_right_comm] at hdiv
    exact hdiv'.trans (mul_le_mul_of_nonneg_right hbad_ratio hnonneg)
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ ((n * n : ℕ) : ℝ) / (N : ℝ) * (M + |val₀|))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat ((n * n : ℕ) : ℝ)).mul_const (M + |val₀|)
  exact abs_nonpos_iff.mp (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n + 1, herr⟩))

/-- **Orthogonality of symmetric Jack functions (degree $n$)**: for $\theta > 0$ and distinct
partitions $\lambda \ne \mu$ of $n$, $\langle P_\lambda, P_\mu \rangle_\theta = 0$. -/
theorem stableJackInner_stableJackP_eq_zero {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    {lam mu : n.Partition} (hne : lam ≠ mu) :
    stableJackInner θ n (stableJackP hθ lam) (stableJackP hθ mu) = 0 := by
  classical
  let e_n := partitionEquivSchurIndex (Fin n) n (by simp)
  let B_n : Module.Basis n.Partition ℝ (symmetricHomogeneousSubmodule (Fin n) ℝ n) :=
    (jackPolyBasis n hθ n).reindex e_n.symm
  have hB_n : ∀ ν : n.Partition, (B_n ν : MvPolynomial (Fin n) ℝ) = jackPolyPart n θ ν := fun ν ↦ by
    simp [B_n, e_n]
  have hproj : ∀ ν : n.Partition, ∃ φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ,
      ∀ ρ : n.Partition, φ (jackPolyPart n θ ρ) = if ρ = ν then 1 else 0 := fun ν ↦ by
    let ψ : symmetricHomogeneousSubmodule (Fin n) ℝ n →ₗ[ℝ] ℝ :=
      (Finsupp.lapply ν).comp B_n.repr.toLinearMap
    obtain ⟨φ, hφ⟩ :=
      (symmetricHomogeneousSubmodule (Fin n) ℝ n).subtype.exists_leftInverse_of_injective
        (Submodule.ker_subtype _)
    refine ⟨ψ.comp φ, fun ρ ↦ ?_⟩
    have h1 : φ (jackPolyPart n θ ρ) = B_n ρ := by
      rw [← hB_n ρ]; exact LinearMap.congr_fun hφ (B_n ρ)
    rw [LinearMap.comp_apply, h1]
    simp [ψ, Finsupp.single_apply, eq_comm]
  choose φ hφ using hproj
  let L_pair (ν₁ ν₂ : n.Partition) : BivPoly n →ₗ[ℝ] ℝ :=
    { toFun := fun F ↦ ∑ m ∈ F.support, φ ν₂ (F.coeff m) * φ ν₁ (MvPolynomial.monomial m 1)
      map_add' := fun F₁ F₂ ↦ by
        have hsub : (F₁ + F₂).support ⊆ F₁.support ∪ F₂.support := MvPolynomial.support_add
        have hS1 : F₁.support ⊆ F₁.support ∪ F₂.support := Finset.subset_union_left
        have hS2 : F₂.support ⊆ F₁.support ∪ F₂.support := Finset.subset_union_right
        rw [Finset.sum_subset hsub (fun m _ hm ↦ by
            rw [notMem_support_iff.mp hm, map_zero, zero_mul]),
          Finset.sum_subset hS1 (fun m _ hm ↦ by
            rw [notMem_support_iff.mp hm, map_zero, zero_mul]),
          Finset.sum_subset hS2 (fun m _ hm ↦ by
            rw [notMem_support_iff.mp hm, map_zero, zero_mul]),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]
      map_smul' := fun r F ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsm : ∀ m, (r • F).coeff m = r • F.coeff m := fun m ↦ by
          rw [bivSmul_eq, coeff_C_mul, smul_eq_C_mul]
        have hsub : (r • F).support ⊆ F.support := by
          intro m hm; rw [mem_support_iff, hsm] at hm
          exact mem_support_iff.mpr fun h0 ↦ hm (by simp [h0])
        rw [Finset.sum_subset hsub (fun m _ hm ↦ by
          rw [notMem_support_iff.mp hm, map_zero, zero_mul]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hsm, map_smul, smul_eq_mul, mul_assoc] }
  have hL_pair_prod : ∀ (ν₁ ν₂ : n.Partition) (p q : MvPolynomial (Fin n) ℝ),
      L_pair ν₁ ν₂ (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q) = φ ν₁ p * φ ν₂ q := by
    intro ν₁ ν₂ p q
    simp only [L_pair, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ m, (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q).coeff m =
        p.coeff m • q := fun m ↦ by
      rw [mul_comm, coeff_C_mul, MvPolynomial.coeff_map, mul_comm, smul_eq_C_mul]
    have hsub : (MvPolynomial.map MvPolynomial.C p * MvPolynomial.C q).support ⊆ p.support := by
      intro m hm; rw [mem_support_iff, hterm] at hm
      exact mem_support_iff.mpr fun h0 ↦ hm (by simp [h0])
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [notMem_support_iff.mp hm, map_zero, zero_mul])]
    conv_rhs => rw [p.as_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hterm m, map_smul, smul_eq_mul,
      show MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m 1 by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    ring
  have hdiag_N : ∀ (N : ℕ), n ≤ N → ∀ (ν₁ ν₂ : n.Partition), ν₁ ≠ ν₂ →
      L_pair ν₁ ν₂ (truncBiv n N (symX N (swapXYHom N (symX N (swapXYHom N
        (PowerSeries.coeff n (omegaKernel N θ))))))) = 0 := by
    intro N hnN ν₁ ν₂ hν
    obtain ⟨c, hc⟩ := omegaKernel_coeff_diag (N := N) hθ n
    rw [hc, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, smul_eq_mul,
      swapXYHom_mapC_mul_C, symX_mapC_mul_C]
    obtain ⟨d, _, hd⟩ := symmetrizePoly_nonsymmJack hθ (⇑η.1)
    rw [hd, swapXYHom_mapC_mul_C, symX_mapC_mul_C, hd, truncBiv_mapC_mul_C, hL_pair_prod]
    simp only [map_smul, smul_eq_mul]
    have hsum_η : ∑ i : Fin N, compSortDesc (⇑η.1) i = n :=
      (Equiv.sum_comp (Tuple.sortDesc (⇑η.1)) (⇑η.1)).trans (sum_compDeg η.1 η.2)
    let ρ : n.Partition := partOfAntitoneTuple (compSortDesc (⇑η.1)) hsum_η
    have hρ_card : ρ.parts.card ≤ N := card_partOfAntitoneTuple_le _ hsum_η
    have hpart_eq : partTuple N ρ = compSortDesc (⇑η.1) :=
      partTuple_partOfAntitoneTuple (Tuple.antitone_sortDesc (⇑η.1)) hsum_η
    have hjp : jackPoly N θ (compSortDesc (⇑η.1)) = jackPolyPart N θ ρ := by
      rw [jackPolyPart_of_le θ hρ_card, hpart_eq]
    rw [hjp, truncVar_jackPolyPart hnN hθ ρ, hφ ν₁ ρ, hφ ν₂ ρ]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hν
    · ring
    · ring
    · ring
  have hPi_diag : ∀ ν₁ ν₂ : n.Partition, ν₁ ≠ ν₂ →
      L_pair ν₁ ν₂ (PowerSeries.coeff n (kernelPi n θ)) = 0 := by
    intro ν₁ ν₂ hν
    rw [← polyOfMap_none θ]
    refine eq_zero_of_perm_avg_zero (fun f ↦ L_pair ν₁ ν₂ (polyOfMap θ f)) fun N hnN ↦ ?_
    have hzero_N := hdiag_N N hnN ν₁ ν₂ hν
    rw [truncBiv_symX_omegaKernel θ hnN, map_smul, map_sum, smul_eq_mul] at hzero_N
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    exact (mul_eq_zero.mp hzero_N).resolve_left (inv_ne_zero hfac_pos.ne')
  let A : n.Partition → n.Partition → ℝ :=
    fun ν₁ ν₂ ↦ L_pair ν₁ ν₂ (PowerSeries.coeff n (kernelPi n θ))
  have hA_expr : ∀ ν₁ ν₂ : n.Partition,
      A ν₁ ν₂ = ∑ ρ : n.Partition,
        ((zPart ρ : ℝ)⁻¹ * θ ^ ρ.parts.card) *
          (φ ν₁ (psumPart (Fin n) ℝ ρ) * φ ν₂ (psumPart (Fin n) ℝ ρ)) := fun ν₁ ν₂ ↦ by
    simp only [A, coeff_kernelPi_eq_psum, map_sum, map_smul, smul_eq_mul, hL_pair_prod]
  have hφ_eq_repr : ∀ (ν ρ : n.Partition),
      φ ν (psumPart (Fin n) ℝ ρ) = (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) ν := by
    intro ν ρ
    have hdecomp := ((stableJackPBasis hθ n).sum_repr (stablePsumPartBases ℝ ρ)).symm
    have hproj_eq := congrArg
      (fun x ↦ ((Submodule.subtype _).comp (stableSymmetricProj ℝ n n) x :
        MvPolynomial (Fin n) ℝ))
      hdecomp
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      coe_stableSymmetricProj_stablePsumPart_bases, map_sum] at hproj_eq
    rw [hproj_eq, map_sum]
    have hterm : ∀ x : n.Partition,
        φ ν (stableSymmetricProj ℝ n n
            ((stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) x •
              stableJackPBasis hθ n x) : MvPolynomial (Fin n) ℝ) =
        if x = ν then (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) x else 0 := fun x ↦ by
      rw [map_smul, Submodule.coe_smul, stableJackPBasis_apply,
        coe_stableSymmetricProj_stableJackP, map_smul, smul_eq_mul, hφ ν x, mul_ite, mul_one,
        mul_zero]
    simp only [hterm, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have hAG : ∀ α γ : n.Partition,
      ∑ β : n.Partition, A α β * stableJackInner θ n (stableJackP hθ β) (stableJackP hθ γ) =
        if α = γ then 1 else 0 := by
    intro α γ
    have hinner_eq : ∀ ρ : n.Partition,
        ∑ β : n.Partition,
          (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) β *
            stableJackInner θ n (stableJackP hθ β) (stableJackP hθ γ) =
        stableJackInner θ n (stablePsumPartBases ℝ ρ) (stableJackP hθ γ) := fun ρ ↦ by
      conv_rhs => rw [← (stableJackPBasis hθ n).sum_repr (stablePsumPartBases ℝ ρ)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        stableJackPBasis_apply]
    simp_rw [hA_expr, hφ_eq_repr, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ ρ : n.Partition,
        ∑ β : n.Partition,
          ((zPart ρ : ℝ)⁻¹ * θ ^ ρ.parts.card) *
            ((stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α *
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) β) *
            stableJackInner θ n (stableJackP hθ β) (stableJackP hθ γ) =
        (stablePsumBasis ℝ n).repr (stableJackP hθ γ) ρ *
          (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α := fun ρ ↦ by
      have hpull : ∑ β : n.Partition,
            ((zPart ρ : ℝ)⁻¹ * θ ^ ρ.parts.card) *
              ((stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α *
                (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) β) *
              stableJackInner θ n (stableJackP hθ β) (stableJackP hθ γ) =
          (((zPart ρ : ℝ)⁻¹ * θ ^ ρ.parts.card) *
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α) *
            ∑ β : n.Partition,
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) β *
                stableJackInner θ n (stableJackP hθ β) (stableJackP hθ γ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      rw [hpull, hinner_eq ρ, stableJackInner_apply]
      have hsum_single : ∑ μ : n.Partition,
            (stablePsumBasis ℝ n).repr (stablePsumPartBases ℝ ρ) μ *
              (stablePsumBasis ℝ n).repr (stableJackP hθ γ) μ *
              ((zPart μ : ℝ) * θ ^ (-(μ.parts.card : ℤ))) =
          (stablePsumBasis ℝ n).repr (stableJackP hθ γ) ρ *
            ((zPart ρ : ℝ) * θ ^ (-(ρ.parts.card : ℤ))) := by
        rw [Finset.sum_eq_single ρ]
        · rw [stablePsumBasis_repr_stablePsumPart, Finsupp.single_eq_same, one_mul]
        · intro μ _ hμ
          rw [stablePsumBasis_repr_stablePsumPart, Finsupp.single_eq_of_ne hμ, zero_mul,
            zero_mul]
        · intro h; exact absurd (mem_univ ρ) h
      rw [hsum_single]
      have hz : (zPart ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'
      have hθz : θ ^ ρ.parts.card * θ ^ (-(ρ.parts.card : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hθ.ne')]
      calc ((zPart ρ : ℝ)⁻¹ * θ ^ ρ.parts.card) *
            (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α *
            ((stablePsumBasis ℝ n).repr (stableJackP hθ γ) ρ *
              ((zPart ρ : ℝ) * θ ^ (-(ρ.parts.card : ℤ))))
          = ((zPart ρ : ℝ)⁻¹ * (zPart ρ : ℝ)) *
              (θ ^ ρ.parts.card * θ ^ (-(ρ.parts.card : ℤ))) *
              ((stablePsumBasis ℝ n).repr (stableJackP hθ γ) ρ *
                (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hz, hθz, one_mul, one_mul]
    simp_rw [hstep]
    have hrecomp : (stableJackPBasis hθ n).repr (stableJackP hθ γ) α =
        ∑ ρ : n.Partition,
          (stablePsumBasis ℝ n).repr (stableJackP hθ γ) ρ *
            (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ρ) α := by
      have h := congrArg ((Finsupp.lapply α).comp (stableJackPBasis hθ n).repr.toLinearMap)
        ((stablePsumBasis ℝ n).sum_repr (stableJackP hθ γ)).symm
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_sum,
        map_smul, Finsupp.smul_apply, smul_eq_mul, stablePsumBasis_apply] using h
    rw [← hrecomp, ← stableJackPBasis_apply hθ γ, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hdiag_self := hAG lam lam
  rw [Finset.sum_eq_single lam (fun β _ hβ ↦ by
      change L_pair lam β (PowerSeries.coeff n (kernelPi n θ)) * _ = 0
      rw [hPi_diag lam β hβ.symm, zero_mul])
    (fun h ↦ absurd (mem_univ lam) h), ite_eq_left rfl] at hdiag_self
  have hA_ne : A lam lam ≠ 0 := left_ne_zero_of_mul_eq_one hdiag_self
  have hdiag_off := hAG lam mu
  rw [Finset.sum_eq_single lam (fun β _ hβ ↦ by
      change L_pair lam β (PowerSeries.coeff n (kernelPi n θ)) * _ = 0
      rw [hPi_diag lam β hβ.symm, zero_mul])
    (fun h ↦ absurd (mem_univ lam) h), ite_eq_right hne] at hdiag_off
  exact (mul_eq_zero.mp hdiag_off).resolve_left hA_ne

/-- **Graded orthogonality of Jack symmetric functions**: for $\theta > 0$, distinct partitions
(of the same or different degrees) have orthogonal Jack symmetric functions under
`SymmetricFunction.jackInner θ`. -/
theorem SymmetricFunction.jackInner_stableJackP_eq_zero {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    {lam : n.Partition} {mu : m.Partition}
    (hne : (⟨n, lam⟩ : Σ k : ℕ, k.Partition) ≠ ⟨m, mu⟩) :
    PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)
      (SymmetricFunction.stableJackP hθ mu) = 0 := by
  rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def,
    PaperLib.SymmetricFunction.jackInner_of_of]
  split_ifs with hnm
  · subst hnm
    have hlm : lam ≠ mu := fun h ↦ hne (by subst h; rfl)
    exact stableJackInner_stableJackP_eq_zero hθ hlm
  · rfl

end Orthogonality

end TauCeti
