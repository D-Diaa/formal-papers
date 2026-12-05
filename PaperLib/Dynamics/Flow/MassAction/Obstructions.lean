module

public import PaperLib.Dynamics.Flow.MassAction.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Face Restriction, Rank Obstructions, and Cauchy–Binet Determinant for Mass-Action CRNs

Face invariance, boundary-to-interior reduction, rank obstructions to periodic orbits
(`rank = m`, `rank ≤ 1`, the general periodic-orbit rank bounds `2 ≤ rank < m`, rank-two strict
positivity, and the `m = 3` specialization), the reduced Jacobian on
`PaperLib.MassAction.ReactionNetwork.stoichSubspace`, the Cauchy–Binet formula for dynamically
nontrivial `(n, 3, 2)` reaction networks, and concrete benchmark examples
(`PaperLib.MassAction.lotkaNetwork`, `PaperLib.MassAction.ivanovaNetwork`,
`PaperLib.MassAction.saddleTwoThreeTwoNetwork`, `PaperLib.MassAction.trivialTwoTwoNetwork`).
All results are proved under standard Lean axioms.

## Main definitions

- **Face restriction & reduced Jacobian**: `PaperLib.MassAction.ReactionNetwork.activeReactions`,
  `PaperLib.MassAction.ReactionNetwork.restrictToFace`,
  `PaperLib.MassAction.ReactionNetwork.reducedJacobian`,
  `PaperLib.MassAction.ReactionNetwork.reducedJacobianDet`,
  `PaperLib.MassAction.ReactionNetwork.IsNondegenerateEquilibrium`,
  `PaperLib.MassAction.ReactionNetwork.IsSaddle`, `PaperLib.MassAction.minor2`.
- **Concrete examples**: `PaperLib.MassAction.lotkaNetwork`,
  `PaperLib.MassAction.ivanovaNetwork`, `PaperLib.MassAction.saddleTwoThreeTwoNetwork`,
  `PaperLib.MassAction.trivialTwoTwoNetwork`.

## Main results

- **Face invariance & rank obstructions**:
  `PaperLib.MassAction.ReactionNetwork.pos_iff_pos_zero_of_isNonnegSolution_periodic`,
  `PaperLib.MassAction.ReactionNetwork.restrictToFace_rank_le`,
  `PaperLib.MassAction.ReactionNetwork.restrictToFace_isPositivePeriodicOrbit`,
  `PaperLib.MassAction.ReactionNetwork.not_admitsPeriodicOrbit_of_rank_eq_m`,
  `PaperLib.MassAction.periodic_eq_const_of_hasDerivAt_contDiff`,
  `PaperLib.MassAction.ReactionNetwork.not_admitsPeriodicOrbit_of_rank_le_one`,
  `PaperLib.MassAction.ReactionNetwork.two_le_rank_and_rank_lt_m_of_admitsPeriodicOrbit`,
  `PaperLib.MassAction.ReactionNetwork.isPositivePeriodicOrbit_of_isPeriodicOrbit_of_rank_two`,
  `PaperLib.MassAction.ReactionNetwork.isDynamicallyNontrivial_of_admitsPeriodicOrbit_of_rank_two`,
  `PaperLib.MassAction.ReactionNetwork.rank_eq_two_of_admitsPeriodicOrbit_three`.
- **Cauchy–Binet & examples**:
  `PaperLib.MassAction.ReactionNetwork.reducedJacobianDet_three_two_eq`,
  `PaperLib.MassAction.ReactionNetwork.reducedJacobianDet_three_two_eq_at_equilibrium`,
  `PaperLib.MassAction.lotkaNetwork_properties`, `PaperLib.MassAction.ivanovaNetwork_properties`,
  `PaperLib.MassAction.saddleTwoThreeTwoNetwork_isSaddle`,
  `PaperLib.MassAction.trivialTwoTwoNetwork_obstructions`.

## References

- M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer, 2019,
  `doi:10.1007/978-3-030-03858-8`.
- G. Craciun and M. Feinberg, *Multiple Equilibria in Complex Chemical Reaction Networks: I. The
  Injectivity Property*, SIAM Journal on Applied Mathematics (2005),
  `doi:10.1137/s0036139904440278`.
- T. Wilhelm and R. Heinrich, *Smallest chemical reaction system with Hopf bifurcation*, Journal of
  Mathematical Chemistry (1995), `doi:10.1007/bf01165134`.
- A. J. Lotka, *Undamped oscillations derived from the law of mass action*, Journal of the American
  Chemical Society (1920), `doi:10.1021/ja01453a010`.
-/

public section

namespace PaperLib.MassAction
open scoped Matrix

private theorem periodic_mem_Icc_mod {α : Type*} {γ : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (t : ℝ) : ∃ s ∈ Set.Icc 0 T, γ t = γ s := by
  let k : ℤ := ⌊t / T⌋
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hlt_k : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  exact ⟨t - k • T, ⟨by rw [zsmul_eq_mul]; linarith, by rw [zsmul_eq_mul]; linarith⟩,
    (hper.sub_zsmul_eq k).symm⟩

/-- **One-dimensional periodic autonomous ODE lemma**: any `C¹` autonomous ODE `s'(t) = F(s(t))`
on `ℝ` has no nonconstant periodic solution. -/
theorem periodic_eq_const_of_hasDerivAt_contDiff {F s : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hs : ∀ t, HasDerivAt s (F (s t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic s T) : ∃ c, ∀ t, s t = c := by
  have hcont_s : Continuous s := continuous_iff_continuousAt.mpr fun t ↦ (hs t).continuousAt
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩ hcont_s.continuousOn
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hcont_s.continuousOn
  have hbounds (t : ℝ) : s t ∈ Set.Icc (s t_min) (s t_max) := by
    obtain ⟨r, hr, htr⟩ := periodic_mem_Icc_mod hT hper t; rw [htr]; exact ⟨ht_min hr, ht_max hr⟩
  have hmax : IsMaxOn s Set.univ t_max := fun t _ ↦ (hbounds t).2
  have hF_zero : F (s t_max) = 0 := (hmax.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero (hs t_max)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨s t_max, hbounds t_max⟩
    (hF.continuous_deriv le_rfl).norm.continuousOn
  have hLip : LipschitzOnWith ‖deriv F u₀‖₊ F (Set.Icc (s t_min) (s t_max)) :=
    (convex_Icc (s t_min) (s t_max)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ hF.differentiable one_ne_zero u) fun _ hu ↦ hu₀ hu
  have heq : s = fun _ : ℝ ↦ s t_max :=
    ODE_solution_unique_univ (v := fun _ ↦ F) (s := fun _ ↦ Set.Icc (s t_min) (s t_max))
      (fun _ ↦ hLip) (fun t ↦ ⟨hs t, hbounds t⟩)
      (fun t ↦ ⟨hF_zero.symm ▸ hasDerivAt_const t (s t_max), hbounds t_max⟩) rfl
  exact ⟨s t_max, fun t ↦ congrFun heq t⟩

namespace ReactionNetwork

/-! ### Face Invariance, Face Restriction, and Rank Obstructions -/

section FaceRestrictionAndRank
variable {n m : ℕ}

private theorem periodic_add_nat_mul {α : Type*} (f : ℝ → α) {T : ℝ}
    (hper : Function.Periodic f T) (b : ℝ) (k : ℕ) : f (b + (k : ℝ) * T) = f b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_add, add_mul, Nat.cast_one, one_mul, ← add_assoc, hper, ih]

private theorem prod_pow_le_prod_pow {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (a : ι → ℕ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ^ a i ≤ ∏ i ∈ s, g i ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hfk := hf k (Finset.mem_insert_self k s); have hgk := hfg k (Finset.mem_insert_self k s)
    rw [Finset.prod_insert hks, Finset.prod_insert hks]
    exact mul_le_mul (pow_le_pow_left₀ hfk hgk _)
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ pow_nonneg (hf i (Finset.mem_insert_of_mem hi)) _)
      (pow_nonneg (hfk.trans hgk) _)

private theorem sum_comp_emb_le {α β : Type*} [Fintype α] [Fintype β] (f : α ↪ β) (g : β → ℕ) :
    ∑ i : α, g (f i) ≤ ∑ j : β, g j := by
  classical
  exact (Finset.sum_map Finset.univ f g).symm.trans_le
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private theorem map_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) :
    Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding = s := by
  ext x; rw [Finset.mem_map]; refine ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ Finset.orderEmbOfFin_mem s rfl a,
    fun hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin s rfl]; exact hx
  exact ⟨a, Finset.mem_univ a, rfl⟩

/-- Along any nonnegative periodic solution with nonnegative rates, the support `{i | 0 < γ t i}`
is constant in time. -/
theorem pos_iff_pos_zero_of_isNonnegSolution_periodic {N : ReactionNetwork n m} {κ : Fin m → ℝ}
    (hκ : ∀ j, 0 ≤ κ j) {γ : ℝ → Fin n → ℝ} (hγ : N.IsNonnegSolution κ γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (t : ℝ) (i : Fin n) : 0 < γ t i ↔ 0 < γ 0 i := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun r ↦ (hγ.1 r).continuousAt
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hcont.norm.continuousOn
  have hR (s : ℝ) (k : Fin n) : γ s k ≤ ‖γ t₀‖ + 1 := by
    obtain ⟨r, hr, hsr⟩ := periodic_mem_Icc_mod hT hper s
    have hnorm := (norm_le_pi_norm (γ r) k).trans (ht₀ hr)
    rw [← hsr, Real.norm_of_nonneg (hγ.2 s k)] at hnorm; linarith
  let C := ‖γ t₀‖ + 1; have hC1 : 1 ≤ C := by linarith [norm_nonneg (γ t₀)]
  have hC0 : 0 ≤ C := by linarith
  let M : ℝ := ∑ j, (N.source j i : ℝ) * κ j * C ^ complexMolecularity (N.source j)
  have hderiv_nonneg (s : ℝ) : 0 ≤ M * γ s i + N.vectorField κ (γ s) i := by
    have hnonneg_prod : 0 ≤ ∑ j, (N.target j i : ℝ) * (κ j * monomial (N.source j) (γ s)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hκ j) (monomial_nonneg_of_mem_nonnegOrthant (hγ.2 s)))
    have hle_M : ∑ j, (N.source j i : ℝ) * (κ j * monomial (N.source j) (γ s)) ≤ M * γ s i := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      cases haj : N.source j i with
      | zero => simp only [Nat.cast_zero, zero_mul]; positivity
      | succ c =>
        have hmon : monomial (N.source j) (γ s) =
            γ s i * (γ s i ^ c * ∏ k ∈ Finset.univ.erase i, γ s k ^ N.source j k) := by
          rw [monomial_def, ← Finset.mul_prod_erase Finset.univ (fun k ↦ γ s k ^ N.source j k)
            (Finset.mem_univ i), haj, pow_succ']; ring
        have hpow_le : γ s i ^ c * ∏ k ∈ Finset.univ.erase i, γ s k ^ N.source j k ≤
            C ^ complexMolecularity (N.source j) := by
          have h1 := mul_le_mul (pow_le_pow_left₀ (hγ.2 s i) (hR s i) c)
            (prod_pow_le_prod_pow (Finset.univ.erase i) (N.source j)
              (fun k _ ↦ hγ.2 s k) (fun k _ ↦ hR s k))
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hγ.2 s _) _) (pow_nonneg hC0 _)
          have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (Nat.le_succ c))
            (Finset.prod_nonneg fun k (_ : k ∈ Finset.univ.erase i) ↦ pow_nonneg hC0 (N.source j k))
          refine (h1.trans h2).trans_eq ?_
          rw [complexMolecularity_def, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.mul_prod_erase Finset.univ (fun k ↦ C ^ N.source j k) (Finset.mem_univ i), haj]
        rw [hmon]
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le
          (mul_nonneg (Nat.cast_nonneg (c + 1)) (hκ j))) (hγ.2 s i)]
    have hsplit : N.vectorField κ (γ s) i =
        (∑ j, (N.target j i : ℝ) * (κ j * monomial (N.source j) (γ s))) -
          (∑ j, (N.source j i : ℝ) * (κ j * monomial (N.source j) (γ s))) := by
      simp [vectorField_apply, stoichMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    linarith
  let hfun : ℝ → ℝ := fun s ↦ Real.exp (M * s) * γ s i
  have hfun_deriv (s : ℝ) :
      HasDerivAt hfun (Real.exp (M * s) * (M * γ s i + N.vectorField κ (γ s) i)) s := by
    simpa [hfun, mul_assoc, mul_add, add_mul, add_comm] using
      (((hasDerivAt_id s).const_mul M).exp).fun_smul ((hasDerivAt_pi.mp (hγ.1 s)) i)
  have hmono := monotone_of_hasDerivAt_nonneg hfun_deriv
    fun s ↦ mul_nonneg (Real.exp_pos _).le (hderiv_nonneg s)
  have hstep {a b : ℝ} (ha : 0 < γ a i) : 0 < γ b i := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((a - b) / T)
    have hab : a ≤ b + (k : ℕ) * T := by have hk' := (div_lt_iff₀ hT).mp hk; linarith
    exact pos_of_mul_pos_right (by simpa [hfun, periodic_add_nat_mul γ hper b k] using
      (mul_pos (Real.exp_pos _) ha).trans_le (hmono hab)) (Real.exp_pos (M * (b + (k : ℕ) * T))).le
  exact ⟨fun ht ↦ hstep ht, fun h0 ↦ hstep h0⟩

section FaceDefs
variable (N : ReactionNetwork n m)

/-- Active reactions on a species face `S : Finset (Fin n)`. -/
@[expose] def activeReactions (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ ∀ i ∉ S, N.source j i = 0

theorem activeReactions_def (S : Finset (Fin n)) :
    N.activeReactions S = Finset.univ.filter fun j ↦ ∀ i ∉ S, N.source j i = 0 := rfl

theorem mem_activeReactions_iff (S : Finset (Fin n)) (j : Fin m) :
    j ∈ N.activeReactions S ↔ ∀ i ∉ S, N.source j i = 0 := by simp [activeReactions_def]

/-- Restriction of `N` to the species face `S` and its active reactions `N.activeReactions S`. -/
@[expose] noncomputable def restrictToFace (S : Finset (Fin n)) :
    ReactionNetwork S.card (N.activeReactions S).card where
  source j' i' := N.source ((N.activeReactions S).orderEmbOfFin rfl j') (S.orderEmbOfFin rfl i')
  target j' i' := N.target ((N.activeReactions S).orderEmbOfFin rfl j') (S.orderEmbOfFin rfl i')

@[simp] theorem restrictToFace_source (S : Finset (Fin n))
    (j' : Fin (N.activeReactions S).card) (i' : Fin S.card) :
    (N.restrictToFace S).source j' i' =
      N.source ((N.activeReactions S).orderEmbOfFin rfl j') (S.orderEmbOfFin rfl i') := rfl

@[simp] theorem restrictToFace_target (S : Finset (Fin n))
    (j' : Fin (N.activeReactions S).card) (i' : Fin S.card) :
    (N.restrictToFace S).target j' i' =
      N.target ((N.activeReactions S).orderEmbOfFin rfl j') (S.orderEmbOfFin rfl i') := rfl

@[simp] theorem restrictToFace_stoichMatrix (S : Finset (Fin n)) :
    (N.restrictToFace S).stoichMatrix =
      N.stoichMatrix.submatrix (S.orderEmbOfFin rfl) ((N.activeReactions S).orderEmbOfFin rfl) := by
  ext i' j'; simp [stoichMatrix_apply]

private theorem stoichMatrix_ext_active (S : Finset (Fin n))
    (u : Fin (N.activeReactions S).card → ℝ) (i : Fin n) :
    (N.stoichMatrix *ᵥ ∑ j', u j' • Pi.single ((N.activeReactions S).orderEmbOfFin rfl j') 1) i =
      ∑ j', N.stoichMatrix i ((N.activeReactions S).orderEmbOfFin rfl j') * u j' := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j' _ ↦ by simp [mul_comm]

/-- Face restriction cannot increase stoichiometric rank. -/
theorem restrictToFace_rank_le (S : Finset (Fin n)) : (N.restrictToFace S).rank ≤ N.rank := by
  let π : (Fin n → ℝ) →ₗ[ℝ] (Fin S.card → ℝ) :=
    { toFun := fun x i' ↦ x (S.orderEmbOfFin rfl i'),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le π N.stoichSubspace)
  rintro _ ⟨u, rfl⟩
  refine ⟨_, ⟨∑ j', u j' • Pi.single ((N.activeReactions S).orderEmbOfFin rfl j') 1, rfl⟩,
    funext fun i' ↦ ?_⟩
  have h := N.stoichMatrix_ext_active S u (S.orderEmbOfFin rfl i')
  simp only [π, LinearMap.coe_mk, AddHom.coe_mk, restrictToFace_stoichMatrix, Matrix.mulVec,
    dotProduct] at h ⊢
  exact h

theorem restrictToFace_isSourceMolecularityLe (S : Finset (Fin n)) {d : ℕ}
    (h : N.IsSourceMolecularityLe d) : (N.restrictToFace S).IsSourceMolecularityLe d :=
  fun j' ↦ (sum_comp_emb_le (S.orderEmbOfFin rfl).toEmbedding
    (N.source ((N.activeReactions S).orderEmbOfFin rfl j'))).trans (h _)

theorem restrictToFace_isTargetMolecularityLe (S : Finset (Fin n)) {d : ℕ}
    (h : N.IsTargetMolecularityLe d) : (N.restrictToFace S).IsTargetMolecularityLe d :=
  fun j' ↦ (sum_comp_emb_le (S.orderEmbOfFin rfl).toEmbedding
    (N.target ((N.activeReactions S).orderEmbOfFin rfl j'))).trans (h _)

theorem restrictToFace_isQuadratic (S : Finset (Fin n)) (h : N.IsQuadratic) :
    (N.restrictToFace S).IsQuadratic := N.restrictToFace_isSourceMolecularityLe S h

theorem restrictToFace_isBimolecular (S : Finset (Fin n)) (h : N.IsBimolecular) :
    (N.restrictToFace S).IsBimolecular :=
  ⟨N.restrictToFace_isSourceMolecularityLe S h.1, N.restrictToFace_isTargetMolecularityLe S h.2⟩

theorem restrictToFace_isTrimolecular (S : Finset (Fin n)) (h : N.IsTrimolecular) :
    (N.restrictToFace S).IsTrimolecular :=
  ⟨N.restrictToFace_isSourceMolecularityLe S h.1, N.restrictToFace_isTargetMolecularityLe S h.2⟩

theorem restrictToFace_isTetramolecular (S : Finset (Fin n)) (h : N.IsTetramolecular) :
    (N.restrictToFace S).IsTetramolecular :=
  ⟨N.restrictToFace_isSourceMolecularityLe S h.1, N.restrictToFace_isTargetMolecularityLe S h.2⟩

theorem restrictToFace_source_proportional (S : Finset (Fin n))
    {j₁ j₂ : Fin (N.activeReactions S).card} {c : ℕ}
    (h : ∀ i, N.source ((N.activeReactions S).orderEmbOfFin rfl j₁) i =
      c * N.source ((N.activeReactions S).orderEmbOfFin rfl j₂) i) :
    ∀ i', (N.restrictToFace S).source j₁ i' = c * (N.restrictToFace S).source j₂ i' :=
  fun i' ↦ h (S.orderEmbOfFin rfl i')
end FaceDefs

private theorem monomial_inactive_eq_zero {N : ReactionNetwork n m} {S : Finset (Fin n)}
    {x : Fin n → ℝ} (hxS : ∀ i ∉ S, x i = 0) {j : Fin m} (hj : j ∉ N.activeReactions S) :
    monomial (N.source j) x = 0 := by
  rw [mem_activeReactions_iff] at hj; push Not at hj
  rcases hj with ⟨k, hk, hnk⟩
  exact (monomial_eq_zero_iff (N.source j) x).mpr ⟨k, hxS k hk, Nat.pos_of_ne_zero hnk⟩

private theorem sum_activeReactions_eq {N : ReactionNetwork n m} {S : Finset (Fin n)}
    {x : Fin n → ℝ} (hxS : ∀ i ∉ S, x i = 0) (κ : Fin m → ℝ) (i : Fin n) :
    N.vectorField κ x i =
      ∑ j ∈ N.activeReactions S, N.stoichMatrix i j * (κ j * monomial (N.source j) x) := by
  rw [vectorField_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N.activeReactions S)]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ N.activeReactions S),
      N.stoichMatrix i j * (κ j * monomial (N.source j) x) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp [monomial_inactive_eq_zero hxS (Finset.mem_filter.mp hj).2]
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem target_eq_zero_outside_support {N : ReactionNetwork n m} {κ : Fin m → ℝ}
    (hκ : ∀ j, 0 < κ j) {γ : ℝ → Fin n → ℝ} (hγ : N.IsNonnegSolution κ γ)
    {S : Finset (Fin n)} (hS : ∀ t i, i ∈ S ↔ 0 < γ t i)
    {j : Fin m} (hj : j ∈ N.activeReactions S) {i : Fin n} (hi : i ∉ S) : N.target j i = 0 := by
  have hxS (k : Fin n) (hk : k ∉ S) : γ 0 k = 0 :=
    le_antisymm (not_lt.mp fun hlt ↦ hk ((hS 0 k).mpr hlt)) (hγ.2 0 k)
  have hγ_zero (t : ℝ) : γ t i = 0 :=
    le_antisymm (not_lt.mp fun hlt ↦ hi ((hS t i).mpr hlt)) (hγ.2 t i)
  have hderiv0 : N.vectorField κ (γ 0) i = 0 :=
    ((hasDerivAt_pi.mp (hγ.1 0)) i).unique (by simpa [hγ_zero] using hasDerivAt_const 0 (0 : ℝ))
  have hmon_pos : 0 < monomial (N.source j) (γ 0) := Finset.prod_pos fun k _ ↦ by
    by_cases hk : k ∈ S
    · exact pow_pos ((hS 0 k).mp hk) _
    · rw [(N.mem_activeReactions_iff S j).mp hj k hk, pow_zero]; exact zero_lt_one
  have hvf_eq : N.vectorField κ (γ 0) i = ∑ j' ∈ N.activeReactions S,
      (N.target j' i : ℝ) * (κ j' * monomial (N.source j') (γ 0)) :=
    (sum_activeReactions_eq hxS κ i).trans <| Finset.sum_congr rfl fun j' hj' ↦ by
      rw [stoichMatrix_apply, (N.mem_activeReactions_iff S j').mp hj' i hi, Nat.cast_zero, sub_zero]
  have hnonneg : ∀ j' ∈ N.activeReactions S,
      0 ≤ (N.target j' i : ℝ) * (κ j' * monomial (N.source j') (γ 0)) := fun j' _ ↦
    mul_nonneg (Nat.cast_nonneg (N.target j' i))
      (mul_nonneg (hκ j').le (monomial_nonneg_of_mem_nonnegOrthant (hγ.2 0)))
  have hle := Finset.single_le_sum hnonneg hj; rw [← hvf_eq, hderiv0] at hle
  exact Nat.cast_eq_zero.mp
    ((mul_eq_zero.mp (le_antisymm hle (hnonneg j hj))).resolve_right (mul_pos (hκ j) hmon_pos).ne')

/-- Restricting a nonnegative periodic orbit `γ` to its support face `S = {i | 0 < γ 0 i}`
yields a positive periodic orbit of `N.restrictToFace S`. -/
theorem restrictToFace_isPositivePeriodicOrbit {N : ReactionNetwork n m} {κ : Fin m → ℝ}
    (hκ : ∀ j, 0 < κ j) {γ : ℝ → Fin n → ℝ} (hγ : N.IsPeriodicOrbit κ γ) :
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < γ 0 i
    let κ' : Fin (N.activeReactions S).card → ℝ :=
      fun j' ↦ κ ((N.activeReactions S).orderEmbOfFin rfl j')
    let γ' : ℝ → Fin S.card → ℝ := fun t i' ↦ γ t (S.orderEmbOfFin rfl i')
    (∀ j', 0 < κ' j') ∧ (N.restrictToFace S).IsPositivePeriodicOrbit κ' γ' := by
  intro S κ' γ'; rcases hγ with ⟨hsol, ⟨T, hT, hper⟩, hnc⟩
  have hS (t : ℝ) (i : Fin n) : i ∈ S ↔ 0 < γ t i := by
    simpa [S] using (N.pos_iff_pos_zero_of_isNonnegSolution_periodic
      (fun j ↦ (hκ j).le) hsol hT hper t i).symm
  have hpos' : ∀ t, γ' t ∈ posOrthant S.card := fun t i' ↦
    (hS t (S.orderEmbOfFin rfl i')).mp (Finset.orderEmbOfFin_mem S rfl i')
  have hsol' : (N.restrictToFace S).IsSolution κ' γ' := fun t ↦ hasDerivAt_pi.mpr fun i' ↦ by
    have hi := (hasDerivAt_pi.mp (hsol.1 t)) (S.orderEmbOfFin rfl i')
    have hvf : N.vectorField κ (γ t) (S.orderEmbOfFin rfl i') =
        (N.restrictToFace S).vectorField κ' (γ' t) i' := by
      rw [sum_activeReactions_eq
        (fun k hk ↦ le_antisymm (not_lt.mp fun hlt ↦ hk ((hS t k).mpr hlt)) (hsol.2 t k)),
        vectorField_apply]
      nth_rw 1 [← map_orderEmbOfFin (N.activeReactions S)]; rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hj'_mem := Finset.orderEmbOfFin_mem (N.activeReactions S) rfl j'
      have hmon : monomial (N.source ((N.activeReactions S).orderEmbOfFin rfl j')) (γ t) =
          monomial ((N.restrictToFace S).source j') (γ' t) := by
        rw [monomial_def, monomial_def,
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
        have h_out : ∏ k ∈ Finset.univ.filter (· ∉ S),
            γ t k ^ N.source ((N.activeReactions S).orderEmbOfFin rfl j') k = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            rw [(N.mem_activeReactions_iff S _).mp hj'_mem k (Finset.mem_filter.mp hk).2, pow_zero]
        rw [h_out, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
        nth_rw 1 [← map_orderEmbOfFin S]; rw [Finset.prod_map]; rfl
      simp only [RelEmbedding.coe_toEmbedding, stoichMatrix_apply, restrictToFace_target,
        restrictToFace_source, κ', hmon]
    rw [hvf] at hi; exact hi
  have hnc' : ¬ ∃ c', ∀ t, γ' t = c' := by
    rintro ⟨c', hc'⟩; let e := Equiv.ofInjective _ (S.orderEmbOfFin rfl).injective
    refine hnc ⟨fun i ↦ if hmem : i ∈ S then
        c' (e.symm ⟨i, by simpa [Finset.range_orderEmbOfFin S rfl] using hmem⟩) else 0,
      fun t ↦ funext fun i ↦ ?_⟩
    by_cases hmem : i ∈ S
    · obtain ⟨i', rfl⟩ : i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact hmem
      have he : e.symm ⟨S.orderEmbOfFin rfl i', by
          simp [Finset.range_orderEmbOfFin S rfl, hmem]⟩ = i' := e.symm_apply_apply i'
      simpa [dite_eq_left, hmem, he, γ'] using congrFun (hc' t) i'
    · simp [hmem, le_antisymm (not_lt.mp fun hlt ↦ hmem ((hS t i).mpr hlt)) (hsol.2 t i)]
  exact ⟨fun j' ↦ hκ _, ⟨⟨hsol', hpos'⟩, ⟨T, hT, fun t ↦ funext fun i' ↦
    congrFun (hper t) (S.orderEmbOfFin rfl i')⟩, hnc'⟩⟩

/-- **Full-rank no-periodic-orbit theorem**: if `N.rank = m`, then `N` admits no periodic
orbit. -/
theorem not_admitsPeriodicOrbit_of_rank_eq_m {N : ReactionNetwork n m} (hrank : N.rank = m) :
    ¬ N.AdmitsPeriodicOrbit := by
  rintro ⟨κ, hκ, γ, hγ⟩; let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < γ 0 i
  obtain ⟨hκ', hγ'⟩ := N.restrictToFace_isPositivePeriodicOrbit hκ hγ
  have hm' : 0 < (N.activeReactions S).card := by
    by_contra hm0
    refine hγ'.2.2 ⟨fun i' ↦ γ 0 (S.orderEmbOfFin rfl i'), fun t ↦ funext fun i' ↦ ?_⟩
    have hderiv (s : ℝ) : HasDerivAt (fun r ↦ γ r (S.orderEmbOfFin rfl i')) 0 s := by
      have hs := (hasDerivAt_pi.mp (hγ'.1.1 s)) i'
      have hvf0 : (N.restrictToFace S).vectorField
          (fun j' ↦ κ ((N.activeReactions S).orderEmbOfFin rfl j'))
          (fun i' ↦ γ s (S.orderEmbOfFin rfl i')) i' = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ absurd j'.isLt (by omega)
      rw [hvf0] at hs; exact hs
    exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hnt' : (N.restrictToFace S).IsDynamicallyNontrivial := by
    by_contra hnt
    exact (N.restrictToFace S).not_isPositivePeriodicOrbit_of_not_isDynamicallyNontrivial
      hnt hκ' hγ'
  obtain ⟨u', hu', hSu'⟩ := hnt'; let g := (N.activeReactions S).orderEmbOfFin rfl
  let uExt : Fin m → ℝ := ∑ j', u' j' • Pi.single (g j') (1 : ℝ)
  have hSuExt : N.stoichMatrix *ᵥ uExt = 0 := by
    have hS (t : ℝ) (i : Fin n) : i ∈ S ↔ 0 < γ t i := by
      simpa [S] using (N.pos_iff_pos_zero_of_isNonnegSolution_periodic
        (fun j ↦ (hκ j).le) hγ.1 hγ.2.1.choose_spec.1 hγ.2.1.choose_spec.2 t i).symm
    ext i; rw [N.stoichMatrix_ext_active S u' i, Pi.zero_apply]
    by_cases hi : i ∈ S
    · obtain ⟨i', rfl⟩ : i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hSu' i'
    · refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hj'_mem := Finset.orderEmbOfFin_mem (N.activeReactions S) rfl j'
      have hsrc0 : N.source (g j') i = 0 := (N.mem_activeReactions_iff S (g j')).mp hj'_mem i hi
      have htgt0 : N.target (g j') i = 0 :=
        target_eq_zero_outside_support hκ hγ.1 hS hj'_mem hi
      dsimp only [g] at hsrc0 htgt0; simp [stoichMatrix_apply, hsrc0, htgt0]
  have hinj : Function.Injective N.stoichMatrix.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker N.stoichMatrix.mulVecLin
    rw [← stoichSubspace_def, ← rank_def, hrank, Module.finrank_fin_fun] at hrn; omega
  have hu0 : uExt = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hSuExt)
  have hu_pos : uExt (g ⟨0, hm'⟩) = u' ⟨0, hm'⟩ := by
    simp only [uExt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single_of_mem ⟨0, hm'⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp [Ne.symm (fun heq ↦ hb (g.injective heq))]
  have hgt := hu' ⟨0, hm'⟩; rw [← hu_pos, hu0, Pi.zero_apply] at hgt; exact lt_irrefl _ hgt

/-- **Rank `≤ 1` no-periodic-orbit theorem**: any network with rank `≤ 1` admits no periodic
orbit. -/
theorem not_admitsPeriodicOrbit_of_rank_le_one {N : ReactionNetwork n m} (hrank : N.rank ≤ 1) :
    ¬ N.AdmitsPeriodicOrbit := by
  rintro ⟨κ, _, γ, ⟨hsol, _⟩, ⟨T, hT, hper⟩, hnc⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrank with h0 | h1
  · have hbot : N.stoichSubspace = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact hnc ⟨γ 0, fun t ↦ by
      have hmem := N.sub_zero_mem_stoichSubspace_of_isSolution hsol t
      rwa [hbot, Submodule.mem_bot, sub_eq_zero] at hmem⟩
  · obtain ⟨v₀, hv₀⟩ := finrank_eq_one_iff'.mp h1
    have hv₀_ne : (v₀ : Fin n → ℝ) ≠ 0 := fun h ↦ hv₀.1 (Subtype.ext h)
    obtain ⟨i₀, hi₀_raw⟩ := Function.ne_iff.mp hv₀_ne
    have hi₀ : v₀.1 i₀ ≠ 0 := by simpa using hi₀_raw
    have hcoeff (t : ℝ) : γ t = γ 0 + ((v₀.1 i₀)⁻¹ * (γ t i₀ - γ 0 i₀)) • v₀.1 := by
      obtain ⟨c, hc⟩ := hv₀.2 ⟨γ t - γ 0, N.sub_zero_mem_stoichSubspace_of_isSolution hsol t⟩
      have hvec : γ t - γ 0 = c • v₀.1 := (congrArg Subtype.val hc).symm
      have hi_eq : γ t i₀ - γ 0 i₀ = c * v₀.1 i₀ := by simpa [smul_eq_mul] using congrFun hvec i₀
      have hc_eq : c = (v₀.1 i₀)⁻¹ * (γ t i₀ - γ 0 i₀) := by field_simp [hi₀]; linarith
      rw [← hc_eq, ← hvec]; abel
    let s : ℝ → ℝ := fun t ↦ (v₀.1 i₀)⁻¹ * (γ t i₀ - γ 0 i₀)
    let F : ℝ → ℝ := fun u ↦ (v₀.1 i₀)⁻¹ * N.vectorField κ (γ 0 + u • v₀.1) i₀
    have hF : ContDiff ℝ 1 F := contDiff_const.mul ((contDiff_pi.mp contDiff_id i₀).comp
      (((N.contDiff_vectorField κ).of_le le_top).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))))
    have hs_deriv (t : ℝ) : HasDerivAt s (F (s t)) t := by
      have hm := (((hasDerivAt_pi.mp (hsol t)) i₀).sub_const (γ 0 i₀)).const_mul (v₀.1 i₀)⁻¹
      rwa [show (v₀.1 i₀)⁻¹ * N.vectorField κ (γ t) i₀ = F (s t) by
        dsimp only [F, s]; rw [← hcoeff t]] at hm
    obtain ⟨c, hc⟩ := periodic_eq_const_of_hasDerivAt_contDiff hF hs_deriv hT
      (fun t ↦ by simp [s, show γ (t + T) = γ t from hper t])
    exact hnc ⟨γ 0 + c • v₀.1, fun t ↦ by rw [hcoeff t, ← hc t]⟩

/-- **Rank-two positivity theorem**: if `N.rank = 2` and `N.HasNoTrivialSpecies`, then every
periodic orbit of `N` with positive rate constants `κ` is strictly positive. -/
theorem isPositivePeriodicOrbit_of_isPeriodicOrbit_of_rank_two {N : ReactionNetwork n m}
    (hrank : N.rank = 2) (hntriv : N.HasNoTrivialSpecies) {κ : Fin m → ℝ} (hκ : ∀ j, 0 < κ j)
    {γ : ℝ → Fin n → ℝ} (hγ : N.IsPeriodicOrbit κ γ) : N.IsPositivePeriodicOrbit κ γ := by
  by_contra hnot
  have hS_ne : ∃ i₀ : Fin n, ¬ 0 < γ 0 i₀ := by
    by_contra! hall
    exact hnot ⟨⟨hγ.1.1, fun t i ↦ (N.pos_iff_pos_zero_of_isNonnegSolution_periodic
      (fun j ↦ (hκ j).le) hγ.1 hγ.2.1.choose_spec.1 hγ.2.1.choose_spec.2 t i).mpr (hall i)⟩, hγ.2⟩
  rcases hS_ne with ⟨i₀, hi₀⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < γ 0 i
  have hi₀_not : i₀ ∉ S := by simpa [S] using hi₀
  have hS (t : ℝ) (i : Fin n) : i ∈ S ↔ 0 < γ t i := by
    simpa [S] using (N.pos_iff_pos_zero_of_isNonnegSolution_periodic
      (fun j ↦ (hκ j).le) hγ.1 hγ.2.1.choose_spec.1 hγ.2.1.choose_spec.2 t i).symm
  let g := (N.activeReactions S).orderEmbOfFin rfl
  let W_act : Submodule ℝ (Fin n → ℝ) := LinearMap.range (N.stoichMatrix.submatrix id g).mulVecLin
  have hW_le : W_act ≤ N.stoichSubspace := by
    rintro _ ⟨u, rfl⟩
    refine ⟨∑ j', u j' • Pi.single (g j') (1 : ℝ), funext fun i ↦ ?_⟩
    have h := N.stoichMatrix_ext_active S u i
    simp only [Matrix.mulVec, dotProduct] at h ⊢; exact h
  have hW_i0 : ∀ v ∈ W_act, v i₀ = 0 := by
    rintro _ ⟨u, rfl⟩; change ((N.stoichMatrix.submatrix id g) *ᵥ u) i₀ = 0
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hj'_mem := Finset.orderEmbOfFin_mem (N.activeReactions S) rfl j'
    have hsrc0 : N.source (g j') i₀ = 0 :=
      (N.mem_activeReactions_iff S (g j')).mp hj'_mem i₀ hi₀_not
    have htgt0 : N.target (g j') i₀ = 0 :=
      target_eq_zero_outside_support hκ hγ.1 hS hj'_mem hi₀_not
    simp [stoichMatrix_apply, hsrc0, htgt0]
  have hnot_triv := hntriv i₀
  rw [N.isTrivialSpecies_iff_stoichMatrix_eq_zero] at hnot_triv; push Not at hnot_triv
  rcases hnot_triv with ⟨j₀, hj₀⟩
  have hj₀_not : (N.stoichMatrix *ᵥ Pi.single j₀ (1 : ℝ)) ∉ W_act := fun hmem ↦ hj₀ <| by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hW_i0 _ hmem
  have hfin_lt : Module.finrank ℝ W_act < 2 := by
    rw [← hrank, rank_def]
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hW_le fun heq ↦ hj₀_not (heq ▸ ⟨Pi.single j₀ 1, rfl⟩))
  let π : (Fin n → ℝ) →ₗ[ℝ] (Fin S.card → ℝ) :=
    { toFun := fun x i' ↦ x (S.orderEmbOfFin rfl i'),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsub_map : (N.restrictToFace S).stoichSubspace ≤ W_act.map π := by
    rintro _ ⟨u, rfl⟩
    refine ⟨(N.stoichMatrix.submatrix id g) *ᵥ u, ⟨u, rfl⟩, funext fun i' ↦ ?_⟩
    change ((N.stoichMatrix.submatrix id g) *ᵥ u) (S.orderEmbOfFin rfl i') =
      ((N.restrictToFace S).stoichMatrix *ᵥ u) i'
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      restrictToFace_stoichMatrix, g]
  have hrank_face : (N.restrictToFace S).rank ≤ 1 := by
    rw [rank_def]
    have hle := (Submodule.finrank_mono hsub_map).trans (Submodule.finrank_map_le π W_act)
    omega
  obtain ⟨hκ', hγ'⟩ := N.restrictToFace_isPositivePeriodicOrbit hκ hγ
  exact (N.restrictToFace S).not_admitsPeriodicOrbit_of_rank_le_one hrank_face
    ⟨_, hκ', _, hγ'.isPeriodicOrbit⟩

/-- A rank-two network without trivial species admitting a periodic orbit is dynamically
nontrivial. -/
theorem isDynamicallyNontrivial_of_admitsPeriodicOrbit_of_rank_two {N : ReactionNetwork n m}
    (hrank : N.rank = 2) (hntriv : N.HasNoTrivialSpecies) (hadmit : N.AdmitsPeriodicOrbit) :
    N.IsDynamicallyNontrivial := by
  rcases hadmit with ⟨κ, hκ, γ, hγ⟩
  have hpos := N.isPositivePeriodicOrbit_of_isPeriodicOrbit_of_rank_two hrank hntriv hκ hγ
  by_contra hnt; exact N.not_isPositivePeriodicOrbit_of_not_isDynamicallyNontrivial hnt hκ hpos

/-- **Periodic-orbit rank bounds**: any reaction network admitting a periodic orbit satisfies
`2 ≤ N.rank ∧ N.rank < m`. -/
theorem two_le_rank_and_rank_lt_m_of_admitsPeriodicOrbit {N : ReactionNetwork n m}
    (hadmit : N.AdmitsPeriodicOrbit) : 2 ≤ N.rank ∧ N.rank < m := by
  have hle := N.rank_le_m
  have hne : N.rank ≠ m := fun hm ↦ N.not_admitsPeriodicOrbit_of_rank_eq_m hm hadmit
  have hgt1 : ¬ N.rank ≤ 1 := fun h1 ↦ N.not_admitsPeriodicOrbit_of_rank_le_one h1 hadmit
  omega

/-- **Three-reaction periodic orbit rank theorem**: any `3`-reaction network admitting a periodic
orbit has stoichiometric rank `2`. -/
theorem rank_eq_two_of_admitsPeriodicOrbit_three {N : ReactionNetwork n 3}
    (hadmit : N.AdmitsPeriodicOrbit) : N.rank = 2 := by
  obtain ⟨h2, h3⟩ := N.two_le_rank_and_rank_lt_m_of_admitsPeriodicOrbit hadmit
  omega
end FaceRestrictionAndRank

/-! ### Reduced Jacobian, Nondegeneracy, Saddles, and `(n, 3, 2)` Cauchy–Binet Formula -/

end ReactionNetwork

section Minor2
variable {n m : ℕ}

/-- Two-by-two minor `M k₁ p * M k₂ q - M k₁ q * M k₂ p`. -/
@[expose] def minor2 (M : Matrix (Fin n) (Fin m) ℝ) (k₁ k₂ : Fin n) (p q : Fin m) : ℝ :=
  M k₁ p * M k₂ q - M k₁ q * M k₂ p

theorem minor2_def (M : Matrix (Fin n) (Fin m) ℝ) (k₁ k₂ : Fin n)
    (p q : Fin m) : minor2 M k₁ k₂ p q = M k₁ p * M k₂ q - M k₁ q * M k₂ p := rfl

theorem minor2_eq_det_submatrix (M : Matrix (Fin n) (Fin m) ℝ) (k₁ k₂ : Fin n)
    (p q : Fin m) :
    minor2 M k₁ k₂ p q = Matrix.det (M.submatrix ![k₁, k₂] ![p, q]) := by
  rw [Matrix.det_fin_two, minor2_def]; simp

end Minor2

namespace ReactionNetwork
section ReducedJacobian
variable {n m : ℕ} (N : ReactionNetwork n m)

theorem jacobianMatrix_mulVec_mem_stoichSubspace (κ : Fin m → ℝ) (x v : Fin n → ℝ) :
    N.jacobianMatrix κ x *ᵥ v ∈ N.stoichSubspace := by
  rw [N.mem_stoichSubspace_iff]
  refine ⟨fun j ↦ ∑ k, κ j * monomialPartial (N.source j) k x * v k, funext fun i ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- The reduced Jacobian endomorphism obtained by restricting `(N.jacobianMatrix κ x).mulVecLin`
to `N.stoichSubspace`. -/
@[expose] noncomputable def reducedJacobian (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    Module.End ℝ N.stoichSubspace :=
  (N.jacobianMatrix κ x).mulVecLin.restrict
    fun v _ ↦ N.jacobianMatrix_mulVec_mem_stoichSubspace κ x v

@[simp] theorem reducedJacobian_apply (κ : Fin m → ℝ) (x : Fin n → ℝ) (v : N.stoichSubspace) :
    ((N.reducedJacobian κ x v : N.stoichSubspace) : Fin n → ℝ) = N.jacobianMatrix κ x *ᵥ v.1 := rfl

/-- The reduced Jacobian determinant `det(J(x)|_S)` on the stoichiometric subspace. -/
@[expose] noncomputable def reducedJacobianDet (κ : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  LinearMap.det (N.reducedJacobian κ x)

theorem reducedJacobianDet_def (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.reducedJacobianDet κ x = LinearMap.det (N.reducedJacobian κ x) := rfl

theorem reducedJacobianDet_eq_det_toMatrix (κ : Fin m → ℝ) (x : Fin n → ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ N.stoichSubspace) :
    N.reducedJacobianDet κ x = Matrix.det (LinearMap.toMatrix b b (N.reducedJacobian κ x)) :=
  (LinearMap.det_toMatrix b (N.reducedJacobian κ x)).symm

/-- Nondegenerate equilibrium: `N.IsEquilibrium κ x` with nonzero reduced Jacobian determinant. -/
@[expose] def IsNondegenerateEquilibrium (κ : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  N.IsEquilibrium κ x ∧ N.reducedJacobianDet κ x ≠ 0

theorem isNondegenerateEquilibrium_def (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsNondegenerateEquilibrium κ x = (N.IsEquilibrium κ x ∧ N.reducedJacobianDet κ x ≠ 0) := rfl

@[grind =] theorem isNondegenerateEquilibrium_iff (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsNondegenerateEquilibrium κ x ↔ N.IsEquilibrium κ x ∧ N.reducedJacobianDet κ x ≠ 0 := Iff.rfl

/-- Saddle equilibrium: a positive equilibrium with strictly negative reduced Jacobian
determinant. -/
@[expose] def IsSaddle (κ : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  N.IsPosEquilibrium κ x ∧ N.reducedJacobianDet κ x < 0

theorem isSaddle_def (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsSaddle κ x = (N.IsPosEquilibrium κ x ∧ N.reducedJacobianDet κ x < 0) := rfl

@[grind =] theorem isSaddle_iff (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsSaddle κ x ↔ N.IsPosEquilibrium κ x ∧ N.reducedJacobianDet κ x < 0 := Iff.rfl

omit N in
private theorem cauchy_binet_two_by_n {n : ℕ} (f f' g g' : Fin n → ℝ) :
    (∑ k₁, f k₁ * g k₁) * (∑ k₂, f' k₂ * g' k₂) -
      (∑ k₁, f k₁ * g' k₁) * (∑ k₂, f' k₂ * g k₂) =
      ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
        (f k₁ * f' k₂ - f k₂ * f' k₁) * (g k₁ * g' k₂ - g' k₁ * g k₂) := by
  let F : Fin n → Fin n → ℝ := fun k₁ k₂ ↦ (f k₁ * f' k₂) * (g k₁ * g' k₂ - g' k₁ * g k₂)
  have hprod : (∑ k₁, f k₁ * g k₁) * (∑ k₂, f' k₂ * g' k₂) -
      (∑ k₁, f k₁ * g' k₁) * (∑ k₂, f' k₂ * g k₂) = ∑ k₁ : Fin n, ∑ k₂ : Fin n, F k₁ k₂ := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by simp only [F]; ring
  have hinner (k₁ : Fin n) : ∑ k₂ : Fin n, F k₁ k₂ =
      (∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂), F k₁ k₂) +
        (∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₂ < k₁), F k₁ k₂) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k₂ ↦ k₁ < k₂)]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun k₂ ↦ ¬ k₁ < k₂))
      (fun k₂ ↦ k₂ < k₁)]
    have heq1 : (Finset.univ.filter (fun k₂ ↦ ¬ k₁ < k₂)).filter (fun k₂ ↦ k₂ < k₁) =
        Finset.univ.filter (fun k₂ ↦ k₂ < k₁) := by
      ext k₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdiag : ∑ k₂ ∈ (Finset.univ.filter (fun k₂ ↦ ¬ k₁ < k₂)).filter
        (fun k₂ ↦ ¬ k₂ < k₁), F k₁ k₂ = 0 := Finset.sum_eq_zero fun k₂ hk₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂
      simp only [F, le_antisymm (not_lt.mp hk₂.2) (not_lt.mp hk₂.1), mul_comm, sub_self, mul_zero]
    rw [heq1, hdiag, add_zero]
  rw [hprod]; simp_rw [hinner, Finset.sum_add_distrib]
  rw [show ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₂ < k₁), F k₁ k₂ =
    ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂), F k₂ k₁ by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k₂ _ ↦ by simp only [F]; ring

omit N in
/-- **Cauchy–Binet formula for dynamically nontrivial `(n, 3, 2)` networks (positive state)**. -/
theorem reducedJacobianDet_three_two_eq {N : ReactionNetwork n 3} (hrank : N.rank = 2)
    (hnt : N.IsDynamicallyNontrivial) (κ : Fin 3 → ℝ) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    let r : Fin 3 → ℝ := fun j ↦ κ j * monomial (N.source j) x
    N.reducedJacobianDet κ x =
      r 0 * r 1 * (∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
        (minor2 N.stoichMatrix k₁ k₂ 0 1 * minor2 N.sourceMatrix k₁ k₂ 0 1) / (x k₁ * x k₂)) +
      r 0 * r 2 * (∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
        (minor2 N.stoichMatrix k₁ k₂ 0 2 * minor2 N.sourceMatrix k₁ k₂ 0 2) / (x k₁ * x k₂)) +
      r 1 * r 2 * (∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
        (minor2 N.stoichMatrix k₁ k₂ 1 2 * minor2 N.sourceMatrix k₁ k₂ 1 2) / (x k₁ * x k₂)) := by
  intro r; obtain ⟨u, hu_pos, hSu⟩ := hnt; have hu2 : u 2 ≠ 0 := (hu_pos 2).ne'
  let col : Fin 3 → N.stoichSubspace := fun j ↦
    ⟨fun i ↦ N.stoichMatrix i j, ⟨Pi.single j 1, funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩
  have hcol2 : col 2 = (-u 0 / u 2) • col 0 + (-u 1 / u 2) • col 1 := by
    ext i; have hi := congrFun hSu i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hi
    simp only [SetLike.val_smul, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, col]
    field_simp [hu2]; linarith
  let bVec : Fin 2 → N.stoichSubspace := ![col 0, col 1]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bVec) := by
    rintro ⟨v, ⟨w, hw⟩⟩ _
    have hvw : v = N.stoichMatrix *ᵥ w := by simpa [Matrix.mulVecLin_apply] using hw.symm
    have hmem : (⟨v, ⟨w, hw⟩⟩ : N.stoichSubspace) =
        w 0 • col 0 + w 1 • col 1 + w 2 • col 2 := by
      ext i; change v i = _; rw [hvw]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, col, mul_comm]
    rw [hmem, hcol2]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))))
  let b : Module.Basis (Fin 2) ℝ N.stoichSubspace :=
    basisOfTopLeSpanOfCardEqFinrank bVec hspan (by rw [Fintype.card_fin, ← rank_def, hrank])
  have hb0 : b 0 = col 0 := by simp [b, bVec]
  have hb1 : b 1 = col 1 := by simp [b, bVec]
  rw [N.reducedJacobianDet_eq_det_toMatrix κ x b, Matrix.det_fin_two]
  let α : Fin 3 → Fin 3 → ℝ :=
    fun p q ↦ ∑ k : Fin n, N.sourceMatrix k p * (N.stoichMatrix k q / x k)
  have hα2 (p : Fin 3) : α p 2 = (-u 0 / u 2) * α p 0 + (-u 1 / u 2) * α p 1 := by
    simp only [α, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun hSu k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hk
    field_simp [hu2, (hx k).ne']; linear_combination N.sourceMatrix k p * hk
  have hJ_col (q : Fin 2) :
      N.reducedJacobian κ x (b q) =
        (r 0 * α 0 q.castSucc - r 2 * (u 0 / u 2) * α 2 q.castSucc) • b 0 +
          (r 1 * α 1 q.castSucc - r 2 * (u 1 / u 2) * α 2 q.castSucc) • b 1 := by
    ext i; simp only [reducedJacobian_apply, SetLike.val_smul, Submodule.coe_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hq : (b q).1 = (col q.castSucc).1 := by fin_cases q <;> simp [hb0, hb1]
    have hterm_j (j : Fin 3) :
        (∑ k : Fin n, N.stoichMatrix i j * (κ j * monomial (N.source j) x) *
            (N.source j k : ℝ) / x k * (col q.castSucc).1 k) =
          r j * α j q.castSucc * (col j).1 i := by
      simp only [α, col, r, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [sourceMatrix_apply]; ring
    rw [Matrix.mulVec, dotProduct, hq]
    simp_rw [N.jacobianMatrix_apply_of_mem_posOrthant κ hx, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm, Fin.sum_univ_three, hterm_j 0, hterm_j 1, hterm_j 2]
    have hc2_i := congrFun (congrArg Subtype.val hcol2) i
    simp only [SetLike.val_smul, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hc2_i
    rw [hc2_i, hb0, hb1]; ring
  have hmat_col (q : Fin 2) :
      LinearMap.toMatrix b b (N.reducedJacobian κ x) 0 q =
        r 0 * α 0 q.castSucc - r 2 * (u 0 / u 2) * α 2 q.castSucc ∧
      LinearMap.toMatrix b b (N.reducedJacobian κ x) 1 q =
        r 1 * α 1 q.castSucc - r 2 * (u 1 / u 2) * α 2 q.castSucc := by
    have hrepr := congrArg b.repr (hJ_col q)
    rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self] at hrepr
    have h0 := Finsupp.ext_iff.mp hrepr 0; have h1 := Finsupp.ext_iff.mp hrepr 1
    simp only [LinearMap.toMatrix_apply]; refine ⟨?_, ?_⟩
    · simpa only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, Fin.isValue, mul_one, mul_zero, add_zero, ↓reduceIte,
        show (1 : Fin 2) = 0 ↔ False by decide, ite_false] using h0
    · simpa only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, Fin.isValue, mul_one, mul_zero, zero_add, ↓reduceIte,
        show (0 : Fin 2) = 1 ↔ False by decide, ite_false] using h1
  have hdet_α :
      LinearMap.toMatrix b b (N.reducedJacobian κ x) 0 0 *
          LinearMap.toMatrix b b (N.reducedJacobian κ x) 1 1 -
        LinearMap.toMatrix b b (N.reducedJacobian κ x) 0 1 *
          LinearMap.toMatrix b b (N.reducedJacobian κ x) 1 0 =
        r 0 * r 1 * (α 0 0 * α 1 1 - α 0 1 * α 1 0) +
          r 0 * r 2 * (α 0 0 * α 2 2 - α 0 2 * α 2 0) +
          r 1 * r 2 * (α 1 1 * α 2 2 - α 1 2 * α 2 1) := by
    rw [(hmat_col 0).1, (hmat_col 0).2, (hmat_col 1).1, (hmat_col 1).2]
    simp only [Fin.castSucc_zero, Fin.castSucc_one]; rw [hα2 0, hα2 1, hα2 2]
    field_simp [hu2]; ring
  have hminor_sum (p q : Fin 3) :
      α p p * α q q - α p q * α q p =
        ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
          (minor2 N.stoichMatrix k₁ k₂ p q * minor2 N.sourceMatrix k₁ k₂ p q) / (x k₁ * x k₂) := by
    have hcb := cauchy_binet_two_by_n (fun k ↦ N.sourceMatrix k p) (fun k ↦ N.sourceMatrix k q)
      (fun k ↦ N.stoichMatrix k p / x k) (fun k ↦ N.stoichMatrix k q / x k)
    change α p p * α q q - α p q * α q p = _; dsimp only [α]; rw [hcb]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [minor2_def]; field_simp [(hx k₁).ne', (hx k₂).ne']
  rw [hdet_α, hminor_sum 0 1, hminor_sum 0 2, hminor_sum 1 2]

omit N in
/-- **Cauchy–Binet formula for `(n, 3, 2)` networks at an equilibrium**. -/
theorem reducedJacobianDet_three_two_eq_at_equilibrium {N : ReactionNetwork n 3}
    (hrank : N.rank = 2) (hnt : N.IsDynamicallyNontrivial) {κ : Fin 3 → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) (heq : N.IsEquilibrium κ x) :
    let r : Fin 3 → ℝ := fun j ↦ κ j * monomial (N.source j) x
    N.reducedJacobianDet κ x =
      r 0 * r 1 * ∑ k₁ : Fin n, ∑ k₂ ∈ Finset.univ.filter (fun k₂ ↦ k₁ < k₂),
        (minor2 N.stoichMatrix k₁ k₂ 0 1 *
          Matrix.det (Matrix.of (fun (a b : Fin 3) ↦
            if a = 0 then 1 else if a = 1 then N.sourceMatrix k₁ b else N.sourceMatrix k₂ b))) /
          (x k₁ * x k₂) := by
  intro r; have hnt' := hnt; obtain ⟨u, hu_pos, hSu⟩ := hnt'; have hu2 : u 2 ≠ 0 := (hu_pos 2).ne'
  have hSr : N.stoichMatrix *ᵥ r = 0 := by rw [← N.vectorField_eq_mulVec]; exact heq
  have hr_prop : r = (r 2 / u 2) • u := by
    have hker : Module.finrank ℝ (LinearMap.ker N.stoichMatrix.mulVecLin) = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker N.stoichMatrix.mulVecLin
      rw [← stoichSubspace_def, ← rank_def, hrank, Module.finrank_fin_fun] at hrn; omega
    obtain ⟨v₀, hv₀⟩ := finrank_eq_one_iff'.mp hker
    obtain ⟨cu, hcu⟩ := hv₀.2 ⟨u, by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hSu⟩
    obtain ⟨cr, hcr⟩ := hv₀.2 ⟨r, by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hSr⟩
    have hu_vec : cu • (v₀ : Fin 3 → ℝ) = u := congrArg Subtype.val hcu
    have hr_vec : cr • (v₀ : Fin 3 → ℝ) = r := congrArg Subtype.val hcr
    have hu2' := congrFun hu_vec 2; simp only [Pi.smul_apply, smul_eq_mul] at hu2'
    have hcu_ne : cu ≠ 0 := fun h0 ↦ hu2 (by rw [← hu2', h0, zero_mul])
    have hr_c : r = (cr / cu) • u := by
      rw [← hr_vec, ← hu_vec, smul_smul, div_mul_cancel₀ _ hcu_ne]
    have h2 := congrFun hr_c 2; simp only [Pi.smul_apply, smul_eq_mul] at h2
    rwa [(eq_div_iff hu2).mpr h2.symm] at hr_c
  have hr02 : r 0 * u 2 = r 2 * u 0 := by
    have h0 := congrFun hr_prop 0; simp only [Pi.smul_apply, smul_eq_mul] at h0
    field_simp [hu2] at h0 ⊢; linarith
  have hr12 : r 1 * u 2 = r 2 * u 1 := by
    have h1 := congrFun hr_prop 1; simp only [Pi.smul_apply, smul_eq_mul] at h1
    field_simp [hu2] at h1 ⊢; linarith
  have hS02 (k₁ k₂ : Fin n) :
      u 2 * minor2 N.stoichMatrix k₁ k₂ 0 2 = -u 1 * minor2 N.stoichMatrix k₁ k₂ 0 1 := by
    have hk₁ := congrFun hSu k₁; have hk₂ := congrFun hSu k₂
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hk₁ hk₂
    simp only [minor2_def]; linear_combination N.stoichMatrix k₁ 0 * hk₂ - N.stoichMatrix k₂ 0 * hk₁
  have hS12 (k₁ k₂ : Fin n) :
      u 2 * minor2 N.stoichMatrix k₁ k₂ 1 2 = u 0 * minor2 N.stoichMatrix k₁ k₂ 0 1 := by
    have hk₁ := congrFun hSu k₁; have hk₂ := congrFun hSu k₂
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply] at hk₁ hk₂
    simp only [minor2_def]; linear_combination N.stoichMatrix k₁ 1 * hk₂ - N.stoichMatrix k₂ 1 * hk₁
  have hr02_minor (k₁ k₂ : Fin n) :
      r 0 * r 2 * minor2 N.stoichMatrix k₁ k₂ 0 2 =
        -(r 0 * r 1) * minor2 N.stoichMatrix k₁ k₂ 0 1 :=
    mul_left_cancel₀ hu2 (by
      linear_combination (r 0 * r 2) * hS02 k₁ k₂ + (r 0 * minor2 N.stoichMatrix k₁ k₂ 0 1) * hr12)
  have hr12_minor (k₁ k₂ : Fin n) :
      r 1 * r 2 * minor2 N.stoichMatrix k₁ k₂ 1 2 =
        (r 0 * r 1) * minor2 N.stoichMatrix k₁ k₂ 0 1 :=
    mul_left_cancel₀ hu2 (by
      linear_combination (r 1 * r 2) * hS12 k₁ k₂ - (r 1 * minor2 N.stoichMatrix k₁ k₂ 0 1) * hr02)
  rw [N.reducedJacobianDet_three_two_eq hrank hnt κ hx]; dsimp only [r]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [show Matrix.det (Matrix.of (fun (a b : Fin 3) ↦
      if a = 0 then 1 else if a = 1 then N.sourceMatrix k₁ b else N.sourceMatrix k₂ b)) =
    minor2 N.sourceMatrix k₁ k₂ 0 1 - minor2 N.sourceMatrix k₁ k₂ 0 2 +
      minor2 N.sourceMatrix k₁ k₂ 1 2 by
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, minor2_def]; norm_num; ring]
  have h02 := hr02_minor k₁ k₂; have h12 := hr12_minor k₁ k₂; dsimp only [r] at h02 h12
  field_simp [(hx k₁).ne', (hx k₂).ne']
  linear_combination (minor2 N.sourceMatrix k₁ k₂ 0 2) * h02 +
    (minor2 N.sourceMatrix k₁ k₂ 1 2) * h12
end ReducedJacobian
end ReactionNetwork

/-! ### Concrete Benchmark Examples -/

section Witnesses

/-- The `(2, 3, 2)` Lotka–Volterra reaction network: `X₀ → 2 X₀`, `X₀ + X₁ → 2 X₁`, `X₁ → 0`. -/
@[expose] def lotkaNetwork : ReactionNetwork 2 3 where
  source | 0 => ![1, 0] | 1 => ![1, 1] | 2 => ![0, 1]
  target | 0 => ![2, 0] | 1 => ![0, 2] | 2 => ![0, 0]

/-- The `(3, 3, 2)` Ivanova reaction network:
`X₀ + X₁ → 2 X₁`, `X₁ + X₂ → 2 X₂`, `X₂ + X₀ → 2 X₀`. -/
@[expose] def ivanovaNetwork : ReactionNetwork 3 3 where
  source | 0 => ![1, 1, 0] | 1 => ![0, 1, 1] | 2 => ![1, 0, 1]
  target | 0 => ![0, 2, 0] | 1 => ![0, 0, 2] | 2 => ![2, 0, 0]

/-- A `(2, 3, 2)` bimolecular network exhibiting a saddle positive equilibrium at `(1, 1)`. -/
@[expose] def saddleTwoThreeTwoNetwork : ReactionNetwork 2 3 where
  source | 0 => ![1, 0] | 1 => ![0, 0] | 2 => ![1, 1]
  target | 0 => ![2, 0] | 1 => ![0, 1] | 2 => ![0, 0]

/-- A dynamically trivial `(2, 2)` network: `X₀ → X₀ + X₁`, `X₁ → 2 X₁`. -/
@[expose] def trivialTwoTwoNetwork : ReactionNetwork 2 2 where
  source | 0 => ![1, 0] | 1 => ![0, 1]
  target | 0 => ![1, 1] | 1 => ![0, 2]

/-- Verification of structural and stability properties of `lotkaNetwork`. -/
theorem lotkaNetwork_properties : lotkaNetwork.rank = 2 ∧ lotkaNetwork.IsDynamicallyNontrivial ∧
    lotkaNetwork.HasNoTrivialSpecies ∧ lotkaNetwork.IsBimolecular ∧
    lotkaNetwork.IsPosEquilibrium (fun _ ↦ 1) (fun _ ↦ 1) ∧
    lotkaNetwork.reducedJacobianDet (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  have hnt : lotkaNetwork.IsDynamicallyNontrivial := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ReactionNetwork.stoichMatrix_apply, lotkaNetwork]⟩
  have hntriv : lotkaNetwork.HasNoTrivialSpecies := fun i htriv ↦ by
    fin_cases i <;> [simpa [lotkaNetwork] using htriv 0; simpa [lotkaNetwork] using htriv 1]
  have hbi : lotkaNetwork.IsBimolecular :=
    ⟨fun j ↦ by fin_cases j <;> simp [complexMolecularity_def, lotkaNetwork],
     fun j ↦ by fin_cases j <;> simp [complexMolecularity_def, lotkaNetwork]⟩
  have heq : lotkaNetwork.IsPosEquilibrium (fun _ ↦ 1) (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_lt_one, funext fun i ↦ by
      fin_cases i <;> norm_num [ReactionNetwork.vectorField_apply,
        ReactionNetwork.stoichMatrix_apply, monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_two, lotkaNetwork]⟩
  have hrank : lotkaNetwork.rank = 2 := by
    have htop : lotkaNetwork.stoichSubspace = ⊤ := eq_top_iff.mpr fun v _ ↦
      ⟨![v 0, 0, -v 1], funext fun i ↦ by
        fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          ReactionNetwork.stoichMatrix_apply, lotkaNetwork]⟩
    rw [ReactionNetwork.rank_def, htop, finrank_top, Module.finrank_fin_fun]
  refine ⟨hrank, hnt, hntriv, hbi, heq, ?_⟩
  rw [lotkaNetwork.reducedJacobianDet_three_two_eq_at_equilibrium hrank hnt heq.1 heq.2]
  norm_num [Fin.sum_univ_two, Finset.sum_filter, minor2_def, Matrix.det_fin_three,
    ReactionNetwork.stoichMatrix_apply, ReactionNetwork.sourceMatrix_apply, lotkaNetwork,
    monomial_def]

/-- Verification of structural and stability properties of `ivanovaNetwork`. -/
theorem ivanovaNetwork_properties :
    ivanovaNetwork.rank = 2 ∧ ivanovaNetwork.IsDynamicallyNontrivial ∧
      ivanovaNetwork.HasNoTrivialSpecies ∧ ivanovaNetwork.IsBimolecular ∧
      ivanovaNetwork.IsPosEquilibrium (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ivanovaNetwork.reducedJacobianDet (fun _ ↦ 1) (fun _ ↦ 1) = 3 := by
  have hnt : ivanovaNetwork.IsDynamicallyNontrivial := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ReactionNetwork.stoichMatrix_apply, ivanovaNetwork]⟩
  have hntriv : ivanovaNetwork.HasNoTrivialSpecies := fun i htriv ↦ by
    fin_cases i <;> [simpa [ivanovaNetwork] using htriv 0; simpa [ivanovaNetwork] using htriv 0;
      simpa [ivanovaNetwork] using htriv 1]
  have hbi : ivanovaNetwork.IsBimolecular :=
    ⟨fun j ↦ by fin_cases j <;> simp [complexMolecularity_def, Fin.sum_univ_three, ivanovaNetwork],
     fun j ↦ by fin_cases j <;> simp [complexMolecularity_def, Fin.sum_univ_three, ivanovaNetwork]⟩
  have heq : ivanovaNetwork.IsPosEquilibrium (fun _ ↦ 1) (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_lt_one, funext fun i ↦ by
      fin_cases i <;> norm_num [ReactionNetwork.vectorField_apply,
        ReactionNetwork.stoichMatrix_apply, monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_three, ivanovaNetwork]⟩
  have hrank : ivanovaNetwork.rank = 2 := by
    have hnot : ![1, 0, 0] ∉ ivanovaNetwork.stoichSubspace := by
      rw [ivanovaNetwork.mem_stoichSubspace_iff_forall_dotProduct_eq_zero]; push Not
      refine ⟨fun _ ↦ 1, funext fun j ↦ ?_, by norm_num [dotProduct, Fin.sum_univ_three]⟩
      fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ReactionNetwork.stoichMatrix_apply, ivanovaNetwork]
    have hsub : ivanovaNetwork.stoichSubspace < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ hnot (htop ▸ trivial)
    have hlt : ivanovaNetwork.rank < 3 := by
      simpa [ReactionNetwork.rank_def, Module.finrank_fin_fun] using
        Submodule.finrank_lt_finrank_of_lt hsub
    let c0 : ivanovaNetwork.stoichSubspace := ⟨![-1, 1, 0], ⟨![1, 0, 0], funext fun i ↦ by
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ReactionNetwork.stoichMatrix_apply, ivanovaNetwork]⟩⟩
    let c1 : ivanovaNetwork.stoichSubspace := ⟨![0, -1, 1], ⟨![0, 1, 0], funext fun i ↦ by
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ReactionNetwork.stoichMatrix_apply, ivanovaNetwork]⟩⟩
    have hli : LinearIndependent ℝ ![c0, c1] := Fintype.linearIndependent_iff.mpr fun a ha j ↦ by
      have h0 : a 0 * (-1) + a 1 * 0 = 0 := by
        simpa [Fin.sum_univ_two, c0, c1] using congrFun (congrArg Subtype.val ha) 0
      have h2 : a 0 * 0 + a 1 * 1 = 0 := by
        simpa [Fin.sum_univ_two, c0, c1] using congrFun (congrArg Subtype.val ha) 2
      have ha0 : a 0 = 0 := by linarith
      have ha1 : a 1 = 0 := by linarith
      fin_cases j <;> simp [ha0, ha1]
    have hge : 2 ≤ ivanovaNetwork.rank := by
      simpa [ReactionNetwork.rank_def] using hli.fintype_card_le_finrank
    omega
  refine ⟨hrank, hnt, hntriv, hbi, heq, ?_⟩
  rw [ivanovaNetwork.reducedJacobianDet_three_two_eq_at_equilibrium hrank hnt heq.1 heq.2]
  norm_num [Fin.sum_univ_three, Finset.sum_filter, minor2_def, Matrix.det_fin_three,
    ReactionNetwork.stoichMatrix_apply, ReactionNetwork.sourceMatrix_apply, ivanovaNetwork,
    monomial_def]

/-- Verification of a concrete `(2, 3, 2)` saddle equilibrium witness. -/
theorem saddleTwoThreeTwoNetwork_isSaddle :
    saddleTwoThreeTwoNetwork.rank = 2 ∧ saddleTwoThreeTwoNetwork.IsDynamicallyNontrivial ∧
      saddleTwoThreeTwoNetwork.IsBimolecular ∧
      saddleTwoThreeTwoNetwork.IsSaddle (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hnt : saddleTwoThreeTwoNetwork.IsDynamicallyNontrivial := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ReactionNetwork.stoichMatrix_apply, saddleTwoThreeTwoNetwork]⟩
  have hbi : saddleTwoThreeTwoNetwork.IsBimolecular :=
    ⟨fun j ↦ by fin_cases j <;> simp [complexMolecularity_def, saddleTwoThreeTwoNetwork],
     fun j ↦ by fin_cases j <;> simp [complexMolecularity_def, saddleTwoThreeTwoNetwork]⟩
  have heq : saddleTwoThreeTwoNetwork.IsPosEquilibrium (fun _ ↦ 1) (fun _ ↦ 1) :=
    ⟨fun _ ↦ zero_lt_one, funext fun i ↦ by
      fin_cases i <;> norm_num [ReactionNetwork.vectorField_apply,
        ReactionNetwork.stoichMatrix_apply, monomial_def, Fin.sum_univ_three,
        Fin.prod_univ_two, saddleTwoThreeTwoNetwork]⟩
  have hrank : saddleTwoThreeTwoNetwork.rank = 2 := by
    have htop : saddleTwoThreeTwoNetwork.stoichSubspace = ⊤ := eq_top_iff.mpr fun v _ ↦
      ⟨![v 0, v 1, 0], funext fun i ↦ by
        fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          ReactionNetwork.stoichMatrix_apply, saddleTwoThreeTwoNetwork]⟩
    rw [ReactionNetwork.rank_def, htop, finrank_top, Module.finrank_fin_fun]
  refine ⟨hrank, hnt, hbi, heq, ?_⟩
  rw [saddleTwoThreeTwoNetwork.reducedJacobianDet_three_two_eq_at_equilibrium hrank hnt heq.1 heq.2]
  norm_num [Fin.sum_univ_two, Finset.sum_filter, minor2_def, Matrix.det_fin_three,
    ReactionNetwork.stoichMatrix_apply, ReactionNetwork.sourceMatrix_apply,
    saddleTwoThreeTwoNetwork, monomial_def]

/-- Verification of Lyapunov and rank obstructions on `trivialTwoTwoNetwork`. -/
theorem trivialTwoTwoNetwork_obstructions : ¬ trivialTwoTwoNetwork.IsDynamicallyNontrivial ∧
    (∀ κ : Fin 2 → ℝ, (∀ j, 0 < κ j) → ∀ x, ¬ trivialTwoTwoNetwork.IsPosEquilibrium κ x) ∧
    ¬ trivialTwoTwoNetwork.AdmitsPeriodicOrbit := by
  have hnt : ¬ trivialTwoTwoNetwork.IsDynamicallyNontrivial := by
    rw [trivialTwoTwoNetwork.isDynamicallyNontrivial_iff_range_transpose_inter_nonneg]; push Not
    refine ⟨![0, 1], fun j ↦ by
      fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, ReactionNetwork.stoichMatrix_apply,
        trivialTwoTwoNetwork], fun h ↦ by
      have h0 := congrFun h 0
      norm_num [Matrix.mulVec, dotProduct, ReactionNetwork.stoichMatrix_apply,
        trivialTwoTwoNetwork] at h0⟩
  have hrank : trivialTwoTwoNetwork.rank ≤ 1 := by
    have hle : trivialTwoTwoNetwork.stoichSubspace ≤ Submodule.span ℝ {![(0 : ℝ), 1]} := by
      rintro _ ⟨u, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨u 0 + u 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ReactionNetwork.stoichMatrix_apply, trivialTwoTwoNetwork]; ring
    rw [ReactionNetwork.rank_def]
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  exact ⟨hnt, fun _ hκ _ ↦ trivialTwoTwoNetwork.not_isPosEquilibrium_of_not_isDynamicallyNontrivial
    hnt hκ, trivialTwoTwoNetwork.not_admitsPeriodicOrbit_of_rank_le_one hrank⟩

end Witnesses
end PaperLib.MassAction
