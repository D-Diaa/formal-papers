module

public import PaperLib.NumberTheory.DiophantineApproximation.HilbertBezout

import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Bounded-Height Graded Noether Normalization

This module establishes the graded Noether normalization step for the effective linear projection
theorem: given a relevant homogeneous prime ideal $I \subseteq K[X_0, \dots, X_{M-1}]$ over a
characteristic-zero field $K$ with `HasHilbertDimDeg I n deg`, there exist $n + 1$ integer linear
forms $L_0, \dots, L_n$ with coefficients in $\{0, \dots, \mathrm{deg}\}$ such that:
1. $I + (L_0, \dots, L_n)$ has vanishing Hilbert function in all degrees $t \ge t_0$,
2. the induced map $\psi : K[Y_0, \dots, Y_n] \to K[X_0, \dots, X_{M-1}] / I$ is injective,
3. $K[X_0, \dots, X_{M-1}] / I$ is finitely generated as a graded $K[Y_0, \dots, Y_n]$-module by
   monomials of degree $< t_0$, and
4. $L_0, \dots, L_n$ have no common zero on $V(I) \setminus \{0\}$.

## Main declarations

- `MvPolynomial.natLinearForm`, `MvPolynomial.linearProjAlgHom`:
  nonnegative integer linear forms and their induced graded $K$-algebra homomorphisms.
- `MvPolynomial.exists_nat_linearCombo_notMem_submodules`:
  elementary pigeonhole avoidance of finitely many proper subspaces using coefficients in
  $\{0, \dots, |S|\}$.
- `MvPolynomial.exists_bounded_noether_data`:
  bounded-height graded Noether normalization with finite graded generators, injectivity, and
  base-point freeness.
-/

public section

open Filter Topology MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### Part 1: Integer linear forms and elementary subspace avoidance -/

section SubspaceAvoidance

variable {K : Type*} [Field K]

/-- The homogeneous linear form `∑ j, C (c j : K) * X j` with nonnegative integer coefficients. -/
noncomputable def natLinearForm {M : ℕ} (c : Fin M → ℕ) : MvPolynomial (Fin M) K :=
  ∑ j : Fin M, C ((c j : ℕ) : K) * X j

/-- Unfolding equation for `MvPolynomial.natLinearForm`. -/
theorem natLinearForm_def {M : ℕ} (c : Fin M → ℕ) :
    natLinearForm (K := K) c = ∑ j : Fin M, C ((c j : ℕ) : K) * X j := by rfl

/-- Every `natLinearForm c` is homogeneous of degree `1`. -/
theorem isHomogeneous_natLinearForm {M : ℕ} (c : Fin M → ℕ) :
    (natLinearForm (K := K) c).IsHomogeneous 1 := by
  rw [natLinearForm_def]
  refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  simpa using (isHomogeneous_C (Fin M) ((c j : ℕ) : K)).mul (isHomogeneous_X K j)

/-- Evaluation formula for `MvPolynomial.natLinearForm`. -/
theorem eval_natLinearForm {M : ℕ} (c : Fin M → ℕ) (x : Fin M → K) :
    MvPolynomial.eval x (natLinearForm (K := K) c) = ∑ j : Fin M, ((c j : ℕ) : K) * x j := by
  rw [natLinearForm_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The graded `K`-algebra homomorphism `K[Y_0, ..., Y_{k-1}] →ₐ[K] K[X_0, ..., X_{M-1}]`
determined by a matrix `A : Fin k → Fin M → ℕ` of nonnegative integer linear forms. -/
noncomputable def linearProjAlgHom {M k : ℕ} (A : Fin k → Fin M → ℕ) :
    MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin M) K :=
  aeval (fun i ↦ natLinearForm (K := K) (A i))

/-- Unfolding equation for `MvPolynomial.linearProjAlgHom`. -/
theorem linearProjAlgHom_def {M k : ℕ} (A : Fin k → Fin M → ℕ) :
    linearProjAlgHom (K := K) A = aeval (fun i ↦ natLinearForm (K := K) (A i)) := by rfl

/-- Value of `linearProjAlgHom` on a coordinate variable `X i`. -/
theorem linearProjAlgHom_X {M k : ℕ} (A : Fin k → Fin M → ℕ) (i : Fin k) :
    linearProjAlgHom (K := K) A (X i) = natLinearForm (K := K) (A i) := by
  rw [linearProjAlgHom_def, aeval_X]

/-- `linearProjAlgHom` preserves homogeneity of every degree `t`. -/
theorem isHomogeneous_linearProjAlgHom {M k : ℕ} (A : Fin k → Fin M → ℕ) {t : ℕ}
    {g : MvPolynomial (Fin k) K} (hg : g.IsHomogeneous t) :
    (linearProjAlgHom (K := K) A g).IsHomogeneous t := by
  rw [linearProjAlgHom_def, g.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = t := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hg (mem_support_iff.mp hd)
  rw [aeval_monomial, algebraMap_eq]
  have hprod : (d.prod fun i e ↦ natLinearForm (K := K) (A i) ^ e).IsHomogeneous
      (∑ i ∈ d.support, d i) := by
    rw [Finsupp.prod]
    refine IsHomogeneous.prod d.support (fun i ↦ natLinearForm (K := K) (A i) ^ d i)
      (fun i ↦ d i) fun i _ ↦ ?_
    simpa using (isHomogeneous_natLinearForm (K := K) (A i)).pow (d i)
  simpa [hdeg] using (isHomogeneous_C (Fin M) (g.coeff d)).mul hprod

/-- Evaluation of `linearProjAlgHom A g` at `x` equals evaluation of `g` at the projected vector
`i ↦ ∑ j, (A i j : K) * x j`. -/
theorem eval_linearProjAlgHom {M k : ℕ} (A : Fin k → Fin M → ℕ) (x : Fin M → K)
    (g : MvPolynomial (Fin k) K) :
    MvPolynomial.eval x (linearProjAlgHom (K := K) A g) =
      MvPolynomial.eval (fun i ↦ ∑ j : Fin M, ((A i j : ℕ) : K) * x j) g := by
  have heq : (aeval x).comp (linearProjAlgHom (K := K) A) =
      aeval (fun i ↦ ∑ j : Fin M, ((A i j : ℕ) : K) * x j) := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.eval x (linearProjAlgHom (K := K) A (X i)) = _
    rw [linearProjAlgHom_X, eval_natLinearForm]
    simp
  exact AlgHom.congr_fun heq g

/-- **Bounded Subspace Avoidance**: over a field `K` of characteristic `0`, given vectors
`v : Fin M → V` and a finite family `S` of `K`-submodules of `V` none of which contains all `v j`,
there exists a linear combination `∑ j, (c j : K) • v j` with `c j ≤ S.card` avoiding every
`W ∈ S`. -/
theorem exists_nat_linearCombo_notMem_submodules [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (v : Fin M → V)
    (S : Finset (Submodule K V)) (hS : ∀ W ∈ S, ∃ j : Fin M, v j ∉ W) :
    ∃ c : Fin M → ℕ, (∀ j : Fin M, c j ≤ S.card) ∧
      ∀ W ∈ S, (∑ j : Fin M, ((c j : ℕ) : K) • v j) ∉ W := by
  classical
  have hstep : ∀ k : ℕ, k ≤ M →
      ∃ c : Fin M → ℕ,
        (∀ j : Fin M, c j ≤ S.card) ∧
        (∀ j : Fin M, k ≤ j.1 → c j = 0) ∧
        ∀ W ∈ S, (∃ j : Fin M, j.1 < k ∧ v j ∉ W) →
          (∑ j : Fin M, ((c j : ℕ) : K) • v j) ∉ W := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, fun _ _ ⟨_, hj, _⟩ ↦ False.elim (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc_le, hc_zero, hc_avoid⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin M := ⟨k, hk⟩
      let u : V := ∑ j : Fin M, ((c j : ℕ) : K) • v j
      let S' : Finset (Submodule K V) := S.filter fun W ↦ ∃ j : Fin M, j.1 < k + 1 ∧ v j ∉ W
      let bad (W : Submodule K V) : Finset ℕ :=
        (Finset.range (S.card + 1)).filter fun t ↦ u + ((t : ℕ) : K) • v j₀ ∈ W
      have hbad_le : ∀ W ∈ S', (bad W).card ≤ 1 := by
        intro W hW
        have hWS : W ∈ S := (Finset.mem_filter.mp hW).1
        rcases (Finset.mem_filter.mp hW).2 with ⟨j, hjlt, hjW⟩
        by_cases hj₀W : v j₀ ∈ W
        · have hjk : j.1 < k := by
            by_contra hge
            have hEq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
            exact hjW (hEq ▸ hj₀W)
          have huW : u ∉ W := hc_avoid W hWS ⟨j, hjk, hjW⟩
          have hempty : bad W = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro t ht
            have hmem : u + ((t : ℕ) : K) • v j₀ ∈ W := (Finset.mem_filter.mp ht).2
            have hsub := W.sub_mem hmem (W.smul_mem ((t : ℕ) : K) hj₀W)
            rw [add_sub_cancel_right] at hsub
            exact huW hsub
          simp [hempty]
        · rw [Finset.card_le_one]
          intro t₁ ht₁ t₂ ht₂
          have h1 : u + ((t₁ : ℕ) : K) • v j₀ ∈ W := (Finset.mem_filter.mp ht₁).2
          have h2 : u + ((t₂ : ℕ) : K) • v j₀ ∈ W := (Finset.mem_filter.mp ht₂).2
          have hdiff : (((t₁ : ℕ) : K) - ((t₂ : ℕ) : K)) • v j₀ ∈ W := by
            have hsub := W.sub_mem h1 h2
            simpa [sub_smul] using hsub
          by_contra hne
          have hneK : ((t₁ : ℕ) : K) - ((t₂ : ℕ) : K) ≠ 0 :=
            sub_ne_zero.mpr (Nat.cast_injective.ne hne)
          have hvmem := W.smul_mem (((t₁ : ℕ) : K) - ((t₂ : ℕ) : K))⁻¹ hdiff
          rw [inv_smul_smul₀ hneK] at hvmem
          exact hj₀W hvmem
      have hunion_lt : (S'.biUnion bad).card < (Finset.range (S.card + 1)).card := by
        calc (S'.biUnion bad).card
            ≤ ∑ W ∈ S', (bad W).card := Finset.card_biUnion_le
          _ ≤ ∑ _W ∈ S', 1 := Finset.sum_le_sum hbad_le
          _ = S'.card := by simp
          _ ≤ S.card := Finset.card_filter_le _ _
          _ < S.card + 1 := Nat.lt_succ_self _
          _ = (Finset.range (S.card + 1)).card := (Finset.card_range _).symm
      have hne_sdiff : ((Finset.range (S.card + 1)) \ S'.biUnion bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : Finset.range (S.card + 1) ⊆ S'.biUnion bad :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        exact not_lt_of_ge (Finset.card_le_card hsub) hunion_lt
      obtain ⟨t, ht⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at ht
      have ht_le : t ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht.1)
      let c' : Fin M → ℕ := Function.update c j₀ t
      have hsum_eq : (∑ j : Fin M, ((c' j : ℕ) : K) • v j) = u + ((t : ℕ) : K) • v j₀ := by
        have hcj₀ : c j₀ = 0 := hc_zero j₀ le_rfl
        have hsplit (f : Fin M → V) :
            ∑ j : Fin M, f j = f j₀ + ∑ j ∈ Finset.univ.erase j₀, f j :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)).symm
        rw [hsplit (fun j ↦ ((c' j : ℕ) : K) • v j),
          show u = ((c j₀ : ℕ) : K) • v j₀ +
            ∑ j ∈ Finset.univ.erase j₀, ((c j : ℕ) : K) • v j from
            hsplit (fun j ↦ ((c j : ℕ) : K) • v j),
          hcj₀, Nat.cast_zero, zero_smul, zero_add, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [c', hne]
        · simp [c']
      refine ⟨c', fun j ↦ ?_, fun j hj ↦ ?_, fun W hWS hex ↦ ?_⟩
      · by_cases hjj : j = j₀
        · subst hjj; simpa [c'] using ht_le
        · simpa [c', hjj] using hc_le j
      · have hne : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at hj
        simpa [c', hne] using hc_zero j (by omega)
      · rw [hsum_eq]
        have hWS' : W ∈ S' := Finset.mem_filter.mpr ⟨hWS, hex⟩
        intro hmem
        exact ht.2 (Finset.mem_biUnion.mpr ⟨W, hWS', Finset.mem_filter.mpr ⟨ht.1, hmem⟩⟩)
  obtain ⟨c, hc_le, -, hc_avoid⟩ := hstep M le_rfl
  exact ⟨c, hc_le, fun W hW ↦
    let ⟨j, hj⟩ := hS W hW; hc_avoid W hW ⟨j, j.2, hj⟩⟩

end SubspaceAvoidance

/-! ### Part 2: Bounded-height graded Noether normalization -/

section BoundedNoether

variable {K : Type*} [Field K]

private lemma sum_biUnion_nat_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a, f b) + (∑ b ∈ s.biUnion t, f b) := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      omega
    omega

private lemma hilbertFunction_anti_le {M : ℕ} {I J : Ideal (MvPolynomial (Fin M) K)}
    (hIJ : I ≤ J) (t : ℕ) : hilbertFunction J t ≤ hilbertFunction I t := by
  rw [hilbertFunction_def, hilbertFunction_def]
  let q : GradedQuotient I t →ₗ[K] GradedQuotient J t :=
    (idealHomogeneousSubmodule I t).liftQ (mkGradedQuotient J t) fun g hg ↦
      (mkGradedQuotient_eq_zero_iff J t g).mpr (hIJ hg)
  have hsurj : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective J t y
    exact ⟨mkGradedQuotient I t g, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

private lemma hilbertFunction_sup_dim_zero_eventually_zero {M deg : ℕ}
    {P : Ideal (MvPolynomial (Fin M) K)}
    (hPHom : P.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hPPrime : P.IsPrime) (hPDim : HasHilbertDimDeg P 0 deg)
    {ℓ : MvPolynomial (Fin M) K} (hℓ : ℓ.IsHomogeneous 1) (hℓP : ℓ ∉ P) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → hilbertFunction (P ⊔ Ideal.span {ℓ}) t = 0 := by
  have hlim : Tendsto (fun t : ℕ ↦ (hilbertFunction P t : ℝ)) atTop (𝓝 (deg : ℝ)) := by
    simpa using hPDim.tendsto
  rcases Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num) with ⟨t₀, ht₀⟩
  have heq : ∀ t, t₀ ≤ t → hilbertFunction P t = deg := by
    intro t ht
    have hdist : |(hilbertFunction P t : ℝ) - (deg : ℝ)| < 1 / 2 := by
      simpa [Real.dist_eq] using ht₀ t ht
    rw [abs_lt] at hdist
    have h1 : (deg : ℤ) - 1 < (hilbertFunction P t : ℤ) := by
      have : ((deg : ℝ) - 1) < (hilbertFunction P t : ℝ) := by linarith
      exact_mod_cast this
    have h2 : (hilbertFunction P t : ℤ) < (deg : ℤ) + 1 := by
      have : (hilbertFunction P t : ℝ) < (deg : ℝ) + 1 := by linarith
      exact_mod_cast this
    omega
  refine ⟨t₀ + 1, fun t ht ↦ ?_⟩
  have h1 := hilbertFunction_sup_span_singleton_prime hPHom hPPrime hℓ hℓP t
  have ht1 : 1 ≤ t := by omega
  simp only [ht1, ↓reduceIte] at h1
  have ha := heq t (by omega)
  have hb := heq (t - 1) (by omega)
  omega

private lemma isHomogeneous_span_linearForms {M k : ℕ} (c : Fin k → Fin M → ℕ) :
    (Ideal.span (Set.range fun i : Fin k ↦ natLinearForm (K := K) (c i))).IsHomogeneous
      (homogeneousSubmodule (Fin M) K) := by
  refine Ideal.homogeneous_span (homogeneousSubmodule (Fin M) K) _ ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨1, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_natLinearForm (K := K) (c i))⟩

private lemma exists_linearForm_notMem_finset [CharZero K] {M deg : ℕ}
    (Pset : Finset (Ideal (MvPolynomial (Fin M) K)))
    (degOf : Ideal (MvPolynomial (Fin M) K) → ℕ)
    (hrel : ∀ P ∈ Pset, ∃ j : Fin M, X j ∉ P)
    (hdeg : ∀ P ∈ Pset, 1 ≤ degOf P)
    (hsum : (∑ P ∈ Pset, degOf P) ≤ deg) :
    ∃ ck : Fin M → ℕ, (∀ j, ck j ≤ deg) ∧ ∀ P ∈ Pset, natLinearForm (K := K) ck ∉ P := by
  classical
  let toSub : Ideal (MvPolynomial (Fin M) K) → Submodule K (MvPolynomial (Fin M) K) :=
    fun P ↦ P.restrictScalars K
  let Ssub : Finset (Submodule K (MvPolynomial (Fin M) K)) := Pset.image toSub
  have hSsub_card : Ssub.card ≤ deg := by
    calc Ssub.card ≤ Pset.card := Finset.card_image_le
      _ = ∑ _P ∈ Pset, 1 := by simp
      _ ≤ ∑ P ∈ Pset, degOf P := Finset.sum_le_sum hdeg
      _ ≤ deg := hsum
  have hSsub_avoid : ∀ W ∈ Ssub, ∃ j : Fin M, (X j : MvPolynomial (Fin M) K) ∉ W := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨P, hP, rfl⟩
    exact hrel P hP
  obtain ⟨ck, hck_le, hck_avoid⟩ := exists_nat_linearCombo_notMem_submodules
    (K := K) (v := fun j : Fin M ↦ (X j : MvPolynomial (Fin M) K)) Ssub hSsub_avoid
  refine ⟨ck, fun j ↦ le_trans (hck_le j) hSsub_card, fun P hP ↦ ?_⟩
  have hW := hck_avoid (toSub P) (Finset.mem_image_of_mem toSub hP)
  have hEq : (∑ j : Fin M, ((ck j : ℕ) : K) • (X j : MvPolynomial (Fin M) K)) =
      natLinearForm (K := K) ck := by
    rw [natLinearForm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, algebraMap_eq]
  rwa [hEq] at hW

private lemma range_snoc_linearForm {M k : ℕ} (c : Fin k → Fin M → ℕ) (ck : Fin M → ℕ) :
    (Set.range fun i : Fin (k + 1) ↦
        natLinearForm (K := K) (Fin.snoc (α := fun _ ↦ Fin M → ℕ) c ck i)) =
      (Set.range fun i : Fin k ↦ natLinearForm (K := K) (c i)) ∪ {natLinearForm (K := K) ck} := by
  ext g
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · right; simp
    · left; exact ⟨i', by simp⟩
  · rintro (⟨i', rfl⟩ | rfl)
    · exact ⟨i'.castSucc, by simp⟩
    · exact ⟨Fin.last k, by simp⟩

/-- Bounded-height graded Noether normalization: there exist `n + 1` integer linear forms with
coefficients `≤ deg` cutting out an irrelevant ideal (vanishing Hilbert function for `t ≥ t₀`). -/
theorem exists_bounded_noether_forms [CharZero K] {M n deg : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIRel : ∃ i : Fin M, X i ∉ I)
    (hIDimDeg : HasHilbertDimDeg I n deg) :
    ∃ (c : Fin (n + 1) → Fin M → ℕ) (t₀ : ℕ),
      (∀ i j, c i j ≤ deg) ∧
      ∀ t, t₀ ≤ t →
        hilbertFunction
          (I ⊔ Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (c i))) t =
            0 := by
  classical
  have hslice : ∀ k : ℕ, k ≤ n →
      ∃ (c : Fin k → Fin M → ℕ)
        (Pset : Finset (Ideal (MvPolynomial (Fin M) K)))
        (degOf : Ideal (MvPolynomial (Fin M) K) → ℕ),
        (∀ i j, c i j ≤ deg) ∧
        (∀ P, P ∈ Pset ↔
          P ∈ (I ⊔ Ideal.span (Set.range fun i : Fin k ↦
            natLinearForm (K := K) (c i))).minimalPrimes) ∧
        (∀ P ∈ Pset,
          P.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧
          P.IsPrime ∧ (∃ j : Fin M, X j ∉ P) ∧
          HasHilbertDimDeg P (n - k) (degOf P)) ∧
        (∑ P ∈ Pset, degOf P) ≤ deg := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : I ⊔ Ideal.span
          (Set.range fun i : Fin 0 ↦ natLinearForm (K := K) (Fin.elim0 i)) = I := by
        simp [Set.range_eq_empty]
      refine ⟨Fin.elim0, {I}, fun _ ↦ deg, fun i ↦ Fin.elim0 i, fun P ↦ ?_, ?_, by simp⟩
      · rw [hbot, Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (h.2 ⟨hIPrime, le_rfl⟩ h.1.2) h.1.2⟩
        subst h
        exact ⟨⟨hIPrime, le_rfl⟩, fun _ ⟨_, hle⟩ _ ↦ hle⟩
      · intro P hP
        rw [Finset.mem_singleton.mp hP]
        exact ⟨hIHom, hIPrime, hIRel, hIDimDeg⟩
    | succ k ih =>
      intro hkn
      obtain ⟨c, Pset, degOf, hc_le, hPset_mem, hPset_info, hsum_deg⟩ := ih (Nat.le_of_succ_le hkn)
      let Jk : Ideal (MvPolynomial (Fin M) K) :=
        I ⊔ Ideal.span (Set.range fun i : Fin k ↦ natLinearForm (K := K) (c i))
      obtain ⟨ck, hck_le, hℓk_notMem⟩ := exists_linearForm_notMem_finset (K := K) Pset degOf
        (fun P hP ↦ (hPset_info P hP).2.2.1) (fun P hP ↦ (hPset_info P hP).2.2.2.one_le_deg)
        hsum_deg
      let ℓk : MvPolynomial (Fin M) K := natLinearForm (K := K) ck
      have hℓk_hom : ℓk.IsHomogeneous 1 := isHomogeneous_natLinearForm (K := K) ck
      let c' : Fin (k + 1) → Fin M → ℕ := Fin.snoc (α := fun _ ↦ Fin M → ℕ) c ck
      have hc'_le : ∀ i j, c' i j ≤ deg := by
        intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [c'] using hck_le j
        · simpa [c'] using hc_le i' j
      let Jk1 : Ideal (MvPolynomial (Fin M) K) :=
        I ⊔ Ideal.span (Set.range fun i : Fin (k + 1) ↦ natLinearForm (K := K) (c' i))
      have hJk1_eq : Jk1 = Jk ⊔ Ideal.span {ℓk} := by
        rw [show Jk1 = I ⊔ Ideal.span _ from rfl, range_snoc_linearForm c ck, Ideal.span_union,
          ← sup_assoc]
      have hdecomp : ∀ P (hP : P ∈ Pset),
          ∃ (Qset : Finset (Ideal (MvPolynomial (Fin M) K)))
            (dQ : Ideal (MvPolynomial (Fin M) K) → ℕ),
            (∀ Q ∈ Qset, Q ∈ (P ⊔ Ideal.span {ℓk}).minimalPrimes) ∧
            (∀ Q, Q ∈ (P ⊔ Ideal.span {ℓk}).minimalPrimes → Q ∈ Qset) ∧
            (∀ Q ∈ Qset,
              Q.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧
              Q.IsPrime ∧ (∃ j : Fin M, X j ∉ Q) ∧
              HasHilbertDimDeg Q (n - (k + 1)) (dQ Q)) ∧
            (∑ Q ∈ Qset, dQ Q) ≤ degOf P := by
        intro P hP
        obtain ⟨hPHom, hPPrime, hPRel, hPDim⟩ := hPset_info P hP
        obtain ⟨Qset, dQ, h1, h2, h3, hsum, -⟩ := exists_minimalPrimes_bezout_decomp
          hPHom hPPrime hPRel hPDim (by omega : 1 ≤ n - k) hℓk_hom (hℓk_notMem P hP)
        have hsub : n - k - 1 = n - (k + 1) := by omega
        refine ⟨Qset, dQ, h1, h2, fun Q hQ ↦ ?_, by simpa using hsum⟩
        obtain ⟨a1, a2, a3, -, -, a6⟩ := h3 Q hQ
        exact ⟨a1, a2, a3, hsub ▸ a6⟩
      let QsetOf (P : Ideal (MvPolynomial (Fin M) K)) : Finset (Ideal (MvPolynomial (Fin M) K)) :=
        if hP : P ∈ Pset then (hdecomp P hP).choose else ∅
      let dQOf (P : Ideal (MvPolynomial (Fin M) K)) : Ideal (MvPolynomial (Fin M) K) → ℕ :=
        if hP : P ∈ Pset then (hdecomp P hP).choose_spec.choose else fun _ ↦ 0
      have hfin : Jk1.minimalPrimes.Finite :=
        Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin M) K) Jk1
      let Pset1 : Finset (Ideal (MvPolynomial (Fin M) K)) := hfin.toFinset
      have hPset1_mem : ∀ Q, Q ∈ Pset1 ↔ Q ∈ Jk1.minimalPrimes := fun Q ↦
        Set.Finite.mem_toFinset hfin
      have hQ_in_union : ∀ Q ∈ Pset1, ∃ P ∈ Pset, Q ∈ QsetOf P := by
        intro Q hQ
        have hQmin : Q ∈ Jk1.minimalPrimes := (hPset1_mem Q).mp hQ
        have : Q.IsPrime := hQmin.1.1
        have hJk_le_Q : Jk ≤ Q := le_trans (by rw [hJk1_eq]; exact le_sup_left) hQmin.1.2
        obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hJk_le_Q
        have hP : P ∈ Pset := (hPset_mem P).mpr hPmin
        have hℓQ : ℓk ∈ Q := (le_trans (by rw [hJk1_eq]; exact le_sup_right) hQmin.1.2)
          (Ideal.subset_span (Set.mem_singleton ℓk))
        have hQminP : Q ∈ (P ⊔ Ideal.span {ℓk}).minimalPrimes := by
          refine ⟨⟨hQmin.1.1, sup_le hPQ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hℓQ))⟩,
            fun R ⟨hRPrime, hPR⟩ hRQ ↦ hQmin.2 ⟨hRPrime, ?_⟩ hRQ⟩
          rw [hJk1_eq]
          exact sup_le (le_trans hPmin.1.2 (le_trans le_sup_left hPR))
            (le_trans le_sup_right hPR)
        refine ⟨P, hP, ?_⟩
        simp only [QsetOf, hP, ↓reduceDIte]
        exact (hdecomp P hP).choose_spec.choose_spec.2.1 Q hQminP
      let pickP (Q : Ideal (MvPolynomial (Fin M) K)) : Ideal (MvPolynomial (Fin M) K) :=
        if hQ : Q ∈ Pset1 then (hQ_in_union Q hQ).choose else ⊥
      let degOf1 (Q : Ideal (MvPolynomial (Fin M) K)) : ℕ := dQOf (pickP Q) Q
      have hdegOf1_info : ∀ Q ∈ Pset1,
          Q.IsHomogeneous (homogeneousSubmodule (Fin M) K) ∧
          Q.IsPrime ∧ (∃ j : Fin M, X j ∉ Q) ∧
          HasHilbertDimDeg Q (n - (k + 1)) (degOf1 Q) := by
        intro Q hQ
        have hP : pickP Q ∈ Pset := by
          simp only [pickP, hQ, ↓reduceDIte]
          exact (hQ_in_union Q hQ).choose_spec.1
        have hQQ : Q ∈ QsetOf (pickP Q) := by
          simp only [pickP, hQ, ↓reduceDIte]
          exact (hQ_in_union Q hQ).choose_spec.2
        simp only [degOf1, dQOf, QsetOf, hP, ↓reduceDIte] at hQQ ⊢
        exact (hdecomp (pickP Q) hP).choose_spec.choose_spec.2.2.1 Q hQQ
      have hdeg_eq : ∀ P ∈ Pset, ∀ Q ∈ Pset1, Q ∈ QsetOf P → degOf1 Q = dQOf P Q := by
        intro P hP Q hQ hQP
        have h1 := (hdegOf1_info Q hQ).2.2.2
        simp only [dQOf, QsetOf, hP, ↓reduceDIte] at hQP ⊢
        exact h1.deg_eq ((hdecomp P hP).choose_spec.choose_spec.2.2.1 Q hQP).2.2.2
      have hsum1 : (∑ Q ∈ Pset1, degOf1 Q) ≤ deg := by
        calc ∑ Q ∈ Pset1, degOf1 Q
            ≤ ∑ P ∈ Pset, ∑ Q ∈ QsetOf P, dQOf P Q := by
              have hsub : Pset1 ⊆ Pset.biUnion QsetOf := fun Q hQ ↦
                let ⟨P, hP, hQP⟩ := hQ_in_union Q hQ
                Finset.mem_biUnion.mpr ⟨P, hP, hQP⟩
              have hbi := sum_biUnion_nat_le Pset QsetOf (fun Q ↦ if Q ∈ Pset1 then degOf1 Q else 0)
              have hEq : ∑ Q ∈ Pset.biUnion QsetOf, (if Q ∈ Pset1 then degOf1 Q else 0) =
                  ∑ Q ∈ Pset1, degOf1 Q := by
                rw [← Finset.sum_subset hsub]
                · exact Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
                · intro Q _ hQ; simp [hQ]
              have hle_bi : ∑ Q ∈ Pset1, degOf1 Q ≤
                  ∑ P ∈ Pset, ∑ Q ∈ QsetOf P, (if Q ∈ Pset1 then degOf1 Q else 0) :=
                hEq ▸ hbi
              refine hle_bi.trans (Finset.sum_le_sum fun P hP ↦ Finset.sum_le_sum fun Q hQP ↦ ?_)
              split_ifs with hQ
              · exact (hdeg_eq P hP Q hQ hQP).le
              · exact Nat.zero_le _
          _ ≤ ∑ P ∈ Pset, degOf P := by
              refine Finset.sum_le_sum fun P hP ↦ ?_
              simp only [QsetOf, dQOf, hP, ↓reduceDIte]
              exact (hdecomp P hP).choose_spec.choose_spec.2.2.2
          _ ≤ deg := hsum_deg
      exact ⟨c', Pset1, degOf1, hc'_le, hPset1_mem, hdegOf1_info, hsum1⟩
  obtain ⟨c, Pset, degOf, hc_le, hPset_mem, hPset_info, hsum_deg⟩ := hslice n le_rfl
  let Jn : Ideal (MvPolynomial (Fin M) K) :=
    I ⊔ Ideal.span (Set.range fun i : Fin n ↦ natLinearForm (K := K) (c i))
  obtain ⟨cn, hcn_le, hℓn_notMem⟩ := exists_linearForm_notMem_finset (K := K) Pset degOf
    (fun P hP ↦ (hPset_info P hP).2.2.1) (fun P hP ↦ (hPset_info P hP).2.2.2.one_le_deg) hsum_deg
  let ℓn : MvPolynomial (Fin M) K := natLinearForm (K := K) cn
  have hℓn_hom : ℓn.IsHomogeneous 1 := isHomogeneous_natLinearForm (K := K) cn
  let c' : Fin (n + 1) → Fin M → ℕ := Fin.snoc (α := fun _ ↦ Fin M → ℕ) c cn
  have hc'_le : ∀ i j, c' i j ≤ deg := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simpa [c'] using hcn_le j
    · simpa [c'] using hc_le i' j
  let J : Ideal (MvPolynomial (Fin M) K) :=
    I ⊔ Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (c' i))
  have hJ_eq : J = Jn ⊔ Ideal.span {ℓn} := by
    rw [show J = I ⊔ Ideal.span _ from rfl, range_snoc_linearForm c cn, Ideal.span_union,
      ← sup_assoc]
  have hJHom : J.IsHomogeneous (homogeneousSubmodule (Fin M) K) :=
    hIHom.sup (isHomogeneous_span_linearForms c')
  obtain ⟨L, hL_props, -, hL_hilb⟩ := exists_graded_prime_filtration J hJHom
  have hL_irrel : ∀ p ∈ L, ∀ j : Fin M, X j ∈ p.1 := by
    intro p hp
    by_contra hnot
    push Not at hnot
    have hp_prime : p.1.IsPrime := (hL_props p hp).2.1
    have hJ_le_p : J ≤ p.1 := (hL_props p hp).2.2
    have hJn_le_p : Jn ≤ p.1 := le_trans (by rw [hJ_eq]; exact le_sup_left) hJ_le_p
    obtain ⟨P, hPmin, hP_le_p⟩ := Ideal.exists_minimalPrimes_le hJn_le_p
    have hP : P ∈ Pset := (hPset_mem P).mpr hPmin
    obtain ⟨hPHom, hPPrime, -, hPDim⟩ := hPset_info P hP
    rw [Nat.sub_self] at hPDim
    obtain ⟨tP, htP⟩ :=
      hilbertFunction_sup_dim_zero_eventually_zero hPHom hPPrime hPDim hℓn_hom (hℓn_notMem P hP)
    have hℓp : ℓn ∈ p.1 := (le_trans (by rw [hJ_eq]; exact le_sup_right) hJ_le_p)
      (Ideal.subset_span (Set.mem_singleton ℓn))
    have hle_p : P ⊔ Ideal.span {ℓn} ≤ p.1 :=
      sup_le hP_le_p (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hℓp))
    have h0 := le_trans (hilbertFunction_anti_le hle_p tP) (htP tP le_rfl).le
    have h1 := one_le_hilbertFunction_of_relevant_prime hp_prime hnot tP
    omega
  let t₀ : ℕ := (L.map Prod.snd).foldr max 0 + 1
  have ht₀_ge : ∀ p ∈ L, p.2 + 1 ≤ t₀ := by
    have hfold : ∀ (L' : List (Ideal (MvPolynomial (Fin M) K) × ℕ)) (p : _),
        p ∈ L' → p.2 ≤ (L'.map Prod.snd).foldr max 0 := by
      intro L'
      induction L' with
      | nil => simp
      | cons a rest ih =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_max_left _ _
        · exact le_trans (ih p hp') (le_max_right _ _)
    intro p hp
    exact Nat.succ_le_succ (hfold L p hp)
  refine ⟨c', t₀, hc'_le, fun t ht ↦ ?_⟩
  rw [hL_hilb t]
  refine List.sum_eq_zero fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hp_le : p.2 + 1 ≤ t := le_trans (ht₀_ge p hp) ht
  simp [show p.2 ≤ t by omega,
    hilbertFunction_eq_zero_of_forall_X_mem (hL_irrel p hp) (show 1 ≤ t - p.2 by omega)]

end BoundedNoether

/-! ### Part 3: Graded quotients, homogeneous components, and Hilbert limits -/

section GradedHelpers

variable {K : Type*} [Field K]

/-- Canonical `K`-linear embedding of the degree-`t` graded piece `GradedQuotient I t` into the
full quotient ring `K[X_0, ..., X_{M-1}] ⧸ I`. -/
noncomputable def gradedQuotientToQuotient {M : ℕ}
    (I : Ideal (MvPolynomial (Fin M) K)) (t : ℕ) :
    GradedQuotient I t →ₗ[K] (MvPolynomial (Fin M) K ⧸ I) :=
  (idealHomogeneousSubmodule I t).liftQ
    ((Ideal.Quotient.mkₐ K I).toLinearMap.comp (homogeneousSubmodule (Fin M) K t).subtype)
    fun _ hg ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr hg

/-- Evaluation of `gradedQuotientToQuotient` on `mkGradedQuotient`. -/
@[simp]
theorem gradedQuotientToQuotient_mk {M : ℕ} (I : Ideal (MvPolynomial (Fin M) K)) (t : ℕ)
    (g : homogeneousSubmodule (Fin M) K t) :
    gradedQuotientToQuotient I t (mkGradedQuotient I t g) = Ideal.Quotient.mk I g.1 := by rfl

/-- `gradedQuotientToQuotient I t` is injective. -/
theorem gradedQuotientToQuotient_injective {M : ℕ}
    (I : Ideal (MvPolynomial (Fin M) K)) (t : ℕ) :
    Function.Injective (gradedQuotientToQuotient I t) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I t x
  rw [gradedQuotientToQuotient_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact (mkGradedQuotient_eq_zero_iff I t g).mpr hx

/-- The `K`-dimension of `range (gradedQuotientToQuotient I t)` equals `hilbertFunction I t`. -/
theorem finrank_range_gradedQuotientToQuotient {M : ℕ}
    (I : Ideal (MvPolynomial (Fin M) K)) (t : ℕ) :
    Module.finrank K (LinearMap.range (gradedQuotientToQuotient I t)) = hilbertFunction I t := by
  rw [hilbertFunction_def]
  exact LinearMap.finrank_range_of_inj (gradedQuotientToQuotient_injective I t)

/-- A homogeneous degree-`t` polynomial maps into `range (gradedQuotientToQuotient I t)`. -/
theorem mem_range_gradedQuotientToQuotient {M : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)} {t : ℕ} {g : MvPolynomial (Fin M) K}
    (hg : g.IsHomogeneous t) :
    Ideal.Quotient.mk I g ∈ LinearMap.range (gradedQuotientToQuotient I t) :=
  ⟨mkGradedQuotient I t ⟨g, (mem_homogeneousSubmodule t g).mpr hg⟩,
    gradedQuotientToQuotient_mk I t ⟨g, (mem_homogeneousSubmodule t g).mpr hg⟩⟩

/-- If `hilbertFunction J t = 0`, every homogeneous polynomial of degree `t` lies in `J`. -/
theorem homogeneous_mem_of_hilbertFunction_eq_zero {M t : ℕ}
    {J : Ideal (MvPolynomial (Fin M) K)} (h0 : hilbertFunction J t = 0)
    {g : MvPolynomial (Fin M) K} (hg : g.IsHomogeneous t) : g ∈ J := by
  have hfin : Module.finrank K (GradedQuotient J t) = 0 := by
    rw [← hilbertFunction_def]; exact h0
  have : Subsingleton (GradedQuotient J t) := Module.finrank_zero_iff.mp hfin
  exact (mkGradedQuotient_eq_zero_iff J t ⟨g, (mem_homogeneousSubmodule t g).mpr hg⟩).mp
    (Subsingleton.elim _ _)

/-- Homogeneous ideals contain every homogeneous component of their elements. -/
theorem homogeneousComponent_mem_ideal {M : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    {f : MvPolynomial (Fin M) K} (hf : f ∈ I) (d : ℕ) :
    homogeneousComponent d f ∈ I := by
  have hdec := hIHom d hf
  have hcoe : (DirectSum.decompose (homogeneousSubmodule (Fin M) K) f d :
      MvPolynomial (Fin M) K) = homogeneousComponent d f := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f d
  rwa [← hcoe]

/-- `linearProjAlgHom` commutes with `homogeneousComponent d`. -/
theorem homogeneousComponent_linearProjAlgHom {M k : ℕ} (A : Fin k → Fin M → ℕ)
    (d : ℕ) (g : MvPolynomial (Fin k) K) :
    linearProjAlgHom (K := K) A (homogeneousComponent d g) =
      homogeneousComponent d (linearProjAlgHom (K := K) A g) := by
  classical
  have hdec : (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g d :
      MvPolynomial (Fin k) K) = homogeneousComponent d g := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply g d
  have hg_sum := (DirectSum.sum_support_decompose (homogeneousSubmodule (Fin k) K) g).symm
  conv_rhs => rw [hg_sum, map_sum, map_sum]
  have hterm : ∀ m ∈ (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g).support,
      homogeneousComponent d
        (linearProjAlgHom (K := K) A
          (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g m : MvPolynomial (Fin k) K)) =
      if m = d then linearProjAlgHom (K := K) A (homogeneousComponent d g) else 0 := by
    intro m _
    have hm_hom : (linearProjAlgHom (K := K) A
        (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g m :
          MvPolynomial (Fin k) K)).IsHomogeneous m :=
      isHomogeneous_linearProjAlgHom A
        ((mem_homogeneousSubmodule m _).mp
          (Subtype.prop (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g m)))
    split_ifs with hmd
    · subst hmd; rw [homogeneousComponent_eq_self hm_hom, hdec]
    · exact homogeneousComponent_eq_zero' d _ fun s hsupp hEq ↦
        hmd ((hm_hom (mem_support_iff.mp hsupp)).symm.trans (by
          rw [Finsupp.weight_apply]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          rw [Finsupp.sum_fintype s (fun _ c ↦ c) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum]
          exact hEq))
  rw [Finset.sum_congr rfl hterm]
  by_cases hd_mem : d ∈ (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g).support
  · rw [Finset.sum_ite_eq' _ d]; simp [hd_mem]
  · rw [Finset.sum_ite_eq' _ d]; simp only [hd_mem, ↓reduceIte]
    have hzero : homogeneousComponent d g = 0 := by
      rw [← hdec]
      have := DFinsupp.notMem_support_iff.mp hd_mem
      simp [this]
    rw [hzero, map_zero]

/-- Pullback of a homogeneous ideal under `linearProjAlgHom` is homogeneous. -/
theorem isHomogeneous_comap_linearProjAlgHom {M k : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (A : Fin k → Fin M → ℕ) :
    (I.comap (linearProjAlgHom (K := K) A).toRingHom).IsHomogeneous
      (homogeneousSubmodule (Fin k) K) := by
  intro d g hg
  have hdec : (DirectSum.decompose (homogeneousSubmodule (Fin k) K) g d : MvPolynomial (Fin k) K) =
      homogeneousComponent d g := by
    rw [← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply g d
  rw [hdec, Ideal.mem_comap]
  change linearProjAlgHom (K := K) A (homogeneousComponent d g) ∈ I
  rw [homogeneousComponent_linearProjAlgHom]
  exact homogeneousComponent_mem_ideal hIHom (Ideal.mem_comap.mp hg) d

private lemma mem_span_range_natLinearForm_homogeneous {M n t : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    {c : Fin (n + 1) → Fin M → ℕ}
    {g : MvPolynomial (Fin M) K} (hg : g.IsHomogeneous t) (ht : 1 ≤ t)
    (hmem : g ∈ I ⊔ Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (c i))) :
    ∃ (h : MvPolynomial (Fin M) K) (q : Fin (n + 1) → MvPolynomial (Fin M) K),
      h ∈ I ∧ (∀ i, (q i).IsHomogeneous (t - 1)) ∧
      g = h + ∑ i : Fin (n + 1), q i * natLinearForm (K := K) (c i) := by
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨h0, hh0I, s, hs, rfl⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hs
  rcases hs with ⟨q0, rfl⟩
  have hEq : h0 + ∑ i : Fin (n + 1), q0 i * natLinearForm (K := K) (c i) =
      homogeneousComponent t h0 +
        ∑ i : Fin (n + 1), homogeneousComponent (t - 1) (q0 i) * natLinearForm (K := K) (c i) := by
    rw [← homogeneousComponent_eq_self hg, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(isHomogeneous_natLinearForm (K := K) (c i)).homogeneousComponent_mul_right (q0 i) t]
    simp [ht]
  exact ⟨homogeneousComponent t h0, fun i ↦ homogeneousComponent (t - 1) (q0 i),
    homogeneousComponent_mem_ideal hIHom hh0I t,
    fun i ↦ homogeneousComponent_isHomogeneous (t - 1) _, hEq⟩

/-- Shifted Hilbert function limit for the polynomial ring `K[Y_0, ..., Y_n]`. -/
theorem hilbertFunction_bot_add_tendsto_one (n D b : ℕ) :
    Tendsto (fun t : ℕ ↦
        (hilbertFunction (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) (t + D - b) : ℝ) *
          (n.factorial : ℝ) / (t : ℝ) ^ n)
      atTop (𝓝 1) := by
  have hbot : HasHilbertDimDeg (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) n 1 := by
    simpa using hasHilbertDimDeg_bot_fin (K := K) (M := n + 1) (Nat.succ_pos n)
  have hcomp : Tendsto (fun t : ℕ ↦ t + D - b) atTop atTop :=
    (tendsto_sub_atTop_nat b).comp (tendsto_add_atTop_nat D)
  have hlim : Tendsto (fun t : ℕ ↦
      (hilbertFunction (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) (t + D - b) : ℝ) *
        (n.factorial : ℝ) / ((t + D - b : ℕ) : ℝ) ^ n) atTop (𝓝 1) := by
    have h := hbot.tendsto.comp hcomp
    simpa only [Nat.cast_one, Function.comp_def] using h
  have hratio : Tendsto (fun t : ℕ ↦ (((t + D - b : ℕ) : ℝ) / (t : ℝ)) ^ n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ 1 + ((D : ℝ) - (b : ℝ)) * (t : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have h1' : Tendsto (fun t : ℕ ↦ ((t + D - b : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (b + 1)] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : b ≤ t + D), Nat.cast_add]
      field_simp [ht0]
      ring
    simpa using h1'.pow n
  have hprod := hlim.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (b + 1)] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htb0 : ((t + D - b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_pow]
  field_simp [ht0, htb0]

private lemma hilbertFunction_span_singleton_tendsto_zero {n dp b : ℕ}
    {p₀ : MvPolynomial (Fin (n + 1)) K} (hp₀ : p₀.IsHomogeneous dp) (hp₀_ne : p₀ ≠ 0)
    (hdp : 1 ≤ dp) :
    Tendsto (fun t : ℕ ↦
        ((if b ≤ t then hilbertFunction (Ideal.span {p₀}) (t - b) else 0 : ℕ) : ℝ) *
          (n.factorial : ℝ) / (t : ℝ) ^ n)
      atTop (𝓝 0) := by
  have hbot : HasHilbertDimDeg (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) n 1 := by
    simpa using hasHilbertDimDeg_bot_fin (K := K) (M := n + 1) (Nat.succ_pos n)
  cases n with
  | zero =>
    have hspan_zero : ∀ t, dp ≤ t → hilbertFunction (Ideal.span {p₀}) t = 0 := by
      intro t ht
      have h1 := hilbertFunction_sup_span_singleton_prime
        (I := (⊥ : Ideal (MvPolynomial (Fin 1) K)))
        (by intro d f hf; simp only [Ideal.mem_bot] at hf; subst hf; simp)
        Ideal.isPrime_bot hp₀ (by simp [hp₀_ne]) t
      simp only [bot_sup_eq, ht, ↓reduceIte] at h1
      have hbot1 : ∀ m, hilbertFunction (⊥ : Ideal (MvPolynomial (Fin 1) K)) m = 1 := fun m ↦ by
        rw [hilbertFunction_bot, Fintype.card_fin, Nat.multichoose_one]
      rw [hbot1 t, hbot1 (t - dp)] at h1
      omega
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (b + dp)] with t ht
    simp [show b ≤ t by omega, hspan_zero (t - b) (by omega)]
  | succ m =>
    have hlim := tendsto_hilbertFunction_sup_span_singleton
      (I := (⊥ : Ideal (MvPolynomial (Fin (m + 2)) K)))
      (by intro d f hf; simp only [Ideal.mem_bot] at hf; subst hf; simp)
      Ideal.isPrime_bot hbot (Nat.succ_pos m) hp₀ (by simp [hp₀_ne])
    simp only [bot_sup_eq, Nat.add_sub_cancel, Nat.cast_one, one_mul] at hlim
    have hcomp := hlim.comp (tendsto_sub_atTop_nat b)
    have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hratio : Tendsto (fun t : ℕ ↦ (((t - b : ℕ) : ℝ) / (t : ℝ)) ^ m) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℕ ↦ 1 - (b : ℝ) * (t : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
      have h1' : Tendsto (fun t : ℕ ↦ ((t - b : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (b + 1)] with t ht
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub (by omega : b ≤ t)]
        field_simp [ht0]
      simpa using h1'.pow m
    have hprod : Tendsto (fun t : ℕ ↦
        ((hilbertFunction (Ideal.span {p₀}) (t - b) : ℝ) * (m.factorial : ℝ) /
          ((t - b : ℕ) : ℝ) ^ m) *
          ((((t - b : ℕ) : ℝ) / (t : ℝ)) ^ m) * ((m + 1 : ℝ) * (t : ℝ)⁻¹))
        atTop (𝓝 ((dp : ℝ) * 1 * ((m + 1 : ℝ) * 0))) :=
      (hcomp.mul hratio).mul (tendsto_const_nhds.mul hinv)
    simp only [mul_one, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with t ht
    have hbt : b ≤ t := by omega
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htb0 : ((t - b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hbt, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ, div_pow]
    field_simp [ht0, htb0]

/-- `finSuccEquiv` intertwines `pderiv 0` with univariate `Polynomial.derivative`. -/
theorem finSuccEquiv_pderiv_zero {R : Type*} [CommRing R] {m : ℕ}
    (g : MvPolynomial (Fin (m + 1)) R) :
    finSuccEquiv R m (pderiv (0 : Fin (m + 1)) g) = (finSuccEquiv R m g).derivative := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hC : finSuccEquiv R m (C r) = Polynomial.C (C r) := by
      simpa [algebraMap_eq] using (finSuccEquiv R m).commutes r
    rw [pderiv_C, map_zero, hC, Polynomial.derivative_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    conv_rhs => rw [map_mul, Polynomial.derivative_mul]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [pderiv_X_self, map_one, finSuccEquiv_X_zero, Polynomial.derivative_X]
      ring
    · rw [pderiv_X_of_ne (Fin.succ_ne_zero j), map_zero, mul_zero, zero_add,
        finSuccEquiv_X_succ, Polynomial.derivative_C]
      ring

/-- Evaluating `linearProjAlgHom A g` modulo `I` agrees with univariate `Polynomial.eval₂` of
`finSuccEquiv K (n + 1) g` at the image of the `0`-th linear form. -/
theorem eval_finSuccEquiv_eq_aeval {M n : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (A : Fin (n + 2) → Fin M → ℕ)
    (g : MvPolynomial (Fin (n + 2)) K) :
    Ideal.Quotient.mk I (linearProjAlgHom (K := K) A g) =
      Polynomial.eval₂
        ((Ideal.Quotient.mkₐ K I).comp
          (linearProjAlgHom (K := K) (fun j : Fin (n + 1) ↦ A j.succ))).toRingHom
        (Ideal.Quotient.mk I (natLinearForm (K := K) (A 0)))
        (finSuccEquiv K (n + 1) g) := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hC : finSuccEquiv K (n + 1) (C r) = Polynomial.C (C r) := by
      simpa [algebraMap_eq] using (finSuccEquiv K (n + 1)).commutes r
    have h1 : linearProjAlgHom (K := K) A (C r) = C r := AlgHom.commutes _ r
    have h2 : linearProjAlgHom (K := K) (fun j : Fin (n + 1) ↦ A j.succ) (C r) = C r :=
      AlgHom.commutes _ r
    rw [hC, h1, Polynomial.eval₂_C]
    change Ideal.Quotient.mk I (C r) =
      Ideal.Quotient.mk I (linearProjAlgHom (K := K) (fun j : Fin (n + 1) ↦ A j.succ) (C r))
    rw [h2]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [finSuccEquiv_X_zero, linearProjAlgHom_X]
    · simp [finSuccEquiv_X_succ, linearProjAlgHom_X]

end GradedHelpers

/-! ### Part 4: Graded finite generation, base-point freeness, and injectivity -/

section NoetherGenAndInj

variable {K : Type*} [Field K]

/-- Given bounded Noether forms `cNoeth` cutting out an irrelevant ideal in degrees `≥ t₀`,
constructs the finite set `gens` of homogeneous monomials of degree `< t₀`, establishes graded
finite generation of `K[X] ⧸ I` over `K[Y_0, ..., Y_n]`, base-point freeness on `V(I)`, and
injectivity of the induced map `ψ : K[Y_0, ..., Y_n] →ₐ[K] K[X] ⧸ I`. -/
theorem noether_graded_gen_and_inj {M n deg t₀ : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hIHom : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (hIPrime : I.IsPrime) (hIDimDeg : HasHilbertDimDeg I n deg)
    (cNoeth : Fin (n + 1) → Fin M → ℕ)
    (ht₀_zero : ∀ t, t₀ ≤ t →
      hilbertFunction
        (I ⊔ Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (cNoeth i))) t =
          0) :
    ∃ gens : Finset (Σ _d : ℕ, MvPolynomial (Fin M) K),
      (∀ u ∈ gens, u.2.IsHomogeneous u.1) ∧
      (∀ (t : ℕ) (g : MvPolynomial (Fin M) K), g.IsHomogeneous t →
        ∃ coeff : (Σ _d : ℕ, MvPolynomial (Fin M) K) → MvPolynomial (Fin (n + 1)) K,
          (∀ u ∈ gens, (coeff u).IsHomogeneous (t - u.1) ∧ (t < u.1 → coeff u = 0)) ∧
          Ideal.Quotient.mk I g =
            ∑ u ∈ gens,
              ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) (coeff u) *
                Ideal.Quotient.mk I u.2) ∧
      Function.Injective ((Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)) ∧
      (∀ x : Fin M → K, x ≠ 0 → (∀ g ∈ I, MvPolynomial.eval x g = 0) →
        ∃ r : Fin (n + 1), MvPolynomial.eval x (natLinearForm (K := K) (cNoeth r)) ≠ 0) := by
  classical
  let P₀ := MvPolynomial (Fin (n + 1)) K
  let R := MvPolynomial (Fin M) K ⧸ I
  let ψ : P₀ →ₐ[K] R :=
    (Ideal.Quotient.mkₐ K I).comp (linearProjAlgHom (K := K) cNoeth)
  let monoms : Finset (Fin M →₀ ℕ) :=
    (Finset.range t₀).biUnion fun d ↦
      ((Fintype.piFinset fun _ : Fin M ↦ Finset.range (d + 1)).image
        Finsupp.equivFunOnFinite.symm).filter fun m ↦ m.sum (fun _ e ↦ e) = d
  let gens : Finset (Σ _d : ℕ, MvPolynomial (Fin M) K) :=
    monoms.image fun m ↦ ⟨m.sum (fun _ e ↦ e), monomial m (1 : K)⟩
  have hgens_hom : ∀ u ∈ gens, u.2.IsHomogeneous u.1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
    exact isHomogeneous_monomial (d := m) (1 : K)
      (by rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)])
  have hmonom_mem : ∀ (m : Fin M →₀ ℕ), m.sum (fun _ e ↦ e) < t₀ → m ∈ monoms := by
    intro m hm
    refine Finset.mem_biUnion.mpr ⟨m.sum (fun _ e ↦ e), Finset.mem_range.mpr hm,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, ?_, by simp⟩, rfl⟩⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range]
    have hle : m j ≤ m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      by_cases hj : j ∈ m.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
    omega
  have hgraded_gen : ∀ (t : ℕ) (g : MvPolynomial (Fin M) K), g.IsHomogeneous t →
      ∃ coeff : (Σ _d : ℕ, MvPolynomial (Fin M) K) → P₀,
        (∀ u ∈ gens, (coeff u).IsHomogeneous (t - u.1) ∧ (t < u.1 → coeff u = 0)) ∧
        Ideal.Quotient.mk I g = ∑ u ∈ gens, ψ (coeff u) * Ideal.Quotient.mk I u.2 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro g hg
      by_cases ht : t < t₀
      · have hsum_g : Ideal.Quotient.mk I g =
            ∑ m ∈ monoms.filter (fun m ↦ m.sum (fun _ e ↦ e) = t),
              ψ (C (g.coeff m)) * Ideal.Quotient.mk I (monomial m 1) := by
          conv_lhs => rw [g.as_sum, map_sum]
          have hsupp : g.support ⊆ monoms.filter (fun m ↦ m.sum (fun _ e ↦ e) = t) := by
            intro m hm
            have hdeg : m.sum (fun _ e ↦ e) = t := by
              simpa [Finsupp.weight_apply] using hg (mem_support_iff.mp hm)
            exact Finset.mem_filter.mpr ⟨hmonom_mem m (hdeg.symm ▸ ht), hdeg⟩
          rw [← Finset.sum_subset hsupp]
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hmul : monomial m (g.coeff m) = C (g.coeff m) * monomial m 1 := by
              rw [C_mul_monomial, mul_one]
            rw [hmul, map_mul]
            congr 1
            have hC : ψ (C (g.coeff m)) = Ideal.Quotient.mk I (C (g.coeff m)) := by
              have h1 : linearProjAlgHom (K := K) cNoeth (C (g.coeff m)) = C (g.coeff m) :=
                AlgHom.commutes _ (g.coeff m)
              change Ideal.Quotient.mk I (linearProjAlgHom (K := K) cNoeth (C (g.coeff m))) = _
              rw [h1]
            exact hC.symm
          · intro m _ hm
            have h0 : g.coeff m = 0 := notMem_support_iff.mp hm
            simp [h0]
        let coeff : (Σ _d : ℕ, MvPolynomial (Fin M) K) → P₀ := fun u ↦
          if u.1 = t then
            C (∑ m ∈ monoms.filter (fun m ↦ m.sum (fun _ e ↦ e) = t ∧
              (⟨m.sum (fun _ e ↦ e), monomial m (1 : K)⟩ : Σ _d : ℕ, MvPolynomial (Fin M) K) = u),
              g.coeff m)
          else 0
        refine ⟨coeff, fun u _ ↦ ?_, ?_⟩
        · by_cases hu : u.1 = t
          · simp only [coeff, hu, ↓reduceIte, Nat.sub_self]
            exact ⟨isHomogeneous_C _ _, fun hlt ↦ False.elim (by omega)⟩
          · refine ⟨?_, ?_⟩
            · simp only [coeff, hu, ↓reduceIte]; exact isHomogeneous_zero _ _ _
            · intro _; simp [coeff, hu]
        · rw [hsum_g]
          have hfiber := Finset.sum_fiberwise_of_maps_to
            (s := monoms.filter (fun m ↦ m.sum (fun _ e ↦ e) = t)) (t := gens)
            (g := fun m ↦ (⟨m.sum (fun _ e ↦ e), monomial m (1 : K)⟩ :
              Σ _d : ℕ, MvPolynomial (Fin M) K))
            (f := fun m ↦ ψ (C (g.coeff m)) * Ideal.Quotient.mk I (monomial m 1))
            (fun m hm ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hm).1)
          rw [← hfiber]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u.1 = t
          · simp only [coeff, hu, ↓reduceIte]
            rw [map_sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr ?_ fun m hm ↦ ?_
            · ext m; simp [Finset.mem_filter, and_assoc]
            · have hm_eq : (⟨m.sum (fun _ e ↦ e), monomial m (1 : K)⟩ :
                  Σ _d : ℕ, MvPolynomial (Fin M) K) = u := (Finset.mem_filter.mp hm).2.2
              have hval : monomial m (1 : K) = u.2 := by
                have := congrArg Sigma.snd hm_eq
                simpa using this
              rw [hval]
          · simp only [coeff, hu, ↓reduceIte, map_zero, zero_mul]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have h2 := congrArg Sigma.fst (Finset.mem_filter.mp hm).2
            exact False.elim (hu (h2.symm.trans h1))
      · have hge : t₀ ≤ t := Nat.le_of_not_lt ht
        have hgJ := homogeneous_mem_of_hilbertFunction_eq_zero (ht₀_zero t hge) hg
        have ht1 : 1 ≤ t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          subst ht0
          have h1 : (1 : MvPolynomial (Fin M) K) ∈ I ⊔
              Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (cNoeth i)) :=
            homogeneous_mem_of_hilbertFunction_eq_zero (ht₀_zero 0 hge) (isHomogeneous_one _ _)
          have hle_ker : I ⊔
              Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (cNoeth i)) ≤
              RingHom.ker (MvPolynomial.eval (0 : Fin M → K)) := by
            refine sup_le ?_ (Ideal.span_le.mpr ?_)
            · intro p hp
              rw [RingHom.mem_ker]
              have hp0 : homogeneousComponent 0 p ∈ I := homogeneousComponent_mem_ideal hIHom hp 0
              rw [homogeneousComponent_zero, ← constantCoeff_eq, ← eval_zero] at hp0
              by_contra hne
              exact hIPrime.ne_top (Ideal.eq_top_of_isUnit_mem I hp0 ((IsUnit.mk0 _ hne).map C))
            · rintro _ ⟨i, rfl⟩
              change MvPolynomial.eval (0 : Fin M → K) (natLinearForm (K := K) (cNoeth i)) = 0
              rw [eval_natLinearForm]
              simp
          have h10 := hle_ker h1
          simp [RingHom.mem_ker] at h10
        obtain ⟨h, q, hhI, hq_hom, hgeq⟩ :=
          mem_span_range_natLinearForm_homogeneous hIHom hg ht1 hgJ
        have hq_rec : ∀ i : Fin (n + 1),
            ∃ c_i : (Σ _d : ℕ, MvPolynomial (Fin M) K) → P₀,
              (∀ u ∈ gens, (c_i u).IsHomogeneous (t - 1 - u.1) ∧ (t - 1 < u.1 → c_i u = 0)) ∧
              Ideal.Quotient.mk I (q i) = ∑ u ∈ gens, ψ (c_i u) * Ideal.Quotient.mk I u.2 :=
          fun i ↦ ih (t - 1) (by omega) (q i) (hq_hom i)
        let c_i (i : Fin (n + 1)) := (hq_rec i).choose
        let coeff : (Σ _d : ℕ, MvPolynomial (Fin M) K) → P₀ :=
          fun u ↦ ∑ i : Fin (n + 1), c_i i u * X i
        refine ⟨coeff, fun u hu ↦ ?_, ?_⟩
        · refine ⟨?_, fun hlt ↦ ?_⟩
          · refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
            by_cases htu : t - 1 < u.1
            · have hc0 : c_i i u = 0 := ((hq_rec i).choose_spec.1 u hu).2 htu
              rw [hc0, zero_mul]
              exact isHomogeneous_zero _ _ _
            · have hdeg_eq : t - 1 - u.1 + 1 = t - u.1 := by omega
              rw [← hdeg_eq]
              exact ((hq_rec i).choose_spec.1 u hu).1.mul (isHomogeneous_X K i)
          · refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hc0 : c_i i u = 0 := ((hq_rec i).choose_spec.1 u hu).2 (by omega)
            rw [hc0, zero_mul]
        · rw [hgeq, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hhI, zero_add, map_sum]
          have hterm : ∀ i : Fin (n + 1),
              Ideal.Quotient.mk I (q i * natLinearForm (K := K) (cNoeth i)) =
                ∑ u ∈ gens, ψ (c_i i u * X i) * Ideal.Quotient.mk I u.2 := by
            intro i
            rw [map_mul, (hq_rec i).choose_spec.2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [map_mul]
            have hXi : ψ (X i) = Ideal.Quotient.mk I (natLinearForm (K := K) (cNoeth i)) := by
              change Ideal.Quotient.mk I (linearProjAlgHom (K := K) cNoeth (X i)) = _
              rw [linearProjAlgHom_X]
            rw [hXi]; ring
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_mul, ← map_sum]
  have hbase_free : ∀ x : Fin M → K, x ≠ 0 → (∀ g ∈ I, MvPolynomial.eval x g = 0) →
      ∃ r : Fin (n + 1), MvPolynomial.eval x (natLinearForm (K := K) (cNoeth r)) ≠ 0 := by
    intro x hx hxI
    by_contra hall
    push Not at hall
    obtain ⟨j, hj⟩ : ∃ j : Fin M, x j ≠ 0 := Function.ne_iff.mp hx
    have hpow_mem : (X j : MvPolynomial (Fin M) K) ^ t₀ ∈
        I ⊔ Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (cNoeth i)) :=
      homogeneous_mem_of_hilbertFunction_eq_zero (ht₀_zero t₀ le_rfl) (isHomogeneous_X_pow j t₀)
    have heval0 : MvPolynomial.eval x ((X j : MvPolynomial (Fin M) K) ^ t₀) = 0 := by
      have hle : I ⊔ Ideal.span (Set.range fun i : Fin (n + 1) ↦ natLinearForm (K := K) (cNoeth i))
          ≤ RingHom.ker (MvPolynomial.eval x) := by
        refine sup_le hxI (Ideal.span_le.mpr ?_)
        rintro _ ⟨r, rfl⟩
        exact hall r
      exact hle hpow_mem
    simp [hj] at heval0
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    let K_ker : Ideal P₀ := I.comap (linearProjAlgHom (K := K) cNoeth).toRingHom
    have hK_hom : K_ker.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) :=
      isHomogeneous_comap_linearProjAlgHom hIHom cNoeth
    have hp_ker : p ∈ K_ker := by
      change linearProjAlgHom (K := K) cNoeth p ∈ I
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hp
    have hex_d : ∃ d : ℕ, homogeneousComponent d p ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hp0
      rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin (n + 1)) K) p]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hcoe : (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) K) p d : P₀) =
          homogeneousComponent d p := by
        rw [← DirectSum.Decomposition.decompose'_eq]
        exact MvPolynomial.decomposition.decompose'_apply p d
      rw [hcoe, hall d]
    rcases hex_d with ⟨dp, hdp_ne⟩
    let p₀ : P₀ := homogeneousComponent dp p
    have hp₀_hom : p₀.IsHomogeneous dp := homogeneousComponent_isHomogeneous dp p
    have hp₀_ker : p₀ ∈ K_ker := homogeneousComponent_mem_ideal hK_hom hp_ker dp
    have hdp_pos : 1 ≤ dp := by
      by_contra hlt
      have h0 : dp = 0 := by omega
      subst h0
      have hc0 : p₀ = C (p.coeff 0) := homogeneousComponent_zero p
      have hc0_ne : p.coeff 0 ≠ 0 := fun h ↦ hdp_ne (by simp [p₀, hc0, h])
      have h1 : (1 : MvPolynomial (Fin M) K) ∈ I := by
        have hmem : C (p.coeff 0) ∈ I := by
          have : linearProjAlgHom (K := K) cNoeth p₀ ∈ I := hp₀_ker
          simpa [hc0, linearProjAlgHom_def] using this
        have hunit := I.mul_mem_left (C (p.coeff 0)⁻¹) hmem
        simpa [← map_mul, inv_mul_cancel₀ hc0_ne] using hunit
      exact hIPrime.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    have hhilb_le : ∀ t : ℕ, hilbertFunction I t ≤
        ∑ u ∈ gens, if u.1 ≤ t then hilbertFunction (Ideal.span {p₀}) (t - u.1) else 0 := by
      intro t
      let gens_t := gens.filter fun u ↦ u.1 ≤ t
      let termMap (u : gens_t) :
          homogeneousSubmodule (Fin (n + 1)) K (t - u.1.1) →ₗ[K]
            LinearMap.range (gradedQuotientToQuotient I t) :=
        { toFun := fun q ↦
            ⟨ψ q.1 * Ideal.Quotient.mk I u.1.2, by
              have hhom : (linearProjAlgHom (K := K) cNoeth q.1 * u.1.2).IsHomogeneous t := by
                have h1 := isHomogeneous_linearProjAlgHom cNoeth
                  ((mem_homogeneousSubmodule _ _).mp q.2)
                have h2 := hgens_hom u.1 (Finset.mem_filter.mp u.2).1
                have hle : u.1.1 ≤ t := (Finset.mem_filter.mp u.2).2
                have := h1.mul h2
                rwa [Nat.sub_add_cancel hle] at this
              simpa [ψ, map_mul] using mem_range_gradedQuotientToQuotient (I := I) hhom⟩
          map_add' := fun a b ↦ Subtype.ext (by simp [map_add, add_mul])
          map_smul' := fun r a ↦ Subtype.ext (by simp [map_smul]) }
      let liftTerm (u : gens_t) :
          GradedQuotient (Ideal.span {p₀}) (t - u.1.1) →ₗ[K]
            LinearMap.range (gradedQuotientToQuotient I t) :=
        (idealHomogeneousSubmodule (Ideal.span {p₀}) (t - u.1.1)).liftQ (termMap u) fun q hq ↦ by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          rw [mem_idealHomogeneousSubmodule_iff, Ideal.mem_span_singleton] at hq
          rcases hq with ⟨w, hw⟩
          change ψ q.1 * Ideal.Quotient.mk I u.1.2 = 0
          rw [hw, map_mul]
          have hp0_zero : ψ p₀ = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hp₀_ker
          simp [hp0_zero]
      let F : (∀ u : gens_t, GradedQuotient (Ideal.span {p₀}) (t - u.1.1)) →ₗ[K]
          LinearMap.range (gradedQuotientToQuotient I t) :=
        { toFun := fun x ↦ ∑ u : gens_t, liftTerm u (x u)
          map_add' := fun a b ↦ by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun r a ↦ by simp [map_smul, Finset.smul_sum] }
      have hF_surj : Function.Surjective F := by
        rintro ⟨y, ⟨z, rfl⟩⟩
        obtain ⟨⟨g, hg⟩, rfl⟩ := mkGradedQuotient_surjective I t z
        obtain ⟨coeff, hcoeff_hom, hgeq⟩ := hgraded_gen t g ((mem_homogeneousSubmodule t g).mp hg)
        refine ⟨fun u ↦ mkGradedQuotient (Ideal.span {p₀}) (t - u.1.1)
          ⟨coeff u.1, (mem_homogeneousSubmodule _ _).mpr
            (hcoeff_hom u.1 (Finset.mem_filter.mp u.2).1).1⟩, ?_⟩
        apply Subtype.ext
        have hlhs : (F fun u ↦ mkGradedQuotient (Ideal.span {p₀}) (t - u.1.1)
            ⟨coeff u.1, (mem_homogeneousSubmodule _ _).mpr
              (hcoeff_hom u.1 (Finset.mem_filter.mp u.2).1).1⟩).1 =
            ∑ u : gens_t, ψ (coeff u.1) * Ideal.Quotient.mk I u.1.2 := by
          change (∑ u : gens_t, liftTerm u _).1 = _
          rw [Submodule.coe_sum]
          rfl
        rw [hlhs]
        dsimp only
        rw [gradedQuotientToQuotient_mk, hgeq]
        rw [Finset.sum_coe_sort gens_t (fun u ↦ ψ (coeff u) * Ideal.Quotient.mk I u.2)]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
        have hlt : t < u.1 := by
          have : ¬ u.1 ≤ t := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hu, hle⟩)
          omega
        rw [(hcoeff_hom u hu).2 hlt, map_zero, zero_mul]
      have hdim_le := LinearMap.finrank_le_finrank_of_surjective hF_surj
      rw [finrank_range_gradedQuotientToQuotient, Module.finrank_pi_fintype] at hdim_le
      refine hdim_le.trans ?_
      rw [Finset.sum_coe_sort gens_t (fun u ↦ Module.finrank K
        (GradedQuotient (Ideal.span {p₀}) (t - u.1))), Finset.sum_filter]
      exact le_of_eq (Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp [hilbertFunction_def])
    have hsum0 : Tendsto (fun t : ℕ ↦
        ((∑ u ∈ gens, if u.1 ≤ t then hilbertFunction (Ideal.span {p₀}) (t - u.1) else 0 : ℕ) : ℝ)
          * (n.factorial : ℝ) / (t : ℝ) ^ n) atTop (𝓝 0) := by
      have ht := tendsto_finsetSum gens fun u _ ↦
        hilbertFunction_span_singleton_tendsto_zero (b := u.1) hp₀_hom hdp_ne hdp_pos
      simp only [Finset.sum_const_zero] at ht
      refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    have hdeg_le0 : (deg : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hIDimDeg.tendsto hsum0 (Eventually.of_forall fun t ↦
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hhilb_le t)) (by positivity))
          (by positivity))
    have hdeg_pos : (0 : ℝ) < (deg : ℝ) := Nat.cast_pos.mpr hIDimDeg.one_le_deg
    linarith
  exact ⟨gens, hgens_hom, hgraded_gen, hψ_inj, hbase_free⟩

end NoetherGenAndInj

end MvPolynomial
