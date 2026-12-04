module

public import PaperLib.Probability.OperatorFreeProbability.Basic
public import PaperLib.Probability.OperatorFreeProbability.Semicircular
public import TauCeti.Probability.FreeProbability.FreeProduct.Basic

import PaperLib.Probability.OperatorFreeProbability.MixedMoments
import PaperLib.Probability.OperatorFreeProbability.NoncrossingPairings
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Real.Sqrt

/-!
# Voiculescu's Operator-Valued Free Central Limit Theorem

Normalized partial sums `freeCLTNormalizedSum` and Voiculescu's operator-valued free central limit
theorem (`tendsto_opValMoment_freeCLT`, `tendsto_opValMoment_freeCLT_of_isOpValSemicircular`,
`tendstoOpValMoments_freeCLT_of_isOpValSemicircular`, `tendsto_opValMoment_freeCLT_of_norm_bdd`)
under standard Lean axioms, together with the scalar free-independence bridge
`isFreelyIndependentElementsOver_ofId_iff` and a concrete free Rademacher witness
(`freeBernoulliExpectation`, `freeBernoulliSeq`, `tendsto_opValMoment_freeCLT_freeBernoulliSeq`).

## Main declarations

* `ProbabilityTheory.freeCLTNormalizedSum`, `ProbabilityTheory.freeCLTNormalizedSum_def`,
  `ProbabilityTheory.freeCLTNormalizedSum_apply`, `ProbabilityTheory.freeCLTNormalizedSum_zero`,
  `ProbabilityTheory.tendsto_opValMoment_freeCLT_zero`,
  `ProbabilityTheory.tendsto_opValMoment_freeCLT_of_even`.
* `ProbabilityTheory.tendsto_opValMoment_freeCLT`,
  `ProbabilityTheory.tendsto_opValMoment_freeCLT_of_isOpValSemicircular`,
  `ProbabilityTheory.tendstoOpValMoments_freeCLT_of_isOpValSemicircular`,
  `ProbabilityTheory.tendsto_opValMoment_freeCLT_of_norm_bdd`.
* `ProbabilityTheory.isFreelyIndependentElementsOver_ofId_iff`,
  `ProbabilityTheory.freeBernoulliExpectation`, `ProbabilityTheory.freeBernoulliSeq`,
  `ProbabilityTheory.tendsto_opValMoment_freeCLT_freeBernoulliSeq`.
-/

public section

open scoped Topology
open Filter Finset TauCeti

namespace ProbabilityTheory

/-! ### Normalized partial sums and zeroth-moment convergence -/

section NormalizedSum

/-- Normalized partial sum `((√m)⁻¹ : ℂ) • ∑ k ∈ range m, a k` for the operator-valued free
central limit theorem. -/
noncomputable def freeCLTNormalizedSum {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (a : ℕ → A) (m : ℕ) : A :=
  ((Real.sqrt m : ℝ)⁻¹ : ℂ) • ∑ k ∈ Finset.range m, a k

/-- Unapplied definitional unfolding of `ProbabilityTheory.freeCLTNormalizedSum`. -/
theorem freeCLTNormalizedSum_def {A : Type*} [AddCommMonoid A] [Module ℂ A] (a : ℕ → A) :
    freeCLTNormalizedSum a =
      fun m : ℕ ↦ ((Real.sqrt m : ℝ)⁻¹ : ℂ) • ∑ k ∈ Finset.range m, a k := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.freeCLTNormalizedSum`. -/
@[simp, grind =]
theorem freeCLTNormalizedSum_apply {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (a : ℕ → A) (m : ℕ) :
    freeCLTNormalizedSum a m = ((Real.sqrt m : ℝ)⁻¹ : ℂ) • ∑ k ∈ Finset.range m, a k := by rfl

/-- At `m = 0`, `ProbabilityTheory.freeCLTNormalizedSum` evaluates to `0`. -/
theorem freeCLTNormalizedSum_zero {A : Type*} [AddCommMonoid A] [Module ℂ A] (a : ℕ → A) :
    freeCLTNormalizedSum a 0 = 0 := by simp

/-- Zeroth (`n = 0`) moment convergence for `freeCLTNormalizedSum` of centered variables. -/
theorem tendsto_opValMoment_freeCLT_zero {A B : Type*} [Semiring A] [Algebra ℂ A]
    [Semiring B] [Algebra ℂ B] [TopologicalSpace B]
    (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) {a : ℕ → A}
    (hmean : ∀ m : ℕ, E (a m) = 0) (η : B →ₗ[ℂ] B) (b : Fin 0 → B) :
    Tendsto (fun m : ℕ ↦ opValMoment ι E (freeCLTNormalizedSum a m) 0 b)
      atTop (𝓝 (opValSemicircularMoment η 0 b)) := by
  simp only [opValMoment_zero, freeCLTNormalizedSum_apply, map_smul, map_sum, hmean,
    Finset.sum_const_zero, smul_zero, opValSemicircularMoment_zero]
  exact tendsto_const_nhds

end NormalizedSum

/-! ### Support-size bounds and odd-order free CLT vanishing -/

section FreeCentralLimitTheorem

section SupportCounting

private def HasNoSingleton {N : ℕ} {α : Type*} (f : Fin N → α) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N, j ≠ i ∧ f j = f i

private lemma two_le_card_fiber {N : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin N → α} (hf : HasNoSingleton f) {y : α} (hy : y ∈ Finset.univ.image f) :
    2 ≤ #(Finset.univ.filter fun i : Fin N ↦ f i = y) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨j, hji, hfj⟩ := hf i
  exact Finset.one_lt_card_iff.mpr
    ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩, hji.symm⟩

private lemma two_mul_card_image_le {N : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin N → α} (hf : HasNoSingleton f) : 2 * #(Finset.univ.image f) ≤ N := by
  calc 2 * #(Finset.univ.image f) = ∑ _ ∈ Finset.univ.image f, 2 := by simp [mul_comm]
    _ ≤ ∑ y ∈ Finset.univ.image f, #(Finset.univ.filter fun i : Fin N ↦ f i = y) :=
      Finset.sum_le_sum fun _ hy ↦ two_le_card_fiber hf hy
    _ = N := by
      rw [← Finset.card_eq_sum_card_fiberwise fun i _ ↦
        Finset.mem_image_of_mem f (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma card_filter_card_image_le (n m r : ℕ) (hm : 0 < m) :
    #(Finset.univ.filter fun f : Fin (n + 1) → Fin m ↦ #(Finset.univ.image f) ≤ r) ≤
      r ^ (n + 1) * m ^ r := by
  rcases r with _ | r'
  · suffices h : (Finset.univ.filter fun f : Fin (n + 1) → Fin m ↦ #(Finset.univ.image f) ≤ 0) =
        ∅ by rw [h]; simp
    ext f; simp [Finset.univ_nonempty.ne_empty]
  · let Φ : (Fin (r' + 1) → Fin m) × (Fin (n + 1) → Fin (r' + 1)) → (Fin (n + 1) → Fin m) :=
      fun p ↦ p.1 ∘ p.2
    have hsurj : Set.SurjOn Φ
        ↑(Finset.univ : Finset ((Fin (r' + 1) → Fin m) × (Fin (n + 1) → Fin (r' + 1))))
        ↑(Finset.univ.filter fun f : Fin (n + 1) → Fin m ↦ #(Finset.univ.image f) ≤ r' + 1) := by
      intro f hf; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      let e := (Finset.univ.image f).equivFin
      refine ⟨(fun l ↦
        if hl : l.1 < #(Finset.univ.image f) then (e.symm ⟨l.1, hl⟩).1 else ⟨0, hm⟩,
        fun i ↦ ⟨(e ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).1,
          lt_of_lt_of_le (e _).2 hf⟩), Finset.mem_coe.mpr (Finset.mem_univ _), funext fun i ↦ ?_⟩
      dsimp only [Φ, Function.comp_apply]; split_ifs with hl
      · exact congrArg Subtype.val (e.symm_apply_apply ⟨f i, _⟩)
      · exact absurd (e ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩).2 hl
    calc _ ≤ #(Finset.univ : Finset ((Fin (r' + 1) → Fin m) × (Fin (n + 1) → Fin (r' + 1)))) :=
          Finset.card_le_card_of_surjOn Φ hsurj
      _ = (r' + 1) ^ (n + 1) * m ^ (r' + 1) := by
          simp [Fintype.card_prod, Fintype.card_fin, mul_comm]

private lemma tendsto_inv_sqrt_pow_smul_sum_of_card_le {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B] (n r : ℕ) (hlt : 2 * r < n + 1)
    (P : ∀ m : ℕ, (Fin (n + 1) → Fin m) → Prop) [∀ m, DecidablePred (P m)]
    (hP : ∀ m (f : Fin (n + 1) → Fin m), P m f → #(Finset.univ.image f) ≤ r)
    (F : ∀ m : ℕ, (Fin (n + 1) → Fin m) → B) {K : ℝ} (hK0 : 0 ≤ K) (hF : ∀ m f, ‖F m f‖ ≤ K) :
    Tendsto (fun m : ℕ ↦
        (((Real.sqrt m : ℝ)⁻¹ : ℂ) ^ (n + 1)) • ∑ f ∈ Finset.univ.filter (P m), F m f)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ (Real.sqrt m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ ↦
      (Real.sqrt m)⁻¹ ^ (n + 1 - 2 * r) * ((r ^ (n + 1) : ℝ) * K)) atTop (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using
      (hinv.pow (n + 1 - 2 * r)).mul_const ((r ^ (n + 1) : ℝ) * K)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : (#(Finset.univ.filter (P m)) : ℝ) ≤ (r ^ (n + 1) : ℝ) * (m : ℝ) ^ r := by
    have hsub : #(Finset.univ.filter (P m)) ≤
        #(Finset.univ.filter fun f : Fin (n + 1) → Fin m ↦ #(Finset.univ.image f) ≤ r) :=
      Finset.card_le_card fun f hf ↦ by
        rw [Finset.mem_filter] at hf ⊢; exact ⟨Finset.mem_univ _, hP m f hf.2⟩
    exact_mod_cast hsub.trans (card_filter_card_image_le n m r hm)
  rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc (Real.sqrt m)⁻¹ ^ (n + 1) * ‖∑ f ∈ Finset.univ.filter (P m), F m f‖
      ≤ (Real.sqrt m)⁻¹ ^ (n + 1) * (#(Finset.univ.filter (P m)) * K) := by
        gcongr; exact (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun f _ ↦ hF m f).trans_eq (by simp [nsmul_eq_mul]))
    _ ≤ (Real.sqrt m)⁻¹ ^ (n + 1) * (((r ^ (n + 1) : ℝ) * (m : ℝ) ^ r) * K) := by gcongr
    _ = ((Real.sqrt m)⁻¹ ^ (n + 1) * (m : ℝ) ^ r) * ((r ^ (n + 1) : ℝ) * K) := by ring
    _ = (Real.sqrt m)⁻¹ ^ (n + 1 - 2 * r) * ((r ^ (n + 1) : ℝ) * K) := by
        rw [Real.inv_sqrt_pow_mul_pow hm' hlt.le]

end SupportCounting

/-- **Even-indexed (odd-order) free CLT vanishing**: for centered freely independent variables with
uniformly bounded operator-valued moments, every odd-order moment (`Even n`) of
`freeCLTNormalizedSum a m` converges to `0` without requiring covariance convergence. -/
theorem tendsto_opValMoment_freeCLT_of_even
    {A B : Type*} [Ring A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
    {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E] {a : ℕ → A}
    (hfree : IsFreelyIndependentElementsOver ι E a) (hmean : ∀ m : ℕ, E (a m) = 0)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : ℕ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖)
    {n : ℕ} (hn : Even n) (b : Fin n → B) :
    Tendsto (fun m : ℕ ↦ opValMoment ι E (freeCLTNormalizedSum a m) n b) atTop (𝓝 0) := by
  classical
  obtain ⟨M, hM0, hM⟩ := hfree.exists_norm_opValMixedMoment_le hbound n
  obtain ⟨k, rfl⟩ := hn
  refine (tendsto_inv_sqrt_pow_smul_sum_of_card_le (k + k) k (by omega)
    (fun m f ↦ HasNoSingleton f) (fun m f hf ↦ ?_)
    (fun m f ↦ opValMixedMoment ι E a (fun i ↦ (f i).1) b)
    (mul_nonneg hM0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    (fun m f ↦ hM _ b)).congr fun m ↦ ?_
  · have h2 := two_mul_card_image_le hf; omega
  · rw [freeCLTNormalizedSum_apply, opValMoment_smul, opValMoment_sum_range]; congr 1
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_
    rw [Finset.mem_filter, not_and_or] at hf
    rcases hf with hf | hf
    · exact absurd (Finset.mem_univ f) hf
    · simp only [HasNoSingleton, not_forall, not_exists, not_and] at hf; obtain ⟨i₀, hi₀⟩ := hf
      exact hfree.opValMixedMoment_eq_zero_of_unique b (hmean (f i₀).1) fun j hj hval ↦
        hi₀ j hj (Fin.ext hval)

/-! ### Flanked alternating-word pair collapse and matching asymptotics -/

section FlankedWordAsymptotics

private def flankedWord {B κ : Type*} {N : ℕ} (f : Fin N → κ) (d : Fin (N + 1) → B) :
    List (B × κ) :=
  List.ofFn fun t : Fin N ↦ (d t.castSucc, f t)

private lemma apply_opValFlankedProd_eq_zero_of_no_adj {A B κ : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E]
    {a : κ → A} (hfree : IsFreelyIndependentElementsOver ι E a) {N : ℕ} (hN : 0 < N)
    {f : Fin N → κ} (hmean : ∀ i, E (a (f i)) = 0)
    (hchain : ∀ p : ℕ, (hp : p + 1 < N) → f ⟨p, by omega⟩ ≠ f ⟨p + 1, hp⟩)
    (d : Fin (N + 1) → B) :
    E (opValFlankedProd ι a (flankedWord f d) (d (Fin.last N))) = 0 := by
  rw [opValFlankedProd_def, IsBimoduleExpectation.map_mul_right]
  let w : List (κ × A) := List.ofFn fun t : Fin N ↦ (f t, ι (d t.castSucc) * a (f t))
  have hw : (w.map Prod.snd).prod = ((flankedWord f d).map fun p ↦ ι p.1 * a p.2).prod := by
    simp [w, flankedWord, List.map_ofFn, Function.comp_def]
  have hzero : E (w.map Prod.snd).prod = 0 := by
    refine isFreelyIndependentOver_iff.mp (isFreelyIndependentElementsOver_iff.mp hfree) w
      (by simp [w, hN.ne']) ?_ ?_ ?_
    · rw [List.isChain_iff_getElem]; intro i hi
      simp only [w, List.length_map, List.length_ofFn] at hi
      simp only [w, List.getElem_map, List.getElem_ofFn]; exact hchain i hi
    · intro z hz; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨d t.castSucc, rfl⟩))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    · intro z hz; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz
      dsimp only; rw [IsBimoduleExpectation.map_mul_left, hmean t, mul_zero]
  rw [← hw, hzero, zero_mul]

private lemma apply_opValFlankedProd_collapse_adj {A B κ : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E]
    {a : κ → A} (hfree : IsFreelyIndependentElementsOver ι E a) {r : ℕ}
    (f : Fin (2 * r + 2) → κ) (p : Fin (2 * r + 1)) {s : κ}
    (hp0 : f ⟨p.1, by omega⟩ = s) (hp1 : f ⟨p.1 + 1, by omega⟩ = s)
    (hother : ∀ j : Fin (2 * r + 2), j.1 ≠ p.1 → j.1 ≠ p.1 + 1 → f j ≠ s)
    (d : Fin (2 * r + 3) → B) :
    let d' := collapseFlankAt d p (E (a s * ι (d ⟨p.1 + 1, by omega⟩) * a s))
    E (opValFlankedProd ι a (flankedWord f d) (d (Fin.last (2 * r + 2)))) =
      E (opValFlankedProd ι a (flankedWord (fun i ↦ f (insertPairGap p.1 i)) d')
        (d' (Fin.last (2 * r)))) := by
  intro d'
  let L : List (κ × A) := List.ofFn fun t : Fin (2 * r + 2) ↦ (f t, ι (d t.castSucc) * a (f t))
  have hL_len : L.length = 2 * r + 2 := List.length_ofFn
  have hsplit : L = L.take p.1 ++ L[p.1]'(by omega) :: L[p.1 + 1]'(by omega) :: L.drop (p.1 + 2) :=
    by
      rw [show p.1 + 2 = (p.1 + 1) + 1 from rfl,
        ← List.drop_eq_getElem_cons (by omega : p.1 + 1 < L.length),
        ← List.drop_eq_getElem_cons (by omega : p.1 < L.length), List.take_append_drop]
  let X : A := a s * ι (d ⟨p.1 + 1, by omega⟩) * a s
  have hpair : L[p.1].2 * L[p.1 + 1].2 = ι (d ⟨p.1, by omega⟩) * X := by
    simp only [L, List.getElem_ofFn, Fin.castSucc_mk, hp0, hp1, X, mul_assoc]
  let u := L.take p.1; let v := L.drop (p.1 + 2)
  have hlhs : opValFlankedProd ι a (flankedWord f d) (d (Fin.last (2 * r + 2))) =
      ((u ++ (s, ι (d ⟨p.1, by omega⟩) * (X - ι (E X))) :: v).map Prod.snd).prod *
        ι (d (Fin.last (2 * r + 2))) +
      ((u.map Prod.snd).prod * ι (d ⟨p.1, by omega⟩ * E X) *
        ((v.map Prod.snd).prod * ι (d (Fin.last (2 * r + 2))))) := by
    have h1 : ((flankedWord f d).map fun q ↦ ι q.1 * a q.2) = L.map Prod.snd := by
      simp [flankedWord, L, List.map_ofFn, Function.comp_def]
    have hpair' (Y : A) : L[p.1].2 * (L[p.1 + 1].2 * Y) =
        ι (d ⟨p.1, by omega⟩) * ((X - ι (E X)) + ι (E X)) * Y := by
      rw [← mul_assoc, hpair, sub_add_cancel]
    rw [opValFlankedProd_def, h1, hsplit]
    simp only [u, v, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      hpair', map_mul]
    noncomm_ring
  have hcen_zero :
      E (((u ++ (s, ι (d ⟨p.1, by omega⟩) * (X - ι (E X))) :: v).map Prod.snd).prod *
        ι (d (Fin.last (2 * r + 2)))) = 0 := by
    rw [IsBimoduleExpectation.map_mul_right]
    have h0 : E ((u ++ (s, ι (d ⟨p.1, by omega⟩) * (X - ι (E X))) :: v).map Prod.snd).prod = 0 :=
      by
        refine IsFreelyIndependentOver.apply_append_cons_eq_zero
          (isFreelyIndependentElementsOver_iff.mp hfree)
          (fun _ ↦ Set.Subset.trans (Set.subset_insert _ _) Algebra.subset_adjoin)
          u s (ι (d ⟨p.1, by omega⟩) * (X - ι (E X))) v ?_ ?_ ?_ ?_
        · simp only [List.mem_append, List.mem_cons]; rintro z (hz | rfl | hz)
          · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (List.take_subset _ _ hz)
            exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
              (Algebra.subset_adjoin (Set.mem_insert _ _))
          · have hX : X ∈ Algebra.adjoin ℂ (insert (a s) (Set.range ι)) :=
              mul_mem (mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
                (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩)))
                (Algebra.subset_adjoin (Set.mem_insert _ _))
            exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
              (sub_mem hX (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩)))
          · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (List.drop_subset _ _ hz)
            exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
              (Algebra.subset_adjoin (Set.mem_insert _ _))
        · rw [IsBimoduleExpectation.map_mul_left, IsBimoduleExpectation.map_sub_inclusion, mul_zero]
        · intro z hz; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hz
          have hq_lt : q < p.1 := by simp only [u, List.length_take] at hq; omega
          rw [List.getElem_take, List.getElem_ofFn]
          exact hother ⟨q, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · intro z hz; obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hz
          have hq_lt : p.1 + 2 + q < 2 * r + 2 := by
            have hd : v.length = 2 * r + 2 - (p.1 + 2) := by simp [v, hL_len]
            omega
          rw [List.getElem_drop, List.getElem_ofFn]
          exact hother ⟨p.1 + 2 + q, hq_lt⟩ (by dsimp; omega) (by dsimp; omega)
    rw [h0, zero_mul]
  rw [hlhs, map_add, hcen_zero, zero_add]; congr 1
  let f' : Fin (2 * r) → κ := fun i ↦ f (insertPairGap p.1 i)
  let L' : List A := List.ofFn fun i : Fin (2 * r) ↦ ι (d' i.castSucc) * a (f' i)
  have hrhs_eq : opValFlankedProd ι a (flankedWord f' d') (d' (Fin.last (2 * r))) =
      L'.prod * ι (d' (Fin.last (2 * r))) := by
    rw [opValFlankedProd_def]
    simp [flankedWord, L', List.map_ofFn, Function.comp_def]
  rw [hrhs_eq]
  have hu_eq : u.map Prod.snd = L'.take p.1 := by
    refine List.ext_getElem (by simp [u, L', hL_len]; omega) fun q hq1 _ ↦ ?_
    have hq_lt : q < p.1 := by simp [u, hL_len] at hq1; omega
    have hq_2r : q < 2 * r := lt_of_lt_of_le hq_lt (Nat.lt_succ_iff.mp p.isLt)
    simp only [u, L, L', List.getElem_map, List.getElem_take, List.getElem_ofFn, d', f',
      Fin.castSucc_mk]
    have hg : insertPairGap p.1 ⟨q, hq_2r⟩ = ⟨q, by omega⟩ := Fin.ext <| by
      rw [insertPairGap_val, ite_eq_left hq_lt]
    rw [collapseFlankAt_apply_lt _ _ _ hq_lt, hg]
  by_cases hp_last : p.1 = 2 * r
  · have hv_nil : v = [] := by simp [v, hp_last, hL_len]
    have htake : L'.take p.1 = L' := List.take_of_length_le (by simp [L', hp_last])
    have hd'_last : d' (Fin.last (2 * r)) =
        d ⟨p.1, by omega⟩ * E X * d (Fin.last (2 * r + 2)) := by
      have hlast_p : Fin.last (2 * r) = p := Fin.ext hp_last.symm
      have hlast_eq : (⟨p.1 + 2, by omega⟩ : Fin (2 * r + 3)) = Fin.last (2 * r + 2) :=
        Fin.ext (by dsimp; omega)
      dsimp only [d']
      rw [hlast_p, collapseFlankAt_apply_eq, hlast_eq]
    rw [hv_nil, hu_eq, htake, hd'_last]; simp [map_mul, mul_assoc]
  · have hp_lt : p.1 < 2 * r := by omega
    have hv_eq : v.map Prod.snd =
        (ι (d ⟨p.1 + 2, by omega⟩) * a (f ⟨p.1 + 2, by omega⟩)) :: L'.drop (p.1 + 1) := by
      refine List.ext_getElem (by simp [v, L', hL_len]; omega) fun q hq1 _ ↦ ?_
      rw [List.getElem_map, List.getElem_drop, List.getElem_ofFn]
      rcases q with _ | q'
      · simp [Fin.castSucc_mk]
      · simp only [List.getElem_cons_succ, List.getElem_drop, L', List.getElem_ofFn, d', f',
          Fin.castSucc_mk]
        have hq1' : p.1 + 2 + (q' + 1) < 2 * r + 2 := by
          have hv_len : (v.map Prod.snd).length = 2 * r + 2 - (p.1 + 2) := by
            simp [v, hL_len]
          omega
        have hq_2r : p.1 + 1 + q' < 2 * r := by omega
        have hgt : p.1 < (⟨p.1 + 1 + q', by omega⟩ : Fin (2 * r + 1)).1 := by dsimp; omega
        have hg : insertPairGap p.1 ⟨p.1 + 1 + q', hq_2r⟩ =
            ⟨p.1 + 1 + q' + 2, by omega⟩ := Fin.ext <| by
          rw [insertPairGap_val, ite_eq_right (by omega)]
        rw [collapseFlankAt_apply_gt _ _ _ hgt, hg]
        have hd_eq : (⟨p.1 + 2 + (q' + 1), by omega⟩ : Fin (2 * r + 3)) =
            ⟨p.1 + 1 + q' + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hf_eq : (⟨p.1 + 2 + (q' + 1), by omega⟩ : Fin (2 * r + 2)) =
            ⟨p.1 + 1 + q' + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hd_eq, hf_eq]
    have hd'_last : d' (Fin.last (2 * r)) = d (Fin.last (2 * r + 2)) := by
      dsimp only [d']
      rw [collapseFlankAt_apply_gt _ _ _ (by rw [Fin.val_last]; exact hp_lt)]
      rfl
    have hL'_split : L' = L'.take p.1 ++
        L'[p.1]'(by rw [List.length_ofFn]; exact hp_lt) :: L'.drop (p.1 + 1) := by
      rw [← List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact hp_lt),
        List.take_append_drop]
    have hL'_p : L'[p.1]'(by rw [List.length_ofFn]; exact hp_lt) =
        ι (d ⟨p.1, by omega⟩ * E X * d ⟨p.1 + 2, by omega⟩) * a (f ⟨p.1 + 2, by omega⟩) := by
      simp only [L', X, List.getElem_ofFn, d', f', Fin.castSucc_mk]
      have hp_fin : (⟨p.1, by omega⟩ : Fin (2 * r + 1)) = p := Fin.ext rfl
      have hg : insertPairGap p.1 ⟨p.1, hp_lt⟩ = ⟨p.1 + 2, by omega⟩ := Fin.ext <| by
        rw [insertPairGap_val, ite_eq_right (by dsimp; exact lt_irrefl _)]
      rw [hp_fin, collapseFlankAt_apply_eq, hg]
    rw [hu_eq, hv_eq, hd'_last]; conv_rhs => rw [hL'_split]
    simp only [List.prod_append, List.prod_cons, hL'_p, map_mul, mul_assoc]

private lemma exists_mul_collapseFlankAt {A B κ : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (ι : B →ₐ[ℂ] A) (a : κ → A) {r : ℕ}
    (f : Fin (2 * r) → κ) (d : Fin (2 * r + 3) → B) (p : Fin (2 * r + 1)) :
    ∃ A_L A_R : A, ∀ x : B,
      opValFlankedProd ι a (flankedWord f (collapseFlankAt d p x))
        (collapseFlankAt d p x (Fin.last (2 * r))) = A_L * ι x * A_R := by
  let L (x : B) : List A :=
    List.ofFn fun t : Fin (2 * r) ↦ ι (collapseFlankAt d p x t.castSucc) * a (f t)
  have hev (x : B) : opValFlankedProd ι a (flankedWord f (collapseFlankAt d p x))
      (collapseFlankAt d p x (Fin.last (2 * r))) =
      (L x).prod * ι (collapseFlankAt d p x (Fin.last (2 * r))) := by
    rw [opValFlankedProd_def]
    simp [flankedWord, L, List.map_ofFn, Function.comp_def]
  by_cases hp : p.1 = 2 * r
  · refine ⟨(L 0).prod * ι (d ⟨p.1, by omega⟩), ι (d ⟨p.1 + 2, by omega⟩), fun x ↦ ?_⟩
    have hLx : L x = L 0 := List.ext_getElem (by simp [L]) fun q hq _ ↦ by
      have hq_lt : q < p.1 := by simp [L] at hq; omega
      simp only [L, List.getElem_ofFn, Fin.castSucc_mk]
      rw [collapseFlankAt_apply_lt _ _ _ hq_lt, collapseFlankAt_apply_lt _ _ _ hq_lt]
    have hlast : collapseFlankAt d p x (Fin.last (2 * r)) =
        d ⟨p.1, by omega⟩ * x * d ⟨p.1 + 2, by omega⟩ := by
      have hlast_p : Fin.last (2 * r) = p := Fin.ext hp.symm
      rw [hlast_p, collapseFlankAt_apply_eq]
    rw [hev, hLx, hlast, map_mul, map_mul]; noncomm_ring
  · have hp_lt : p.1 < 2 * r := by omega
    refine ⟨((L 0).take p.1).prod * ι (d ⟨p.1, by omega⟩),
      ι (d ⟨p.1 + 2, by omega⟩) * a (f ⟨p.1, hp_lt⟩) * ((L 0).drop (p.1 + 1)).prod *
        ι (d ⟨2 * r + 2, by omega⟩), fun x ↦ ?_⟩
    have htake : (L x).take p.1 = (L 0).take p.1 :=
      List.ext_getElem (by simp [L]) fun q hq _ ↦ by
        have hq_lt : q < p.1 := by simp [L] at hq; omega
        simp only [L, List.getElem_take, List.getElem_ofFn, Fin.castSucc_mk]
        rw [collapseFlankAt_apply_lt _ _ _ hq_lt, collapseFlankAt_apply_lt _ _ _ hq_lt]
    have hdrop : (L x).drop (p.1 + 1) = (L 0).drop (p.1 + 1) :=
      List.ext_getElem (by simp [L]) fun q hq _ ↦ by
        have hq_2r : p.1 + 1 + q < 2 * r := by simp [L] at hq; omega
        have hgt : p.1 < (⟨p.1 + 1 + q, by omega⟩ : Fin (2 * r + 1)).1 := by dsimp; omega
        simp only [L, List.getElem_drop, List.getElem_ofFn, Fin.castSucc_mk]
        rw [collapseFlankAt_apply_gt _ _ _ hgt, collapseFlankAt_apply_gt _ _ _ hgt]
    have hlast : collapseFlankAt d p x (Fin.last (2 * r)) = d ⟨2 * r + 2, by omega⟩ := by
      rw [collapseFlankAt_apply_gt _ _ _ (by rw [Fin.val_last]; exact hp_lt)]
      rfl
    have hlenL : (L x).length = 2 * r := by simp [L]
    have hsplit : L x = (L x).take p.1 ++ (L x)[p.1]'(hlenL.symm ▸ hp_lt) :: (L x).drop (p.1 + 1) :=
      by rw [← List.drop_eq_getElem_cons (hlenL.symm ▸ hp_lt), List.take_append_drop]
    have hmid : (L x)[p.1]'(hlenL.symm ▸ hp_lt) =
        ι (d ⟨p.1, by omega⟩) * ι x * ι (d ⟨p.1 + 2, by omega⟩) * a (f ⟨p.1, hp_lt⟩) := by
      simp only [L, List.getElem_ofFn, Fin.castSucc_mk]
      have hp_fin : (⟨p.1, by omega⟩ : Fin (2 * r + 1)) = p := Fin.ext rfl
      rw [hp_fin, collapseFlankAt_apply_eq, map_mul, map_mul]
    rw [hev, hsplit, List.prod_append, List.prod_cons, htake, hdrop, hmid, hlast]; noncomm_ring

private lemma tendsto_perfectMatching_flanked {A B : Type*} [Ring A] [Algebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsBimoduleExpectation ι E] {a : ℕ → A} {η : B →L[ℂ] B}
    (hfree : IsFreelyIndependentElementsOver ι E a) (hmean : ∀ m : ℕ, E (a m) = 0)
    (hvar : ∀ b : B, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range n, E (a m * ι b * a m))
      atTop (𝓝 (η b)))
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : ℕ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖) :
    ∀ (r : ℕ) (σ : PerfectMatching (Fin (2 * r))) (d : ℕ → Fin (2 * r + 1) → B)
      (d₀ : Fin (2 * r + 1) → B),
      (∀ i, Tendsto (fun m ↦ d m i) atTop (𝓝 (d₀ i))) →
      Tendsto (fun m : ℕ ↦
          (((m : ℂ)⁻¹) ^ r) • ∑ g : Fin r ↪ Fin m,
            E (opValFlankedProd ι a
              (flankedWord (fun i ↦ (g (perfectMatchingPairProj σ i)).1) (d m))
              (d m (Fin.last (2 * r)))))
        atTop (𝓝 (evalFlankedPair η.toLinearMap r σ d₀))
  | 0, σ, d, d₀, hd => by
    have heq (m : ℕ) : (((m : ℂ)⁻¹) ^ 0) • ∑ g : Fin 0 ↪ Fin m,
        E (opValFlankedProd ι a
          (flankedWord (fun i ↦ (g (perfectMatchingPairProj σ i)).1) (d m))
          (d m (Fin.last 0))) = d m 0 := by
      have huniv : (Finset.univ : Finset (Fin 0 ↪ Fin m)) = {⟨Fin.elim0, fun i ↦ i.elim0⟩} := by
        ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Function.Embedding.ext fun i ↦ i.elim0
      rw [pow_zero, one_smul, huniv, Finset.sum_singleton, opValFlankedProd_def]
      simp [flankedWord]
    rw [evalFlankedPair_zero]; simp_rw [heq]; exact hd 0
  | r + 1, σ, d, d₀, hd => by
    classical
    by_cases hadj : (adjacentPairs σ).Nonempty
    · let p := (adjacentPairs σ).min' hadj
      have hp_mem : p ∈ adjacentPairs σ := Finset.min'_mem _ hadj
      let σ' := collapsePair σ p hp_mem
      rw [evalFlankedPair_succ, dite_eq_left hadj]
      dsimp only
      let ηSeq (m : ℕ) (x : B) : B :=
        ((m : ℝ)⁻¹ : ℂ) • ∑ s ∈ Finset.range m, E (a s * ι x * a s)
      obtain ⟨C₁_raw, hC₁_raw⟩ := hbound 1
      let C₁ : ℝ := max 0 C₁_raw
      have hC₁_nn : 0 ≤ C₁ := le_max_left 0 _
      have hC₁ (s : ℕ) (x : B) : ‖E (a s * ι x * a s)‖ ≤ C₁ * ‖x‖ := by
        have h1 := hC₁_raw s (fun _ ↦ x); rw [opValMoment_one, Fin.prod_univ_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (norm_nonneg x))
      have hηSeq : Tendsto (fun m ↦ ηSeq m (d m ⟨p.1 + 1, by omega⟩))
          atTop (𝓝 (η (d₀ ⟨p.1 + 1, by omega⟩))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hdiff : Tendsto (fun m ↦
            C₁ * ‖d m ⟨p.1 + 1, by omega⟩ - d₀ ⟨p.1 + 1, by omega⟩‖ +
              ‖ηSeq m (d₀ ⟨p.1 + 1, by omega⟩) - η (d₀ ⟨p.1 + 1, by omega⟩)‖) atTop (𝓝 0) := by
          have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp (hd ⟨p.1 + 1, by omega⟩)).const_mul
            C₁).add (tendsto_iff_norm_sub_tendsto_zero.mp (hvar (d₀ ⟨p.1 + 1, by omega⟩)))
          simpa only [mul_zero, add_zero] using h1
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdiff
        have hlin (u v : B) : ηSeq m (u - v) = ηSeq m u - ηSeq m v := by
          simp only [ηSeq, map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]
        have hsp : ηSeq m (d m ⟨p.1 + 1, by omega⟩) - η (d₀ ⟨p.1 + 1, by omega⟩) =
            ηSeq m (d m ⟨p.1 + 1, by omega⟩ - d₀ ⟨p.1 + 1, by omega⟩) +
              (ηSeq m (d₀ ⟨p.1 + 1, by omega⟩) - η (d₀ ⟨p.1 + 1, by omega⟩)) := by
          rw [hlin]; abel
        rw [hsp]; refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        set y := d m ⟨p.1 + 1, by omega⟩ - d₀ ⟨p.1 + 1, by omega⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [ηSeq, Finset.range_zero, Finset.sum_empty, smul_zero, norm_zero]
          exact mul_nonneg hC₁_nn (norm_nonneg y)
        · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          simp only [ηSeq]
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
          calc (m : ℝ)⁻¹ * ‖∑ s ∈ Finset.range m, E (a s * ι y * a s)‖
              ≤ (m : ℝ)⁻¹ * (m * (C₁ * ‖y‖)) := by
                gcongr; exact (norm_sum_le _ _).trans
                  ((Finset.sum_le_sum fun s _ ↦ hC₁ s y).trans_eq (by simp [nsmul_eq_mul]))
            _ = C₁ * ‖y‖ := inv_mul_cancel_left₀ hm_pos.ne' _
      let d' (m : ℕ) : Fin (2 * r + 1) → B :=
        collapseFlankAt (d m) p (ηSeq m (d m ⟨p.1 + 1, by omega⟩))
      have hd' (i : Fin (2 * r + 1)) :
          Tendsto (fun m ↦ d' m i) atTop
            (𝓝 (collapseFlankAt d₀ p (η (d₀ ⟨p.1 + 1, by omega⟩)) i)) := by
        dsimp only [d']
        rcases lt_trichotomy i.1 p.1 with hlt | heq | hgt
        · simp only [collapseFlankAt_apply_lt _ _ _ hlt]; exact hd _
        · have hip : i = p := Fin.ext heq; subst hip
          simp only [collapseFlankAt_apply_eq]; exact ((hd _).mul hηSeq).mul (hd _)
        · simp only [collapseFlankAt_apply_gt _ _ _ hgt]; exact hd _
      have hmain := tendsto_perfectMatching_flanked hfree hmean hvar hbound r σ' d' _ hd'
      let q_idx : Fin (r + 1) := perfectMatchingPairProj σ ⟨p.1, by omega⟩
      have hp_pair : σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ :=
        (mem_adjacentPairs_iff σ p).mp hp_mem
      have hq_idx1 : perfectMatchingPairProj σ ⟨p.1 + 1, by omega⟩ = q_idx :=
        ((perfectMatchingPairProj_eq_iff σ _ _).mpr (.inr hp_pair.symm)).symm
      let e' := (perfectMatchingLeftPts σ').equivFinOfCardEq (card_perfectMatchingLeftPts σ')
      let emb : Fin r ↪ Fin (r + 1) :=
        ⟨fun l ↦ perfectMatchingPairProj σ (insertPairGap p.1 (e'.symm l).1), fun l₁ l₂ h ↦ by
          rcases (perfectMatchingPairProj_eq_iff σ _ _).mp h with h1 | h1
          · exact e'.symm.injective (Subtype.ext ((insertPairGap_strictMono p.1).injective h1.symm))
          · have h2 : insertPairGap p.1 (σ'.val (e'.symm l₁).1) =
                insertPairGap p.1 (e'.symm l₂).1 := by
              dsimp [σ']; rw [insertPairGap_collapsePair, ← h1]
            have h3 := (insertPairGap_strictMono p.1).injective h2
            have hl₁ : (e'.symm l₁).1 < σ'.val (e'.symm l₁).1 :=
              (mem_perfectMatchingLeftPts σ' _).mp (e'.symm l₁).2
            have hl₂ : (e'.symm l₂).1 < σ'.val (e'.symm l₂).1 :=
              (mem_perfectMatchingLeftPts σ' _).mp (e'.symm l₂).2
            have hinv : σ'.val (e'.symm l₂).1 = (e'.symm l₁).1 := by
              rw [← h3, σ'.apply_apply]
            omega⟩
      have hemb_proj (i : Fin (2 * r)) :
          emb (perfectMatchingPairProj σ' i) = perfectMatchingPairProj σ (insertPairGap p.1 i) := by
        have hsym : (e'.symm (perfectMatchingPairProj σ' i)).1 = min i (σ'.val i) :=
          equivFinOfCardEq_symm_perfectMatchingPairProj σ' i
        change perfectMatchingPairProj σ
          (insertPairGap p.1 (e'.symm (perfectMatchingPairProj σ' i)).1) = _
        rw [hsym]
        rcases min_choice i (σ'.val i) with hmin | hmin
        · rw [hmin]
        · rw [hmin]; apply ((perfectMatchingPairProj_eq_iff σ _ _).mpr (.inr ?_)).symm
          exact insertPairGap_collapsePair σ p hp_mem i
      have hq_not_mem : q_idx ∉ Finset.univ.image emb := by
        rw [Finset.mem_image]; rintro ⟨l, -, hl⟩
        have hne := insertPairGap_ne p.1 (e'.symm l).1
        rcases (perfectMatchingPairProj_eq_iff σ _ _).mp hl.symm with h | h
        · exact hne.1 (congrArg Fin.val h)
        · rw [hp_pair] at h; exact hne.2 (congrArg Fin.val h)
      have huniv_split : insert q_idx (Finset.univ.image emb) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_insert_of_notMem hq_not_mem,
          Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨M_fl, hM_fl_nn, hM_fl⟩ := exists_norm_opValFlankedProd_le hfree hbound (2 * r)
      have hrem_tendsto : Tendsto (fun m : ℕ ↦
          (((m : ℂ)⁻¹) ^ (r + 1)) • ∑ g' : Fin r ↪ Fin m, ∑ s ∈ Finset.univ.image g',
            E (opValFlankedProd ι a
              (flankedWord (fun i ↦ (g' (perfectMatchingPairProj σ' i)).1)
                (collapseFlankAt (d m) p (E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1))))
              (collapseFlankAt (d m) p (E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1))
                (Fin.last (2 * r)))))
          atTop (𝓝 0) := by
        have hd_bdd : ∀ᶠ m in atTop, ∀ j : Fin (2 * r + 3), ‖d m j‖ ≤ ‖d₀ j‖ + 1 :=
          Filter.eventually_all.mpr fun j ↦
            ((hd j).norm.eventually (gt_mem_nhds (lt_add_one ‖d₀ j‖))).mono fun _ hm ↦ hm.le
        let D : ℝ := 1 + ∑ j : Fin (2 * r + 3), (‖d₀ j‖ + 1)
        have hD_pos : 0 ≤ D := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
        have hD_le (j : Fin (2 * r + 3)) : ‖d₀ j‖ + 1 ≤ D := by
          have := Finset.single_le_sum (f := fun k : Fin (2 * r + 3) ↦ ‖d₀ k‖ + 1)
            (fun _ _ ↦ by positivity) (Finset.mem_univ j); linarith
        let B_c : ℝ := (r : ℝ) * (M_fl * C₁ * D ^ (2 * r + 3))
        have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * B_c) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B_c
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [eventually_gt_atTop 0, hd_bdd] with m hm hd_m
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hterm (g' : Fin r ↪ Fin m) (s : Fin m) :
            ‖E (opValFlankedProd ι a
              (flankedWord (fun i ↦ (g' (perfectMatchingPairProj σ' i)).1)
                (collapseFlankAt (d m) p (E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1))))
              (collapseFlankAt (d m) p (E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1))
                (Fin.last (2 * r))))‖ ≤ M_fl * C₁ * D ^ (2 * r + 3) := by
          set c := collapseFlankAt (d m) p (E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1))
          refine (hM_fl _ _ (by simp [flankedWord])).trans ?_
          have hfl : flankedListNormProd
              (flankedWord (fun i ↦ (g' (perfectMatchingPairProj σ' i)).1) c)
              (c (Fin.last (2 * r))) = ∏ i : Fin (2 * r + 1), ‖c i‖ := by
            rw [Fin.prod_univ_castSucc, flankedListNormProd_def, flankedWord, List.map_ofFn,
              List.prod_ofFn]
            rfl
          rw [hfl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
          have hp_val : ‖c p‖ ≤ C₁ * D ^ 3 := by
            have hcp : c p = d m ⟨p.1, by omega⟩ *
                E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1) * d m ⟨p.1 + 2, by omega⟩ :=
              collapseFlankAt_apply_eq _ _ _
            rw [hcp]
            have hd0 := (hd_m ⟨p.1, by omega⟩).trans (hD_le _)
            have hd1 := (hd_m ⟨p.1 + 1, by omega⟩).trans (hD_le _)
            have hd2 := (hd_m ⟨p.1 + 2, by omega⟩).trans (hD_le _)
            have hE1 : ‖E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1)‖ ≤ C₁ * D :=
              (hC₁ s.1 _).trans (mul_le_mul_of_nonneg_left hd1 hC₁_nn)
            calc ‖d m ⟨p.1, by omega⟩ * E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1) *
                    d m ⟨p.1 + 2, by omega⟩‖
                ≤ ‖d m ⟨p.1, by omega⟩‖ * ‖E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1)‖ *
                    ‖d m ⟨p.1 + 2, by omega⟩‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ D * (C₁ * D) * D :=
                  mul_le_mul (mul_le_mul hd0 hE1 (norm_nonneg _) hD_pos) hd2 (norm_nonneg _)
                    (by positivity)
              _ = C₁ * D ^ 3 := by ring
          have hrest : ∏ i ∈ Finset.univ.erase p, ‖c i‖ ≤ D ^ (2 * r) := by
            calc ∏ i ∈ Finset.univ.erase p, ‖c i‖
                ≤ ∏ _ ∈ Finset.univ.erase p, D := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
                  rcases lt_trichotomy i.1 p.1 with hlt | heq | hgt
                  · have hci : c i = d m ⟨i.1, by omega⟩ := collapseFlankAt_apply_lt _ _ _ hlt
                    rw [hci]; exact (hd_m _).trans (hD_le _)
                  · exact absurd (Fin.ext heq) (Finset.mem_erase.mp hi).1
                  · have hci : c i = d m ⟨i.1 + 2, by omega⟩ := collapseFlankAt_apply_gt _ _ _ hgt
                    rw [hci]; exact (hd_m _).trans (hD_le _)
              _ = D ^ (2 * r) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p),
                    Finset.card_univ, Fintype.card_fin]; rfl
          calc M_fl * (‖c p‖ * ∏ i ∈ Finset.univ.erase p, ‖c i‖)
              ≤ M_fl * ((C₁ * D ^ 3) * D ^ (2 * r)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hp_val hrest
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) hM_fl_nn
            _ = M_fl * C₁ * D ^ (2 * r + 3) := by ring
        have hcard_emb : (#(Finset.univ : Finset (Fin r ↪ Fin m)) : ℝ) ≤ (m : ℝ) ^ r := by
          have hle : Fintype.card (Fin r ↪ Fin m) ≤ Fintype.card (Fin r → Fin m) :=
            Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
          rw [Finset.card_univ]; exact_mod_cast hle
        rw [norm_smul, norm_pow, norm_inv, Complex.norm_natCast]
        calc (m : ℝ)⁻¹ ^ (r + 1) * ‖∑ g' : Fin r ↪ Fin m, _‖
            ≤ (m : ℝ)⁻¹ ^ (r + 1) * ((m : ℝ) ^ r * B_c) := by
              gcongr; refine (norm_sum_le _ _).trans ?_
              calc ∑ g' : Fin r ↪ Fin m, ‖∑ s ∈ Finset.univ.image g', _‖
                  ≤ ∑ _ : Fin r ↪ Fin m, B_c := by
                    refine Finset.sum_le_sum fun g' _ ↦ (norm_sum_le _ _).trans ?_
                    refine (Finset.sum_le_sum fun s _ ↦ hterm g' s).trans_eq ?_
                    rw [Finset.sum_const, Finset.card_image_of_injective _ g'.injective,
                      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ = #(Finset.univ : Finset (Fin r ↪ Fin m)) * B_c := by simp [nsmul_eq_mul]
                _ ≤ (m : ℝ) ^ r * B_c := mul_le_mul_of_nonneg_right hcard_emb (by positivity)
          _ = (m : ℝ)⁻¹ * ((m : ℝ)⁻¹ ^ r * (m : ℝ) ^ r) * B_c := by rw [pow_succ']; ring
          _ = (m : ℝ)⁻¹ * B_c := by rw [← mul_pow, inv_mul_cancel₀ hm_pos.ne', one_pow, mul_one]
      have hsub := hmain.sub hrem_tendsto
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      let u (s : Fin m) : B := E (a s.1 * ι (d m ⟨p.1 + 1, by omega⟩) * a s.1)
      let T (g' : Fin r ↪ Fin m) (x : B) : B :=
        E (opValFlankedProd ι a
          (flankedWord (fun i ↦ (g' (perfectMatchingPairProj σ' i)).1) (collapseFlankAt (d m) p x))
          (collapseFlankAt (d m) p x (Fin.last (2 * r))))
      have hbij : ∑ g : Fin (r + 1) ↪ Fin m,
            E (opValFlankedProd ι a
              (flankedWord (fun i ↦ (g (perfectMatchingPairProj σ i)).1) (d m))
              (d m (Fin.last (2 * (r + 1))))) =
          ∑ g' : Fin r ↪ Fin m, ∑ s ∈ Finset.univ \ Finset.univ.image g', T g' (u s) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun (g : Fin (r + 1) ↪ Fin m) _ ↦ ⟨emb.trans g, g q_idx⟩)
          (fun g _ ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_) (fun ⟨g', s⟩ hs ↦ ?_) (fun g _ ↦ ?_)
        · rw [Finset.mem_sigma]
          refine ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [Finset.mem_image]; rintro ⟨l, -, hl⟩
          exact hq_not_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, g.injective hl⟩)
        · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp heq
          have h2' : g₁ q_idx = g₂ q_idx := eq_of_heq h2
          refine Function.Embedding.ext fun x ↦ ?_
          have hx : x ∈ insert q_idx (Finset.univ.image emb) := huniv_split ▸ Finset.mem_univ x
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h2'
          · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx'
            exact DFunLike.congr_fun h1 l
        · rw [Finset.mem_sigma, Finset.mem_sdiff] at hs; obtain ⟨-, -, hs_not⟩ := hs
          let gfun (x : Fin (r + 1)) : Fin m :=
            if hx : ∃ l : Fin r, emb l = x then g' (Classical.choose hx) else s
          have hg_emb (l : Fin r) : gfun (emb l) = g' l := by
            dsimp only [gfun]; split_ifs with hx
            · exact congrArg g' (emb.injective (Classical.choose_spec hx))
            · exact absurd ⟨l, rfl⟩ hx
          have hg_q : gfun q_idx = s := by
            dsimp only [gfun]; split_ifs with hx
            · obtain ⟨l, hl⟩ := hx
              exact absurd (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩) hq_not_mem
            · rfl
          have hg_inj : Function.Injective gfun := fun x₁ x₂ h ↦ by
            have hx_eq (x : Fin (r + 1)) (hnot : ¬∃ l : Fin r, emb l = x) : x = q_idx := by
              have hx : x ∈ insert q_idx (Finset.univ.image emb) := huniv_split ▸ Finset.mem_univ x
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · rfl
              · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx'; exact absurd ⟨l, rfl⟩ hnot
            by_cases h1 : ∃ l : Fin r, emb l = x₁ <;> by_cases h2 : ∃ l : Fin r, emb l = x₂
            · obtain ⟨l₁, rfl⟩ := h1; obtain ⟨l₂, rfl⟩ := h2
              rw [hg_emb, hg_emb] at h; exact congrArg emb (g'.injective h)
            · obtain ⟨l₁, rfl⟩ := h1; rw [hx_eq x₂ h2, hg_emb, hg_q] at h
              exact absurd (Finset.mem_image.mpr ⟨l₁, Finset.mem_univ _, h⟩) hs_not
            · obtain ⟨l₂, rfl⟩ := h2; rw [hx_eq x₁ h1, hg_q, hg_emb] at h
              exact absurd (Finset.mem_image.mpr ⟨l₂, Finset.mem_univ _, h.symm⟩) hs_not
            · rw [hx_eq x₁ h1, hx_eq x₂ h2]
          refine ⟨⟨gfun, hg_inj⟩, Finset.mem_univ _, Sigma.ext ?_ (heq_of_eq hg_q)⟩
          exact Function.Embedding.ext hg_emb
        · refine (apply_opValFlankedProd_collapse_adj hfree
              (fun i ↦ (g (perfectMatchingPairProj σ i)).1)
            p rfl (by rw [hq_idx1]) (fun j hj1 hj2 hval ↦ ?_) (d m)).trans ?_
          · have hpeq := g.injective (Fin.ext hval)
            rcases (perfectMatchingPairProj_eq_iff σ ⟨p.1, by omega⟩ j).mp hpeq.symm with h | h
            · exact hj1 (congrArg Fin.val h)
            · rw [hp_pair] at h; exact hj2 (congrArg Fin.val h)
          · simp only [T, u, q_idx, Function.Embedding.trans_apply, hemb_proj]
      have hT_lin (g' : Fin r ↪ Fin m) :
          (m : ℂ)⁻¹ • ∑ s : Fin m, T g' (u s) =
            T g' (ηSeq m (d m ⟨p.1 + 1, by omega⟩)) := by
        obtain ⟨A_L, A_R, hAR⟩ :=
          exists_mul_collapseFlankAt ι a (fun i ↦ (g' (perfectMatchingPairProj σ' i)).1) (d m) p
        simp only [T, hAR, ηSeq, map_smul, map_sum, mul_smul_comm, smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, u, Complex.ofReal_natCast]
        rw [Fin.sum_univ_eq_sum_range
          fun s ↦ E (A_L * ι (E (a s * ι (d m ⟨p.1 + 1, by omega⟩) * a s)) * A_R)]
      have hsplit_g (g' : Fin r ↪ Fin m) :
          ∑ s ∈ Finset.univ \ Finset.univ.image g', T g' (u s) =
            (∑ s : Fin m, T g' (u s)) - ∑ s ∈ Finset.univ.image g', T g' (u s) := by
        have hadd :=
          Finset.sum_sdiff (f := fun s ↦ T g' (u s)) (Finset.subset_univ (Finset.univ.image g'))
        exact eq_sub_of_add_eq hadd
      rw [hbij]; simp_rw [hsplit_g, Finset.sum_sub_distrib, smul_sub]
      congr 1; rw [pow_succ, mul_smul]; congr 1; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun g' _ ↦ (hT_lin g').symm
    · rw [evalFlankedPair_of_not_nonempty _ hadj]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      rw [Finset.sum_eq_zero, smul_zero]; intro g _
      refine apply_opValFlankedProd_eq_zero_of_no_adj hfree (by omega)
        (fun _ ↦ hmean _) (fun q hq hval ↦ ?_) (d m)
      have hg_eq :
          g (perfectMatchingPairProj σ ⟨q, by omega⟩) =
            g (perfectMatchingPairProj σ ⟨q + 1, hq⟩) := Fin.ext hval
      rcases (perfectMatchingPairProj_eq_iff σ ⟨q, by omega⟩ ⟨q + 1, hq⟩).mp
          (g.injective hg_eq) with h | h
      · have := congrArg Fin.val h; dsimp at this; omega
      · exact hadj ⟨⟨q, by omega⟩, (mem_adjacentPairs_iff σ _).mpr h.symm⟩

end FlankedWordAsymptotics

/-- **Voiculescu's operator-valued free central limit theorem**: if `(a m)_{m : ℕ}` are centered
freely independent elements over `(ι, E)` with uniformly bounded moments of all orders and
Cesàro-convergent covariances `(n⁻¹ • ∑ m < n, E (a m * ι b * a m)) → η b`, then the normalized
partial sums `freeCLTNormalizedSum a m` converge in all operator-valued moments to
`opValSemicircularMoment η.toLinearMap`. -/
theorem tendsto_opValMoment_freeCLT
    {A B : Type*} [Ring A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
    {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E]
    {a : ℕ → A} {η : B →L[ℂ] B}
    (hfree : IsFreelyIndependentElementsOver ι E a)
    (hmean : ∀ m : ℕ, E (a m) = 0)
    (hvar : ∀ b : B, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range n, E (a m * ι b * a m))
      atTop (𝓝 (η b)))
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : ℕ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖)
    (n : ℕ) (b : Fin n → B) :
    Tendsto (fun m : ℕ ↦ opValMoment ι E (freeCLTNormalizedSum a m) n b)
      atTop (𝓝 (opValSemicircularMoment η.toLinearMap n b)) := by
  classical
  by_cases hn : Even n
  · rw [opValSemicircularMoment_of_even η.toLinearMap n b hn]
    exact tendsto_opValMoment_freeCLT_of_even hfree hmean hbound hn b
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    let d₀ : Fin (2 * (k + 1) + 1) → B := fun i ↦
      if hi0 : i.1 = 0 then 1
      else if hi1 : i.1 = 2 * k + 2 then 1
      else b ⟨i.1 - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hi0)
        (by have := i.isLt; omega)⟩
    have hd_last : d₀ (Fin.last (2 * (k + 1))) = 1 := by
      simp only [d₀, Fin.val_last]; split_ifs <;> first | rfl | omega
    have hfl_eq (m : ℕ) (f : Fin (2 * (k + 1)) → Fin m) :
        opValMixedMoment ι E a (fun i ↦ (f i).1) b =
          E (opValFlankedProd ι a (flankedWord (fun i ↦ (f i).1) d₀)
            (d₀ (Fin.last (2 * (k + 1))))) := by
      have hlist : (flankedWord (fun i ↦ (f i).1) d₀).map (fun p ↦ ι p.1 * a p.2) =
          a (f 0).1 :: List.ofFn fun i : Fin (2 * k + 1) ↦ ι (b i) * a (f i.succ).1 := by
        simp only [flankedWord, List.map_ofFn]; rw [List.ofFn_succ]
        refine congrArg₂ (· :: ·) ?_ (congrArg List.ofFn (funext fun i ↦ ?_))
        · change ι (d₀ 0) * a (f 0).1 = a (f 0).1; rw [show d₀ 0 = 1 from rfl, map_one, one_mul]
        · have hi0 : (i.succ.castSucc : Fin (2 * (k + 1) + 1)).1 ≠ 0 := by
            rw [Fin.val_castSucc, Fin.val_succ]; omega
          have hi1 : (i.succ.castSucc : Fin (2 * (k + 1) + 1)).1 ≠ 2 * k + 2 :=
            Nat.ne_of_lt (by
              simpa [Fin.val_castSucc, Fin.val_succ, two_mul] using Nat.succ_lt_succ i.isLt)
          change ι (d₀ i.succ.castSucc) * _ = _
          simp only [d₀, hi0, hi1, ↓reduceDIte]; rfl
      rw [opValMixedMoment_def, opValFlankedProd_def, hlist, hd_last, List.prod_cons, map_one,
        mul_one]
      rfl
    obtain ⟨M, hM0, hM⟩ := hfree.exists_norm_opValMixedMoment_le hbound (2 * k + 1)
    have hsmall : Tendsto (fun m : ℕ ↦ (((Real.sqrt m : ℝ)⁻¹ : ℂ) ^ (2 * k + 2)) •
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * (k + 1)) → Fin m ↦
          HasNoSingleton f ∧ #(Finset.univ.image f) ≤ k),
          opValMixedMoment ι E a (fun i ↦ (f i).1) b) atTop (𝓝 0) :=
      tendsto_inv_sqrt_pow_smul_sum_of_card_le (2 * k + 1) k (by omega)
        (fun m f ↦ HasNoSingleton f ∧ #(Finset.univ.image f) ≤ k) (fun _ _ h ↦ h.2)
        (fun _ f ↦ opValMixedMoment ι E a (fun i ↦ (f i).1) b)
        (mul_nonneg hM0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (fun _ f ↦ hM _ b)
    have hmain : Tendsto (fun m : ℕ ↦ ∑ σ : PerfectMatching (Fin (2 * (k + 1))),
        (((m : ℂ)⁻¹) ^ (k + 1)) • ∑ g : Fin (k + 1) ↪ Fin m,
          E (opValFlankedProd ι a
            (flankedWord (fun i ↦ (g (perfectMatchingPairProj σ i)).1) d₀)
            (d₀ (Fin.last (2 * (k + 1))))))
        atTop (𝓝 (∑ σ : PerfectMatching (Fin (2 * (k + 1))),
          evalFlankedPair η.toLinearMap (k + 1) σ d₀)) :=
      tendsto_finsetSum _ fun σ _ ↦ tendsto_perfectMatching_flanked hfree hmean hvar hbound
        (k + 1) σ (fun _ ↦ d₀) d₀ fun _ ↦ tendsto_const_nhds
    have hlim : ∑ σ : PerfectMatching (Fin (2 * (k + 1))),
          evalFlankedPair η.toLinearMap (k + 1) σ d₀ =
        opValSemicircularMoment η.toLinearMap (2 * k + 1) b := by
      rw [sum_evalFlankedPair_eq_flankedSemicircular,
        flankedSemicircular_eq_opValSemicircularMoment]
      have hmid : (fun i : Fin (2 * k + 1) ↦ d₀ ⟨i.1 + 1, by omega⟩) = b := by
        ext i; dsimp only [d₀]
        simp only [show (⟨i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)).1 ≠ 0 by dsimp; omega,
          show (⟨i.1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)).1 ≠ 2 * k + 2 by
            have := i.isLt; dsimp; omega,
          ↓reduceDIte]; rfl
      have hd0 : d₀ 0 = 1 := rfl
      rw [hd0, hd_last, hmid, one_mul, mul_one]
    rw [← hlim]
    have hadd := hsmall.add hmain
    rw [zero_add] at hadd
    refine hadd.congr fun m ↦ ?_
    rw [freeCLTNormalizedSum_apply, opValMoment_smul, opValMoment_sum_range]
    have hpow : (((Real.sqrt m : ℝ)⁻¹ : ℂ) ^ (2 * k + 1 + 1)) = ((m : ℂ)⁻¹) ^ (k + 1) := by
      have hre : (Real.sqrt m)⁻¹ ^ (2 * k + 1 + 1) = (m : ℝ)⁻¹ ^ (k + 1) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg m)]
      calc (((Real.sqrt m : ℝ)⁻¹ : ℂ) ^ (2 * k + 1 + 1))
          = (((Real.sqrt m)⁻¹ ^ (2 * k + 1 + 1) : ℝ) : ℂ) := by push_cast; rfl
        _ = (((m : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) := congrArg Complex.ofReal hre
        _ = ((m : ℂ)⁻¹) ^ (k + 1) := by push_cast; rfl
    have hfilt_eq : ∑ f : Fin (2 * k + 1 + 1) → Fin m,
          opValMixedMoment ι E a (fun i ↦ (f i).1) b =
        (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * (k + 1)) → Fin m ↦
            HasNoSingleton f ∧ #(Finset.univ.image f) ≤ k),
          opValMixedMoment ι E a (fun i ↦ (f i).1) b) +
        (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * (k + 1)) → Fin m ↦
            HasNoSingleton f ∧ #(Finset.univ.image f) = k + 1),
          opValMixedMoment ι E a (fun i ↦ (f i).1) b) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_).symm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hf
      by_cases hns : HasNoSingleton f
      · have hle : #(Finset.univ.image f) ≤ k + 1 := by
          have := two_mul_card_image_le hns; omega
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact absurd (Or.inl ⟨Finset.mem_univ _, hns, Nat.lt_succ_iff.mp hlt⟩) hf
        · exact absurd (Or.inr ⟨Finset.mem_univ _, hns, heq⟩) hf
      · simp only [HasNoSingleton, not_forall, not_exists, not_and] at hns
        obtain ⟨i₀, hi₀⟩ := hns
        exact hfree.opValMixedMoment_eq_zero_of_unique b (hmean (f i₀).1) fun j hj hval ↦
          hi₀ j hj (Fin.ext hval)
    rw [hfilt_eq, smul_add]; congr 1
    rw [hpow, ← Finset.smul_sum]
    have hsum_eq : ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * (k + 1)) → Fin m ↦
          HasNoSingleton f ∧ #(Finset.univ.image f) = k + 1),
          opValMixedMoment ι E a (fun i ↦ (f i).1) b =
        ∑ σ : PerfectMatching (Fin (2 * (k + 1))), ∑ g : Fin (k + 1) ↪ Fin m,
          opValMixedMoment ι E a (fun i ↦ (g (perfectMatchingPairProj σ i)).1) b :=
      (Finset.sum_congr (by ext f; rw [Finset.mem_filter, Finset.mem_filter]; simp [HasNoSingleton])
          fun _ _ ↦ rfl).trans
        (sum_exact_support_eq_sum_perfectMatching (k + 1) m
          (fun f ↦ opValMixedMoment ι E a (fun i ↦ (f i).1) b))
    rw [hsum_eq]; congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun g _ ↦
      (hfl_eq m (g ∘ perfectMatchingPairProj σ)).symm

/-- Semicircular-realization form of `tendsto_opValMoment_freeCLT`: if `s : A'` is a centered
operator-valued semicircular element over `(ι', E')` with covariance `η`, then the operator-valued
moments of `freeCLTNormalizedSum a m` converge to those of `s`. -/
theorem tendsto_opValMoment_freeCLT_of_isOpValSemicircular
    {A B A' : Type*} [Ring A] [Algebra ℂ A] [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    [Ring A'] [StarRing A'] [Algebra ℂ A']
    {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E]
    {ι' : B →⋆ₐ[ℂ] A'} {E' : A' →ₗ[ℂ] B} {s : A'}
    {a : ℕ → A} {η : B →L[ℂ] B}
    (hfree : IsFreelyIndependentElementsOver ι E a)
    (hmean : ∀ m : ℕ, E (a m) = 0)
    (hvar : ∀ b : B, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range n, E (a m * ι b * a m))
      atTop (𝓝 (η b)))
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : ℕ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖)
    (hs : IsOpValSemicircular ι' E' s 0 η.toLinearMap)
    (n : ℕ) (b : Fin n → B) :
    Tendsto (fun m : ℕ ↦ opValMoment ι E (freeCLTNormalizedSum a m) n b)
      atTop (𝓝 (opValMoment ι'.toAlgHom E' s n b)) := by
  have hmom := hs.centered_moment n b
  rw [map_zero, sub_zero] at hmom
  rw [hmom]
  exact tendsto_opValMoment_freeCLT hfree hmean hvar hbound n b

/-- Bundled `TendstoOpValMoments` form of Voiculescu's operator-valued free CLT when a centered
operator-valued semicircular element `s : A` with covariance `η` lives in the same ambient space. -/
theorem tendstoOpValMoments_freeCLT_of_isOpValSemicircular
    {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
    {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι.toAlgHom E]
    {a : ℕ → A} {s : A} {η : B →L[ℂ] B}
    (hfree : IsFreelyIndependentElementsOver ι.toAlgHom E a)
    (hmean : ∀ m : ℕ, E (a m) = 0)
    (hvar : ∀ b : B, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range n, E (a m * ι b * a m))
      atTop (𝓝 (η b)))
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : ℕ) (b : Fin k → B),
      ‖opValMoment ι.toAlgHom E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖)
    (hs : IsOpValSemicircular ι E s 0 η.toLinearMap) :
    TendstoOpValMoments ι.toAlgHom E (freeCLTNormalizedSum a) s :=
  tendstoOpValMoments_iff.mpr fun n b ↦
    tendsto_opValMoment_freeCLT_of_isOpValSemicircular hfree hmean hvar hbound hs n b

/-- **C⋆-algebra norm-bounded operator-valued free CLT**: in a C⋆-conditional expectation space
`(A, B, ι, E)`, uniform norm boundedness `∀ m, ‖a m‖ ≤ M` automatically discharges the uniform
all-order operator-valued moment bound of `tendsto_opValMoment_freeCLT`. -/
theorem tendsto_opValMoment_freeCLT_of_norm_bdd
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsOperatorConditionalExpectation ι E]
    {a : ℕ → A} {η : B →L[ℂ] B}
    (hfree : IsFreelyIndependentElementsOver ι.toAlgHom E a)
    (hmean : ∀ m : ℕ, E (a m) = 0)
    (hvar : ∀ b : B, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range n, E (a m * ι b * a m))
      atTop (𝓝 (η b)))
    (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖a m‖ ≤ M)
    (n : ℕ) (b : Fin n → B) :
    Tendsto (fun m : ℕ ↦ opValMoment ι.toAlgHom E (freeCLTNormalizedSum a m) n b)
      atTop (𝓝 (opValSemicircularMoment η.toLinearMap n b)) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max 0 M₀
  have hM (m : ℕ) : ‖a m‖ ≤ M := (hM₀ m).trans (le_max_right 0 M₀)
  refine tendsto_opValMoment_freeCLT hfree hmean hvar (fun k ↦ ⟨M ^ (k + 1), fun m c ↦ ?_⟩) n b
  have hprod : ∀ (r : ℕ) (d : Fin r → B),
      ‖(List.ofFn fun i : Fin r ↦ ι (d i) * a m).prod‖ ≤ M ^ r * ∏ i : Fin r, ‖d i‖ := by
    intro r; induction r with
    | zero =>
      intro _; simp only [List.ofFn_zero, List.prod_nil, pow_zero, Fin.prod_univ_zero, mul_one]
      rcases subsingleton_or_nontrivial A with _ | _
      · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
      · exact CStarRing.norm_one.le
    | succ r ih =>
      intro d; rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, pow_succ']
      calc ‖(ι (d 0) * a m) * (List.ofFn fun i : Fin r ↦ ι (d i.succ) * a m).prod‖
          ≤ (‖d 0‖ * M) * (M ^ r * ∏ i : Fin r, ‖d i.succ‖) :=
            (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
              (NonUnitalStarAlgHom.norm_apply_le ι.toNonUnitalStarAlgHom (d 0)) (hM m)
              (norm_nonneg _) (norm_nonneg _))) (ih _) (norm_nonneg _) (by positivity))
        _ = M * M ^ r * (‖d 0‖ * ∏ i : Fin r, ‖d i.succ‖) := by ring
  rw [opValMoment_def]
  calc ‖E (a m * (List.ofFn fun i : Fin k ↦ ι (c i) * a m).prod)‖
      ≤ ‖a m * (List.ofFn fun i : Fin k ↦ ι (c i) * a m).prod‖ :=
        IsOperatorConditionalExpectation.norm_map_le ι E _
    _ ≤ M * (M ^ k * ∏ i : Fin k, ‖c i‖) :=
        (norm_mul_le _ _).trans (mul_le_mul (hM m) (hprod k c) (norm_nonneg _) (le_max_left 0 _))
    _ = M ^ (k + 1) * ∏ i : Fin k, ‖c i‖ := by rw [pow_succ']; ring

end FreeCentralLimitTheorem

/-! ### Scalar free-independence bridge and concrete free Bernoulli witness -/

section ScalarBridgeAndWitness

/-- Over the scalar subalgebra `Algebra.ofId ℂ A`, operator-valued free independence of elements
`ProbabilityTheory.IsFreelyIndependentElementsOver` coincides with scalar free independence
`TauCeti.IsFreelyIndependentElements`. -/
theorem isFreelyIndependentElementsOver_ofId_iff
    {A κ : Type*} [Semiring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ) (a : κ → A) :
    IsFreelyIndependentElementsOver (Algebra.ofId ℂ A) φ a ↔
      TauCeti.IsFreelyIndependentElements φ a := by
  have hadj (i : κ) :
      Algebra.adjoin ℂ (insert (a i) (Set.range (Algebra.ofId ℂ A))) = Algebra.adjoin ℂ {a i} := by
    refine le_antisymm (Algebra.adjoin_le fun x hx ↦ ?_)
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨z, rfl⟩
    exacts [Algebra.subset_adjoin rfl, Subalgebra.algebraMap_mem _ z]
  simp only [isFreelyIndependentElementsOver_iff, TauCeti.isFreelyIndependentElements_iff, hadj,
    isFreelyIndependentOver_iff, TauCeti.isFreelyIndependent_iff]

private noncomputable def bernoulliFactorState : ℂ × ℂ →ₗ[ℂ] ℂ where
  toFun p := (2 : ℂ)⁻¹ * (p.1 + p.2)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' z p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

private lemma bernoulliFactorState_one : bernoulliFactorState 1 = 1 := by
  simp only [bernoulliFactorState, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_one, Prod.snd_one]
  norm_num

/-- Canonical free product expectation on the countable free product `∗_{m : ℕ} (ℂ × ℂ)` of
symmetric Rademacher factors. -/
noncomputable def freeBernoulliExpectation :
    LinearAlgebra.FreeProduct ℂ (fun _ : ℕ ↦ ℂ × ℂ) →ₗ[ℂ] ℂ :=
  TauCeti.freeProductExpectation (fun _ : ℕ ↦ bernoulliFactorState)
    (fun _ ↦ bernoulliFactorState_one)

/-- Sequence of freely independent centered unit-variance Rademacher generators `(1, -1)` in
`LinearAlgebra.FreeProduct ℂ (fun _ : ℕ ↦ ℂ × ℂ)`. -/
noncomputable def freeBernoulliSeq (m : ℕ) :
    LinearAlgebra.FreeProduct ℂ (fun _ : ℕ ↦ ℂ × ℂ) :=
  LinearAlgebra.FreeProduct.ι ℂ (fun _ : ℕ ↦ ℂ × ℂ) m (1, -1)

/-- Concrete non-vacuous witness of Voiculescu's operator-valued free CLT: the normalized sums of
`freeBernoulliSeq` converge in all operator-valued moments over `ℂ` to the standard semicircular
moments `opValSemicircularMoment LinearMap.id`. -/
theorem tendsto_opValMoment_freeCLT_freeBernoulliSeq (n : ℕ) (b : Fin n → ℂ) :
    Tendsto
      (fun m : ℕ ↦ opValMoment (Algebra.ofId ℂ _) freeBernoulliExpectation
        (freeCLTNormalizedSum freeBernoulliSeq m) n b)
      atTop (𝓝 (opValSemicircularMoment LinearMap.id n b)) := by
  let A := LinearAlgebra.FreeProduct ℂ (fun _ : ℕ ↦ ℂ × ℂ)
  let instBim : IsBimoduleExpectation (Algebra.ofId ℂ A) freeBernoulliExpectation :=
    ⟨TauCeti.freeProductExpectation_one _ _,
      fun z x ↦ by rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, map_smul, smul_eq_mul],
      fun x z ↦ by rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
        mul_one, map_smul, smul_eq_mul, mul_comm]⟩
  have hfree : IsFreelyIndependentElementsOver (Algebra.ofId ℂ A) freeBernoulliExpectation
      freeBernoulliSeq :=
    (isFreelyIndependentElementsOver_ofId_iff _ _).mpr (TauCeti.isFreelyIndependentElements_ι _ _ _)
  have hmean (m : ℕ) : freeBernoulliExpectation (freeBernoulliSeq m) = 0 := by
    rw [freeBernoulliSeq, freeBernoulliExpectation, TauCeti.freeProductExpectation_ι]
    simp [bernoulliFactorState]
  have hvar (z : ℂ) : Tendsto
      (fun r : ℕ ↦ ((r : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range r,
        freeBernoulliExpectation (freeBernoulliSeq m * Algebra.ofId ℂ A z * freeBernoulliSeq m))
      atTop (𝓝 (ContinuousLinearMap.id ℂ ℂ z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hsq (m : ℕ) :
        freeBernoulliExpectation (freeBernoulliSeq m * Algebra.ofId ℂ A z * freeBernoulliSeq m) =
          z := by
      rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        smul_mul_assoc, map_smul, smul_eq_mul, freeBernoulliSeq, ← map_mul,
        freeBernoulliExpectation, TauCeti.freeProductExpectation_ι]
      simp [bernoulliFactorState]; ring
    simp only [ContinuousLinearMap.id_apply, hsq, sum_const, card_range, nsmul_eq_mul,
      smul_eq_mul, Complex.ofReal_natCast]
    exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hr.ne') z).symm
  have hbound (k : ℕ) : ∃ C : ℝ, ∀ (m : ℕ) (c : Fin k → ℂ),
      ‖opValMoment (Algebra.ofId ℂ A) freeBernoulliExpectation (freeBernoulliSeq m) k c‖ ≤
        C * ∏ i : Fin k, ‖c i‖ := by
    refine ⟨1, fun m c ↦ ?_⟩
    have hprod : ∀ (r : ℕ) (d : Fin r → ℂ),
        (List.ofFn fun i : Fin r ↦ Algebra.ofId ℂ A (d i) * freeBernoulliSeq m).prod =
          (∏ i : Fin r, d i) • (freeBernoulliSeq m) ^ r := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro d; rw [List.ofFn_succ, List.prod_cons, ih _, Fin.prod_univ_succ,
          Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_mul_smul_comm, ← pow_succ']
    rw [opValMoment_def, hprod k c, mul_smul_comm, ← pow_succ', map_smul, smul_eq_mul,
      norm_mul, one_mul, norm_prod]
    have hpow_norm : ‖freeBernoulliExpectation (freeBernoulliSeq m ^ (k + 1))‖ ≤ 1 := by
      rw [freeBernoulliSeq, ← map_pow, freeBernoulliExpectation, TauCeti.freeProductExpectation_ι]
      change ‖(2 : ℂ)⁻¹ * (((1 : ℂ) ^ (k + 1)) + (-1 : ℂ) ^ (k + 1))‖ ≤ 1
      rw [one_pow, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
      have htri : ‖(1 : ℂ) + (-1 : ℂ) ^ (k + 1)‖ ≤ 2 :=
        (norm_add_le _ _).trans_eq (by rw [norm_pow, norm_neg, norm_one, one_pow]; norm_num)
      linarith
    exact (mul_le_mul_of_nonneg_left hpow_norm (prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
      (mul_one _)
  exact tendsto_opValMoment_freeCLT hfree hmean hvar hbound n b

end ScalarBridgeAndWitness

end ProbabilityTheory

end
