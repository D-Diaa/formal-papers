module

public import PaperLib.Analysis.OperatorSpace.TernaryRingExt

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Block-Multiplicity $W^*$-TROs on $\ell^2(\iota)$

Develops concrete block-multiplicity $W^*$-TROs on Hilbert spaces of the form $\ell^2(\iota)$
(`blockMultiplicitySubmodule`, `blockMultiplicityWStarTRO`), constructs the explicit completely
contractive projection `blockMultiplicityProj`, proves WOT density of the span of block matrix
units `blockUnit`, derives injectivity (`isInjectiveOpSpace_blockMultiplicityWStarTRO`), and
provides an infinite-dimensional witness on $\ell^2(\mathbb{N})$.

## Main declarations

- `OperatorSpace.ConcreteWStarTRO.blockMultiplicitySubmodule`,
  `OperatorSpace.ConcreteWStarTRO.blockMultiplicityWStarTRO`: block-multiplicity submodule and
  $W^*$-TRO on $\ell^2(\iota)$ associated to row and column multiplicity embeddings
  `(Σ γ, R γ × M γ) ↪ ι` and `(Σ γ, C γ × M γ) ↪ ι`.
- `OperatorSpace.ConcreteWStarTRO.blockMultiplicityProj`,
  `OperatorSpace.ConcreteWStarTRO.blockMultiplicityProj_isCompleteContraction`,
  `OperatorSpace.ConcreteWStarTRO.isInjectiveOpSpace_blockMultiplicitySubmodule`,
  `OperatorSpace.ConcreteWStarTRO.isInjectiveOpSpace_blockMultiplicityWStarTRO`: explicit
  completely contractive projection and injectivity of concrete block-multiplicity $W^*$-TROs.
- `OperatorSpace.ConcreteWStarTRO.blockUnit`, `OperatorSpace.ConcreteWStarTRO.blockUnit_adjoint`,
  `OperatorSpace.ConcreteWStarTRO.blockUnit_triple`,
  `OperatorSpace.ConcreteWStarTRO.closureWOT_span_blockUnit_eq_blockMultiplicityWStarTRO`: block
  matrix units and WOT density.
- `OperatorSpace.ConcreteWStarTRO.witness_lp_nat_blockMultiplicityWStarTRO`: infinite-dimensional
  witness `B(ℓ²(ℕ)) ⊗ I_2` on $\ell^2(\mathbb{N})$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix

namespace OperatorSpace.ConcreteWStarTRO

section Helpers

variable {ι : Type*}

private lemma lp2_norm_sq_eq_tsum (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    ‖ξ‖ ^ 2 = ∑' x : ι, ‖ξ x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ξ

private lemma lp2_summable_norm_sq (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun x : ι ↦ ‖ξ x‖ ^ 2) :=
  (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ξ).summable.congr fun x ↦ by
    simp

private lemma lp2_memℓp_of_summable {f : ι → ℂ} (hf : Summable (fun x : ι ↦ ‖f x‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hf

private lemma lp2_inner_single_left [DecidableEq ι] (x : ι) (v : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ), v⟫_ℂ = v x := by
  rw [lp.inner_single_left]; simp

private lemma lp2_norm_le_of_tsum_le {ξ : lp (fun _ : ι ↦ ℂ) 2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' x : ι, ‖ξ x‖ ^ 2 ≤ C ^ 2) : ‖ξ‖ ≤ C := by
  rw [← lp2_norm_sq_eq_tsum] at h
  exact (sq_le_sq₀ (norm_nonneg ξ) hC).mp h

private lemma lp2_single_apply_ne [DecidableEq ι] (y x : ι) (c : ℂ) (hxy : x ≠ y) :
    lp.single (E := fun _ : ι ↦ ℂ) 2 y c x = 0 := by
  rw [lp.single_apply, Pi.single_eq_of_ne hxy]

private lemma lp2_finset_sum_apply {α : Type*} (s : Finset α)
    (f : α → lp (fun _ : ι ↦ ℂ) 2) (x : ι) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Coordinate-subset projection `P_s` on `ℓ²(ι)` restricting vectors to `s : Set ι`. -/
private def lp2Mask (s : Set ι) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  classical
  have hsum : ∀ ξ : lp (fun _ : ι ↦ ℂ) 2,
      Summable (fun x : ι ↦ ‖if x ∈ s then ξ x else 0‖ ^ 2) := fun ξ ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun x ↦ by split_ifs <;> [exact le_rfl; exact by simp])
      (lp2_summable_norm_sq ξ)
  refine LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun x ↦ if x ∈ s then ξ x else 0, lp2_memℓp_of_summable (hsum ξ)⟩
      map_add' := fun ξ η ↦ by
        ext x
        change (if x ∈ s then ξ x + η x else 0) =
          (if x ∈ s then ξ x else 0) + (if x ∈ s then η x else 0)
        split_ifs <;> simp
      map_smul' := fun c ξ ↦ by
        ext x
        change (if x ∈ s then c * ξ x else 0) = c * (if x ∈ s then ξ x else 0)
        split_ifs <;> simp }
    1 (fun ξ ↦ by
      rw [one_mul]; refine lp2_norm_le_of_tsum_le (norm_nonneg ξ) ?_
      rw [lp2_norm_sq_eq_tsum]
      refine (hsum ξ).tsum_le_tsum (fun x ↦ ?_) (lp2_summable_norm_sq ξ)
      change ‖if x ∈ s then ξ x else 0‖ ^ 2 ≤ ‖ξ x‖ ^ 2
      split_ifs <;> [exact le_rfl; exact by simp])

private lemma lp2Mask_apply (s : Set ι) (ξ : lp (fun _ : ι ↦ ℂ) 2) (x : ι) [Decidable (x ∈ s)] :
    (lp2Mask s ξ) x = if x ∈ s then ξ x else 0 := by
  change (@ite ℂ (x ∈ s) (Classical.propDecidable _) (ξ x) 0) = _
  split_ifs <;> rfl

private lemma lp2Mask_norm_le (s : Set ι) (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    ‖lp2Mask s ξ‖ ≤ ‖ξ‖ := by
  classical
  refine lp2_norm_le_of_tsum_le (norm_nonneg ξ) ?_
  rw [lp2_norm_sq_eq_tsum]
  refine (lp2_summable_norm_sq _).tsum_le_tsum (fun x ↦ ?_) (lp2_summable_norm_sq ξ)
  rw [lp2Mask_apply]; split_ifs <;> [exact le_rfl; exact by simp]

private lemma lp2Mask_apply_single [DecidableEq ι] (s : Set ι) (x : ι) [Decidable (x ∈ s)] :
    lp2Mask s (lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ)) =
      if x ∈ s then lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ) else 0 := by
  classical
  ext z; rw [lp2Mask_apply]
  by_cases hzx : z = x
  · subst hzx; split_ifs <;> simp
  · by_cases hxs : x ∈ s
    · simp only [hxs, ↓reduceIte, lp2_single_apply_ne _ _ _ hzx]; split_ifs <;> rfl
    · simp only [hxs, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply, ite_eq_right_iff]
      intro _; exact lp2_single_apply_ne _ _ _ hzx

private lemma lp2Mask_adjoint (s : Set ι) : (lp2Mask s).adjoint = lp2Mask s := by
  classical
  ext ξ x
  change ((lp2Mask s).adjoint ξ) x = (lp2Mask s ξ) x
  rw [← lp2_inner_single_left x, ContinuousLinearMap.adjoint_inner_right, lp2Mask_apply_single]
  split_ifs with hx
  · rw [lp2_inner_single_left, lp2Mask_apply]; simp only [hx, ↓reduceIte]
  · rw [inner_zero_left, lp2Mask_apply]; simp only [hx, ↓reduceIte]

/-- Partial isometry on `ℓ²(ι)` induced by two injections `eR eC : α ↪ ι`, sending coordinate
`eC a` to coordinate `eR a` and zero elsewhere. -/
private def lp2Shift {α : Type*} (eR eC : α ↪ ι) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  classical
  let f : lp (fun _ : ι ↦ ℂ) 2 → (ι → ℂ) := fun ξ x ↦
    if h : ∃ a : α, x = eR a then ξ (eC h.choose) else 0
  have hmem : ∀ ξ : lp (fun _ : ι ↦ ℂ) 2,
      Summable (fun x : ι ↦ ‖f ξ x‖ ^ 2) ∧
      ∑' x : ι, ‖f ξ x‖ ^ 2 = ∑' a : α, ‖ξ (eC a)‖ ^ 2 := fun ξ ↦ by
    have hsumA : Summable (fun a : α ↦ ‖ξ (eC a)‖ ^ 2) :=
      (lp2_summable_norm_sq ξ).comp_injective eC.injective
    have hzero : ∀ x ∉ Set.range eR, ‖f ξ x‖ ^ 2 = 0 := fun x hx ↦ by
      have hno : ¬ ∃ a : α, x = eR a := fun ⟨a, h⟩ ↦ hx ⟨a, h.symm⟩
      simp [f, hno]
    have hcomp : ∀ a : α, ‖f ξ (eR a)‖ ^ 2 = ‖ξ (eC a)‖ ^ 2 := fun a ↦ by
      have hex : ∃ a' : α, eR a = eR a' := ⟨a, rfl⟩
      have hch : hex.choose = a := eR.injective hex.choose_spec.symm
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hex), hch]
    have hsum_f : Summable (fun x : ι ↦ ‖f ξ x‖ ^ 2) := by
      rw [← eR.injective.summable_iff hzero]
      simpa [Function.comp_def, hcomp] using hsumA
    have htsum : ∑' x : ι, ‖f ξ x‖ ^ 2 = ∑' a : α, ‖ξ (eC a)‖ ^ 2 := by
      have hsupp : Function.support (fun x : ι ↦ ‖f ξ x‖ ^ 2) ⊆ Set.range eR := fun x hx ↦ by
        by_contra hnot; exact hx (hzero x hnot)
      rw [← eR.injective.tsum_eq hsupp]; exact tsum_congr hcomp
    exact ⟨hsum_f, htsum⟩
  refine LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨f ξ, lp2_memℓp_of_summable (hmem ξ).1⟩
      map_add' := fun ξ η ↦ by
        ext x; change f (ξ + η) x = f ξ x + f η x; simp only [f]; split_ifs <;> simp
      map_smul' := fun a ξ ↦ by
        ext x; change f (a • ξ) x = a * f ξ x; simp only [f]; split_ifs <;> simp }
    1 (fun ξ ↦ by
      rw [one_mul]; refine lp2_norm_le_of_tsum_le (norm_nonneg ξ) ?_
      change ∑' x : ι, ‖f ξ x‖ ^ 2 ≤ ‖ξ‖ ^ 2
      rw [(hmem ξ).2, lp2_norm_sq_eq_tsum]
      exact Summable.tsum_le_tsum_of_inj eC eC.injective
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
        ((lp2_summable_norm_sq ξ).comp_injective eC.injective) (lp2_summable_norm_sq ξ))

private lemma lp2Shift_apply_eq {α : Type*} (eR eC : α ↪ ι) (ξ : lp (fun _ : ι ↦ ℂ) 2) (a : α) :
    lp2Shift eR eC ξ (eR a) = ξ (eC a) := by
  classical
  have hex : ∃ a' : α, eR a = eR a' := ⟨a, rfl⟩
  have hch : hex.choose = a := eR.injective hex.choose_spec.symm
  change (if h : ∃ a' : α, eR a = eR a' then ξ (eC h.choose) else 0) = ξ (eC a)
  rw [dite_eq_left_of_eq_true (eq_true hex), hch]

private lemma lp2Shift_apply_not_range {α : Type*} (eR eC : α ↪ ι) (ξ : lp (fun _ : ι ↦ ℂ) 2)
    {x : ι} (hx : x ∉ Set.range eR) : lp2Shift eR eC ξ x = 0 := by
  classical
  have hno : ¬ ∃ a : α, x = eR a := fun ⟨a, h⟩ ↦ hx ⟨a, h.symm⟩
  change (if h : ∃ a : α, x = eR a then ξ (eC h.choose) else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false hno)]

private lemma lp2Shift_norm_sq_eq {α : Type*} (eR eC : α ↪ ι) (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    ‖lp2Shift eR eC ξ‖ ^ 2 = ∑' a : α, ‖ξ (eC a)‖ ^ 2 := by
  rw [lp2_norm_sq_eq_tsum]
  have hsupp : Function.support (fun x : ι ↦ ‖lp2Shift eR eC ξ x‖ ^ 2) ⊆ Set.range eR := by
    intro x hx; by_contra hnot
    change ‖lp2Shift eR eC ξ x‖ ^ 2 ≠ 0 at hx
    rw [lp2Shift_apply_not_range eR eC ξ hnot] at hx
    simp at hx
  rw [← eR.injective.tsum_eq hsupp]
  exact tsum_congr fun a ↦ by rw [lp2Shift_apply_eq]

private lemma lp2Shift_apply_single [DecidableEq ι] {α : Type*} (eR eC : α ↪ ι) (y : ι)
    [Decidable (∃ a : α, y = eC a)] :
    lp2Shift eR eC (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ)) =
      if h : ∃ a : α, y = eC a then
        lp.single (E := fun _ : ι ↦ ℂ) 2 (eR h.choose) (1 : ℂ)
      else 0 := by
  classical
  ext x
  by_cases hy : ∃ a : α, y = eC a
  · rcases hy with ⟨a, rfl⟩
    have hy' : ∃ a' : α, eC a = eC a' := ⟨a, rfl⟩
    have hch : hy'.choose = a := eC.injective hy'.choose_spec.symm
    rw [dite_eq_left_of_eq_true (eq_true hy'), hch]
    by_cases hx : x ∈ Set.range eR
    · rcases hx with ⟨a', rfl⟩
      rw [lp2Shift_apply_eq]
      by_cases haa : a' = a
      · subst haa; simp
      · rw [lp2_single_apply_ne _ _ _ (fun h ↦ haa (eC.injective h)),
          lp2_single_apply_ne _ _ _ (fun h ↦ haa (eR.injective h))]
    · rw [lp2Shift_apply_not_range eR eC _ hx,
        lp2_single_apply_ne _ _ _ (fun h ↦ hx ⟨a, h.symm⟩)]
  · rw [dite_eq_right_of_eq_false (eq_false hy), lp.coeFn_zero, Pi.zero_apply]
    by_cases hx : x ∈ Set.range eR
    · rcases hx with ⟨a, rfl⟩
      rw [lp2Shift_apply_eq, lp2_single_apply_ne _ _ _ (fun h ↦ hy ⟨a, h.symm⟩)]
    · exact lp2Shift_apply_not_range eR eC _ hx

private lemma clm_ext_lp2_single [DecidableEq ι]
    {S T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ x y : ι,
      ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
        S (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ =
      ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
        T (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ) : S = T := by
  have hsingle : ∀ (U : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
      (ξ : lp (fun _ : ι ↦ ℂ) 2),
      HasSum (fun y : ι ↦ ξ y • U (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))) (U ξ) :=
    fun U ξ ↦ by
      refine ((lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) ξ).map U U.continuous).congr_fun
        fun y ↦ ?_
      have hs : lp.single (E := fun _ : ι ↦ ℂ) 2 y (ξ y) =
          ξ y • lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ) := by
        ext z; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hzy : z = y
        · subst hzy; simp
        · simp only [lp.single_apply, Pi.single_eq_of_ne hzy, mul_zero]
      simp only [Function.comp_def, hs, map_smul]
  have hcoord : ∀ y : ι, S (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ)) =
      T (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ)) := fun y ↦ by
    ext z; rw [← lp2_inner_single_left z, ← lp2_inner_single_left z]; exact h z y
  ext ξ x
  have heq : S ξ = T ξ :=
    ((hsingle S ξ).congr_fun fun y ↦ by rw [hcoord y]).unique (hsingle T ξ)
  exact congrArg (fun v : lp (fun _ : ι ↦ ℂ) 2 ↦ v x) heq

/-- Approximating the mask `lp2Mask (Set.range embed)` in `ℓ²`-norm monotonically over all
finite supersets `K ⊇ K₀`. -/
private lemma exists_finset_mask_approx_single {Γ : Type*} {A M : Γ → Type*}
    (embed : (Σ γ : Γ, A γ × M γ) ↪ ι) (ξ : lp (fun _ : ι ↦ ℂ) 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : Finset (Σ γ : Γ, A γ), ∀ K : Finset (Σ γ : Γ, A γ), K₀ ⊆ K →
      ‖lp2Mask {x | ∃ (γ : Γ) (a : A γ) (m : M γ), ⟨γ, a⟩ ∈ K ∧ x = embed ⟨γ, a, m⟩} ξ -
        lp2Mask (Set.range embed) ξ‖ < δ := by
  classical
  let maskSet (K : Finset (Σ γ : Γ, A γ)) : Set ι :=
    {x | ∃ (γ : Γ) (a : A γ) (m : M γ), ⟨γ, a⟩ ∈ K ∧ x = embed ⟨γ, a, m⟩}
  have hsum : Summable (fun p : (Σ γ : Γ, A γ × M γ) ↦ ‖ξ (embed p)‖ ^ 2) :=
    (lp2_summable_norm_sq ξ).comp_injective embed.injective
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum.hasSum (δ ^ 2) (sq_pos_of_pos hδ))
  let K₀ := S.image fun p : (Σ γ : Γ, A γ × M γ) ↦ (⟨p.1, p.2.1⟩ : Σ γ : Γ, A γ)
  refine ⟨K₀, fun K hK ↦ (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ?_⟩
  rw [lp2_norm_sq_eq_tsum]
  have hsupp : Function.support (fun x : ι ↦
      ‖(lp2Mask (maskSet K) ξ - lp2Mask (Set.range embed) ξ) x‖ ^ 2) ⊆ Set.range embed := by
    intro x hx; by_contra hnot
    have hnotK : x ∉ maskSet K := fun ⟨γ, a, m, _, h⟩ ↦ hnot ⟨⟨γ, a, m⟩, h.symm⟩
    exact hx (by simp [lp2Mask_apply, hnotK, hnot])
  rw [← embed.injective.tsum_eq hsupp]
  have hsum_c : Summable (fun p : (Σ γ : Γ, A γ × M γ) ↦
      if p ∈ S then (0 : ℝ) else ‖ξ (embed p)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum
  have hsum_diff : Summable (fun p : (Σ γ : Γ, A γ × M γ) ↦
      ‖(lp2Mask (maskSet K) ξ - lp2Mask (Set.range embed) ξ) (embed p)‖ ^ 2) :=
    (lp2_summable_norm_sq (lp2Mask (maskSet K) ξ - lp2Mask (Set.range embed) ξ)).comp_injective
      embed.injective
  have hle := hsum_diff.tsum_le_tsum (fun p ↦ by
      have hpR : embed p ∈ Set.range embed := ⟨p, rfl⟩
      simp only [lp.coeFn_sub, Pi.sub_apply, lp2Mask_apply, hpR, ↓reduceIte]
      by_cases hpS : p ∈ S
      · have hpK : embed p ∈ maskSet K :=
          ⟨p.1, p.2.1, p.2.2, hK (Finset.mem_image_of_mem _ hpS), rfl⟩
        simp [hpK, hpS]
      · simp only [hpS, ↓reduceIte]; split_ifs <;> simp) hsum_c
  have hsplit : (∑ p ∈ S, ‖ξ (embed p)‖ ^ 2) +
      ∑' p : (Σ γ : Γ, A γ × M γ), (if p ∈ S then (0 : ℝ) else ‖ξ (embed p)‖ ^ 2) =
      ∑' p : (Σ γ : Γ, A γ × M γ), ‖ξ (embed p)‖ ^ 2 := by
    have hfin : (∑' p : (Σ γ : Γ, A γ × M γ), if p ∈ S then ‖ξ (embed p)‖ ^ 2 else 0) =
        ∑ p ∈ S, ‖ξ (embed p)‖ ^ 2 := by
      rw [tsum_eq_sum (s := S) (fun p hp ↦ by simp [hp])]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
    rw [← hfin, ← Summable.tsum_add
      (summable_of_ne_finset_zero (s := S) fun p hp ↦ by simp [hp]) hsum_c]
    exact tsum_congr fun p ↦ by split_ifs <;> ring
  have hdist := hS S le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum S fun _ _ ↦ sq_nonneg _))]
    at hdist
  linarith

end Helpers

section BlockTheory

universe u

variable {ι Γ : Type u} {R C M : Γ → Type u}
  (rowEmbed : (Σ γ : Γ, R γ × M γ) ↪ ι)
  (colEmbed : (Σ γ : Γ, C γ × M γ) ↪ ι)

/-- The concrete block-multiplicity operator submodule on `ℓ²(ι)` associated to row embedding
`rowEmbed : (Σ γ, R γ × M γ) ↪ ι` and column embedding `colEmbed : (Σ γ, C γ × M γ) ↪ ι`:
operators whose matrix entries vanish outside matching `(γ, m)` blocks and are independent of the
multiplicity index `m : M γ` inside each block. -/
def blockMultiplicitySubmodule [DecidableEq ι] :
    Submodule ℂ (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) where
  carrier :=
    {T | (∀ x y : ι,
            ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
              T (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ ≠ 0 →
            ∃ γ r c m, x = rowEmbed ⟨γ, r, m⟩ ∧ y = colEmbed ⟨γ, c, m⟩) ∧
         (∀ γ r c m m',
            ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m⟩) (1 : ℂ),
              T (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ, c, m⟩) (1 : ℂ))⟫_ℂ =
            ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m'⟩) (1 : ℂ),
              T (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ, c, m'⟩) (1 : ℂ))⟫_ℂ)}
  add_mem' {S T} hS hT := by
    refine ⟨fun x y hne ↦ ?_, fun γ r c m m' ↦ ?_⟩
    · rw [add_apply, inner_add_right] at hne
      by_cases h1 : ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
          S (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ ≠ 0
      · exact hS.1 x y h1
      · push Not at h1; rw [h1, zero_add] at hne; exact hT.1 x y hne
    · simp only [add_apply, inner_add_right, hS.2 γ r c m m', hT.2 γ r c m m']
  zero_mem' := ⟨fun _ _ h ↦ by simp at h, fun _ _ _ _ _ ↦ by simp⟩
  smul_mem' c {T} hT :=
    ⟨fun x y hne ↦ hT.1 x y (fun hz ↦ by
        rw [smul_apply, inner_smul_right, hz, mul_zero] at hne
        exact hne rfl),
     fun γ r c' m m' ↦ by simp only [smul_apply, inner_smul_right, hT.2 γ r c' m m']⟩

@[simp] theorem mem_blockMultiplicitySubmodule_iff [DecidableEq ι]
    {T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} :
    T ∈ blockMultiplicitySubmodule rowEmbed colEmbed ↔
      (∀ x y : ι,
        ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
          T (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ ≠ 0 →
        ∃ γ r c m, x = rowEmbed ⟨γ, r, m⟩ ∧ y = colEmbed ⟨γ, c, m⟩) ∧
      (∀ γ r c m m',
        ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m⟩) (1 : ℂ),
          T (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ, c, m⟩) (1 : ℂ))⟫_ℂ =
        ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m'⟩) (1 : ℂ),
          T (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ, c, m'⟩) (1 : ℂ))⟫_ℂ) :=
  Iff.rfl

/-- The block-multiplicity operator submodule is closed in the weak operator topology. -/
theorem isClosed_wot_blockMultiplicitySubmodule [DecidableEq ι] :
    IsClosed (ContinuousLinearMapWOT.ofCLM ''
      (blockMultiplicitySubmodule rowEmbed colEmbed :
        Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2))) := by
  let P := {p : ι × ι // ¬ ∃ γ r c m, p.1 = rowEmbed ⟨γ, r, m⟩ ∧ p.2 = colEmbed ⟨γ, c, m⟩}
  let Q := Σ γ : Γ, R γ × C γ × M γ × M γ
  have heq : ContinuousLinearMapWOT.ofCLM ''
      (blockMultiplicitySubmodule rowEmbed colEmbed :
        Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)) =
      (⋂ p : P,
        {A : lp (fun _ : ι ↦ ℂ) 2 →WOT[ℂ] lp (fun _ : ι ↦ ℂ) 2 |
          ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 p.1.1 (1 : ℂ),
            A (lp.single (E := fun _ : ι ↦ ℂ) 2 p.1.2 (1 : ℂ))⟫_ℂ = 0}) ∩
      (⋂ q : Q,
        {A : lp (fun _ : ι ↦ ℂ) 2 →WOT[ℂ] lp (fun _ : ι ↦ ℂ) 2 |
          ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨q.1, q.2.1, q.2.2.2.1⟩) (1 : ℂ),
            A (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨q.1, q.2.2.1, q.2.2.2.1⟩)
              (1 : ℂ))⟫_ℂ =
          ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨q.1, q.2.1, q.2.2.2.2⟩) (1 : ℂ),
            A (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨q.1, q.2.2.1, q.2.2.2.2⟩)
              (1 : ℂ))⟫_ℂ}) := by
    ext A; obtain ⟨T, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
    simp only [Set.mem_image, SetLike.mem_coe, ContinuousLinearMapWOT.ofCLM_injective.eq_iff,
      exists_eq_right, mem_blockMultiplicitySubmodule_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, ContinuousLinearMapWOT.ofCLM_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun p ↦ by by_contra hne; exact p.2 (h1 p.1.1 p.1.2 hne),
        fun q ↦ h2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun x y hne ↦ by by_contra hnot; exact hne (h1 ⟨(x, y), hnot⟩),
        fun γ r c m m' ↦ h2 ⟨γ, r, c, m, m'⟩⟩
  rw [heq]
  refine (isClosed_iInter fun p : P ↦ isClosed_eq
      (ContinuousLinearMapWOT.continuous_inner_apply
        (continuous_id : Continuous (fun A : lp (fun _ : ι ↦ ℂ) 2 →WOT[ℂ] lp (fun _ : ι ↦ ℂ) 2 ↦ A))
        (lp.single (E := fun _ : ι ↦ ℂ) 2 p.1.2 (1 : ℂ))
        (lp.single (E := fun _ : ι ↦ ℂ) 2 p.1.1 (1 : ℂ))) continuous_const).inter
    (isClosed_iInter fun q : Q ↦ isClosed_eq
      (ContinuousLinearMapWOT.continuous_inner_apply
        (continuous_id : Continuous (fun A : lp (fun _ : ι ↦ ℂ) 2 →WOT[ℂ] lp (fun _ : ι ↦ ℂ) 2 ↦ A))
        (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨q.1, q.2.2.1, q.2.2.2.1⟩) (1 : ℂ))
        (lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨q.1, q.2.1, q.2.2.2.1⟩) (1 : ℂ)))
      (ContinuousLinearMapWOT.continuous_inner_apply
        (continuous_id : Continuous (fun A : lp (fun _ : ι ↦ ℂ) 2 →WOT[ℂ] lp (fun _ : ι ↦ ℂ) 2 ↦ A))
        (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨q.1, q.2.2.1, q.2.2.2.2⟩) (1 : ℂ))
        (lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨q.1, q.2.1, q.2.2.2.2⟩) (1 : ℂ))))

private def colSliceEmbed (γ : Γ) (m : M γ) : C γ ↪ ι :=
  ⟨fun c ↦ colEmbed ⟨γ, c, m⟩, fun _ _ h ↦ by have h' := colEmbed.injective h; cases h'; rfl⟩

private def rowSliceEmbed (γ : Γ) (m : M γ) : R γ ↪ ι :=
  ⟨fun r ↦ rowEmbed ⟨γ, r, m⟩, fun _ _ h ↦ by have h' := rowEmbed.injective h; cases h'; rfl⟩

/-- Partial-isometry slice moving the `(γ, m)` column copy to the representative `(γ, m₀ γ)` copy
for `m₀ γ := (hM γ).some`. -/
private def sliceCol (hM : ∀ γ, Nonempty (M γ)) (γ : Γ) (m : M γ) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  lp2Shift (colSliceEmbed colEmbed γ (hM γ).some) (colSliceEmbed colEmbed γ m)

private lemma tsum_sliceCol_norm_sq_le (hM : ∀ γ, Nonempty (M γ))
    (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun p : (Σ γ : Γ, M γ) ↦ ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2) ∧
    ∑' p : (Σ γ : Γ, M γ), ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have hsum_all : Summable (fun q : (Σ γ : Γ, C γ × M γ) ↦ ‖ξ (colEmbed q)‖ ^ 2) :=
    (lp2_summable_norm_sq ξ).comp_injective colEmbed.injective
  let e : (Σ p : (Σ γ : Γ, M γ), C p.1) ≃ (Σ γ : Γ, C γ × M γ) :=
    ⟨fun ⟨⟨γ, m⟩, c⟩ ↦ ⟨γ, c, m⟩, fun ⟨γ, c, m⟩ ↦ ⟨⟨γ, m⟩, c⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hsum_sig : Summable (fun q : (Σ p : (Σ γ : Γ, M γ), C p.1) ↦ ‖ξ (colEmbed (e q))‖ ^ 2) :=
    hsum_all.comp_injective e.injective
  have htsum_eq : ∑' p : (Σ γ : Γ, M γ), ∑' c : C p.1, ‖ξ (colEmbed ⟨p.1, c, p.2⟩)‖ ^ 2 =
      ∑' q : (Σ γ : Γ, C γ × M γ), ‖ξ (colEmbed q)‖ ^ 2 := by
    rw [← e.tsum_eq (fun q ↦ ‖ξ (colEmbed q)‖ ^ 2)]
    exact (Summable.tsum_sigma' (fun p ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig).symm
  have hle : ∑' q : (Σ γ : Γ, C γ × M γ), ‖ξ (colEmbed q)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum]
    exact Summable.tsum_le_tsum_of_inj colEmbed colEmbed.injective
      (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hsum_all (lp2_summable_norm_sq ξ)
  have hnorm : ∀ p : (Σ γ : Γ, M γ),
      ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2 = ∑' c : C p.1, ‖ξ (colEmbed ⟨p.1, c, p.2⟩)‖ ^ 2 :=
    fun p ↦ lp2Shift_norm_sq_eq _ _ ξ
  simp_rw [hnorm]
  exact ⟨hsum_sig.sigma, htsum_eq.le.trans hle⟩

private def blockProjEval (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (ξ : lp (fun _ : ι ↦ ℂ) 2) (x : ι) : ℂ := by
  classical
  exact if h : ∃ p : (Σ γ : Γ, R γ × M γ), x = rowEmbed p then
    (T (sliceCol colEmbed hM h.choose.1 h.choose.2.2 ξ))
      (rowEmbed ⟨h.choose.1, h.choose.2.1, (hM h.choose.1).some⟩)
  else 0

private lemma blockProjEval_rowEmbed (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (ξ : lp (fun _ : ι ↦ ℂ) 2) (γ : Γ) (r : R γ) (m : M γ) :
    blockProjEval rowEmbed colEmbed hM T ξ (rowEmbed ⟨γ, r, m⟩) =
      (T (sliceCol colEmbed hM γ m ξ)) (rowEmbed ⟨γ, r, (hM γ).some⟩) := by
  classical
  unfold blockProjEval
  have hex : ∃ p : (Σ γ' : Γ, R γ' × M γ'), rowEmbed ⟨γ, r, m⟩ = rowEmbed p := ⟨⟨γ, r, m⟩, rfl⟩
  have hch : hex.choose = ⟨γ, r, m⟩ := rowEmbed.injective hex.choose_spec.symm
  have hfn : ∀ p : (Σ γ' : Γ, R γ' × M γ'), p = ⟨γ, r, m⟩ →
      (T (sliceCol colEmbed hM p.1 p.2.2 ξ)) (rowEmbed ⟨p.1, p.2.1, (hM p.1).some⟩) =
      (T (sliceCol colEmbed hM γ m ξ)) (rowEmbed ⟨γ, r, (hM γ).some⟩) := by
    rintro _ rfl; rfl
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hfn _ hch

private lemma blockProjEval_not_range (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (ξ : lp (fun _ : ι ↦ ℂ) 2) {x : ι} (hx : x ∉ Set.range rowEmbed) :
    blockProjEval rowEmbed colEmbed hM T ξ x = 0 := by
  classical
  unfold blockProjEval
  have hno : ¬ ∃ p : (Σ γ : Γ, R γ × M γ), x = rowEmbed p := fun ⟨p, h⟩ ↦ hx ⟨p, h.symm⟩
  exact dite_eq_right_of_eq_false (eq_false hno)

private lemma blockProjEval_summable_and_bound (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (ξ : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun x : ι ↦ ‖blockProjEval rowEmbed colEmbed hM T ξ x‖ ^ 2) ∧
    ∑' x : ι, ‖blockProjEval rowEmbed colEmbed hM T ξ x‖ ^ 2 ≤ (‖T‖ * ‖ξ‖) ^ 2 := by
  have hsl := tsum_sliceCol_norm_sq_le colEmbed hM ξ
  let g : (Σ p : (Σ γ : Γ, M γ), R p.1) → ℝ := fun ⟨p, r⟩ ↦
    ‖(T (sliceCol colEmbed hM p.1 p.2 ξ)) (rowEmbed ⟨p.1, r, (hM p.1).some⟩)‖ ^ 2
  have hfiber : ∀ p : (Σ γ : Γ, M γ),
      Summable (fun r : R p.1 ↦ g ⟨p, r⟩) ∧
      ∑' r : R p.1, g ⟨p, r⟩ ≤ ‖T‖ ^ 2 * ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2 := fun p ↦ by
    let eR := rowSliceEmbed rowEmbed p.1 (hM p.1).some
    have hsumR := (lp2_summable_norm_sq (T (sliceCol colEmbed hM p.1 p.2 ξ))).comp_injective
      eR.injective
    refine ⟨hsumR, ?_⟩
    have h1 : ∑' r : R p.1, g ⟨p, r⟩ ≤ ‖T (sliceCol colEmbed hM p.1 p.2 ξ)‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum]
      exact Summable.tsum_le_tsum_of_inj eR eR.injective
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hsumR (lp2_summable_norm_sq _)
    have h2 : ‖T (sliceCol colEmbed hM p.1 p.2 ξ)‖ ^ 2 ≤
        ‖T‖ ^ 2 * ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (T.le_opNorm _)
    exact h1.trans h2
  have hsum_out : Summable (fun p : (Σ γ : Γ, M γ) ↦ ∑' r : R p.1, g ⟨p, r⟩) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun p ↦ (hfiber p).2) (hsl.1.mul_left (‖T‖ ^ 2))
  have hsum_sig : Summable g := by
    classical
    refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ∑' p, ∑' r : R p.1, g ⟨p, r⟩) fun s ↦ ?_
    let sP := s.image Sigma.fst
    calc ∑ q ∈ s, g q
        = ∑ p ∈ sP, ∑ q ∈ s.filter (fun q ↦ q.1 = p), g q :=
          (Finset.sum_fiberwise_of_maps_to (s := s) (g := Sigma.fst) (t := sP)
            (fun q hq ↦ Finset.mem_image_of_mem _ hq) g).symm
      _ ≤ ∑ p ∈ sP, ∑' r : R p.1, g ⟨p, r⟩ := Finset.sum_le_sum fun p _ ↦ by
          let t : Finset (R p.1) := (s.filter (fun q ↦ q.1 = p)).attach.image
            fun ⟨q, hq⟩ ↦ (Finset.mem_filter.mp hq).2 ▸ q.2
          have hsum_eq : ∑ q ∈ s.filter (fun q ↦ q.1 = p), g q ≤ ∑ r ∈ t, g ⟨p, r⟩ := by
            rw [← Finset.sum_attach (s.filter (fun q ↦ q.1 = p)), Finset.sum_image]
            · refine Finset.sum_le_sum fun ⟨⟨p₁, r₁⟩, h₁⟩ _ ↦ ?_
              have hp₁ : p₁ = p := (Finset.mem_filter.mp h₁).2; subst hp₁; exact le_rfl
            · rintro ⟨⟨p₁, r₁⟩, h₁⟩ _ ⟨⟨p₂, r₂⟩, h₂⟩ _ heq
              have hp₁ : p₁ = p := (Finset.mem_filter.mp h₁).2
              have hp₂ : p₂ = p := (Finset.mem_filter.mp h₂).2
              subst hp₁; subst hp₂; simp only at heq; subst heq; rfl
          exact hsum_eq.trans ((hfiber p).1.sum_le_tsum t fun _ _ ↦ sq_nonneg _)
      _ ≤ ∑' p, ∑' r : R p.1, g ⟨p, r⟩ :=
          hsum_out.sum_le_tsum sP fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  let e : (Σ p : (Σ γ : Γ, M γ), R p.1) ≃ (Σ γ : Γ, R γ × M γ) :=
    ⟨fun ⟨⟨γ, m⟩, r⟩ ↦ ⟨γ, r, m⟩, fun ⟨γ, r, m⟩ ↦ ⟨⟨γ, m⟩, r⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hinj : Function.Injective (rowEmbed ∘ e) := rowEmbed.injective.comp e.injective
  have hzero : ∀ x ∉ Set.range (rowEmbed ∘ e),
      ‖blockProjEval rowEmbed colEmbed hM T ξ x‖ ^ 2 = 0 := fun x hx ↦ by
    have hnotR : x ∉ Set.range rowEmbed := fun ⟨p, h⟩ ↦ hx ⟨e.symm p, by simp [h]⟩
    rw [blockProjEval_not_range rowEmbed colEmbed hM T ξ hnotR]; simp
  have hcomp : ∀ q, ‖blockProjEval rowEmbed colEmbed hM T ξ (rowEmbed (e q))‖ ^ 2 = g q := by
    rintro ⟨⟨γ, m⟩, r⟩
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (blockProjEval_rowEmbed rowEmbed colEmbed hM T ξ γ r m)
  have hsum_x : Summable (fun x : ι ↦ ‖blockProjEval rowEmbed colEmbed hM T ξ x‖ ^ 2) := by
    rw [← hinj.summable_iff hzero]; simpa [Function.comp_def, hcomp] using hsum_sig
  have hsupp : Function.support (fun x : ι ↦ ‖blockProjEval rowEmbed colEmbed hM T ξ x‖ ^ 2) ⊆
      Set.range (rowEmbed ∘ e) := fun x hx ↦ by by_contra hnot; exact hx (hzero x hnot)
  have htsum_eq : ∑' q, ‖(blockProjEval rowEmbed colEmbed hM T ξ) ((rowEmbed ∘ e) q)‖ ^ 2 =
      ∑' p, ∑' r : R p.1, g ⟨p, r⟩ := by
    have hcomp_sum : Summable (fun q ↦
        ‖(blockProjEval rowEmbed colEmbed hM T ξ) ((rowEmbed ∘ e) q)‖ ^ 2) := by
      simpa [Function.comp_def, hcomp] using hsum_sig
    exact (Summable.tsum_sigma' (fun p ↦ hcomp_sum.comp_injective sigma_mk_injective)
      hcomp_sum).trans (tsum_congr fun p ↦ tsum_congr fun r ↦ hcomp ⟨p, r⟩)
  refine ⟨hsum_x, ?_⟩
  rw [← hinj.tsum_eq hsupp, htsum_eq, mul_pow]
  calc ∑' p : (Σ γ : Γ, M γ), ∑' r : R p.1, g ⟨p, r⟩
      ≤ ∑' p : (Σ γ : Γ, M γ), ‖T‖ ^ 2 * ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2 :=
        hsum_out.tsum_le_tsum (fun p ↦ (hfiber p).2) (hsl.1.mul_left _)
    _ = ‖T‖ ^ 2 * ∑' p : (Σ γ : Γ, M γ), ‖sliceCol colEmbed hM p.1 p.2 ξ‖ ^ 2 := tsum_mul_left
    _ ≤ ‖T‖ ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hsl.2 (sq_nonneg _)

/-- The canonical completely contractive projection from `B(ℓ²(ι))` onto
`blockMultiplicitySubmodule rowEmbed colEmbed`, copying the `(γ, m₀ γ)` corner of each block
diagonally across all multiplicity indices `m : M γ`. -/
def blockMultiplicityProj (hM : ∀ γ, Nonempty (M γ)) :
    (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) →L[ℂ]
      (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :=
  let mkOp (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
      lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ ⟨blockProjEval rowEmbed colEmbed hM T ξ,
          lp2_memℓp_of_summable (blockProjEval_summable_and_bound rowEmbed colEmbed hM T ξ).1⟩
        map_add' := fun ξ η ↦ by
          ext x
          change blockProjEval rowEmbed colEmbed hM T (ξ + η) x =
            blockProjEval rowEmbed colEmbed hM T ξ x + blockProjEval rowEmbed colEmbed hM T η x
          by_cases hx : x ∈ Set.range rowEmbed
          · rcases hx with ⟨⟨γ, r, m⟩, rfl⟩
            simp only [blockProjEval_rowEmbed, map_add, lp.coeFn_add, Pi.add_apply]
          · simp only [blockProjEval_not_range rowEmbed colEmbed hM _ _ hx, add_zero]
        map_smul' := fun c ξ ↦ by
          ext x
          change blockProjEval rowEmbed colEmbed hM T (c • ξ) x =
            c * blockProjEval rowEmbed colEmbed hM T ξ x
          by_cases hx : x ∈ Set.range rowEmbed
          · rcases hx with ⟨⟨γ, r, m⟩, rfl⟩
            simp only [blockProjEval_rowEmbed, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          · simp only [blockProjEval_not_range rowEmbed colEmbed hM _ _ hx, mul_zero] }
      ‖T‖ (fun ξ ↦ lp2_norm_le_of_tsum_le (mul_nonneg (norm_nonneg T) (norm_nonneg ξ))
        (blockProjEval_summable_and_bound rowEmbed colEmbed hM T ξ).2)
  LinearMap.mkContinuous
    { toFun := mkOp
      map_add' := fun S T ↦ by
        ext ξ x
        change blockProjEval rowEmbed colEmbed hM (S + T) ξ x =
          blockProjEval rowEmbed colEmbed hM S ξ x + blockProjEval rowEmbed colEmbed hM T ξ x
        by_cases hx : x ∈ Set.range rowEmbed
        · rcases hx with ⟨⟨γ, r, m⟩, rfl⟩
          simp only [blockProjEval_rowEmbed, add_apply, lp.coeFn_add, Pi.add_apply]
        · simp only [blockProjEval_not_range rowEmbed colEmbed hM _ _ hx, add_zero]
      map_smul' := fun c T ↦ by
        ext ξ x
        change blockProjEval rowEmbed colEmbed hM (c • T) ξ x =
          c * blockProjEval rowEmbed colEmbed hM T ξ x
        by_cases hx : x ∈ Set.range rowEmbed
        · rcases hx with ⟨⟨γ, r, m⟩, rfl⟩
          simp only [blockProjEval_rowEmbed, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        · simp only [blockProjEval_not_range rowEmbed colEmbed hM _ _ hx, mul_zero] }
    1 (fun T ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦
        lp2_norm_le_of_tsum_le (mul_nonneg (norm_nonneg T) (norm_nonneg ξ))
          (blockProjEval_summable_and_bound rowEmbed colEmbed hM T ξ).2)

/-- Matrix-entry evaluation of `blockMultiplicityProj` on embedded row and column basis vectors. -/
theorem blockMultiplicityProj_matrixEntry [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (γ γ' : Γ) (r : R γ) (m : M γ) (c' : C γ') (m' : M γ')
    [Decidable (γ' = γ ∧ HEq m' m)] :
    ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m⟩) (1 : ℂ),
      blockMultiplicityProj rowEmbed colEmbed hM T
        (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ', c', m'⟩) (1 : ℂ))⟫_ℂ =
      if h : γ' = γ ∧ HEq m' m then
        inner ℂ (lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, (hM γ).some⟩) (1 : ℂ))
          (T (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ, h.1 ▸ c', (hM γ).some⟩) (1 : ℂ)))
      else 0 := by
  classical
  rw [lp2_inner_single_left]
  change blockProjEval rowEmbed colEmbed hM T _ (rowEmbed ⟨γ, r, m⟩) = _
  rw [blockProjEval_rowEmbed, sliceCol, lp2Shift_apply_single]
  by_cases hcond : γ' = γ ∧ HEq m' m
  · rcases hcond with ⟨rfl, hm⟩; cases eq_of_heq hm
    have hex : ∃ c : C γ', colEmbed ⟨γ', c', m'⟩ = colSliceEmbed colEmbed γ' m' c := ⟨c', rfl⟩
    have hch : hex.choose = c' := (colSliceEmbed colEmbed γ' m').injective hex.choose_spec.symm
    rw [dite_eq_left_of_eq_true (eq_true hex), hch,
      dite_eq_left_of_eq_true (eq_true ⟨rfl, HEq.refl _⟩), lp2_inner_single_left]
    rfl
  · have hno : ¬ ∃ c : C γ, colEmbed ⟨γ', c', m'⟩ = colSliceEmbed colEmbed γ m c := by
      rintro ⟨c, heq⟩; have h' := colEmbed.injective heq
      have hγ : γ' = γ := congrArg Sigma.fst h'; subst hγ; cases h'
      exact hcond ⟨rfl, HEq.refl _⟩
    rw [dite_eq_right_of_eq_false (eq_false hno), dite_eq_right_of_eq_false (eq_false hcond),
      map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- Matrix entries of `blockMultiplicityProj` vanish outside `Set.range rowEmbed`. -/
theorem blockMultiplicityProj_matrixEntry_eq_zero_of_not_row [DecidableEq ι]
    (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    {x : ι} (hx : x ∉ Set.range rowEmbed) (y : ι) :
    ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
      blockMultiplicityProj rowEmbed colEmbed hM T
        (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ = 0 := by
  rw [lp2_inner_single_left]; exact blockProjEval_not_range rowEmbed colEmbed hM T _ hx

/-- Matrix entries of `blockMultiplicityProj` vanish outside `Set.range colEmbed`. -/
theorem blockMultiplicityProj_matrixEntry_eq_zero_of_not_col [DecidableEq ι]
    (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (x : ι) {y : ι} (hy : y ∉ Set.range colEmbed) :
    ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 x (1 : ℂ),
      blockMultiplicityProj rowEmbed colEmbed hM T
        (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ))⟫_ℂ = 0 := by
  classical
  rw [lp2_inner_single_left]
  by_cases hx : x ∈ Set.range rowEmbed
  · rcases hx with ⟨⟨γ, r, m⟩, rfl⟩
    change blockProjEval rowEmbed colEmbed hM T _ (rowEmbed ⟨γ, r, m⟩) = 0
    rw [blockProjEval_rowEmbed, sliceCol, lp2Shift_apply_single]
    have hno : ¬ ∃ c : C γ, y = colSliceEmbed colEmbed γ m c :=
      fun ⟨c, h⟩ ↦ hy ⟨⟨γ, c, m⟩, h.symm⟩
    rw [dite_eq_right_of_eq_false (eq_false hno), map_zero, lp.coeFn_zero, Pi.zero_apply]
  · exact blockProjEval_not_range rowEmbed colEmbed hM T _ hx

/-- `blockMultiplicityProj` is a complete contraction on `B(ℓ²(ι))`. -/
theorem blockMultiplicityProj_isCompleteContraction (hM : ∀ γ, Nonempty (M γ)) :
    (blockMultiplicityProj rowEmbed colEmbed hM).IsCompleteContraction ℂ := by
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n T
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
  let η : (Σ γ : Γ, M γ) → PiLp 2 (fun _ : Fin n ↦ lp (fun _ : ι ↦ ℂ) 2) := fun p ↦
    WithLp.toLp 2 fun j : Fin n ↦ sliceCol colEmbed hM p.1 p.2 (ξ.ofLp j)
  have hη_sum : Summable (fun p : (Σ γ : Γ, M γ) ↦ ‖η p‖ ^ 2) ∧
      ∑' p : (Σ γ : Γ, M γ), ‖η p‖ ^ 2 ≤ ∑ j : Fin n, ‖ξ.ofLp j‖ ^ 2 := by
    have hfin := fun j : Fin n ↦ tsum_sliceCol_norm_sq_le colEmbed hM (ξ.ofLp j)
    have hnorm : ∀ p : (Σ γ : Γ, M γ),
        ‖η p‖ ^ 2 = ∑ j : Fin n, ‖sliceCol colEmbed hM p.1 p.2 (ξ.ofLp j)‖ ^ 2 :=
      fun p ↦ PiLp.norm_sq_eq_of_L2 _ (η p)
    simp_rw [hnorm]
    refine ⟨summable_sum fun j _ ↦ (hfin j).1, ?_⟩
    rw [Summable.tsum_finsetSum fun j _ ↦ (hfin j).1]
    exact Finset.sum_le_sum fun j _ ↦ (hfin j).2
  let f : Fin m → (Σ γ : Γ, M γ) → ℝ := fun i p ↦
    ∑' r : R p.1,
      ‖((ContinuousLinearMap.blockCLM T (η p)).ofLp i)
        (rowEmbed ⟨p.1, r, (hM p.1).some⟩)‖ ^ 2
  have hrow : ∀ i : Fin m, Summable (f i) ∧
      ‖(ContinuousLinearMap.blockCLM
        (T.map (blockMultiplicityProj rowEmbed colEmbed hM)) ξ).ofLp i‖ ^ 2 =
        ∑' p : (Σ γ : Γ, M γ), f i p := fun i ↦ by
    let v := (ContinuousLinearMap.blockCLM
      (T.map (blockMultiplicityProj rowEmbed colEmbed hM)) ξ).ofLp i
    have hv_row : ∀ (γ : Γ) (r : R γ) (k : M γ),
        v (rowEmbed ⟨γ, r, k⟩) =
          ((ContinuousLinearMap.blockCLM T (η ⟨γ, k⟩)).ofLp i)
            (rowEmbed ⟨γ, r, (hM γ).some⟩) := by
      intro γ r k
      have hv_def : v (rowEmbed ⟨γ, r, k⟩) =
          (∑ j : Fin n, blockMultiplicityProj rowEmbed colEmbed hM (T i j) (ξ.ofLp j))
            (rowEmbed ⟨γ, r, k⟩) := by
        simp only [v, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply]
      rw [hv_def, lp2_finset_sum_apply]
      simp only [ContinuousLinearMap.blockCLM_apply, lp2_finset_sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦
        blockProjEval_rowEmbed rowEmbed colEmbed hM (T i j) (ξ.ofLp j) γ r k
    have hv_off : ∀ x : ι, x ∉ Set.range rowEmbed → v x = 0 := fun x hx ↦ by
      have hv_def : v x =
          (∑ j : Fin n, blockMultiplicityProj rowEmbed colEmbed hM (T i j) (ξ.ofLp j)) x := by
        simp only [v, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply]
      rw [hv_def, lp2_finset_sum_apply]
      exact Finset.sum_eq_zero fun j _ ↦
        blockProjEval_not_range rowEmbed colEmbed hM (T i j) (ξ.ofLp j) hx
    let e : (Σ p : (Σ γ : Γ, M γ), R p.1) ≃ (Σ γ : Γ, R γ × M γ) :=
      ⟨fun ⟨⟨γ, k⟩, r⟩ ↦ ⟨γ, r, k⟩, fun ⟨γ, r, k⟩ ↦ ⟨⟨γ, k⟩, r⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    have hinj := rowEmbed.injective.comp e.injective
    have hsupp : Function.support (fun x : ι ↦ ‖v x‖ ^ 2) ⊆ Set.range (rowEmbed ∘ e) := by
      intro x hx; by_contra hnot
      have hnotR : x ∉ Set.range rowEmbed := fun ⟨p, h⟩ ↦ hnot ⟨e.symm p, by simp [h]⟩
      change ‖v x‖ ^ 2 ≠ 0 at hx
      rw [hv_off x hnotR] at hx
      simp at hx
    have hsum_sig : Summable (fun q : (Σ p : (Σ γ : Γ, M γ), R p.1) ↦
        ‖v ((rowEmbed ∘ e) q)‖ ^ 2) :=
      (lp2_summable_norm_sq v).comp_injective hinj
    have hfi : ∀ p, f i p = ∑' r : R p.1, ‖v (rowEmbed (e ⟨p, r⟩))‖ ^ 2 := fun p ↦
      tsum_congr fun r ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hv_row p.1 r p.2).symm
    refine ⟨hsum_sig.sigma.congr (fun p ↦ (hfi p).symm), ?_⟩
    change ‖v‖ ^ 2 = _
    rw [lp2_norm_sq_eq_tsum, ← hinj.tsum_eq hsupp,
      Summable.tsum_sigma' (fun p ↦ hsum_sig.comp_injective sigma_mk_injective) hsum_sig]
    exact tsum_congr fun p ↦ (hfi p).symm
  have hsum_p : ∀ p : (Σ γ : Γ, M γ),
      ∑ i : Fin m, f i p ≤ ‖ContinuousLinearMap.blockCLM T‖ ^ 2 * ‖η p‖ ^ 2 := fun p ↦ by
    have h1 : ∑ i : Fin m, f i p ≤ ‖ContinuousLinearMap.blockCLM T (η p)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
      let eR := rowSliceEmbed rowEmbed p.1 (hM p.1).some
      rw [lp2_norm_sq_eq_tsum]
      exact Summable.tsum_le_tsum_of_inj eR eR.injective
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
        ((lp2_summable_norm_sq _).comp_injective eR.injective) (lp2_summable_norm_sq _)
    have h2 : ‖ContinuousLinearMap.blockCLM T (η p)‖ ^ 2 ≤
        ‖ContinuousLinearMap.blockCLM T‖ ^ 2 * ‖η p‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        ((ContinuousLinearMap.blockCLM T).le_opNorm (η p))
    exact h1.trans h2
  calc ∑ i : Fin m,
        ‖(ContinuousLinearMap.blockCLM
          (T.map (blockMultiplicityProj rowEmbed colEmbed hM)) ξ).ofLp i‖ ^ 2
      = ∑ i : Fin m, ∑' p : (Σ γ : Γ, M γ), f i p :=
        Finset.sum_congr rfl fun i _ ↦ (hrow i).2
    _ = ∑' p : (Σ γ : Γ, M γ), ∑ i : Fin m, f i p :=
        (Summable.tsum_finsetSum fun i _ ↦ (hrow i).1).symm
    _ ≤ ∑' p : (Σ γ : Γ, M γ), ‖ContinuousLinearMap.blockCLM T‖ ^ 2 * ‖η p‖ ^ 2 :=
        (summable_sum fun i _ ↦ (hrow i).1).tsum_le_tsum hsum_p (hη_sum.1.mul_left _)
    _ = ‖ContinuousLinearMap.blockCLM T‖ ^ 2 * ∑' p : (Σ γ : Γ, M γ), ‖η p‖ ^ 2 := tsum_mul_left
    _ ≤ ‖ContinuousLinearMap.blockCLM T‖ ^ 2 * ∑ j : Fin n, ‖ξ.ofLp j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hη_sum.2 (sq_nonneg _)

/-- Every output of `blockMultiplicityProj` belongs to `blockMultiplicitySubmodule`. -/
theorem blockMultiplicityProj_mem [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ))
    (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    blockMultiplicityProj rowEmbed colEmbed hM T ∈
      blockMultiplicitySubmodule rowEmbed colEmbed := by
  classical
  rw [mem_blockMultiplicitySubmodule_iff]
  refine ⟨fun x y hne ↦ ?_, fun γ r c m m' ↦ by
    rw [blockMultiplicityProj_matrixEntry, blockMultiplicityProj_matrixEntry]; simp⟩
  have hx : x ∈ Set.range rowEmbed := by
    by_contra hnot
    exact hne (blockMultiplicityProj_matrixEntry_eq_zero_of_not_row rowEmbed colEmbed hM T hnot y)
  have hy : y ∈ Set.range colEmbed := by
    by_contra hnot
    exact hne (blockMultiplicityProj_matrixEntry_eq_zero_of_not_col rowEmbed colEmbed hM T x hnot)
  rcases hx with ⟨⟨γ, r, m⟩, rfl⟩; rcases hy with ⟨⟨γ', c', m'⟩, rfl⟩
  rw [blockMultiplicityProj_matrixEntry] at hne
  by_cases hcond : γ' = γ ∧ HEq m' m
  · rcases hcond with ⟨rfl, hm⟩; cases eq_of_heq hm; exact ⟨γ', r, c', m', rfl, rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false hcond)] at hne
    exact absurd rfl hne

/-- `blockMultiplicityProj` fixes every element of `blockMultiplicitySubmodule`. -/
theorem blockMultiplicityProj_eq_self_of_mem [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ))
    {T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (hT : T ∈ blockMultiplicitySubmodule rowEmbed colEmbed) :
    blockMultiplicityProj rowEmbed colEmbed hM T = T := by
  classical
  rw [mem_blockMultiplicitySubmodule_iff] at hT
  refine clm_ext_lp2_single fun x y ↦ ?_
  by_cases hx : x ∈ Set.range rowEmbed
  · rcases hx with ⟨⟨γ, r, m⟩, rfl⟩
    by_cases hy : y ∈ Set.range colEmbed
    · rcases hy with ⟨⟨γ', c', m'⟩, rfl⟩
      rw [blockMultiplicityProj_matrixEntry]
      by_cases hcond : γ' = γ ∧ HEq m' m
      · rcases hcond with ⟨rfl, hm⟩; cases eq_of_heq hm
        rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, HEq.refl _⟩)]
        exact (hT.2 γ' r c' m' (hM γ').some).symm
      · rw [dite_eq_right_of_eq_false (eq_false hcond)]; symm; by_contra hne
        obtain ⟨γ₀, r₀, c₀, m₀, hr, hc⟩ := hT.1 _ _ hne
        have h1 := rowEmbed.injective hr; have h2 := colEmbed.injective hc
        have hγ1 : γ = γ₀ := congrArg Sigma.fst h1
        have hγ2 : γ' = γ₀ := congrArg Sigma.fst h2
        subst hγ1; subst hγ2; cases h1; cases h2; exact hcond ⟨rfl, HEq.refl _⟩
    · rw [blockMultiplicityProj_matrixEntry_eq_zero_of_not_col rowEmbed colEmbed hM T _ hy]
      symm; by_contra hne
      obtain ⟨γ₀, _, c₀, m₀, _, hc⟩ := hT.1 _ _ hne; exact hy ⟨⟨γ₀, c₀, m₀⟩, hc.symm⟩
  · rw [blockMultiplicityProj_matrixEntry_eq_zero_of_not_row rowEmbed colEmbed hM T hx y]
    symm; by_contra hne
    obtain ⟨γ₀, r₀, _, m₀, hr, _⟩ := hT.1 _ _ hne; exact hx ⟨⟨γ₀, r₀, m₀⟩, hr.symm⟩

/-- `blockMultiplicityProj` is idempotent. -/
theorem blockMultiplicityProj_comp_self (hM : ∀ γ, Nonempty (M γ)) :
    (blockMultiplicityProj rowEmbed colEmbed hM).comp
      (blockMultiplicityProj rowEmbed colEmbed hM) =
      blockMultiplicityProj rowEmbed colEmbed hM := by
  classical
  ext T ξ x
  change (blockMultiplicityProj rowEmbed colEmbed hM
    (blockMultiplicityProj rowEmbed colEmbed hM T)) ξ x = _
  rw [blockMultiplicityProj_eq_self_of_mem rowEmbed colEmbed hM
    (blockMultiplicityProj_mem rowEmbed colEmbed hM T)]

/-- The range of `blockMultiplicityProj` is `blockMultiplicitySubmodule`. -/
theorem range_blockMultiplicityProj [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ)) :
    LinearMap.range (blockMultiplicityProj rowEmbed colEmbed hM).toLinearMap =
      blockMultiplicitySubmodule rowEmbed colEmbed := by
  ext T
  exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ blockMultiplicityProj_mem rowEmbed colEmbed hM S,
    fun hT ↦ ⟨T, blockMultiplicityProj_eq_self_of_mem rowEmbed colEmbed hM hT⟩⟩

/-- **Injectivity of block-multiplicity submodules:** whenever every multiplicity index type
`M γ` is nonempty, `blockMultiplicitySubmodule rowEmbed colEmbed` is an injective concrete
operator space on `ℓ²(ι)`. -/
theorem isInjectiveOpSpace_blockMultiplicitySubmodule [DecidableEq ι]
    (hM : ∀ γ, Nonempty (M γ)) :
    (blockMultiplicitySubmodule rowEmbed colEmbed).IsInjectiveOpSpace := by
  rw [Submodule.isInjectiveOpSpace_iff_exists_cc_idempotent]
  exact ⟨blockMultiplicityProj rowEmbed colEmbed hM,
    blockMultiplicityProj_isCompleteContraction rowEmbed colEmbed hM,
    blockMultiplicityProj_comp_self rowEmbed colEmbed hM,
    range_blockMultiplicityProj rowEmbed colEmbed hM⟩

private def rowUnitEmbed (γ : Γ) (r : R γ) : M γ ↪ ι :=
  ⟨fun m ↦ rowEmbed ⟨γ, r, m⟩, fun _ _ h ↦ by have h' := rowEmbed.injective h; cases h'; rfl⟩

private def colUnitEmbed (γ : Γ) (c : C γ) : M γ ↪ ι :=
  ⟨fun m ↦ colEmbed ⟨γ, c, m⟩, fun _ _ h ↦ by have h' := colEmbed.injective h; cases h'; rfl⟩

/-- The canonical block matrix unit `E_{γ; r, c} ⊗ I_{M γ}` on `ℓ²(ι)` mapping each basis vector
`e_{colEmbed ⟨γ, c, m⟩}` to `e_{rowEmbed ⟨γ, r, m⟩}` and killing all other basis vectors. -/
def blockUnit (γ : Γ) (r : R γ) (c : C γ) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  lp2Shift (rowUnitEmbed rowEmbed γ r) (colUnitEmbed colEmbed γ c)

/-- Action of `blockUnit` on the standard orthonormal basis vectors `lp.single 2 y 1`. -/
theorem blockUnit_apply_single [DecidableEq ι] (γ : Γ) (r : R γ) (c : C γ) (y : ι)
    [Decidable (∃ m : M γ, y = colEmbed ⟨γ, c, m⟩)] :
    blockUnit rowEmbed colEmbed γ r c (lp.single (E := fun _ : ι ↦ ℂ) 2 y (1 : ℂ)) =
      if h : ∃ m : M γ, y = colEmbed ⟨γ, c, m⟩ then
        lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, h.choose⟩) (1 : ℂ)
      else 0 := by
  classical
  have h := lp2Shift_apply_single (rowUnitEmbed rowEmbed γ r) (colUnitEmbed colEmbed γ c) y
  change lp2Shift (rowUnitEmbed rowEmbed γ r) (colUnitEmbed colEmbed γ c) _ = _
  rw [h]
  by_cases hy : ∃ m : M γ, y = colEmbed ⟨γ, c, m⟩
  · have hy' : ∃ a : M γ, y = colUnitEmbed colEmbed γ c a := hy
    rw [dite_eq_left_of_eq_true (eq_true hy), dite_eq_left_of_eq_true (eq_true hy')]; rfl
  · have hny' : ¬ ∃ a : M γ, y = colUnitEmbed colEmbed γ c a := hy
    rw [dite_eq_right_of_eq_false (eq_false hy), dite_eq_right_of_eq_false (eq_false hny')]

/-- Action of `blockUnit` on a matching column basis vector. -/
theorem blockUnit_apply_single_col [DecidableEq ι] (γ : Γ) (r : R γ) (c : C γ) (m : M γ) :
    blockUnit rowEmbed colEmbed γ r c
        (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨γ, c, m⟩) (1 : ℂ)) =
      lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m⟩) (1 : ℂ) := by
  classical
  rw [blockUnit_apply_single]
  have hy : ∃ m' : M γ, colEmbed ⟨γ, c, m⟩ = colEmbed ⟨γ, c, m'⟩ := ⟨m, rfl⟩
  have hch : hy.choose = m := (colUnitEmbed colEmbed γ c).injective hy.choose_spec.symm
  rw [dite_eq_left_of_eq_true (eq_true hy), hch]

/-- Every `blockUnit` belongs to `blockMultiplicitySubmodule`. -/
theorem blockUnit_mem_blockMultiplicitySubmodule [DecidableEq ι] (γ : Γ) (r : R γ) (c : C γ) :
    blockUnit rowEmbed colEmbed γ r c ∈ blockMultiplicitySubmodule rowEmbed colEmbed := by
  classical
  rw [mem_blockMultiplicitySubmodule_iff]
  refine ⟨fun x y hne ↦ ?_, fun γ' r' c' m m' ↦ ?_⟩
  · rw [blockUnit_apply_single] at hne
    by_cases hy : ∃ m : M γ, y = colEmbed ⟨γ, c, m⟩
    · rw [dite_eq_left_of_eq_true (eq_true hy), lp2_inner_single_left] at hne
      have hx : x = rowEmbed ⟨γ, r, hy.choose⟩ := by
        by_contra hne'; exact hne (lp2_single_apply_ne _ _ _ hne')
      exact ⟨γ, r, c, hy.choose, hx, hy.choose_spec⟩
    · rw [dite_eq_right_of_eq_false (eq_false hy), inner_zero_right] at hne; exact (hne rfl).elim
  · by_cases hcond : γ' = γ ∧ HEq c' c
    · rcases hcond with ⟨rfl, hc⟩; cases eq_of_heq hc
      rw [blockUnit_apply_single_col, blockUnit_apply_single_col,
        lp2_inner_single_left, lp2_inner_single_left]
      by_cases hrr : r' = r
      · subst hrr; simp
      · rw [lp2_single_apply_ne _ _ _
            (fun h ↦ hrr (by have h' := rowEmbed.injective h; cases h'; rfl)),
          lp2_single_apply_ne _ _ _
            (fun h ↦ hrr (by have h' := rowEmbed.injective h; cases h'; rfl))]
    · have hno : ∀ m₀ : M γ', ¬ ∃ m₁ : M γ, colEmbed ⟨γ', c', m₀⟩ = colEmbed ⟨γ, c, m₁⟩ := by
        rintro m₀ ⟨m₁, heq⟩; have h' := colEmbed.injective heq
        have hγ : γ' = γ := congrArg Sigma.fst h'; subst hγ; cases h'
        exact hcond ⟨rfl, HEq.refl _⟩
      rw [blockUnit_apply_single, blockUnit_apply_single,
        dite_eq_right_of_eq_false (eq_false (hno m)),
        dite_eq_right_of_eq_false (eq_false (hno m')), inner_zero_right, inner_zero_right]

/-- The adjoint of `blockUnit rowEmbed colEmbed γ r c` is `blockUnit colEmbed rowEmbed γ c r`. -/
theorem blockUnit_adjoint (γ : Γ) (r : R γ) (c : C γ) :
    (blockUnit rowEmbed colEmbed γ r c).adjoint = blockUnit colEmbed rowEmbed γ c r := by
  classical
  refine clm_ext_lp2_single fun x y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, blockUnit_apply_single, blockUnit_apply_single]
  by_cases hx : ∃ m : M γ, x = colEmbed ⟨γ, c, m⟩
  · rcases hx with ⟨m, rfl⟩
    have hx' : ∃ m' : M γ, colEmbed ⟨γ, c, m⟩ = colEmbed ⟨γ, c, m'⟩ := ⟨m, rfl⟩
    have hchx : hx'.choose = m := (colUnitEmbed colEmbed γ c).injective hx'.choose_spec.symm
    rw [dite_eq_left_of_eq_true (eq_true hx'), hchx]
    by_cases hy : ∃ m' : M γ, y = rowEmbed ⟨γ, r, m'⟩
    · rcases hy with ⟨m', rfl⟩
      have hy' : ∃ m'' : M γ, rowEmbed ⟨γ, r, m'⟩ = rowEmbed ⟨γ, r, m''⟩ := ⟨m', rfl⟩
      have hchy : hy'.choose = m' := (rowUnitEmbed rowEmbed γ r).injective hy'.choose_spec.symm
      rw [dite_eq_left_of_eq_true (eq_true hy'), hchy,
        lp2_inner_single_left, lp2_inner_single_left]
      by_cases hmm : m = m'
      · subst hmm; simp
      · rw [lp2_single_apply_ne _ _ _
            (fun h ↦ hmm (by have h' := rowEmbed.injective h; cases h'; rfl)),
          lp2_single_apply_ne _ _ _
            (fun h ↦ hmm (by have h' := colEmbed.injective h; cases h'; rfl))]
    · rw [dite_eq_right_of_eq_false (eq_false hy), inner_zero_right, lp2_inner_single_left]
      exact lp2_single_apply_ne y (rowEmbed ⟨γ, r, m⟩) (1 : ℂ) (fun h ↦ hy ⟨m, h.symm⟩)
  · rw [dite_eq_right_of_eq_false (eq_false hx), inner_zero_left]
    split_ifs with hy
    · symm; rw [lp2_inner_single_left]
      exact lp2_single_apply_ne _ _ _ (fun h ↦ hx ⟨hy.choose, h⟩)
    · simp

/-- Triple product identity for `blockUnit`: the operator triple product of three block matrix
units is either a block matrix unit (when block, column, and row indices match) or `0`. -/
theorem blockUnit_triple (γ₁ γ₂ γ₃ : Γ) (r₁ : R γ₁) (c₁ : C γ₁)
    (r₂ : R γ₂) (c₂ : C γ₂) (r₃ : R γ₃) (c₃ : C γ₃)
    [Decidable (γ₁ = γ₂ ∧ γ₂ = γ₃ ∧ HEq c₁ c₂ ∧ HEq r₂ r₃)] :
    (blockUnit rowEmbed colEmbed γ₁ r₁ c₁).comp
      ((blockUnit rowEmbed colEmbed γ₂ r₂ c₂).adjoint.comp
        (blockUnit rowEmbed colEmbed γ₃ r₃ c₃)) =
      if h : γ₁ = γ₂ ∧ γ₂ = γ₃ ∧ HEq c₁ c₂ ∧ HEq r₂ r₃ then
        blockUnit rowEmbed colEmbed γ₁ r₁ (h.1 ▸ h.2.1 ▸ c₃)
      else 0 := by
  classical
  rw [blockUnit_adjoint]
  refine clm_ext_lp2_single fun x y ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  by_cases hcond : γ₁ = γ₂ ∧ γ₂ = γ₃ ∧ HEq c₁ c₂ ∧ HEq r₂ r₃
  · rcases hcond with ⟨rfl, rfl, hc, hr⟩; cases eq_of_heq hc; cases eq_of_heq hr
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, HEq.refl _, HEq.refl _⟩),
      blockUnit_apply_single]
    by_cases hy : ∃ m : M γ₁, y = colEmbed ⟨γ₁, c₃, m⟩
    · rcases hy with ⟨m, rfl⟩
      have hy' : ∃ m' : M γ₁, colEmbed ⟨γ₁, c₃, m⟩ = colEmbed ⟨γ₁, c₃, m'⟩ := ⟨m, rfl⟩
      have hch : hy'.choose = m := (colUnitEmbed colEmbed γ₁ c₃).injective hy'.choose_spec.symm
      rw [dite_eq_left_of_eq_true (eq_true hy'), hch,
        blockUnit_apply_single_col colEmbed rowEmbed,
        blockUnit_apply_single_col rowEmbed colEmbed,
        blockUnit_apply_single_col rowEmbed colEmbed]
    · rw [dite_eq_right_of_eq_false (eq_false hy), map_zero, map_zero, blockUnit_apply_single,
        dite_eq_right_of_eq_false (eq_false hy)]
  · rw [dite_eq_right_of_eq_false (eq_false hcond), zero_apply, inner_zero_right,
      blockUnit_apply_single]
    split_ifs with hy
    · rw [blockUnit_apply_single]
      by_cases h23 : ∃ m : M γ₂, rowEmbed ⟨γ₃, r₃, hy.choose⟩ = rowEmbed ⟨γ₂, r₂, m⟩
      · rcases h23 with ⟨m₂, heq23⟩
        have h' := rowEmbed.injective heq23; have hγ23 : γ₃ = γ₂ := congrArg Sigma.fst h'
        subst hγ23; cases h'
        have h23' : ∃ m' : M γ₃, rowEmbed ⟨γ₃, r₃, hy.choose⟩ = rowEmbed ⟨γ₃, r₃, m'⟩ :=
          ⟨hy.choose, rfl⟩
        have hch23 : h23'.choose = hy.choose :=
          (rowUnitEmbed rowEmbed γ₃ r₃).injective h23'.choose_spec.symm
        rw [dite_eq_left_of_eq_true (eq_true h23'), hch23, blockUnit_apply_single]
        have hno12 : ¬ ∃ m : M γ₁, colEmbed ⟨γ₃, c₂, hy.choose⟩ = colEmbed ⟨γ₁, c₁, m⟩ := by
          rintro ⟨m₁, heq12⟩; have h'' := colEmbed.injective heq12
          have hγ12 : γ₃ = γ₁ := congrArg Sigma.fst h''; subst hγ12; cases h''
          exact hcond ⟨rfl, rfl, HEq.refl _, HEq.refl _⟩
        rw [dite_eq_right_of_eq_false (eq_false hno12), inner_zero_right]
      · rw [dite_eq_right_of_eq_false (eq_false h23), map_zero, inner_zero_right]
    · simp

private def blockUnitSpanTRO :
    ConcreteTRO (lp (fun _ : ι ↦ ℂ) 2) (lp (fun _ : ι ↦ ℂ) 2) :=
  ConcreteTRO.ofSpan
    (insert 0 (Set.range fun p : (Σ γ : Γ, R γ × C γ) ↦
      blockUnit rowEmbed colEmbed p.1 p.2.1 p.2.2))
    (by
      intro X Y Z hX hY hZ
      rcases hX with rfl | ⟨⟨γ₁, r₁, c₁⟩, rfl⟩; · simp
      rcases hY with rfl | ⟨⟨γ₂, r₂, c₂⟩, rfl⟩; · simp
      rcases hZ with rfl | ⟨⟨γ₃, r₃, c₃⟩, rfl⟩; · simp
      classical rw [blockUnit_triple]
      by_cases h : γ₁ = γ₂ ∧ γ₂ = γ₃ ∧ HEq c₁ c₂ ∧ HEq r₂ r₃
      · rw [dite_eq_left_of_eq_true (eq_true h)]
        exact Set.mem_insert_of_mem 0 ⟨⟨γ₁, r₁, h.1 ▸ (h.2.1 ▸ c₃)⟩, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        exact Set.mem_insert 0 _)

private lemma blockUnitSpanTRO_toSubmodule :
    (blockUnitSpanTRO rowEmbed colEmbed).toSubmodule =
      Submodule.span ℂ (Set.range fun p : (Σ γ : Γ, R γ × C γ) ↦
        blockUnit rowEmbed colEmbed p.1 p.2.1 p.2.2) := by
  have h1 : (blockUnitSpanTRO rowEmbed colEmbed).toSubmodule =
      Submodule.span ℂ (insert 0 (Set.range fun p : (Σ γ : Γ, R γ × C γ) ↦
        blockUnit rowEmbed colEmbed p.1 p.2.1 p.2.2)) := rfl
  rw [h1, Submodule.span_insert_zero]

private lemma blockMultiplicitySubmodule_le_closureWOT_span_blockUnit [DecidableEq ι]
    (hM : ∀ γ, Nonempty (M γ)) :
    blockMultiplicitySubmodule rowEmbed colEmbed ≤
      (blockUnitSpanTRO rowEmbed colEmbed).closureWOT.toSubmodule := by
  classical
  intro T hT
  rw [ConcreteTRO.mem_toSubmodule, ConcreteTRO.mem_closureWOT_iff]
  let rowSet : Set ι := Set.range rowEmbed
  let colSet : Set ι := Set.range colEmbed
  have hmaskT : (lp2Mask rowSet).comp (T.comp (lp2Mask colSet)) = T := by
    refine clm_ext_lp2_single fun x y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, lp2Mask_adjoint,
      lp2Mask_apply_single, lp2Mask_apply_single]
    split_ifs with hx hy
    · rfl
    · rw [map_zero, inner_zero_right]; symm; by_contra hne
      obtain ⟨γ, _, c, m, _, hc⟩ := ((mem_blockMultiplicitySubmodule_iff _ _).mp hT).1 x y hne
      exact hy ⟨⟨γ, c, m⟩, hc.symm⟩
    · rw [inner_zero_left]; symm; by_contra hne
      obtain ⟨γ, r, _, m, hr, _⟩ := ((mem_blockMultiplicitySubmodule_iff _ _).mp hT).1 x y hne
      exact hx ⟨⟨γ, r, m⟩, hr.symm⟩
    · rw [inner_zero_left]; symm; by_contra hne
      obtain ⟨γ, r, _, m, hr, _⟩ := ((mem_blockMultiplicitySubmodule_iff _ _).mp hT).1 x y hne
      exact hx ⟨⟨γ, r, m⟩, hr.symm⟩
  let rowMaskSet (A : Finset (Σ γ : Γ, R γ)) : Set ι :=
    {x | ∃ (γ : Γ) (r : R γ) (m : M γ), ⟨γ, r⟩ ∈ A ∧ x = rowEmbed ⟨γ, r, m⟩}
  let colMaskSet (B : Finset (Σ γ : Γ, C γ)) : Set ι :=
    {y | ∃ (γ : Γ) (c : C γ) (m : M γ), ⟨γ, c⟩ ∈ B ∧ y = colEmbed ⟨γ, c, m⟩}
  let T_AB (A : Finset (Σ γ : Γ, R γ)) (B : Finset (Σ γ : Γ, C γ)) :
      lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    (lp2Mask (rowMaskSet A)).comp (T.comp (lp2Mask (colMaskSet B)))
  have hTAB_mem : ∀ A B, T_AB A B ∈ blockUnitSpanTRO rowEmbed colEmbed := fun A B ↦ by
    rw [← ConcreteTRO.mem_toSubmodule, blockUnitSpanTRO_toSubmodule]
    let coeff : (Σ γ : Γ, R γ) → (Σ γ : Γ, C γ) → ℂ := fun a b ↦
      if h : a.1 = b.1 then
        ⟪lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨a.1, a.2, (hM a.1).some⟩) (1 : ℂ),
          T (lp.single (E := fun _ : ι ↦ ℂ) 2 (colEmbed ⟨a.1, h ▸ b.2, (hM a.1).some⟩)
            (1 : ℂ))⟫_ℂ
      else 0
    have hsum_eq : T_AB A B =
        ∑ a ∈ A, ∑ b ∈ B,
          if h : a.1 = b.1 then
            coeff a b • blockUnit rowEmbed colEmbed a.1 a.2 (h ▸ b.2)
          else 0 := by
      refine clm_ext_lp2_single fun x y ↦ ?_
      simp only [T_AB, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
        Finset.sum_apply, inner_sum]
      rw [← ContinuousLinearMap.adjoint_inner_left, lp2Mask_adjoint,
        lp2Mask_apply_single, lp2Mask_apply_single]
      by_cases hx : x ∈ rowMaskSet A
      · simp only [hx, ↓reduceIte]; rcases hx with ⟨γ, r, m, ha, rfl⟩
        by_cases hy : y ∈ colMaskSet B
        · simp only [hy, ↓reduceIte]; rcases hy with ⟨γ', c', m', hb, rfl⟩
          rw [Finset.sum_eq_single (⟨γ, r⟩ : Σ γ₀ : Γ, R γ₀)]
          · rw [Finset.sum_eq_single (⟨γ', c'⟩ : Σ γ₀ : Γ, C γ₀)]
            · by_cases hγ : γ = γ'
              · subst hγ
                simp only [↓reduceDIte, smul_apply, inner_smul_right,
                  blockUnit_apply_single_col]
                by_cases hmm : m = m'
                · subst hmm
                  rw [lp2_inner_single_left (rowEmbed ⟨γ, r, m⟩)
                    (lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m⟩) (1 : ℂ))]
                  simp only [lp.single_apply_self, mul_one, coeff, ↓reduceDIte]
                  exact ((mem_blockMultiplicitySubmodule_iff _ _).mp hT).2 γ r c' m (hM γ).some
                · rw [lp2_inner_single_left (rowEmbed ⟨γ, r, m⟩)
                    (lp.single (E := fun _ : ι ↦ ℂ) 2 (rowEmbed ⟨γ, r, m'⟩) (1 : ℂ)),
                    lp2_single_apply_ne _ _ _
                      (fun h ↦ hmm (by have h' := rowEmbed.injective h; cases h'; rfl)), mul_zero]
                  by_contra hneT
                  obtain ⟨γ₀, r₀, c₀, m₀, hr0, hc0⟩ :=
                    ((mem_blockMultiplicitySubmodule_iff _ _).mp hT).1 _ _ hneT
                  have h1 := rowEmbed.injective hr0; have h2 := colEmbed.injective hc0
                  have hg1 : γ = γ₀ := congrArg Sigma.fst h1; subst hg1; cases h1; cases h2
                  exact hmm rfl
              · rw [dite_eq_right_of_eq_false (eq_false hγ), zero_apply, inner_zero_right]
                by_contra hneT
                obtain ⟨γ₀, r₀, c₀, m₀, hr0, hc0⟩ :=
                  ((mem_blockMultiplicitySubmodule_iff _ _).mp hT).1 _ _ hneT
                exact hγ ((congrArg Sigma.fst (rowEmbed.injective hr0)).trans
                  (congrArg Sigma.fst (colEmbed.injective hc0)).symm)
            · rintro ⟨γb, cb⟩ _ hne_b; split_ifs with hγ
              · dsimp only at hγ; subst hγ
                rw [smul_apply, inner_smul_right, blockUnit_apply_single]
                have hno : ¬ ∃ m₀ : M γ, colEmbed ⟨γ', c', m'⟩ = colEmbed ⟨γ, cb, m₀⟩ := by
                  rintro ⟨m₀, heq⟩; have h' := colEmbed.injective heq
                  have hg : γ' = γ := congrArg Sigma.fst h'; subst hg; cases h'; exact hne_b rfl
                rw [dite_eq_right_of_eq_false (eq_false hno), inner_zero_right, mul_zero]
              · simp
            · intro hnot; exact (hnot hb).elim
          · intro a _ hne_a; refine Finset.sum_eq_zero fun b _ ↦ ?_
            split_ifs with hγ
            · rw [smul_apply, inner_smul_right, blockUnit_apply_single]
              split_ifs with hcol
              · rw [lp2_inner_single_left]
                have hneR : rowEmbed ⟨γ, r, m⟩ ≠ rowEmbed ⟨a.1, a.2, hcol.choose⟩ := by
                  intro heq; have h' := rowEmbed.injective heq
                  rcases a with ⟨γa, ra⟩; have hg : γ = γa := congrArg Sigma.fst h'
                  subst hg; cases h'; exact hne_a rfl
                rw [lp2_single_apply_ne _ _ _ hneR, mul_zero]
              · simp
            · simp
          · intro hnot; exact (hnot ha).elim
        · simp only [hy, ↓reduceIte, map_zero, inner_zero_right]; symm
          refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
          rcases b with ⟨γb, cb⟩
          split_ifs with hγ
          · dsimp only at hγ; subst hγ
            rw [smul_apply, inner_smul_right, blockUnit_apply_single]
            have hno : ¬ ∃ m₀ : M a.1, y = colEmbed ⟨a.1, cb, m₀⟩ :=
              fun ⟨m₀, h⟩ ↦ hy ⟨a.1, cb, m₀, hb, h⟩
            rw [dite_eq_right_of_eq_false (eq_false hno), inner_zero_right, mul_zero]
          · simp
      · simp only [hx, ↓reduceIte, inner_zero_left]; symm
        refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hγ
        · rw [smul_apply, inner_smul_right, blockUnit_apply_single]
          split_ifs with hcol
          · rw [lp2_inner_single_left]
            rw [lp2_single_apply_ne _ _ _ (fun h ↦ hx ⟨a.1, a.2, hcol.choose, ha, h⟩), mul_zero]
          · simp
        · simp
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    split_ifs with hγ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a.1, a.2, hγ ▸ b.2⟩, rfl⟩)
    · exact Submodule.zero_mem _
  let net : Finset (Σ γ : Γ, R γ) × Finset (Σ γ : Γ, C γ) →
      (lp (fun _ : ι ↦ ℂ) 2 →WOT[ℂ] lp (fun _ : ι ↦ ℂ) 2) :=
    fun p ↦ ContinuousLinearMapWOT.ofCLM (T_AB p.1 p.2)
  have htend : Tendsto net atTop (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro ξ η
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := (‖T‖ + 1) * (‖ξ‖ + ‖η‖ + 1)
    have hK : 0 < K := by positivity
    obtain ⟨A₀, hA⟩ := exists_finset_mask_approx_single rowEmbed η
      (δ := ε / (2 * K)) (by positivity)
    obtain ⟨B₀, hB⟩ := exists_finset_mask_approx_single colEmbed ξ
      (δ := ε / (2 * K)) (by positivity)
    refine ⟨(A₀, B₀), fun p hp ↦ ?_⟩
    rcases p with ⟨A, B⟩
    rcases hp with ⟨hAsub, hBsub⟩
    simp only [net, ContinuousLinearMapWOT.ofCLM_apply, dist_eq_norm]
    have h1 : ⟪η, T_AB A B ξ⟫_ℂ - ⟪η, T ξ⟫_ℂ =
        ⟪lp2Mask (rowMaskSet A) η - lp2Mask rowSet η, T (lp2Mask (colMaskSet B) ξ)⟫_ℂ +
        ⟪lp2Mask rowSet η, T (lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ)⟫_ℂ := by
      have hTξ : ⟪η, T ξ⟫_ℂ = ⟪lp2Mask rowSet η, T (lp2Mask colSet ξ)⟫_ℂ := by
        conv_lhs => rw [← hmaskT]
        simp only [ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.adjoint_inner_left, lp2Mask_adjoint]
      have hTABξ : ⟪η, T_AB A B ξ⟫_ℂ =
          ⟪lp2Mask (rowMaskSet A) η, T (lp2Mask (colMaskSet B) ξ)⟫_ℂ := by
        simp only [T_AB, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.adjoint_inner_left, lp2Mask_adjoint]
      rw [hTABξ, hTξ, inner_sub_left, map_sub, inner_sub_right]; ring
    have hξ_le : ‖T‖ * ‖ξ‖ ≤ K :=
      mul_le_mul (by linarith) (by linarith [norm_nonneg η]) (norm_nonneg ξ) (by positivity)
    have hη_le : ‖T‖ * ‖η‖ ≤ K :=
      mul_le_mul (by linarith) (by linarith [norm_nonneg ξ]) (norm_nonneg η) (by positivity)
    have hb1 : ‖⟪lp2Mask (rowMaskSet A) η - lp2Mask rowSet η,
        T (lp2Mask (colMaskSet B) ξ)⟫_ℂ‖ < ε / 2 := calc
      _ ≤ ‖lp2Mask (rowMaskSet A) η - lp2Mask rowSet η‖ * ‖T (lp2Mask (colMaskSet B) ξ)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖lp2Mask (rowMaskSet A) η - lp2Mask rowSet η‖ * K :=
          mul_le_mul_of_nonneg_left (((T.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (lp2Mask_norm_le _ ξ) (norm_nonneg T))).trans hξ_le)
            (norm_nonneg _)
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right (hA A hAsub) hK
      _ = ε / 2 := by field_simp
    have hb2 : ‖⟪lp2Mask rowSet η, T (lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ)⟫_ℂ‖ < ε / 2 :=
      calc
        _ ≤ ‖lp2Mask rowSet η‖ * ‖T (lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖η‖ * (‖T‖ * ‖lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ‖) :=
            mul_le_mul (lp2Mask_norm_le _ η) (T.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
        _ = ‖lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ‖ * (‖T‖ * ‖η‖) := by ring
        _ ≤ ‖lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ‖ * K :=
            mul_le_mul_of_nonneg_left hη_le (norm_nonneg _)
        _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right (hB B hBsub) hK
        _ = ε / 2 := by field_simp
    calc ‖⟪η, T_AB A B ξ⟫_ℂ - ⟪η, T ξ⟫_ℂ‖
        ≤ ‖⟪lp2Mask (rowMaskSet A) η - lp2Mask rowSet η, T (lp2Mask (colMaskSet B) ξ)⟫_ℂ‖ +
          ‖⟪lp2Mask rowSet η, T (lp2Mask (colMaskSet B) ξ - lp2Mask colSet ξ)⟫_ℂ‖ := by
          rw [h1]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hb1 hb2
      _ = ε := add_halves ε
  exact mem_closure_of_tendsto htend
    (Filter.Eventually.of_forall fun p ↦ ⟨T_AB p.1 p.2, hTAB_mem p.1 p.2, rfl⟩)

/-- The concrete block-multiplicity $W^*$-TRO on `ℓ²(ι)` whose underlying submodule equals
`blockMultiplicitySubmodule rowEmbed colEmbed` and coincides with the WOT closure of the span
of the `blockUnit` partial isometries. -/
def blockMultiplicityWStarTRO [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ)) :
    ConcreteWStarTRO (lp (fun _ : ι ↦ ℂ) 2) where
  toConcreteTRO :=
    { toSubmodule := blockMultiplicitySubmodule rowEmbed colEmbed
      triple_mem' := fun {X Y Z} hX hY hZ ↦ by
        have hle := blockMultiplicitySubmodule_le_closureWOT_span_blockUnit rowEmbed colEmbed hM
        have hcl : closure (ContinuousLinearMapWOT.ofCLM ''
            ((blockUnitSpanTRO rowEmbed colEmbed : ConcreteTRO _ _) :
              Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2))) ⊆
            ContinuousLinearMapWOT.ofCLM ''
              (blockMultiplicitySubmodule rowEmbed colEmbed :
                Set (lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)) := by
          refine closure_minimal (Set.image_mono ?_)
            (isClosed_wot_blockMultiplicitySubmodule rowEmbed colEmbed)
          intro U hU
          change U ∈ (blockUnitSpanTRO rowEmbed colEmbed).toSubmodule at hU
          rw [blockUnitSpanTRO_toSubmodule] at hU
          exact (Submodule.span_le.mpr (by
            rintro _ ⟨⟨γ, r, c⟩, rfl⟩
            exact blockUnit_mem_blockMultiplicitySubmodule rowEmbed colEmbed γ r c)) hU
        obtain ⟨V, hV, hVW⟩ := hcl ((blockUnitSpanTRO rowEmbed colEmbed).closureWOT.triple_mem
          (hle hX) (hle hY) (hle hZ))
        rwa [ContinuousLinearMapWOT.ofCLM_injective hVW] at hV }
  isClosed_wot' := isClosed_wot_blockMultiplicitySubmodule rowEmbed colEmbed

@[simp] theorem toSubmodule_blockMultiplicityWStarTRO [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ)) :
    (blockMultiplicityWStarTRO rowEmbed colEmbed hM).toSubmodule =
      blockMultiplicitySubmodule rowEmbed colEmbed :=
  Submodule.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_blockMultiplicityWStarTRO_iff [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ))
    {T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} :
    T ∈ blockMultiplicityWStarTRO rowEmbed colEmbed hM ↔
      T ∈ blockMultiplicitySubmodule rowEmbed colEmbed := Iff.rfl

/-- The WOT closure of the TRO spanned by `blockUnit`s equals `blockMultiplicityWStarTRO`. -/
theorem closureWOT_span_blockUnit_eq_blockMultiplicityWStarTRO [DecidableEq ι]
    (hM : ∀ γ, Nonempty (M γ)) :
    closureWOT (ConcreteTRO.span (Set.range fun p : (Σ γ : Γ, R γ × C γ) ↦
        blockUnit rowEmbed colEmbed p.1 p.2.1 p.2.2)) =
      blockMultiplicityWStarTRO rowEmbed colEmbed hM := by
  ext T; constructor
  · intro hT
    have hle : ConcreteTRO.span (Set.range fun p : (Σ γ : Γ, R γ × C γ) ↦
          blockUnit rowEmbed colEmbed p.1 p.2.1 p.2.2) ≤
        (blockMultiplicityWStarTRO rowEmbed colEmbed hM).toConcreteTRO :=
      ConcreteTRO.span_le.mpr fun _ ⟨⟨γ, r, c⟩, h⟩ ↦
        h ▸ blockUnit_mem_blockMultiplicitySubmodule rowEmbed colEmbed γ r c
    exact (ConcreteTRO.closureWOT_le_iff_of_isClosed_wot
      (blockMultiplicityWStarTRO rowEmbed colEmbed hM).isClosed_wot).mpr hle hT
  · intro hT
    have hT' := blockMultiplicitySubmodule_le_closureWOT_span_blockUnit rowEmbed colEmbed hM hT
    have hle : blockUnitSpanTRO rowEmbed colEmbed ≤
        ConcreteTRO.span (Set.range fun p : (Σ γ : Γ, R γ × C γ) ↦
          blockUnit rowEmbed colEmbed p.1 p.2.1 p.2.2) := fun U hU ↦ by
      change U ∈ (blockUnitSpanTRO rowEmbed colEmbed).toSubmodule at hU
      rw [blockUnitSpanTRO_toSubmodule] at hU
      exact (Submodule.span_le.mpr (ConcreteTRO.subset_span _)) hU
    exact ConcreteTRO.closureWOT_mono hle hT'

/-- Every `blockMultiplicityWStarTRO` has an injective underlying operator space. -/
theorem isInjectiveOpSpace_blockMultiplicityWStarTRO [DecidableEq ι] (hM : ∀ γ, Nonempty (M γ)) :
    (blockMultiplicityWStarTRO rowEmbed colEmbed hM).toSubmodule.IsInjectiveOpSpace :=
  isInjectiveOpSpace_blockMultiplicitySubmodule rowEmbed colEmbed hM

end BlockTheory

/-! ### Section 2: Infinite-Dimensional Witness on $\ell^2(\mathbb{N})$ -/

section Witnesses

/-- Infinite-dimensional witness on `ℓ²(ℕ)`: the multiplicity-$2$ diagonal block $W^*$-TRO
`B(ℓ²(ℕ)) ⊗ I_2` realized via `(n, b) ↦ 2 * n + b.val` is an injective concrete $W^*$-TRO
containing the identity operator and the off-diagonal block unit `E_{0, 1} ⊗ I_2`. -/
theorem witness_lp_nat_blockMultiplicityWStarTRO :
    let embed : (Σ _ : PUnit, ℕ × Fin 2) ↪ ℕ :=
      ⟨fun ⟨_, n, b⟩ ↦ 2 * n + b.val, fun ⟨_, n₁, b₁⟩ ⟨_, n₂, b₂⟩ h ↦ by
        dsimp only at h
        have hb : b₁.val = b₂.val := by omega
        have hn : n₁ = n₂ := by omega
        have hb' : b₁ = b₂ := Fin.ext hb
        subst hn; subst hb'; rfl⟩
    let hM : ∀ _ : PUnit, Nonempty (Fin 2) := fun _ ↦ ⟨0⟩
    (blockMultiplicityWStarTRO embed embed hM).toSubmodule.IsInjectiveOpSpace ∧
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∈
        blockMultiplicityWStarTRO embed embed hM ∧
      blockUnit embed embed PUnit.unit 0 1 ∈
        blockMultiplicityWStarTRO embed embed hM := by
  intro embed hM
  refine ⟨isInjectiveOpSpace_blockMultiplicityWStarTRO embed embed hM, ?_,
    blockUnit_mem_blockMultiplicitySubmodule embed embed PUnit.unit 0 1⟩
  rw [mem_blockMultiplicityWStarTRO_iff, mem_blockMultiplicitySubmodule_iff]
  refine ⟨fun x y hne ↦ ?_, fun γ r c m m' ↦ ?_⟩
  · rw [ContinuousLinearMap.id_apply, lp2_inner_single_left] at hne
    have hxy : x = y := by by_contra hne'; exact hne (lp2_single_apply_ne _ _ _ hne')
    subst hxy
    refine ⟨PUnit.unit, x / 2, x / 2, ⟨x % 2, Nat.mod_lt x two_pos⟩, ?_, ?_⟩ <;>
    · change x = 2 * (x / 2) + x % 2; omega
  · simp only [ContinuousLinearMap.id_apply, lp2_inner_single_left]
    by_cases hrc : r = c
    · subst hrc; simp
    · rw [lp2_single_apply_ne _ _ _ (fun h ↦ hrc (by have h' := embed.injective h; cases h'; rfl)),
        lp2_single_apply_ne _ _ _ (fun h ↦ hrc (by have h' := embed.injective h; cases h'; rfl))]

end Witnesses

end OperatorSpace.ConcreteWStarTRO

end
