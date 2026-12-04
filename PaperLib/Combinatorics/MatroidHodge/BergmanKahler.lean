module

public import PaperLib.Combinatorics.MatroidHodge.BhmpwOrtho
public import PaperLib.Combinatorics.MatroidHodge.KahlerDecomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kähler Package for Bergman Fans of Loopless Matroids

This file proves `Matroid.fullKahler_bergmanFan`: for every finite loopless matroid `M`, the
Bergman fan `bergmanFan M` satisfies `FullKahler` (the Kähler package for all ample divisors,
recursively on all stars).
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace Matroid

section BergmanKahlerProof

variable {α : Type} [Finite α] [DecidableEq α]

/-! ### 3. Spanning of the BHMPW Decomposition -/

/-- The subspace spanned by `θ(A^k(Σ_{M ＼ {e}}))` and (for `k = m + 1`) `∑_G ψ_G(A^m(B_G))`. -/
private noncomputable def bhmpwSpan (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) : ℕ → Submodule ℝ (bergmanFan M).ChowRing
  | 0 =>
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    Submodule.map (bhmpwPull M heE hne).toLinearMap ((bergmanFan (M ＼ {e})).piece 0)
  | m + 1 =>
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    let f : ((bergmanFan (M ＼ {e})).piece (m + 1) ×
        ∀ G : BhmpwIdx M e,
          let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
          let _ : (M ／ (G.plus.val : Set α)).Loopless :=
            contract_loopless_of_isFlat M G.plus.isFlat
          (bhmpwBaseFan M G).piece m) →ₗ[ℝ] (bergmanFan M).ChowRing :=
      { toFun := fun p ↦ bhmpwPull M heE hne p.1.1 +
          ∑ G : BhmpwIdx M e, bhmpwPsi M G (p.2 G).1
        map_add' := fun p q ↦ by
          change bhmpwPull M heE hne (p.1.1 + q.1.1) +
            ∑ G, bhmpwPsi M G ((p.2 G).1 + (q.2 G).1) = _
          simp_rw [map_add, Finset.sum_add_distrib]; ring
        map_smul' := fun r p ↦ by
          rw [RingHom.id_apply]
          change bhmpwPull M heE hne (r • p.1.1) +
            ∑ G, bhmpwPsi M G (r • (p.2 G).1) = _
          simp_rw [map_smul, ← Finset.smul_sum, ← smul_add] }
    LinearMap.range f

private lemma bhmpwPull_mem_bhmpwSpan (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) {k : ℕ}
    {a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing}
    (ha : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      a ∈ (bergmanFan (M ＼ {e})).piece k) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    bhmpwPull M heE hne a ∈ bhmpwSpan M heE hne k := by
  dsimp only at a ha ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  cases k with
  | zero => exact ⟨a, ha, rfl⟩
  | succ m =>
    refine ⟨(⟨a, ha⟩, 0), ?_⟩
    change bhmpwPull M heE hne a + ∑ G : BhmpwIdx M e, bhmpwPsi M G 0 = _
    simp

private lemma bhmpwPsi_mem_bhmpwSpan (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) {m : ℕ} (G : BhmpwIdx M e)
    {y : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      (bhmpwBaseFan M G).ChowRing}
    (hy : let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
      let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
      y ∈ (bhmpwBaseFan M G).piece m) :
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    bhmpwPsi M G y ∈ bhmpwSpan M heE hne (m + 1) := by
  dsimp only at y hy ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
  let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
  classical
  let yvec : ∀ F : BhmpwIdx M e,
      let _ : (M ↾ (F.ray.val : Set α)).Loopless := restr_is_loopless M F.ray.subset_ground
      let _ : (M ／ (F.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M F.plus.isFlat
      (bhmpwBaseFan M F).piece m := fun F ↦
    if h : F = G then h ▸ ⟨y, hy⟩ else 0
  refine ⟨(0, yvec), ?_⟩
  change bhmpwPull M heE hne 0 + ∑ F : BhmpwIdx M e, bhmpwPsi M F (yvec F).1 = bhmpwPsi M G y
  rw [map_zero, zero_add, Finset.sum_eq_single G]
  · simp [yvec]
  · intro F _ hFG; simp [yvec, hFG]
  · intro h; exact absurd (Finset.mem_univ G) h

private lemma bhmpwPull_mul_mem_bhmpwSpan (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) {d k : ℕ}
    {a : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      (bergmanFan (M ＼ {e})).ChowRing}
    (ha : let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      a ∈ (bergmanFan (M ＼ {e})).piece d)
    {z : (bergmanFan M).ChowRing} (hz : z ∈ bhmpwSpan M heE hne k) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    bhmpwPull M heE hne a * z ∈ bhmpwSpan M heE hne (d + k) := by
  dsimp only at a ha ⊢
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  cases k with
  | zero =>
    obtain ⟨b, hb, rfl⟩ := hz
    change bhmpwPull M heE hne a * bhmpwPull M heE hne b ∈ bhmpwSpan M heE hne (d + 0)
    rw [← map_mul]
    exact bhmpwPull_mem_bhmpwSpan M heE hne (SetLike.GradedMul.mul_mem ha hb)
  | succ m =>
    obtain ⟨⟨⟨b, hb⟩, y⟩, rfl⟩ := hz
    change bhmpwPull M heE hne a *
      (bhmpwPull M heE hne b + ∑ G : BhmpwIdx M e, bhmpwPsi M G (y G).1) ∈
      bhmpwSpan M heE hne (d + (m + 1))
    rw [mul_add, ← map_mul, Finset.mul_sum]
    have h1 : bhmpwPull M heE hne (a * b) ∈ bhmpwSpan M heE hne (d + (m + 1)) :=
      bhmpwPull_mem_bhmpwSpan M heE hne (SetLike.GradedMul.mul_mem ha hb)
    refine Submodule.add_mem _ h1 (Submodule.sum_mem _ fun G _ ↦ ?_)
    rw [bhmpwPull_mul_psi M heE hne G a (y G).1]
    have hidx : d + (m + 1) = (d + m) + 1 := by omega
    rw [hidx]
    exact bhmpwPsi_mem_bhmpwSpan M heE hne G
      (SetLike.GradedMul.mul_mem (bhmpwRho_mem_piece M heE hne G ha) (y G).2)

/-- Every ray `F` with `F.val ≠ {e}` is green (`x_F = θ(x_{F \ {e}})`), blue (`F = G.ray`), or
red (`F = G.plus`). -/
private lemma bhmpw_ray_trichotomy (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (F : BergmanRay M) (h1 : F.val ≠ {e}) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    (∃ G : BhmpwIdx M e, F = G.ray) ∨ (∃ G : BhmpwIdx M e, F = G.plus) ∨
      bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (nonColoopRaySdiff M heE hne F h1)) =
        (bergmanFan M).rayClass F := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  by_cases hblue : ∃ G : BhmpwIdx M e, F = G.ray
  · exact Or.inl hblue
  · by_cases hred : ∃ G : BhmpwIdx M e, F = G.plus
    · exact Or.inr (Or.inl hred)
    · right; right
      rw [bhmpwPull_rayClass]
      rw [Finset.sum_eq_single F]
      · have hEq : F.val \ {e} = (nonColoopRaySdiff M heE hne F h1).val := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hEq h)]
      · intro R _ hRF
        refine ite_eq_right_iff.mpr fun hEq ↦ ?_
        change R.val \ {e} = F.val \ {e} at hEq
        by_cases heF : e ∈ F.val
        · by_cases heR : e ∈ R.val
          · exfalso; apply hRF; apply BergmanRay.ext
            rw [← Finset.insert_erase heR, ← Finset.insert_erase heF,
              ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase, hEq]
          · exfalso; apply hred
            have hFins : F.val = insert e R.val := by
              rw [← Finset.insert_erase heF, ← Finset.sdiff_singleton_eq_erase, ← hEq,
                Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heR]
            refine ⟨⟨R, heR, by rw [← Finset.coe_insert, ← hFins]; exact F.isFlat,
              by rw [← Finset.coe_insert, ← hFins]; exact F.ssubset_ground⟩,
              BergmanRay.ext hFins⟩
        · by_cases heR : e ∈ R.val
          · exfalso; apply hblue
            have hRins : R.val = insert e F.val := by
              rw [← Finset.insert_erase heR, ← Finset.sdiff_singleton_eq_erase, hEq,
                Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem heF]
            refine ⟨⟨F, heF, by rw [← Finset.coe_insert, ← hRins]; exact R.isFlat,
              by rw [← Finset.coe_insert, ← hRins]; exact R.ssubset_ground⟩, rfl⟩
          · exfalso; apply hRF; apply BergmanRay.ext
            rw [← Finset.erase_eq_of_notMem heR, ← Finset.erase_eq_of_notMem heF,
              ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase, hEq]
      · intro h; exact absurd (Finset.mem_univ F) h

private lemma green_prod_eq_bhmpwPull (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (s : Finset (BergmanRay M))
    (hs : ∀ F ∈ s, ∃ (h1 : F.val ≠ {e}),
      let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
      bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (nonColoopRaySdiff M heE hne F h1)) =
        (bergmanFan M).rayClass F) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    ∃ a ∈ (bergmanFan (M ＼ {e})).piece s.card,
      (bergmanFan M).coneMonomial s = bhmpwPull M heE hne a := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨1, SetLike.GradedOne.one_mem, ?_⟩
    rw [SimplicialFan.coneMonomial_def, Finset.prod_empty, map_one]
  | cons F t hFt ih =>
    obtain ⟨h1, hF⟩ := hs F (Finset.mem_cons_self F t)
    obtain ⟨at_, hat_mem, hat_eq⟩ := ih (fun Q hQ ↦ hs Q (Finset.mem_cons_of_mem hQ))
    refine ⟨(bergmanFan (M ＼ {e})).rayClass (nonColoopRaySdiff M heE hne F h1) * at_, ?_, ?_⟩
    · rw [Finset.card_cons, Nat.add_comm]
      exact SetLike.GradedMul.mul_mem ((bergmanFan (M ＼ {e})).rayClass_mem_one _) hat_mem
    · rw [SimplicialFan.coneMonomial_def, Finset.prod_cons, map_mul, hF, ← hat_eq,
        SimplicialFan.coneMonomial_def]

/-- Sublemma A: chains with no `{e}` and no blue rays lie in `bhmpwSpan`. -/
private lemma coneMonomial_mem_bhmpwSpan_noBlue (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e)
    {τ : Finset (BergmanRay M)} (hτ : τ ∈ (bergmanFan M).cones)
    (hne_e : ∀ F ∈ τ, F.val ≠ {e}) (hnoBlue : ∀ G : BhmpwIdx M e, G.ray ∉ τ) :
    (bergmanFan M).coneMonomial τ ∈ bhmpwSpan M heE hne τ.card := by
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  classical
  let Sred := τ.filter (fun F ↦ ∃ G : BhmpwIdx M e, F = G.plus)
  by_cases hred : Sred.Nonempty
  · obtain ⟨F₀, hF₀S, hF₀min⟩ := Finset.exists_min_image Sred (fun F ↦ F.val.card) hred
    obtain ⟨hF₀τ, G, rfl⟩ := Finset.mem_filter.mp hF₀S
    let τ_below := (τ.erase G.plus).filter (fun F ↦ F.val ⊂ G.plus.val)
    let τ_above := (τ.erase G.plus).filter (fun F ↦ G.plus.val ⊂ F.val)
    have hch := (mem_bergmanFan_cones_iff M).mp hτ
    have hdisj : Disjoint τ_below τ_above :=
      Finset.disjoint_filter.mpr fun F _ h1 h2 ↦ h1.ne (Finset.Subset.antisymm h1.le h2.le)
    have hunion : τ_below ∪ τ_above = τ.erase G.plus := by
      ext F
      simp only [τ_below, τ_above, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨hFne, hFτ⟩
        rcases hch F hFτ G.plus hF₀τ with hsub | hsub
        · exact Or.inl ⟨⟨hFne, hFτ⟩, lt_of_le_of_ne hsub (fun h ↦ hFne (BergmanRay.ext h))⟩
        · exact Or.inr ⟨⟨hFne, hFτ⟩, lt_of_le_of_ne hsub (fun h ↦ hFne (BergmanRay.ext h.symm))⟩
    have hcard_eq : τ_below.card + (τ_above.card + 1) = τ.card := by
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem hF₀τ] at h1
      have hpos : 0 < τ.card := Finset.card_pos.mpr ⟨G.plus, hF₀τ⟩
      omega
    -- Every ray in `τ_below` is green.
    have hbelow_green : ∀ F ∈ τ_below, ∃ (h1 : F.val ≠ {e}),
        bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (nonColoopRaySdiff M heE hne F h1)) =
          (bergmanFan M).rayClass F := fun F hF ↦ by
      have ⟨hFer, hFss⟩ := Finset.mem_filter.mp hF
      have hFτ : F ∈ τ := (Finset.mem_erase.mp hFer).2
      have h1 := hne_e F hFτ
      refine ⟨h1, ?_⟩
      rcases bhmpw_ray_trichotomy M heE hne F h1 with ⟨G', rfl⟩ | ⟨G', rfl⟩ | hgreen
      · exact absurd hFτ (hnoBlue G')
      · have hmemS : G'.plus ∈ Sred := Finset.mem_filter.mpr ⟨hFτ, G', rfl⟩
        have hle := hF₀min G'.plus hmemS
        have hlt := Finset.card_lt_card hFss
        omega
      · exact hgreen
    obtain ⟨a, ha_mem, ha_eq⟩ := green_prod_eq_bhmpwPull M heE hne τ_below hbelow_green
    -- Every ray in `τ_above` is `bhmpwRightRay M G (superRayOfPlus M G _)`.
    let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
    let _ : (M ／ (G.plus.val : Set α)).Loopless := contract_loopless_of_isFlat M G.plus.isFlat
    have habove_lift : ∃ y ∈ (bhmpwBaseFan M G).piece τ_above.card,
        (bergmanFan M).rayClass G.plus * (bergmanFan M).coneMonomial τ_above =
          bhmpwPsi M G y := by
      have hsub_above : ∀ F ∈ τ_above, G.plus.val ⊂ F.val := fun F hF ↦
        (Finset.mem_filter.mp hF).2
      have hprod_phi : ∀ (s : Finset (BergmanRay M)), (∀ F ∈ s, G.plus.val ⊂ F.val) →
          ∃ p : MvPolynomial (BergmanRay (M ↾ (G.ray.val : Set α)) ⊕
            BergmanRay (M ／ (G.plus.val : Set α))) ℝ,
            Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal p ∈ (bhmpwBaseFan M G).piece s.card ∧
            (bergmanFan M).coneMonomial s = bhmpwPhi M G p := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty =>
          intro _
          refine ⟨1, ?_, ?_⟩
          · rw [map_one, Finset.card_empty]; exact SetLike.GradedOne.one_mem
          · rw [SimplicialFan.coneMonomial_def, Finset.prod_empty, map_one]
        | cons F t hFt ih =>
          intro hss_all
          have hFss := hss_all F (Finset.mem_cons_self F t)
          obtain ⟨pt, hpt_mem, hpt_eq⟩ := ih (fun Q hQ ↦ hss_all Q (Finset.mem_cons_of_mem hQ))
          let K := superRayOfPlus M G hFss
          refine ⟨MvPolynomial.X (Sum.inr K) * pt, ?_, ?_⟩
          · rw [map_mul, Finset.card_cons, Nat.add_comm]
            exact SetLike.GradedMul.mul_mem ((bhmpwBaseFan M G).rayClass_mem_one (Sum.inr K))
              hpt_mem
          · rw [SimplicialFan.coneMonomial_def, Finset.prod_cons, map_mul, bhmpwPhi_X_inr,
              bhmpwRightRay_superRayOfPlus M G hFss, ← hpt_eq, SimplicialFan.coneMonomial_def]
      obtain ⟨p, hp_mem, hp_eq⟩ := hprod_phi τ_above hsub_above
      refine ⟨Ideal.Quotient.mk (bhmpwBaseFan M G).chowIdeal p, hp_mem, ?_⟩
      rw [hp_eq, bhmpwPsi_quot]
    obtain ⟨y, hy_mem, hy_eq⟩ := habove_lift
    have hcm_split : (bergmanFan M).coneMonomial τ =
        bhmpwPull M heE hne a * bhmpwPsi M G y := by
      rw [← ha_eq, ← hy_eq]
      rw [SimplicialFan.coneMonomial_def, ← Finset.mul_prod_erase _ _ hF₀τ, ← hunion,
        Finset.prod_union hdisj, SimplicialFan.coneMonomial_def, SimplicialFan.coneMonomial_def]
      ring
    rw [hcm_split, ← hcard_eq]
    exact bhmpwPull_mul_mem_bhmpwSpan M heE hne ha_mem
      (bhmpwPsi_mem_bhmpwSpan M heE hne G hy_mem)
  · -- No red rays and no blue rays: every ray in `τ` is green.
    have hall_green : ∀ F ∈ τ, ∃ (h1 : F.val ≠ {e}),
        bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (nonColoopRaySdiff M heE hne F h1)) =
          (bergmanFan M).rayClass F := fun F hF ↦ by
      have h1 := hne_e F hF
      refine ⟨h1, ?_⟩
      rcases bhmpw_ray_trichotomy M heE hne F h1 with ⟨G, rfl⟩ | ⟨G, rfl⟩ | hgreen
      · exact absurd hF (hnoBlue G)
      · exact absurd ⟨G.plus, Finset.mem_filter.mpr ⟨hF, G, rfl⟩⟩ hred
      · exact hgreen
    obtain ⟨a, ha_mem, ha_eq⟩ := green_prod_eq_bhmpwPull M heE hne τ hall_green
    rw [ha_eq]
    exact bhmpwPull_mem_bhmpwSpan M heE hne ha_mem

private noncomputable def blueCount (M : Matroid α) (e : α) (τ : Finset (BergmanRay M)) : ℕ :=
  (τ.filter (fun F : BergmanRay M ↦ ∃ G : BhmpwIdx M e, F = G.ray)).card

private noncomputable def doubletCount (M : Matroid α) (e : α) (τ : Finset (BergmanRay M)) : ℕ :=
  (Finset.univ.filter (fun G : BhmpwIdx M e ↦ G.ray ∈ τ ∧ G.plus ∈ τ)).card

/-- Sublemma B: chains with no `{e}` lie in `bhmpwSpan`, assuming lower cardinalities do. -/
private lemma coneMonomial_mem_bhmpwSpan_noSingleton (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) {k : ℕ}
    (ih_card : ∀ j < k, ∀ σ : Finset (BergmanRay M), σ.card = j →
      (bergmanFan M).coneMonomial σ ∈ bhmpwSpan M heE hne j) :
    ∀ (τ : Finset (BergmanRay M)), τ.card = k → (∀ F ∈ τ, F.val ≠ {e}) →
      (bergmanFan M).coneMonomial τ ∈ bhmpwSpan M heE hne k := by
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  suffices haux : ∀ b d (τ : Finset (BergmanRay M)),
      blueCount M e τ = b → doubletCount M e τ = d →
      τ.card = k → (∀ F ∈ τ, F.val ≠ {e}) →
      (bergmanFan M).coneMonomial τ ∈ bhmpwSpan M heE hne k from
    fun τ hcard hne_e ↦ haux (blueCount M e τ) (doubletCount M e τ) τ rfl rfl hcard hne_e
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih_b =>
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro τ hb hd hcard hne_e
      by_cases hτ : τ ∈ (bergmanFan M).cones
      swap
      · rw [(bergmanFan M).coneMonomial_eq_zero_of_notMem hτ]; exact Submodule.zero_mem _
      by_cases hb0 : b = 0
      · subst hb0
        have hnoBlue : ∀ G : BhmpwIdx M e, G.ray ∉ τ := fun G hG ↦ by
          have hpos : 0 < blueCount M e τ := by
            unfold blueCount
            exact Finset.card_pos.mpr ⟨G.ray, Finset.mem_filter.mpr ⟨hG, G, rfl⟩⟩
          omega
        exact hcard ▸ coneMonomial_mem_bhmpwSpan_noBlue M heE hne hτ hne_e hnoBlue
      · by_cases hd0 : d = 0
        · -- `b > 0`, `d = 0`: some blue `G.ray ∈ τ` with `G.plus ∉ τ`.
          have hpos : 0 < (τ.filter (fun F ↦ ∃ G : BhmpwIdx M e, F = G.ray)).card := by
            change 0 < blueCount M e τ; omega
          obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp hpos
          obtain ⟨hF₀τ, G, rfl⟩ := Finset.mem_filter.mp hF₀
          have hGPnot : G.plus ∉ τ := fun hGP ↦ by
            have hdp : 0 < doubletCount M e τ := by
              unfold doubletCount
              exact Finset.card_pos.mpr ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hF₀τ, hGP⟩⟩
            omega
          have hGP_not_er : G.plus ∉ τ.erase G.ray := fun h ↦ hGPnot (Finset.mem_of_mem_erase h)
          have hsplit : (bergmanFan M).coneMonomial τ =
              bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (G.delRay heE hne)) *
                (bergmanFan M).coneMonomial (τ.erase G.ray) -
              (bergmanFan M).coneMonomial (insert G.plus (τ.erase G.ray)) := by
            rw [bhmpwPull_delRay M heE hne G, add_mul, SimplicialFan.coneMonomial_def,
              SimplicialFan.coneMonomial_def, SimplicialFan.coneMonomial_def,
              Finset.prod_insert hGP_not_er, Finset.mul_prod_erase _ _ hF₀τ]
            ring
          rw [hsplit]
          have hposk : 1 ≤ k := by
            have := Finset.card_pos.mpr ⟨G.ray, hF₀τ⟩; omega
          have her_card : (τ.erase G.ray).card = k - 1 := by
            rw [Finset.card_erase_of_mem hF₀τ, hcard]
          have hterm1 : bhmpwPull M heE hne
              ((bergmanFan (M ＼ {e})).rayClass (G.delRay heE hne)) *
              (bergmanFan M).coneMonomial (τ.erase G.ray) ∈ bhmpwSpan M heE hne k := by
            have h1 := bhmpwPull_mul_mem_bhmpwSpan M heE hne
              ((bergmanFan (M ＼ {e})).rayClass_mem_one (G.delRay heE hne))
              (ih_card (k - 1) (by omega) (τ.erase G.ray) her_card)
            rwa [Nat.add_sub_of_le hposk] at h1
          let τ' := insert G.plus (τ.erase G.ray)
          have hτ'_card : τ'.card = k := by
            rw [Finset.card_insert_of_notMem hGP_not_er, her_card, Nat.sub_add_cancel hposk]
          have hGP_ne_e : G.plus.val ≠ {e} := fun hEq ↦ by
            obtain ⟨x, hx⟩ := G.ray.nonempty
            have hxG : x ∈ insert e G.ray.val := Finset.mem_insert_of_mem hx
            have hxe : x = e := Finset.mem_singleton.mp (hEq ▸ hxG)
            exact G.notMem (hxe ▸ hx)
          have hτ'_ne_e : ∀ F ∈ τ', F.val ≠ {e} := fun F hF ↦ by
            rcases Finset.mem_insert.mp hF with rfl | hFer
            · exact hGP_ne_e
            · exact hne_e F (Finset.mem_of_mem_erase hFer)
          have hblue_lt : blueCount M e τ' < b := by
            rw [← hb]; unfold blueCount
            refine Finset.card_lt_card ⟨fun F hF ↦ ?_, fun hrev ↦ ?_⟩
            · obtain ⟨hFτ', G', hEq⟩ := Finset.mem_filter.mp hF
              rcases Finset.mem_insert.mp hFτ' with rfl | hFer
              · exfalso
                have : e ∈ G'.ray.val := congrArg BergmanRay.val hEq ▸
                  Finset.mem_insert_self e G.ray.val
                exact G'.notMem this
              · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hFer, G', hEq⟩
            · have hGmem : G.ray ∈ τ.filter (fun F ↦ ∃ G' : BhmpwIdx M e, F = G'.ray) :=
                Finset.mem_filter.mpr ⟨hF₀τ, G, rfl⟩
              have hGmem' := (Finset.mem_filter.mp (hrev hGmem)).1
              rcases Finset.mem_insert.mp hGmem' with hEq | hFer
              · exact G.notMem (congrArg BergmanRay.val hEq ▸ Finset.mem_insert_self e G.ray.val)
              · exact (Finset.mem_erase.mp hFer).1 rfl
          exact Submodule.sub_mem _ hterm1
            (ih_b (blueCount M e τ') hblue_lt (doubletCount M e τ') τ' rfl rfl hτ'_card hτ'_ne_e)
        · -- `b > 0`, `d > 0`: pick a doublet `G` (`G.ray ∈ τ` and `G.plus ∈ τ`).
          have hdp : 0 < (Finset.univ.filter
              (fun G : BhmpwIdx M e ↦ G.ray ∈ τ ∧ G.plus ∈ τ)).card := by
            change 0 < doubletCount M e τ; omega
          obtain ⟨G, hGf⟩ := Finset.card_pos.mp hdp
          obtain ⟨_, hGray_τ, hGplus_τ⟩ := Finset.mem_filter.mp hGf
          have hch := (mem_bergmanFan_cones_iff M).mp hτ
          -- Choose `j ∈ M.E \ G.plus.val` separating rays below/equal `G⁺` from rays above `G⁺`.
          have hj_ex : ∃ j ∈ M.E, j ∉ G.plus.val ∧
              ∀ Q ∈ τ, (G.plus.val ⊂ Q.val → j ∈ Q.val) ∧ (Q.val ⊆ G.plus.val → j ∉ Q.val) := by
            let τ_above := τ.filter (fun Q ↦ G.plus.val ⊂ Q.val)
            by_cases hab : τ_above.Nonempty
            · obtain ⟨Fnext, hFn, hFn_min⟩ :=
                Finset.exists_min_image τ_above (fun Q ↦ Q.val.card) hab
              obtain ⟨hFn_τ, hFn_ss⟩ := Finset.mem_filter.mp hFn
              obtain ⟨j, hj⟩ := Finset.sdiff_nonempty.mpr hFn_ss.not_ge
              obtain ⟨hjFn, hjGP⟩ := Finset.mem_sdiff.mp hj
              refine ⟨j, Fnext.subset_ground hjFn, hjGP, fun Q hQ ↦ ⟨fun hQss ↦ ?_, fun hQsub h ↦
                hjGP (hQsub h)⟩⟩
              rcases hch Fnext hFn_τ Q hQ with hsub | hsub
              · exact hsub hjFn
              · have hle := hFn_min Q (Finset.mem_filter.mpr ⟨hQ, hQss⟩)
                exact (Finset.eq_of_subset_of_card_le hsub hle ▸ hjFn)
            · obtain ⟨j, hjE, hjGP⟩ := Set.exists_of_ssubset G.plus.ssubset_ground
              refine ⟨j, hjE, hjGP, fun Q hQ ↦ ⟨fun hQss ↦ ?_, fun hQsub h ↦ hjGP (hQsub h)⟩⟩
              exact absurd ⟨Q, Finset.mem_filter.mpr ⟨hQ, hQss⟩⟩ hab
          obtain ⟨j, hjE, hjGP, hj_sep⟩ := hj_ex
          have heGP : e ∈ G.plus.val := Finset.mem_insert_self e G.ray.val
          let c : α → ℝ := fun i ↦ (if i = e then 1 else 0) - (if i = j then 1 else 0)
          let f : BergmanRay M → ℝ := fun R ↦ ∑ i ∈ R.val, c i
          have hf_mem : f ∈ (bergmanFan M).linForms :=
            ⟨c, by simp [c, mem_groundFinset.mpr heE, mem_groundFinset.mpr hjE], fun _ ↦ rfl⟩
          have hf_GP : f G.plus = 1 := by simp [f, c, heGP, hjGP]
          have hlin := (bergmanFan M).sum_smul_rayClass_eq_zero hf_mem
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.plus), hf_GP, one_smul] at hlin
          have hGP_eq : (bergmanFan M).rayClass G.plus =
              -∑ R ∈ Finset.univ.erase G.plus, f R • (bergmanFan M).rayClass R :=
            eq_neg_of_add_eq_zero_left hlin
          have hcm_eq : (bergmanFan M).coneMonomial τ =
              -∑ R ∈ Finset.univ.erase G.plus,
                f R • ((bergmanFan M).rayClass R *
                  (bergmanFan M).coneMonomial (τ.erase G.plus)) := by
            rw [SimplicialFan.coneMonomial_def, ← Finset.mul_prod_erase _ _ hGplus_τ,
              ← SimplicialFan.coneMonomial_def, hGP_eq, neg_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun R _ ↦ ?_; rw [smul_mul_assoc]
          rw [hcm_eq]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun R hRer ↦ ?_)
          have hRneGP : R ≠ G.plus := (Finset.mem_erase.mp hRer).1
          by_cases hfR : f R = 0
          · rw [hfR, zero_smul]; exact Submodule.zero_mem _
          refine Submodule.smul_mem _ (f R) ?_
          have hfR_val : f R = (if e ∈ R.val then (1 : ℝ) else 0) -
              (if j ∈ R.val then (1 : ℝ) else 0) := by
            simp only [f, c, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          by_cases heR : e ∈ R.val
          · -- Subcase B2b: `e ∈ R.val` and `j ∉ R.val`.
            have hjR : j ∉ R.val := by
              intro h; apply hfR; simp [hfR_val, heR, h]
            have hRnot : R ∉ τ.erase G.plus := by
              intro hRτ'
              have hRτ : R ∈ τ := Finset.mem_of_mem_erase hRτ'
              have hRsubGP : R.val ⊆ G.plus.val := by
                rcases hch R hRτ G.plus hGplus_τ with hsub | hsub
                · exact hsub
                · exfalso
                  have hss : G.plus.val ⊂ R.val :=
                    lt_of_le_of_ne hsub (fun h ↦ hRneGP (BergmanRay.ext h.symm))
                  exact hjR ((hj_sep R hRτ).1 hss)
              rcases hch R hRτ G.ray hGray_τ with hsub | hsub
              · exact G.notMem (hsub heR)
              · have hGPsub : G.plus.val ⊆ R.val := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hxG
                  · exact heR
                  · exact hsub hxG
                exact hRneGP (BergmanRay.ext (Finset.Subset.antisymm hRsubGP hGPsub))
            have hprod_eq : (bergmanFan M).rayClass R *
                (bergmanFan M).coneMonomial (τ.erase G.plus) =
                (bergmanFan M).coneMonomial (insert R (τ.erase G.plus)) := by
              rw [SimplicialFan.coneMonomial_def, SimplicialFan.coneMonomial_def,
                Finset.prod_insert hRnot]
            rw [hprod_eq]
            let τ' := insert R (τ.erase G.plus)
            by_cases hτ' : τ' ∈ (bergmanFan M).cones
            swap
            · rw [(bergmanFan M).coneMonomial_eq_zero_of_notMem hτ']; exact Submodule.zero_mem _
            have hch' := (mem_bergmanFan_cones_iff M).mp hτ'
            have hGray_τ' : G.ray ∈ τ' :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨fun h ↦ G.notMem (congrArg BergmanRay.val h ▸ heGP), hGray_τ⟩)
            have hR_sup_GP : G.plus.val ⊂ R.val := by
              have hGR : G.ray.val ⊆ R.val := by
                rcases hch' R (Finset.mem_insert_self R _) G.ray hGray_τ' with hsub | hsub
                · exact absurd (hsub heR) G.notMem
                · exact hsub
              have hGPsub : G.plus.val ⊆ R.val := fun x hx ↦ by
                rcases Finset.mem_insert.mp hx with rfl | hxG
                · exact heR
                · exact hGR hxG
              exact lt_of_le_of_ne hGPsub (fun h ↦ hRneGP (BergmanRay.ext h.symm))
            have hτ'_card : τ'.card = k := by
              have hpos : 0 < τ.card := Finset.card_pos.mpr ⟨G.plus, hGplus_τ⟩
              rw [Finset.card_insert_of_notMem hRnot, Finset.card_erase_of_mem hGplus_τ]
              omega
            have hR_ne_e : R.val ≠ {e} := fun hEq ↦ by
              obtain ⟨x, hx⟩ := G.ray.nonempty
              have hxe : x = e := Finset.mem_singleton.mp
                (hEq ▸ hR_sup_GP.le (Finset.mem_insert_of_mem hx))
              exact G.notMem (hxe ▸ hx)
            have hτ'_ne_e : ∀ F ∈ τ', F.val ≠ {e} := fun F hF ↦ by
              rcases Finset.mem_insert.mp hF with rfl | hFer
              · exact hR_ne_e
              · exact hne_e F (Finset.mem_of_mem_erase hFer)
            have hblue_eq : blueCount M e τ' = b := by
              rw [← hb]; unfold blueCount; congr 1
              ext F; simp only [Finset.mem_filter, τ', Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨_, hFτ⟩, G', hEq⟩
                · exact absurd (congrArg BergmanRay.val hEq ▸ heR) G'.notMem
                · exact ⟨hFτ, G', hEq⟩
              · rintro ⟨hFτ, G', rfl⟩
                refine ⟨Or.inr ⟨fun hEq ↦ G'.notMem (congrArg BergmanRay.val hEq ▸ heGP), hFτ⟩,
                  G', rfl⟩
            have hdoub_lt : doubletCount M e τ' < d := by
              rw [← hd]; unfold doubletCount
              refine Finset.card_lt_card ⟨fun H hH ↦ ?_, fun hrev ↦ ?_⟩
              · obtain ⟨_, hHray, hHplus⟩ := Finset.mem_filter.mp hH
                have hHray_τ : H.ray ∈ τ := by
                  rcases Finset.mem_insert.mp hHray with hEq | hFer
                  · exact absurd (congrArg BergmanRay.val hEq ▸ heR) H.notMem
                  · exact Finset.mem_of_mem_erase hFer
                have hHplus_τ : H.plus ∈ τ := by
                  rcases Finset.mem_insert.mp hHplus with hEq | hFer
                  · -- Impossible: `H.plus = R` and `H.ray ∈ τ` contradicts chain `τ` at `G.plus`.
                    exfalso
                    obtain ⟨x, hxR, hxGP⟩ := Finset.exists_of_ssubset hR_sup_GP
                    have hxe : x ≠ e := fun h ↦ hxGP (h ▸ heGP)
                    have hxHray : x ∈ H.ray.val := by
                      have hxHp : x ∈ H.plus.val := hEq.symm ▸ hxR
                      exact (Finset.mem_insert.mp hxHp).resolve_left hxe
                    rcases hch H.ray hHray_τ G.plus hGplus_τ with hsub | hsub
                    · exact hxGP (hsub hxHray)
                    · exact H.notMem (hsub heGP)
                  · exact Finset.mem_of_mem_erase hFer
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHray_τ, hHplus_τ⟩
              · have hG_mem : G ∈ Finset.univ.filter
                    (fun H : BhmpwIdx M e ↦ H.ray ∈ τ ∧ H.plus ∈ τ) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGray_τ, hGplus_τ⟩
                have hGP_τ' := (Finset.mem_filter.mp (hrev hG_mem)).2.2
                rcases Finset.mem_insert.mp hGP_τ' with hEq | hFer
                · exact hRneGP hEq.symm
                · exact (Finset.mem_erase.mp hFer).1 rfl
            exact ih_d (doubletCount M e τ') hdoub_lt τ' hblue_eq rfl hτ'_card hτ'_ne_e
          · -- Subcase B2a: `e ∉ R.val` and `j ∈ R.val`.
            have hjR : j ∈ R.val := by
              by_contra h; apply hfR; simp [hfR_val, heR, h]
            have hRnot_τ : R ∉ τ := fun hRτ ↦ by
              rcases hch R hRτ G.plus hGplus_τ with hsub | hsub
              · exact hjGP (hsub hjR)
              · exact heR (hsub heGP)
            have hGP_R_not : ({G.plus, R} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
              rw [mem_bergmanFan_cones_iff]; intro h2
              rcases h2 G.plus (by simp) R (by simp) with hsub | hsub
              · exact heR (hsub heGP)
              · exact hjGP (hsub hjR)
            have hGP_R_zero : (bergmanFan M).rayClass G.plus * (bergmanFan M).rayClass R = 0 := by
              have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hGP_R_not
              rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hRneGP.symm] at h0
            have hGR_eq : (bergmanFan M).rayClass R * (bergmanFan M).rayClass G.ray =
                bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (G.delRay heE hne)) *
                  (bergmanFan M).rayClass R := by
              rw [bhmpwPull_delRay M heE hne G, add_mul, hGP_R_zero, add_zero, mul_comm]
            have hGray_er : G.ray ∈ τ.erase G.plus :=
              Finset.mem_erase.mpr ⟨fun h ↦ G.notMem (congrArg BergmanRay.val h ▸ heGP), hGray_τ⟩
            let σ := insert R ((τ.erase G.plus).erase G.ray)
            have hRnot_er : R ∉ (τ.erase G.plus).erase G.ray := fun h ↦
              hRnot_τ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
            have hprod_eq : (bergmanFan M).rayClass R *
                (bergmanFan M).coneMonomial (τ.erase G.plus) =
                bhmpwPull M heE hne ((bergmanFan (M ＼ {e})).rayClass (G.delRay heE hne)) *
                  (bergmanFan M).coneMonomial σ := by
              rw [SimplicialFan.coneMonomial_def, ← Finset.mul_prod_erase _ _ hGray_er,
                ← mul_assoc, hGR_eq, mul_assoc, SimplicialFan.coneMonomial_def,
                Finset.prod_insert hRnot_er]
            rw [hprod_eq]
            have hge2 : 2 ≤ k := by
              have hsub2 : ({G.ray, G.plus} : Finset (BergmanRay M)) ⊆ τ := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hGray_τ
                · rw [Finset.mem_singleton.mp hx']; exact hGplus_τ
              have hne2 : G.ray ≠ G.plus := fun h ↦ G.notMem (congrArg BergmanRay.val h ▸ heGP)
              have hc2 : ({G.ray, G.plus} : Finset (BergmanRay M)).card = 2 := Finset.card_pair hne2
              have := Finset.card_le_card hsub2; omega
            have hσ_card : σ.card = k - 1 := by
              rw [Finset.card_insert_of_notMem hRnot_er, Finset.card_erase_of_mem hGray_er,
                Finset.card_erase_of_mem hGplus_τ, hcard]; omega
            have hmem := bhmpwPull_mul_mem_bhmpwSpan M heE hne
              ((bergmanFan (M ＼ {e})).rayClass_mem_one (G.delRay heE hne))
              (ih_card (k - 1) (by omega) σ hσ_card)
            rwa [Nat.add_sub_of_le (by omega)] at hmem

/-- Every cone monomial of cardinality `k` lies in `bhmpwSpan M heE hne k`. -/
private lemma coneMonomial_mem_bhmpwSpan (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) :
    ∀ k (τ : Finset (BergmanRay M)), τ.card = k →
      (bergmanFan M).coneMonomial τ ∈ bhmpwSpan M heE hne k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hcard
    by_cases hτ : τ ∈ (bergmanFan M).cones
    swap
    · rw [(bergmanFan M).coneMonomial_eq_zero_of_notMem hτ]; exact Submodule.zero_mem _
    by_cases hsing : ∃ v₀ ∈ τ, v₀.val = {e}
    · -- Sublemma C: expand `x_{v₀}` using `c(e)=1, c(i₀)=-1`.
      obtain ⟨v₀, hv₀τ, hv₀val⟩ := hsing
      have hch := (mem_bergmanFan_cones_iff M).mp hτ
      have hi₀_ex : ∃ i₀ ∈ M.E, i₀ ≠ e ∧ ∀ Q ∈ τ.erase v₀, i₀ ∈ Q.val := by
        by_cases her : (τ.erase v₀).Nonempty
        · obtain ⟨Qmin, hQm, hQm_min⟩ :=
            Finset.exists_min_image (τ.erase v₀) (fun Q ↦ Q.val.card) her
          obtain ⟨hQm_ne, hQm_τ⟩ := Finset.mem_erase.mp hQm
          have hv₀ss : v₀.val ⊂ Qmin.val := by
            rcases hch v₀ hv₀τ Qmin hQm_τ with hsub | hsub
            · exact lt_of_le_of_ne hsub (fun h ↦ hQm_ne (BergmanRay.ext h.symm))
            · exfalso
              obtain ⟨x, hx⟩ := Qmin.nonempty
              have hxe : x = e := Finset.mem_singleton.mp (hv₀val ▸ hsub hx)
              have hsub' : v₀.val ⊆ Qmin.val := by
                rw [hv₀val]; exact Finset.singleton_subset_iff.mpr (hxe ▸ hx)
              exact hQm_ne (BergmanRay.ext (Finset.Subset.antisymm hsub hsub'))
          obtain ⟨i₀, hi₀⟩ := Finset.sdiff_nonempty.mpr hv₀ss.not_ge
          obtain ⟨hi₀Q, hi₀v₀⟩ := Finset.mem_sdiff.mp hi₀
          have hi₀ne : i₀ ≠ e := fun h ↦
            hi₀v₀ (by rw [hv₀val, h]; exact Finset.mem_singleton_self e)
          refine ⟨i₀, Qmin.subset_ground hi₀Q, hi₀ne, fun Q hQ ↦ ?_⟩
          have hQτ : Q ∈ τ := Finset.mem_of_mem_erase hQ
          rcases hch Qmin hQm_τ Q hQτ with hsub | hsub
          · exact hsub hi₀Q
          · exact Finset.eq_of_subset_of_card_le hsub (hQm_min Q hQ) ▸ hi₀Q
        · obtain ⟨i₀, hi₀E, hi₀v₀⟩ := Set.exists_of_ssubset v₀.ssubset_ground
          have hi₀ne : i₀ ≠ e := fun h ↦
            hi₀v₀ (by rw [hv₀val, h]; exact Finset.mem_singleton_self e)
          exact ⟨i₀, hi₀E, hi₀ne, fun Q hQ ↦ absurd ⟨Q, hQ⟩ her⟩
      obtain ⟨i₀, hi₀E, hi₀ne, hi₀_all⟩ := hi₀_ex
      let c : α → ℝ := fun i ↦ (if i = e then 1 else 0) - (if i = i₀ then 1 else 0)
      let f : BergmanRay M → ℝ := fun R ↦ ∑ i ∈ R.val, c i
      have hf_mem : f ∈ (bergmanFan M).linForms :=
        ⟨c, by simp [c, mem_groundFinset.mpr heE, mem_groundFinset.mpr hi₀E], fun _ ↦ rfl⟩
      have hf_v₀ : f v₀ = 1 := by simp [f, c, hv₀val, hi₀ne]
      have hlin := (bergmanFan M).sum_smul_rayClass_eq_zero hf_mem
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hf_v₀, one_smul] at hlin
      have hv₀_eq : (bergmanFan M).rayClass v₀ =
          -∑ R ∈ Finset.univ.erase v₀, f R • (bergmanFan M).rayClass R :=
        eq_neg_of_add_eq_zero_left hlin
      have hcm_eq : (bergmanFan M).coneMonomial τ =
          -∑ R ∈ Finset.univ.erase v₀,
            f R • ((bergmanFan M).rayClass R * (bergmanFan M).coneMonomial (τ.erase v₀)) := by
        rw [SimplicialFan.coneMonomial_def, ← Finset.mul_prod_erase _ _ hv₀τ,
          ← SimplicialFan.coneMonomial_def, hv₀_eq, neg_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun R _ ↦ ?_; rw [smul_mul_assoc]
      rw [hcm_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun R hRer ↦ ?_)
      have hRne : R ≠ v₀ := (Finset.mem_erase.mp hRer).1
      by_cases hfR : f R = 0
      · rw [hfR, zero_smul]; exact Submodule.zero_mem _
      refine Submodule.smul_mem _ (f R) ?_
      have hRnot : R ∉ τ.erase v₀ := fun hRτ' ↦ by
        have hRτ : R ∈ τ := Finset.mem_of_mem_erase hRτ'
        have heR : e ∈ R.val := by
          rcases hch v₀ hv₀τ R hRτ with hsub | hsub
          · exact hsub (by rw [hv₀val]; exact Finset.mem_singleton_self e)
          · exfalso
            obtain ⟨x, hx⟩ := R.nonempty
            have hxe : x = e := Finset.mem_singleton.mp (hv₀val ▸ hsub hx)
            have hsub' : v₀.val ⊆ R.val := by
              rw [hv₀val]; exact Finset.singleton_subset_iff.mpr (hxe ▸ hx)
            exact hRne (BergmanRay.ext (Finset.Subset.antisymm hsub hsub'))
        have hi₀R : i₀ ∈ R.val := hi₀_all R hRτ'
        apply hfR
        simp [f, c, heR, hi₀R]
      have hprod_eq : (bergmanFan M).rayClass R * (bergmanFan M).coneMonomial (τ.erase v₀) =
          (bergmanFan M).coneMonomial (insert R (τ.erase v₀)) := by
        rw [SimplicialFan.coneMonomial_def, SimplicialFan.coneMonomial_def,
          Finset.prod_insert hRnot]
      rw [hprod_eq]
      have hcard' : (insert R (τ.erase v₀)).card = k := by
        have hpos : 0 < τ.card := Finset.card_pos.mpr ⟨v₀, hv₀τ⟩
        rw [Finset.card_insert_of_notMem hRnot, Finset.card_erase_of_mem hv₀τ]; omega
      have hne_e' : ∀ F ∈ insert R (τ.erase v₀), F.val ≠ {e} := fun F hF hEq ↦ by
        rcases Finset.mem_insert.mp hF with rfl | hFer
        · exact hRne (BergmanRay.ext (hEq.trans hv₀val.symm))
        · exact (Finset.mem_erase.mp hFer).1 (BergmanRay.ext (hEq.trans hv₀val.symm))
      exact coneMonomial_mem_bhmpwSpan_noSingleton M heE hne ih _ hcard' hne_e'
    · push Not at hsing
      exact coneMonomial_mem_bhmpwSpan_noSingleton M heE hne ih τ hcard hsing

private lemma piece_le_bhmpwSpan (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (k : ℕ) :
    (bergmanFan M).piece k ≤ bhmpwSpan M heE hne k := by
  rw [(bergmanFan M).piece_eq_span_coneMonomial k, Submodule.span_le]
  rintro _ ⟨τ, _, rfl, rfl⟩
  exact coneMonomial_mem_bhmpwSpan M heE hne τ.card τ rfl

private lemma bhmpw_span0 (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    ∀ z ∈ (bergmanFan M).piece 0, ∃ a ∈ (bergmanFan (M ＼ {e})).piece 0,
      z = bhmpwPull M heE hne a := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  intro z hz
  obtain ⟨a, ha, hEq⟩ := piece_le_bhmpwSpan M heE hne 0 hz
  exact ⟨a, ha, hEq.symm⟩

private lemma bhmpw_spanS (M : Matroid α) [M.Loopless] {e : α}
    (heE : e ∈ M.E) (hne : ¬ M.IsColoop e) (m : ℕ) :
    let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
    ∀ z ∈ (bergmanFan M).piece (m + 1),
      ∃ a ∈ (bergmanFan (M ＼ {e})).piece (m + 1),
        ∃ y : ∀ G : BhmpwIdx M e,
          let _ : (M ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless M G.ray.subset_ground
          let _ : (M ／ (G.plus.val : Set α)).Loopless :=
            contract_loopless_of_isFlat M G.plus.isFlat
          (bhmpwBaseFan M G).piece m,
          z = bhmpwPull M heE hne a + ∑ G : BhmpwIdx M e, bhmpwPsi M G (y G).1 := by
  dsimp only
  let _ : (M ＼ {e}).Loopless := not_isColoop_delete_loopless M
  intro z hz
  obtain ⟨⟨⟨a, ha⟩, y⟩, hEq⟩ := piece_le_bhmpwSpan M heE hne (m + 1) hz
  exact ⟨a, ha, y, hEq.symm⟩

/-! ### 4. Main Theorem: `FullKahler` for All Loopless Bergman Fans -/

private lemma satisfiesKahlerPackage_cast_dim {A : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {deg₁ : 𝒜 d₁ →ₗ[ℝ] ℝ} {deg₂ : 𝒜 d₂ →ₗ[ℝ] ℝ}
    (hdeg : ∀ (x : A) (hx₁ : x ∈ 𝒜 d₁) (hx₂ : x ∈ 𝒜 d₂), deg₁ ⟨x, hx₁⟩ = deg₂ ⟨x, hx₂⟩)
    {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : GradedAlgebra.SatisfiesKahlerPackage 𝒜 d₁ deg₁ hℓ) :
    GradedAlgebra.SatisfiesKahlerPackage 𝒜 d₂ deg₂ hℓ := by
  subst hd
  have hEq : deg₁ = deg₂ := by ext ⟨x, hx⟩; exact hdeg x hx hx
  subst hEq; exact hKP

/-- **Main Theorem (Adiprasito–Huh–Katz / BHMPW)**: for every finite loopless matroid `M`,
the Bergman fan `bergmanFan M` satisfies the full Kähler package (`FullKahler`). -/
theorem fullKahler_bergmanFan (M : Matroid α) [M.Loopless] :
    (bergmanFan M).FullKahler (isBalanced_bergmanFan M) := by
  suffices haux : ∀ n (N : Matroid α) [N.Loopless], N.E.ncard = n →
      (bergmanFan N).FullKahler (isBalanced_bergmanFan N) from
    haux M.E.ncard M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N _ hn
    by_cases hr1 : N.rank ≤ 1
    · exact SimplicialFan.fullKahler_of_dim_zero (isBalanced_bergmanFan N)
        (by rw [bergmanFan_dim]; omega)
    by_cases hr2 : N.rank = 2
    · exact SimplicialFan.fullKahler_of_dim_one (isBalanced_bergmanFan N)
        (by rw [bergmanFan_dim]; omega)
        (fun u v ↦ bergmanFan_rayClass_eq_of_rank_eq_two N hr2 u v)
    have hr3 : 3 ≤ N.rank := by omega
    have hEne : N.E.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      have hr0 : N.rank = 0 := by rw [← rk_ground, hEmp, rk_empty]
      omega
    obtain ⟨e, heE⟩ := hEne
    have hdel_lt : (N ＼ {e}).E.ncard < n := by
      rw [← hn, delete_ground]
      exact Set.ncard_sdiff_singleton_lt_of_mem heE N.ground_finite
    by_cases hcol : N.IsColoop e
    · let _ : (N ＼ {e}).Loopless := coloop_delete_loopless N
      exact fullKahler_bergmanFan_of_isColoop N hcol (by omega)
        (ih (N ＼ {e}).E.ncard hdel_lt (N ＼ {e}) rfl)
    · -- Non-coloop BHMPW orthogonal decomposition + star ample-cone propagation.
      let _ : (N ＼ {e}).Loopless := not_isColoop_delete_loopless N
      have hFK_del : (bergmanFan (N ＼ {e})).FullKahler (isBalanced_bergmanFan (N ＼ {e})) :=
        ih (N ＼ {e}).E.ncard hdel_lt (N ＼ {e}) rfl
      have hFK_restr : ∀ F : BergmanRay N,
          let _ : (N ↾ (F.val : Set α)).Loopless := restr_is_loopless N F.subset_ground
          (bergmanFan (N ↾ (F.val : Set α))).FullKahler
            (isBalanced_bergmanFan (N ↾ (F.val : Set α))) := fun F ↦ by
        let _ : (N ↾ (F.val : Set α)).Loopless := restr_is_loopless N F.subset_ground
        have hlt : (N ↾ (F.val : Set α)).E.ncard < n := by
          rw [← hn, restrict_ground_eq]
          exact Set.ncard_lt_ncard F.ssubset_ground N.ground_finite
        exact ih _ hlt (N ↾ (F.val : Set α)) rfl
      have hFK_contr : ∀ F : BergmanRay N,
          let _ : (N ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat N F.isFlat
          (bergmanFan (N ／ (F.val : Set α))).FullKahler
            (isBalanced_bergmanFan (N ／ (F.val : Set α))) := fun F ↦ by
        let _ : (N ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat N F.isFlat
        have hss : (N ／ (F.val : Set α)).E ⊂ N.E := by
          rw [contract_ground]
          refine ⟨Set.sdiff_subset, fun hrev ↦ ?_⟩
          obtain ⟨x, hx⟩ := F.nonempty
          exact (hrev (F.subset_ground hx)).2 hx
        have hlt : (N ／ (F.val : Set α)).E.ncard < n :=
          hn ▸ Set.ncard_lt_ncard hss N.ground_finite
        exact ih _ hlt (N ／ (F.val : Set α)) rfl
      have hstar : ∀ F : BergmanRay N,
          ((bergmanFan N).star F).FullKahler ((isBalanced_bergmanFan N).star F) := fun F ↦ by
        let _ : (N ↾ (F.val : Set α)).Loopless := restr_is_loopless N F.subset_ground
        let _ : (N ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat N F.isFlat
        exact ((hFK_restr F).prod (hFK_contr F)).fanIso (bergmanFanStarIso N F).symm
      let ℓ₀ := bergmanEta (N ＼ {e})
      have hℓ₀_amp : (bergmanFan (N ＼ {e})).IsAmple ℓ₀ := isAmple_bergmanEta (N ＼ {e})
      let ℓ : (bergmanFan N).piece 1 :=
        ⟨bhmpwPull N heE hcol ℓ₀.1, bhmpwPull_mem_piece N heE hcol ℓ₀.2⟩
      have hℓ_nef : (bergmanFan N).IsNef ℓ := isNef_bhmpwPull N heE hcol hℓ₀_amp.isNef
      have hdim_del : (bergmanFan (N ＼ {e})).dim = (bergmanFan N).dim := by
        rw [bergmanFan_dim, bergmanFan_dim, not_isColoop_delete_rank N hcol]
      let deg₀ : (bergmanFan (N ＼ {e})).piece (bergmanFan N).dim →ₗ[ℝ] ℝ :=
        ((bergmanFan (N ＼ {e})).balancedDeg (isBalanced_bergmanFan (N ＼ {e}))).comp
          (LinearEquiv.ofEq _ _ (congrArg (bergmanFan (N ＼ {e})).piece hdim_del.symm)).toLinearMap
      have hKP₀ : GradedAlgebra.SatisfiesKahlerPackage (bergmanFan (N ＼ {e})).piece
          (bergmanFan N).dim deg₀ ℓ₀.2 :=
        satisfiesKahlerPackage_cast_dim (bergmanFan (N ＼ {e})).piece hdim_del
          (fun _ _ _ ↦ rfl) (hFK_del.kahler hℓ₀_amp)
      have hKPB : ∀ G : BhmpwIdx N e,
          let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
          let _ : (N ／ (G.plus.val : Set α)).Loopless :=
            contract_loopless_of_isFlat N G.plus.isFlat
          GradedAlgebra.SatisfiesKahlerPackage (bhmpwBaseFan N G).piece (bhmpwBaseFan N G).dim
            ((bhmpwBaseFan N G).balancedDeg
              ((isBalanced_bergmanFan _).prod (isBalanced_bergmanFan _)))
            (bhmpwRho_mem_piece N heE hcol G ℓ₀.2) := fun G ↦ by
        dsimp only
        let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
        let _ : (N ／ (G.plus.val : Set α)).Loopless :=
          contract_loopless_of_isFlat N G.plus.isFlat
        exact ((hFK_restr G.ray).prod (hFK_contr G.plus)).kahler
          (isAmple_bhmpwRho N heE hcol G hℓ₀_amp)
      have hKP : GradedAlgebra.SatisfiesKahlerPackage (bergmanFan N).piece (bergmanFan N).dim
          ((bergmanFan N).balancedDeg (isBalanced_bergmanFan N)) ℓ.2 :=
        GradedAlgebra.satisfiesKahlerPackage_of_orthoDecomp
          (bergmanFan N).piece (bergmanFan (N ＼ {e})).piece
          (d := (bergmanFan N).dim)
          (deg := (bergmanFan N).balancedDeg (isBalanced_bergmanFan N))
          (deg₀ := deg₀)
          (hℓ := ℓ.2) (hℓ₀ := ℓ₀.2)
          (ι := BhmpwIdx N e)
          (B := fun G ↦
            let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
            let _ : (N ／ (G.plus.val : Set α)).Loopless :=
              contract_loopless_of_isFlat N G.plus.isFlat
            (bhmpwBaseFan N G).ChowRing)
          (ℬ := fun G ↦
            let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
            let _ : (N ／ (G.plus.val : Set α)).Loopless :=
              contract_loopless_of_isFlat N G.plus.isFlat
            (bhmpwBaseFan N G).piece)
          (dB := fun G ↦
            let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
            let _ : (N ／ (G.plus.val : Set α)).Loopless :=
              contract_loopless_of_isFlat N G.plus.isFlat
            (bhmpwBaseFan N G).dim)
          (hdB := fun G ↦ bhmpwBaseFan_dim N G hr3)
          (degB := fun G ↦
            let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
            let _ : (N ／ (G.plus.val : Set α)).Loopless :=
              contract_loopless_of_isFlat N G.plus.isFlat
            (bhmpwBaseFan N G).balancedDeg
              ((isBalanced_bergmanFan _).prod (isBalanced_bergmanFan _)))
          (ℓB := fun G ↦ bhmpwRho N heE hcol G ℓ₀.1)
          (hℓB := fun G ↦ bhmpwRho_mem_piece N heE hcol G ℓ₀.2)
          ((bergmanFan (N ＼ {e})).piece_eq_bot_of_gt (by omega))
          (fun G ↦
            let _ : (N ↾ (G.ray.val : Set α)).Loopless := restr_is_loopless N G.ray.subset_ground
            let _ : (N ／ (G.plus.val : Set α)).Loopless :=
              contract_loopless_of_isFlat N G.plus.isFlat
            (bhmpwBaseFan N G).piece_eq_bot_of_gt (Nat.lt_succ_self _))
          (bhmpwPull N heE hcol).toLinearMap
          (fun {_} {_} ha ↦ bhmpwPull_mem_piece N heE hcol ha)
          (fun G ↦ bhmpwPsi N G)
          (fun G {_} {_} hy ↦ bhmpwPsi_mem_piece N G hy)
          (bhmpw_span0 N heE hcol)
          (bhmpw_spanS N heE hcol)
          (fun a ↦ (map_mul (bhmpwPull N heE hcol) ℓ₀.1 a).symm)
          (fun G y ↦ bhmpwPull_mul_psi N heE hcol G ℓ₀.1 y)
          (fun {_} {_} hm {a₁} {a₂} ha₁ ha₂ ↦ by
            let a : (bergmanFan (N ＼ {e})).piece (bergmanFan (N ＼ {e})).dim :=
              ⟨a₁ * a₂, (hm.trans hdim_del.symm) ▸ SetLike.GradedMul.mul_mem ha₁ ha₂⟩
            have hsub : (⟨(bhmpwPull N heE hcol).toLinearMap a₁ *
                  (bhmpwPull N heE hcol).toLinearMap a₂,
                hm ▸ SetLike.GradedMul.mul_mem (bhmpwPull_mem_piece N heE hcol ha₁)
                  (bhmpwPull_mem_piece N heE hcol ha₂)⟩ :
                (bergmanFan N).piece (bergmanFan N).dim) =
                ⟨bhmpwPull N heE hcol a.1, hdim_del ▸ bhmpwPull_mem_piece N heE hcol a.2⟩ := by
              apply Subtype.ext; exact (map_mul (bhmpwPull N heE hcol) a₁ a₂).symm
            exact (congrArg ((bergmanFan N).balancedDeg (isBalanced_bergmanFan N)) hsub).trans
              (balancedDeg_bhmpwPull N heE hcol a) )
          (fun G {_} {_} hm {_} ha {_} hy ↦
            balancedDeg_bhmpwPull_mul_psi N heE hcol hr3 G hm ha hy)
          (fun F G hFG {_} {_} hm {_} hy₁ {_} hy₂ ↦
            balancedDeg_psi_mul_psi_of_ne N heE hcol hr3 hFG hm hy₁ hy₂)
          (fun G {_} {_} hm {_} hy₁ {_} hy₂ ↦
            balancedDeg_psi_mul_psi_self N hr3 G hm hy₁ hy₂)
          hKP₀ hKPB
      exact SimplicialFan.fullKahler_of_star_one_nef (isBalanced_bergmanFan N) hstar
        ⟨bergmanEta N, isAmple_bergmanEta N⟩ hℓ_nef hKP

end BergmanKahlerProof

end Matroid
