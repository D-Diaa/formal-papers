module

public import PaperLib.Geometry.Toric.NewtonPolygon

/-!
# Low-Perimeter Classification on Smooth Complete Planar Toric Surfaces

Classification of non-boundary interior curves of anticanonical degree at most `3` on smooth
complete planar toric surfaces (`TauCeti.Toric.planarCyclicFan`):

1. **Primitive linear system of a fake toric projective plane**
   (`TauCeti.Toric.IsInFakeProjPlanePrimitiveSystem`): unit-edge-length circumscribing triangle
   characterization and its exact support-minimum sum identity
   `sum_toricSupportMin_eq_neg_det`.
2. **Low-anticanonical-degree classification**
   (`TauCeti.Toric.toricLowAnticanonicalDeg_classification`):
   every interior curve with positive anticanonical degree `≤ 3` satisfies either:
   - `toricAnticanonicalDeg = 2` with an opposite-ray `FanHom` to `projectiveLineFan`
     (`exists_oppositeRay_of_toricAnticanonicalDeg_eq_two`), or
   - `toricAnticanonicalDeg = 3` with a ray-deletion `Fan.IsSubdivision` onto a
     `fakeProjPlaneFan` sending the curve into its primitive linear system
     (`exists_fakeProjPlane_of_toricAnticanonicalDeg_eq_three`).
3. **Elimination form and witnesses**:
   `four_le_toricAnticanonicalDeg_of_no_low_deg_contraction`, `stdProjPlane_line_witness`,
   `p1ProdP1_ruling_witness`, and `not_isInFakeProjPlanePrimitiveSystem_stdProjPlane_conic`.

## Main declarations

* `TauCeti.Toric.IsInFakeProjPlanePrimitiveSystem`,
  `TauCeti.Toric.isInFakeProjPlanePrimitiveSystem_iff`,
  `TauCeti.Toric.IsInFakeProjPlanePrimitiveSystem.sum_toricSupportMin_eq_neg_det`
* `TauCeti.Toric.two_le_toricAnticanonicalDeg`,
  `TauCeti.Toric.exists_oppositeRay_of_toricAnticanonicalDeg_eq_two`,
  `TauCeti.Toric.exists_fakeProjPlane_of_toricAnticanonicalDeg_eq_three`,
  `TauCeti.Toric.toricLowAnticanonicalDeg_classification`,
  `TauCeti.Toric.four_le_toricAnticanonicalDeg_of_no_low_deg_contraction`
* `TauCeti.Toric.stdProjPlane_line_witness`,
  `TauCeti.Toric.p1ProdP1_ruling_witness`,
  `TauCeti.Toric.not_isInFakeProjPlanePrimitiveSystem_stdProjPlane_conic`
-/

@[expose] public section

namespace TauCeti.Toric

section LowPerimeterClassification

/-- Predicate expressing that a finite support $S$ on a planar triple of primitive rays
`(n₁, n₂, n₃)` lies in the *primitive linear system* of the corresponding fake toric projective
plane: there exist three vertices `v₁, v₂, v₃` (with `v₃ - v₁ = n₁^\perp`, `v₁ - v₂ = n₂^\perp`,
`v₂ - v₃ = n₃^\perp`) forming a circumscribing triangle of unit lattice edge lengths around `S`. -/
def IsInFakeProjPlanePrimitiveSystem (n₁ n₂ n₃ : Fin 2 → ℤ)
    (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) : Prop :=
  ∃ v₁ v₂ v₃ : Fin 2 → ℤ,
    v₃ - v₁ = planarPerp n₁ ∧
    v₁ - v₂ = planarPerp n₂ ∧
    v₂ - v₃ = planarPerp n₃ ∧
    planarDot v₁ n₁ = toricSupportMin S hS n₁ ∧
    planarDot v₁ n₂ = toricSupportMin S hS n₂ ∧
    planarDot v₂ n₂ = toricSupportMin S hS n₂ ∧
    planarDot v₂ n₃ = toricSupportMin S hS n₃ ∧
    planarDot v₃ n₃ = toricSupportMin S hS n₃ ∧
    planarDot v₃ n₁ = toricSupportMin S hS n₁

@[grind =] theorem isInFakeProjPlanePrimitiveSystem_iff (n₁ n₂ n₃ : Fin 2 → ℤ)
    (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) :
    IsInFakeProjPlanePrimitiveSystem n₁ n₂ n₃ S hS ↔
      ∃ v₁ v₂ v₃ : Fin 2 → ℤ,
        v₃ - v₁ = planarPerp n₁ ∧
        v₁ - v₂ = planarPerp n₂ ∧
        v₂ - v₃ = planarPerp n₃ ∧
        planarDot v₁ n₁ = toricSupportMin S hS n₁ ∧
        planarDot v₁ n₂ = toricSupportMin S hS n₂ ∧
        planarDot v₂ n₂ = toricSupportMin S hS n₂ ∧
        planarDot v₂ n₃ = toricSupportMin S hS n₃ ∧
        planarDot v₃ n₃ = toricSupportMin S hS n₃ ∧
        planarDot v₃ n₁ = toricSupportMin S hS n₁ :=
  Iff.rfl

/-- Any curve in the primitive linear system of a fake toric projective plane satisfies
`toricSupportMin S hS n₁ + toricSupportMin S hS n₂ + toricSupportMin S hS n₃ = -finTwoDet n₁ n₂`. -/
theorem IsInFakeProjPlanePrimitiveSystem.sum_toricSupportMin_eq_neg_det
    {n₁ n₂ n₃ : Fin 2 → ℤ} (h : IsFakeProjPlaneRays n₁ n₂ n₃)
    {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    (hp : IsInFakeProjPlanePrimitiveSystem n₁ n₂ n₃ S hS) :
    toricSupportMin S hS n₁ + toricSupportMin S hS n₂ + toricSupportMin S hS n₃ =
      -finTwoDet n₁ n₂ := by
  rcases hp with ⟨v₁, v₂, v₃, _, hv₁₂, _, h11, h12, _, h23, _, _⟩
  have hsum_zero : planarDot v₁ (n₁ + n₂ + n₃) = 0 := by
    rw [(isFakeProjPlaneRays_iff.mp h).2.2.2.1, planarDot_zero_right]
  rw [planarDot_add_right, planarDot_add_right, h11, h12] at hsum_zero
  have hv12_n3 : planarDot (v₁ - v₂) n₃ = finTwoDet n₂ n₃ := by
    rw [hv₁₂, planarDot_planarPerp_left]
  rw [planarDot_sub_left, h23, h.det_snd_trd] at hv12_n3
  linarith

private lemma balanced_weights_two_le {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {w : Fin c → ℕ}
    (hprim : ∀ i, IsPrimitive (r i))
    (hbal : ∑ i : Fin c, (w i : ℤ) • r i = 0)
    (hpos : 0 < ∑ i : Fin c, w i) :
    2 ≤ ∑ i : Fin c, w i := by
  by_contra hlt
  have hsum1 : ∑ i : Fin c, w i = 1 := by omega
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin c, w i ≠ 0)
  have hwi_le : w i ≤ 1 := by
    have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  have hwi : w i = 1 := by omega
  have hothers : ∀ j, j ≠ i → w j = 0 := fun j hji ↦ by
    have := Finset.sum_le_sum_of_subset (f := w) (Finset.subset_univ ({i, j} : Finset (Fin c)))
    rw [Finset.sum_pair hji.symm] at this; omega
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hothers j hji]; simp)
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), hwi, Nat.cast_one, one_smul] at hbal
  exact (hprim i).ne_zero hbal

private lemma balanced_weights_eq_two {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {w : Fin c → ℕ}
    (hprim : ∀ i, IsPrimitive (r i))
    (hbal : ∑ i : Fin c, (w i : ℤ) • r i = 0)
    (hsum : ∑ i : Fin c, w i = 2) :
    ∃ i j : Fin c, i ≠ j ∧ w i = 1 ∧ w j = 1 ∧ (∀ k, k ≠ i → k ≠ j → w k = 0) ∧
      r i + r j = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin c, w k ≠ 0)
  have hwi_le : w i ≤ 2 := by
    have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  have hwi_ne2 : w i ≠ 2 := by
    intro h2
    have hothers : ∀ j, j ≠ i → w j = 0 := fun j hji ↦ by
      have := Finset.sum_le_sum_of_subset (f := w) (Finset.subset_univ ({i, j} : Finset (Fin c)))
      rw [Finset.sum_pair hji.symm] at this; omega
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hothers j hji]; simp)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), h2] at hbal
    have hri0 : r i = 0 := by
      ext k; have hk := congrFun hbal k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Nat.cast_ofNat] at hk ⊢; omega
    exact (hprim i).ne_zero hri0
  have hwi : w i = 1 := by omega
  have hrem : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i); omega
  obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ j ∈ Finset.univ.erase i, w j ≠ 0)
  have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  have hwj_le : w j ≤ 1 := by
    have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) hj_mem; omega
  have hwj : w j = 1 := by omega
  have hothers : ∀ k, k ≠ i → k ≠ j → w k = 0 := fun k hki hkj ↦ by
    have := Finset.sum_le_sum_of_subset (f := w) (Finset.subset_univ ({i, j, k} : Finset (Fin c)))
    rw [Finset.sum_insert (by simp [hji.symm, hki.symm]), Finset.sum_pair hkj.symm] at this; omega
  refine ⟨i, j, hji.symm, hwi, hwj, hothers, ?_⟩
  have hsum_ij : ∑ k : Fin c, (w k : ℤ) • r k = (w i : ℤ) • r i + (w j : ℤ) • r j := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin c))) (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hothers k hk.1 hk.2]; simp), Finset.sum_pair hji.symm]
  rw [hsum_ij, hwi, hwj, Nat.cast_one, one_smul, one_smul] at hbal
  exact hbal

private lemma balanced_weights_eq_three {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {w : Fin c → ℕ}
    (hprim : ∀ i, IsPrimitive (r i))
    (hbal : ∑ i : Fin c, (w i : ℤ) • r i = 0)
    (hsum : ∑ i : Fin c, w i = 3) :
    ∃ i j k : Fin c, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      w i = 1 ∧ w j = 1 ∧ w k = 1 ∧
      (∀ l, l ≠ i → l ≠ j → l ≠ k → w l = 0) ∧
      r i + r j + r k = 0 := by
  have hle1 : ∀ i : Fin c, w i ≤ 1 := by
    intro i; by_contra hgt
    have hwi_le : w i ≤ 3 := by
      have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
    rcases (by omega : w i = 2 ∨ w i = 3) with h2 | h3
    · have hrem : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
        have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i); omega
      obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
        ∑ j ∈ Finset.univ.erase i, w j ≠ 0)
      have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      have hwj_le : w j ≤ 1 := by
        have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) hj_mem; omega
      have hwj : w j = 1 := by omega
      have hothers : ∀ k, k ≠ i → k ≠ j → w k = 0 := fun k hki hkj ↦ by
        have := Finset.sum_le_sum_of_subset (f := w)
          (Finset.subset_univ ({i, j, k} : Finset (Fin c)))
        rw [Finset.sum_insert (by simp [hji.symm, hki.symm]), Finset.sum_pair hkj.symm] at this
        omega
      have hsum_ij : ∑ k : Fin c, (w k : ℤ) • r k = (w i : ℤ) • r i + (w j : ℤ) • r j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin c))) (fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hothers k hk.1 hk.2]; simp), Finset.sum_pair hji.symm]
      rw [hsum_ij, h2, hwj, Nat.cast_one, one_smul] at hbal
      have hrj : r j = (-2 : ℤ) • r i := by
        ext a; have ha := congrFun hbal a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Nat.cast_ofNat] at ha ⊢
        omega
      obtain ⟨f, hf⟩ := isPrimitive_def.mp (hprim j)
      rw [hrj, map_smul, smul_eq_mul] at hf; omega
    · have hothers : ∀ j, j ≠ i → w j = 0 := fun j hji ↦ by
        have := Finset.sum_le_sum_of_subset (f := w) (Finset.subset_univ ({i, j} : Finset (Fin c)))
        rw [Finset.sum_pair hji.symm] at this; omega
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hothers j hji]; simp)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), h3] at hbal
      have hri0 : r i = 0 := by
        ext a; have ha := congrFun hbal a
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Nat.cast_ofNat] at ha ⊢; omega
      exact (hprim i).ne_zero hri0
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ l : Fin c, w l ≠ 0)
  have hwi : w i = 1 := by have := hle1 i; omega
  have hrem1 : ∑ l ∈ Finset.univ.erase i, w l = 2 := by
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i); omega
  obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ l ∈ Finset.univ.erase i, w l ≠ 0)
  have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  have hwj : w j = 1 := by have := hle1 j; omega
  have hrem2 : ∑ l ∈ (Finset.univ.erase i).erase j, w l = 1 := by
    have := Finset.add_sum_erase (Finset.univ.erase i) w hj_mem; omega
  obtain ⟨k, hk_mem, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ l ∈ (Finset.univ.erase i).erase j, w l ≠ 0)
  have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
  have hwk : w k = 1 := by have := hle1 k; omega
  have hothers : ∀ l, l ≠ i → l ≠ j → l ≠ k → w l = 0 := fun l hli hlj hlk ↦ by
    have := Finset.sum_le_sum_of_subset (f := w)
      (Finset.subset_univ ({i, j, k, l} : Finset (Fin c)))
    rw [Finset.sum_insert (by simp [hji.symm, hki.symm, hli.symm]),
      Finset.sum_insert (by simp [hkj.symm, hlj.symm]), Finset.sum_pair hlk.symm] at this
    omega
  refine ⟨i, j, k, hji.symm, hki.symm, hkj.symm, hwi, hwj, hwk, hothers, ?_⟩
  have hsum_ijk : ∑ l : Fin c, (w l : ℤ) • r l =
      (w i : ℤ) • r i + (w j : ℤ) • r j + (w k : ℤ) • r k := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin c))) (fun l _ hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [hothers l hl.1 hl.2.1 hl.2.2]; simp),
      Finset.sum_insert (by simp [hji.symm, hki.symm]), Finset.sum_pair hkj.symm, add_assoc]
  rw [hsum_ijk, hwi, hwj, hwk, Nat.cast_one, one_smul, one_smul, one_smul] at hbal
  exact hbal

private lemma finTwoDet_ne_zero_of_prim_sum_zero {u v w : Fin 2 → ℤ}
    (hu : IsPrimitive u) (hv : IsPrimitive v) (hw : IsPrimitive w)
    (hne : u ≠ v) (hsum : u + v + w = 0) :
    finTwoDet u v ≠ 0 := by
  intro hdet
  obtain ⟨f, hf⟩ := isPrimitive_def.mp hu
  have hlin : (f v) • u = v := by
    have hv_eq : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    have hu_eq : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    have hfv : f v = v 0 * f (Pi.single 0 1) + v 1 * f (Pi.single 1 1) := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hfu : u 0 * f (Pi.single 0 1) + u 1 * f (Pi.single 1 1) = 1 := by
      have htmp : f u = u 0 * f (Pi.single 0 1) + u 1 * f (Pi.single 1 1) := by
        conv_lhs => rw [hu_eq]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
    rw [finTwoDet_apply] at hdet
    ext k; fin_cases k
    · change f v * u 0 = v 0
      rw [hfv]
      linear_combination f (Pi.single 1 1) * hdet + v 0 * hfu
    · change f v * u 1 = v 1
      rw [hfv]
      linear_combination -f (Pi.single 0 1) * hdet + v 1 * hfu
  obtain ⟨g, hg⟩ := isPrimitive_def.mp hv
  rw [← hlin, map_smul, smul_eq_mul] at hg
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hg |>.imp (·.1) (·.1) with h1 | hm1
  · rw [h1, one_smul] at hlin; exact hne hlin
  · rw [hm1, neg_one_smul] at hlin
    rw [← hlin, add_neg_cancel, zero_add] at hsum
    exact hw.ne_zero hsum

private lemma exists_cyclicPrev_iterate_eq {c : ℕ} (hc : 0 < c) (a b : Fin c) :
    ∃ k : ℕ, cyclicPrev^[k] a = b := by
  have hiter : ∀ k : ℕ, (cyclicPrev^[k] a).1 = (a.1 + k * (c - 1)) % c := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt a.2]
    | succ m ih =>
      rw [Function.iterate_succ_apply', cyclicPrev_val, ih]
      have h1 : (a.1 + m * (c - 1)) % c + c - 1 = (a.1 + m * (c - 1)) % c + (c - 1) := by omega
      rw [h1, Nat.mod_add_mod]; congr 1; ring
  refine ⟨(a.1 + c - b.1) % c, ?_⟩
  ext; rw [hiter]
  set k := (a.1 + c - b.1) % c
  have hmul : a.1 + k * (c - 1) + k = a.1 + k * c := by
    have : k * (c - 1) + k = k * c := by cases c with | zero => omega | succ c' => simp; ring
    omega
  have hk_add : (a.1 + c - b.1 + b.1) % c = a.1 % c := by
    rw [Nat.sub_add_cancel (by omega : b.1 ≤ a.1 + c), Nat.add_mod_right]
  have hsub : (k + b.1) % c = a.1 := by
    dsimp [k]; rw [Nat.mod_add_mod, hk_add, Nat.mod_eq_of_lt a.2]
  have hcong : (a.1 + k * (c - 1) + k) % c = a.1 := by
    rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
  set x := (a.1 + k * (c - 1)) % c
  have hxlt : x < c := Nat.mod_lt _ hc
  have hmod_eq : (x + k) % c = (b.1 + k) % c := by
    dsimp [x]; rw [Nat.mod_add_mod, hcong, add_comm b.1 k, hsub]
  have hdvd : (c : ℤ) ∣ (x : ℤ) - (b.1 : ℤ) := by
    have hz : ((x : ℤ) + (k : ℤ)) % (c : ℤ) = ((b.1 : ℤ) + (k : ℤ)) % (c : ℤ) := by
      exact_mod_cast hmod_eq
    refine ⟨((x : ℤ) + (k : ℤ)) / (c : ℤ) - ((b.1 : ℤ) + (k : ℤ)) / (c : ℤ), ?_⟩
    have h1 := Int.emod_add_mul_ediv ((x : ℤ) + (k : ℤ)) (c : ℤ)
    have h2 := Int.emod_add_mul_ediv ((b.1 : ℤ) + (k : ℤ)) (c : ℤ)
    linarith
  have habs : |(x : ℤ) - (b.1 : ℤ)| < (c : ℤ) := by rw [abs_lt]; constructor <;> omega
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith [abs_lt.mp habs]
  rw [hq0, mul_zero] at hq
  omega

private lemma planarPerp_sum_two_ne_zero {u v w : Fin 2 → ℤ}
    (hsum : u + v + w = 0) (hdet : 0 < finTwoDet u v) :
    planarPerp u + planarPerp v ≠ 0 ∧
    planarPerp v + planarPerp w ≠ 0 ∧
    planarPerp u + planarPerp w ≠ 0 := by
  have hp_sum : planarPerp u + planarPerp v + planarPerp w = 0 := by
    rw [← planarPerp_add, ← planarPerp_add, hsum, planarPerp_zero]
  have hp_ne : ∀ x : Fin 2 → ℤ, finTwoDet u v ≠ 0 →
      (x = u ∨ x = v ∨ x = w) → planarPerp x ≠ 0 := by
    intro x hd hx h0
    have hx0 : x = 0 := planarPerp_injective (h0.trans planarPerp_zero.symm)
    rcases hx with rfl | rfl | rfl
    · rw [hx0, finTwoDet_zero_left] at hd; exact hd rfl
    · rw [hx0, finTwoDet_zero_right] at hd; exact hd rfl
    · rw [hx0, add_zero] at hsum
      rw [eq_neg_of_add_eq_zero_right hsum, finTwoDet_neg_right, finTwoDet_self, neg_zero] at hd
      exact hd rfl
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have : planarPerp w = 0 := by rw [h0, zero_add] at hp_sum; exact hp_sum
    exact hp_ne w hdet.ne' (Or.inr (Or.inr rfl)) this
  · have : planarPerp u = 0 := by rw [add_assoc, h0, add_zero] at hp_sum; exact hp_sum
    exact hp_ne u hdet.ne' (Or.inl rfl) this
  · have : planarPerp v = 0 := by
      have : planarPerp u + planarPerp w + planarPerp v = 0 := by
        rw [← hp_sum]; abel
      rw [h0, zero_add] at this; exact this
    exact hp_ne v hdet.ne' (Or.inr (Or.inl rfl)) this

private lemma isInFakeProjPlanePrimitiveSystem_of_three_edges {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} {hS : S.Nonempty}
    {i₁ i₂ i₃ : Fin c}
    (hsum : r i₁ + r i₂ + r i₃ = 0) (hdet : 0 < finTwoDet (r i₁) (r i₂))
    (hw1 : cyclicEdgeDist r S hS i₁ = 1) (hw2 : cyclicEdgeDist r S hS i₂ = 1)
    (hw3 : cyclicEdgeDist r S hS i₃ = 1)
    (hall : ∀ l, l ≠ i₁ → l ≠ i₂ → l ≠ i₃ → cyclicEdgeDist r S hS l = 0) :
    IsInFakeProjPlanePrimitiveSystem (r i₁) (r i₂) (r i₃) S hS := by
  have hdet_all := (isRegular_planarCyclicFan_iff h).mp hreg
  have hstep : ∀ l : Fin c,
      cyclicCircumscribingVertex r S hS (cyclicPrev l) - cyclicCircumscribingVertex r S hS l =
        (cyclicEdgeDist r S hS l : ℤ) • planarPerp (r l) := fun l ↦ by
    have h₀₁ : finTwoDet (r (cyclicPrev l)) (r l) = 1 := by
      simpa only [cyclicNext_cyclicPrev] using hdet_all (cyclicPrev l)
    simpa only [cyclicEdgeDist_def, cyclicCircumscribingVertex_def, cyclicNext_cyclicPrev] using
      circumscribingVertex_sub_eq_latticeSegmentDist_zsmul_planarPerp
        (S := S) (hS := hS) h₀₁ (hdet_all l)
  have hprev_eq : ∀ l : Fin c, l ≠ i₁ → l ≠ i₂ → l ≠ i₃ →
      cyclicCircumscribingVertex r S hS (cyclicPrev l) = cyclicCircumscribingVertex r S hS l :=
    fun l h1 h2 h3 ↦ latticeSegmentDist_eq_zero_iff.mp (hall l h1 h2 h3)
  have hreach_prev : ∀ (k : ℕ) (a : Fin c),
      (∀ t < k, cyclicPrev^[t] a ≠ i₁ ∧ cyclicPrev^[t] a ≠ i₂ ∧ cyclicPrev^[t] a ≠ i₃) →
      cyclicCircumscribingVertex r S hS (cyclicPrev^[k] a) =
        cyclicCircumscribingVertex r S hS a := by
    intro k; induction k with
    | zero => intro a _; rfl
    | succ m ih =>
      intro a havoid
      have hlast := havoid m (Nat.lt_succ_self m)
      rw [Function.iterate_succ_apply', hprev_eq _ hlast.1 hlast.2.1 hlast.2.2,
        ih a (fun t ht ↦ havoid t (Nat.lt_succ_of_lt ht))]
  have hmem3 : ∀ a : Fin c,
      cyclicCircumscribingVertex r S hS a = cyclicCircumscribingVertex r S hS i₁ ∨
      cyclicCircumscribingVertex r S hS a = cyclicCircumscribingVertex r S hS i₂ ∨
      cyclicCircumscribingVertex r S hS a = cyclicCircumscribingVertex r S hS i₃ := fun a ↦ by
    classical
    have hex1 : ∃ k : ℕ, cyclicPrev^[k] a = i₁ ∨ cyclicPrev^[k] a = i₂ ∨ cyclicPrev^[k] a = i₃ :=
      let ⟨k, hk⟩ := exists_cyclicPrev_iterate_eq (Fin.pos a) a i₁
      ⟨k, Or.inl hk⟩
    have hspec := Nat.find_spec hex1
    have havoid : ∀ t < Nat.find hex1,
        cyclicPrev^[t] a ≠ i₁ ∧ cyclicPrev^[t] a ≠ i₂ ∧ cyclicPrev^[t] a ≠ i₃ := fun t ht ↦ by
      have hn := Nat.find_min hex1 ht; push Not at hn; exact hn
    have heq := hreach_prev (Nat.find hex1) a havoid
    rcases hspec with h1 | h2 | h3
    · exact Or.inl (by rw [← heq, h1])
    · exact Or.inr (Or.inl (by rw [← heq, h2]))
    · exact Or.inr (Or.inr (by rw [← heq, h3]))
  set v₁ := cyclicCircumscribingVertex r S hS i₁
  set v₂ := cyclicCircumscribingVertex r S hS i₂
  set v₃ := cyclicCircumscribingVertex r S hS i₃
  have hd1 : cyclicCircumscribingVertex r S hS (cyclicPrev i₁) - v₁ = planarPerp (r i₁) := by
    rw [hstep i₁, hw1, Nat.cast_one, one_smul]
  have hd2 : cyclicCircumscribingVertex r S hS (cyclicPrev i₂) - v₂ = planarPerp (r i₂) := by
    rw [hstep i₂, hw2, Nat.cast_one, one_smul]
  have hd3 : cyclicCircumscribingVertex r S hS (cyclicPrev i₃) - v₃ = planarPerp (r i₃) := by
    rw [hstep i₃, hw3, Nat.cast_one, one_smul]
  have hdot1 : planarDot v₁ (r i₁) = toricSupportMin S hS (r i₁) :=
    planarDot_circumscribingVertex_left (hdet_all i₁)
  have hdot2 : planarDot v₂ (r i₂) = toricSupportMin S hS (r i₂) :=
    planarDot_circumscribingVertex_left (hdet_all i₂)
  have hdot3 : planarDot v₃ (r i₃) = toricSupportMin S hS (r i₃) :=
    planarDot_circumscribingVertex_left (hdet_all i₃)
  have hdot_prev : ∀ l : Fin c,
      planarDot (cyclicCircumscribingVertex r S hS (cyclicPrev l)) (r l) =
        toricSupportMin S hS (r l) := fun l ↦ by
    have h01 : finTwoDet (r (cyclicPrev l)) (r l) = 1 := by
      simpa only [cyclicNext_cyclicPrev] using hdet_all (cyclicPrev l)
    simpa only [cyclicCircumscribingVertex_def, cyclicNext_cyclicPrev] using
      planarDot_circumscribingVertex_right (S := S) (hS := hS) h01
  have hdot_prev1 := hdot_prev i₁
  have hdot_prev2 := hdot_prev i₂
  have hdot_prev3 := hdot_prev i₃
  have ⟨hne12, hne23, hne13⟩ := planarPerp_sum_two_ne_zero hsum hdet
  have hprev_ne_self : ∀ l : Fin c,
      cyclicCircumscribingVertex r S hS (cyclicPrev l) - cyclicCircumscribingVertex r S hS l =
        planarPerp (r l) →
      cyclicCircumscribingVertex r S hS (cyclicPrev l) ≠ cyclicCircumscribingVertex r S hS l :=
    fun l hdl heq ↦ by
      rw [heq, sub_self] at hdl
      exact (h.isPrimitive l).ne_zero (planarPerp_injective (hdl.symm.trans planarPerp_zero.symm))
  have hprev1_cases : cyclicCircumscribingVertex r S hS (cyclicPrev i₁) = v₂ ∨
      cyclicCircumscribingVertex r S hS (cyclicPrev i₁) = v₃ :=
    (hmem3 (cyclicPrev i₁)).resolve_left (hprev_ne_self i₁ hd1)
  have hprev2_cases : cyclicCircumscribingVertex r S hS (cyclicPrev i₂) = v₁ ∨
      cyclicCircumscribingVertex r S hS (cyclicPrev i₂) = v₃ := by
    rcases hmem3 (cyclicPrev i₂) with h1 | h2 | h3
    · exact Or.inl h1
    · exact (hprev_ne_self i₂ hd2 h2).elim
    · exact Or.inr h3
  have hprev3_cases : cyclicCircumscribingVertex r S hS (cyclicPrev i₃) = v₁ ∨
      cyclicCircumscribingVertex r S hS (cyclicPrev i₃) = v₂ := by
    rcases hmem3 (cyclicPrev i₃) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hprev_ne_self i₃ hd3 h3).elim
  have hcsum_le : toricSupportMin S hS (r i₁) + toricSupportMin S hS (r i₂) +
      toricSupportMin S hS (r i₃) ≤ 0 := by
    let m := hS.choose
    have hm : m ∈ S := hS.choose_spec
    have h0 : planarDot m (r i₁ + r i₂ + r i₃) = 0 := by rw [hsum, planarDot_zero_right]
    rw [planarDot_add_right, planarDot_add_right] at h0
    linarith [toricSupportMin_le S hS (r i₁) hm, toricSupportMin_le S hS (r i₂) hm,
      toricSupportMin_le S hS (r i₃) hm]
  have hprev1_eq : cyclicCircumscribingVertex r S hS (cyclicPrev i₁) = v₃ := by
    rcases hprev1_cases with h1v2 | h1v3
    · exfalso; rw [h1v2] at hd1 hdot_prev1
      rcases hprev2_cases with h2v1 | h2v3
      · rw [h2v1] at hd2; exact hne12 (by rw [← hd1, ← hd2]; abel)
      · rw [h2v3] at hd2 hdot_prev2
        rcases hprev3_cases with h3v1 | h3v2
        · rw [h3v1] at hd3 hdot_prev3
          have hv1_sum : planarDot v₁ (r i₁ + r i₂ + r i₃) = 0 := by
            rw [hsum, planarDot_zero_right]
          rw [planarDot_add_right, planarDot_add_right, hdot1, hdot_prev3] at hv1_sum
          have hv2_n2 : planarDot (v₂ - v₁) (r i₂) = finTwoDet (r i₁) (r i₂) := by
            rw [hd1, planarDot_planarPerp_left]
          rw [planarDot_sub_left, hdot2] at hv2_n2
          linarith
        · rw [h3v2] at hd3; exact hne23 (by rw [← hd2, ← hd3]; abel)
    · exact h1v3
  rw [hprev1_eq] at hd1 hdot_prev1
  have hprev2_eq : cyclicCircumscribingVertex r S hS (cyclicPrev i₂) = v₁ := by
    rcases hprev2_cases with h2v1 | h2v3
    · exact h2v1
    · exfalso; rw [h2v3] at hd2
      rcases hprev3_cases with h3v1 | h3v2
      · rw [h3v1] at hd3; exact hne13 (by rw [← hd1, ← hd3]; abel)
      · rw [h3v2] at hd3; exact hne23 (by rw [← hd2, ← hd3]; abel)
  rw [hprev2_eq] at hd2 hdot_prev2
  have hprev3_eq : cyclicCircumscribingVertex r S hS (cyclicPrev i₃) = v₂ := by
    rcases hprev3_cases with h3v1 | h3v2
    · exfalso; rw [h3v1] at hd3; exact hne13 (by rw [← hd1, ← hd3]; abel)
    · exact h3v2
  rw [hprev3_eq] at hd3 hdot_prev3
  exact ⟨v₁, v₂, v₃, hd1, hd2, hd3, hdot1, hdot_prev2, hdot2, hdot_prev3, hdot3, hdot_prev1⟩

/-- **Lower bound on anticanonical degree**: every interior curve with positive anticanonical degree
on a smooth complete planar toric surface has $C' \cdot (-K_S) \ge 2$. -/
theorem two_le_toricAnticanonicalDeg {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (hpos : 0 < toricAnticanonicalDeg r S hS) :
    2 ≤ toricAnticanonicalDeg r S hS := by
  rw [toricAnticanonicalDeg_eq_sum_edgeDist h hreg S hS] at hpos ⊢
  exact balanced_weights_two_le h.isPrimitive (sum_edgeDist_zsmul_rays_eq_zero h hreg S hS) hpos

/-- **Anticanonical degree $2$ classification**: if $C' \cdot (-K_S) = 2$, then there exist opposite
rays $r_i + r_j = 0$ inducing a genuine `FanHom` $\pi : \Sigma(r) \to \Sigma_{\mathbb{P}^1}$
(`planarCyclicFan.toProjectiveLineFanHom h h_opp`) contracting the curve $C'$ to a point. -/
theorem exists_oppositeRay_of_toricAnticanonicalDeg_eq_two {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (h2 : toricAnticanonicalDeg r S hS = 2) :
    ∃ (i j : Fin c) (h_opp : r i + r j = 0),
      i ≠ j ∧
      cyclicEdgeDist r S hS i = 1 ∧
      cyclicEdgeDist r S hS j = 1 ∧
      (∀ k, k ≠ i → k ≠ j → cyclicEdgeDist r S hS k = 0) ∧
      (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap (r i) = 0 ∧
      (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap (r j) = 0 ∧
      Function.Surjective (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap := by
  rw [toricAnticanonicalDeg_eq_sum_edgeDist h hreg S hS] at h2
  obtain ⟨i, j, hij, hwi, hwj, hall, h_opp⟩ :=
    balanced_weights_eq_two h.isPrimitive (sum_edgeDist_zsmul_rays_eq_zero h hreg S hS) h2
  refine ⟨i, j, h_opp, hij, hwi, hwj, hall, ?_, ?_, ?_⟩
  · simp [planarCyclicFan.toProjectiveLineFanHom_latticeMap]
  · simp [planarCyclicFan.toProjectiveLineFanHom_latticeMap,
      oppositeRayQuotHom_apply_of_add_eq_zero h_opp]
  · rw [planarCyclicFan.toProjectiveLineFanHom_latticeMap]
    exact oppositeRayQuotHom_surjective (h.isPrimitive i)

/-- **Anticanonical degree $3$ classification**: if $C' \cdot (-K_S) = 3$, then there exist three
rays $r_{i_1}, r_{i_2}, r_{i_3}$ forming a fake toric projective plane
(`hfake : IsFakeProjPlaneRays (r i₁) (r i₂) (r i₃)`), a genuine ray-deletion subdivision
`(planarCyclicFan h).IsSubdivision (fakeProjPlaneFan hfake)` (hence a birational toric morphism
`FanHom` and algebraic morphism `FanHom.algebraicMap`), and $S$ lies in the primitive linear system
of `fakeProjPlaneFan hfake`. -/
theorem exists_fakeProjPlane_of_toricAnticanonicalDeg_eq_three {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) (h3 : toricAnticanonicalDeg r S hS = 3) :
    ∃ (i₁ i₂ i₃ : Fin c) (hfake : IsFakeProjPlaneRays (r i₁) (r i₂) (r i₃)),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      cyclicEdgeDist r S hS i₁ = 1 ∧
      cyclicEdgeDist r S hS i₂ = 1 ∧
      cyclicEdgeDist r S hS i₃ = 1 ∧
      (∀ l, l ≠ i₁ → l ≠ i₂ → l ≠ i₃ → cyclicEdgeDist r S hS l = 0) ∧
      (planarCyclicFan h).IsSubdivision (fakeProjPlaneFan hfake) ∧
      IsInFakeProjPlanePrimitiveSystem (r i₁) (r i₂) (r i₃) S hS := by
  rw [toricAnticanonicalDeg_eq_sum_edgeDist h hreg S hS] at h3
  obtain ⟨i, j, k, hij, hik, hjk, hwi, hwj, hwk, hall, hsum⟩ :=
    balanced_weights_eq_three h.isPrimitive (sum_edgeDist_zsmul_rays_eq_zero h hreg S hS) h3
  have hdet_ne : finTwoDet (r i) (r j) ≠ 0 :=
    finTwoDet_ne_zero_of_prim_sum_zero (h.isPrimitive i) (h.isPrimitive j) (h.isPrimitive k)
      (h.injective.ne hij) hsum
  rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
  · have hgt' : 0 < finTwoDet (r j) (r i) := by rw [finTwoDet_swap]; omega
    have hsum' : r j + r i + r k = 0 := by rw [add_comm (r j) (r i)]; exact hsum
    have hfake : IsFakeProjPlaneRays (r j) (r i) (r k) :=
      isFakeProjPlaneRays_iff.mpr
        ⟨h.isPrimitive j, h.isPrimitive i, h.isPrimitive k, hsum', hgt'⟩
    have hall' : ∀ l, l ≠ j → l ≠ i → l ≠ k → cyclicEdgeDist r S hS l = 0 :=
      fun l hlj hli hlk ↦ hall l hli hlj hlk
    refine ⟨j, i, k, hfake, hij.symm, hjk, hik, hwj, hwi, hwk, hall',
      planarCyclicFan.isSubdivision_fakeProjPlaneFan h hsum' hgt',
      isInFakeProjPlanePrimitiveSystem_of_three_edges h hreg hsum' hgt' hwj hwi hwk hall'⟩
  · have hfake : IsFakeProjPlaneRays (r i) (r j) (r k) :=
      isFakeProjPlaneRays_iff.mpr
        ⟨h.isPrimitive i, h.isPrimitive j, h.isPrimitive k, hsum, hgt⟩
    refine ⟨i, j, k, hfake, hij, hik, hjk, hwi, hwj, hwk, hall,
      planarCyclicFan.isSubdivision_fakeProjPlaneFan h hsum hgt,
      isInFakeProjPlanePrimitiveSystem_of_three_edges h hreg hsum hgt hwi hwj hwk hall⟩

/-- **Low-anticanonical-degree classification on smooth projective toric surfaces**:
every interior curve $C' \subset S$ with $0 < C' \cdot (-K_S) \le 3$ satisfies either:
(i) $C' \cdot (-K_S) = 2$ and there is an opposite-ray toric morphism `FanHom`
$\pi : \Sigma(r) \to \Sigma_{\mathbb{P}^1}$ contracting $C'$ to a point, or
(ii) $C' \cdot (-K_S) = 3$ and there is a ray-deletion subdivision onto a fake toric projective
plane `fakeProjPlaneFan hfake` sending $C'$ into its primitive linear system. -/
theorem toricLowAnticanonicalDeg_classification {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty)
    (hpos : 0 < toricAnticanonicalDeg r S hS) (hle3 : toricAnticanonicalDeg r S hS ≤ 3) :
    (toricAnticanonicalDeg r S hS = 2 ∧
      ∃ (i j : Fin c) (h_opp : r i + r j = 0),
        i ≠ j ∧ cyclicEdgeDist r S hS i = 1 ∧ cyclicEdgeDist r S hS j = 1 ∧
        (∀ k, k ≠ i → k ≠ j → cyclicEdgeDist r S hS k = 0) ∧
        (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap (r i) = 0 ∧
        (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap (r j) = 0 ∧
        Function.Surjective (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap) ∨
    (toricAnticanonicalDeg r S hS = 3 ∧
      ∃ (i₁ i₂ i₃ : Fin c) (hfake : IsFakeProjPlaneRays (r i₁) (r i₂) (r i₃)),
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        cyclicEdgeDist r S hS i₁ = 1 ∧ cyclicEdgeDist r S hS i₂ = 1 ∧
        cyclicEdgeDist r S hS i₃ = 1 ∧
        (∀ l, l ≠ i₁ → l ≠ i₂ → l ≠ i₃ → cyclicEdgeDist r S hS l = 0) ∧
        (planarCyclicFan h).IsSubdivision (fakeProjPlaneFan hfake) ∧
        IsInFakeProjPlanePrimitiveSystem (r i₁) (r i₂) (r i₃) S hS) := by
  have hge2 := two_le_toricAnticanonicalDeg h hreg hS hpos
  rcases (by omega : toricAnticanonicalDeg r S hS = 2 ∨ toricAnticanonicalDeg r S hS = 3) with
    h2 | h3
  · exact Or.inl ⟨h2, exists_oppositeRay_of_toricAnticanonicalDeg_eq_two h hreg hS h2⟩
  · exact Or.inr ⟨h3, exists_fakeProjPlane_of_toricAnticanonicalDeg_eq_three h hreg hS h3⟩

/-- **Elimination form**: if an interior curve $C' \subset S$ with positive anticanonical degree
satisfies neither Case (i) nor Case (ii), then $C' \cdot (-K_S) \ge 4$. -/
theorem four_le_toricAnticanonicalDeg_of_no_low_deg_contraction {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty)
    (hpos : 0 < toricAnticanonicalDeg r S hS)
    (hnoP1 : ¬ ∃ (i j : Fin c), i ≠ j ∧ r i + r j = 0 ∧
      cyclicEdgeDist r S hS i = 1 ∧ cyclicEdgeDist r S hS j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → cyclicEdgeDist r S hS k = 0)
    (hnoFake : ¬ ∃ (i₁ i₂ i₃ : Fin c) (hfake : IsFakeProjPlaneRays (r i₁) (r i₂) (r i₃)),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      (planarCyclicFan h).IsSubdivision (fakeProjPlaneFan hfake) ∧
      IsInFakeProjPlanePrimitiveSystem (r i₁) (r i₂) (r i₃) S hS) :
    4 ≤ toricAnticanonicalDeg r S hS := by
  by_contra hlt
  rcases toricLowAnticanonicalDeg_classification h hreg hS hpos (by omega) with
    ⟨_, i, j, h_opp, hij, hwi, hwj, hall, _, _, _⟩ |
    ⟨_, i₁, i₂, i₃, hfake, h12, h13, h23, _, _, _, _, hsub, hprim⟩
  · exact hnoP1 ⟨i, j, hij, h_opp, hwi, hwj, hall⟩
  · exact hnoFake ⟨i₁, i₂, i₃, hfake, h12, h13, h23, hsub, hprim⟩

/-! ### Positive and Negative Witnesses -/

/-- Explicit evaluation formula for `cyclicEdgeDist r S hS i` in terms of the three adjacent ray
support minima `c_prev`, `c_curr`, and `c_next`. -/
theorem cyclicEdgeDist_eq {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (S : Finset (Fin 2 → ℤ))
    (hS : S.Nonempty) (i : Fin c) {c₀ c₁ c₂ : ℤ}
    (h₀ : toricSupportMin S hS (r (cyclicPrev i)) = c₀)
    (h₁ : toricSupportMin S hS (r i) = c₁)
    (h₂ : toricSupportMin S hS (r (cyclicNext i)) = c₂) :
    cyclicEdgeDist r S hS i =
      latticeSegmentDist (supportingLineInter (r (cyclicPrev i)) (r i) c₀ c₁)
        (supportingLineInter (r i) (r (cyclicNext i)) c₁ c₂) := by
  simp only [cyclicEdgeDist_def, cyclicCircumscribingVertex_def, circumscribingVertex_def,
    cyclicNext_cyclicPrev, h₀, h₁, h₂]

/-- Helper to evaluate `toricSupportMin S hS n = c` from a witness `m ∈ S` and lower bound. -/
theorem toricSupportMin_eq_of_mem (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (n m : Fin 2 → ℤ) (c : ℤ) (hm : m ∈ S) (hval : planarDot m n = c)
    (hle : ∀ x ∈ S, c ≤ planarDot x n) :
    toricSupportMin S hS n = c :=
  (toricSupportMin_eq_iff S hS n c).2 ⟨hle, m, hm, hval⟩

/-- Positive witness for Case (ii) and `IsInFakeProjPlanePrimitiveSystem`: a line $1 + x + y$ on
$\mathbb{P}^2$ has anticanonical degree $3$ and lies in the primitive linear system of
$\mathbb{P}^2$. -/
theorem stdProjPlane_line_witness :
    let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}
    ∃ hS : S.Nonempty,
      toricAnticanonicalDeg stdProjPlaneRays S hS = 3 ∧
      IsInFakeProjPlanePrimitiveSystem ![1, 0] ![0, 1] ![-1, -1] S hS := by
  intro S
  have hS : S.Nonempty := ⟨![0, 0], by simp [S]⟩
  have hm0 : toricSupportMin S hS ![1, 0] = 0 :=
    toricSupportMin_eq_of_mem S hS ![1, 0] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm1 : toricSupportMin S hS ![0, 1] = 0 :=
    toricSupportMin_eq_of_mem S hS ![0, 1] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm2 : toricSupportMin S hS ![-1, -1] = -1 :=
    toricSupportMin_eq_of_mem S hS ![-1, -1] ![1, 0] (-1) (by simp [S]) (by simp) (by simp [S])
  have hcyc : IsCyclicPlanarFanRays stdProjPlaneRays :=
    isFakeProjPlaneRays_stdProjPlane.isCyclicPlanarFanRays
  have hreg : (planarCyclicFan hcyc).IsRegular :=
    (isRegular_planarCyclicFan_iff hcyc).2 fun i ↦ by fin_cases i <;> decide
  have he0 : cyclicEdgeDist stdProjPlaneRays S hS 0 = 1 := by
    rw [cyclicEdgeDist_eq stdProjPlaneRays S hS 0
      (show toricSupportMin S hS (stdProjPlaneRays 2) = -1 from hm2)
      (show toricSupportMin S hS (stdProjPlaneRays 0) = 0 from hm0)
      (show toricSupportMin S hS (stdProjPlaneRays 1) = 0 from hm1)]; decide
  have he1 : cyclicEdgeDist stdProjPlaneRays S hS 1 = 1 := by
    rw [cyclicEdgeDist_eq stdProjPlaneRays S hS 1
      (show toricSupportMin S hS (stdProjPlaneRays 0) = 0 from hm0)
      (show toricSupportMin S hS (stdProjPlaneRays 1) = 0 from hm1)
      (show toricSupportMin S hS (stdProjPlaneRays 2) = -1 from hm2)]; decide
  have he2 : cyclicEdgeDist stdProjPlaneRays S hS 2 = 1 := by
    rw [cyclicEdgeDist_eq stdProjPlaneRays S hS 2
      (show toricSupportMin S hS (stdProjPlaneRays 1) = 0 from hm1)
      (show toricSupportMin S hS (stdProjPlaneRays 2) = -1 from hm2)
      (show toricSupportMin S hS (stdProjPlaneRays 0) = 0 from hm0)]; decide
  have hdeg : toricAnticanonicalDeg stdProjPlaneRays S hS = 3 := by
    rw [toricAnticanonicalDeg_eq_sum_edgeDist hcyc hreg S hS, Fin.sum_univ_three, he0, he1, he2]
  refine ⟨hS, hdeg, ![0, 0], ![1, 0], ![0, 1], by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hm0, hm1, hm2] <;> decide

/-- Positive witness for Case (i): a ruling $1 + y$ on $\mathbb{P}^1 \times \mathbb{P}^1$ has
anticanonical degree $2$ and is contracted by the opposite-ray projection to $\mathbb{P}^1$. -/
theorem p1ProdP1_ruling_witness :
    let S : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1]}
    ∃ hS : S.Nonempty,
      toricAnticanonicalDeg p1ProdP1Rays S hS = 2 ∧
      cyclicEdgeDist p1ProdP1Rays S hS 0 = 1 ∧
      cyclicEdgeDist p1ProdP1Rays S hS 2 = 1 := by
  intro S
  have hS : S.Nonempty := ⟨![0, 0], by simp [S]⟩
  have hm0 : toricSupportMin S hS ![1, 0] = 0 :=
    toricSupportMin_eq_of_mem S hS ![1, 0] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm1 : toricSupportMin S hS ![0, 1] = 0 :=
    toricSupportMin_eq_of_mem S hS ![0, 1] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm2 : toricSupportMin S hS ![-1, 0] = 0 :=
    toricSupportMin_eq_of_mem S hS ![-1, 0] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm3 : toricSupportMin S hS ![0, -1] = -1 :=
    toricSupportMin_eq_of_mem S hS ![0, -1] ![0, 1] (-1) (by simp [S]) (by simp) (by simp [S])
  have he0 : cyclicEdgeDist p1ProdP1Rays S hS 0 = 1 := by
    rw [cyclicEdgeDist_eq p1ProdP1Rays S hS 0
      (show toricSupportMin S hS (p1ProdP1Rays 3) = -1 from hm3)
      (show toricSupportMin S hS (p1ProdP1Rays 0) = 0 from hm0)
      (show toricSupportMin S hS (p1ProdP1Rays 1) = 0 from hm1)]; decide
  have he1 : cyclicEdgeDist p1ProdP1Rays S hS 1 = 0 := by
    rw [cyclicEdgeDist_eq p1ProdP1Rays S hS 1
      (show toricSupportMin S hS (p1ProdP1Rays 0) = 0 from hm0)
      (show toricSupportMin S hS (p1ProdP1Rays 1) = 0 from hm1)
      (show toricSupportMin S hS (p1ProdP1Rays 2) = 0 from hm2)]; decide
  have he2 : cyclicEdgeDist p1ProdP1Rays S hS 2 = 1 := by
    rw [cyclicEdgeDist_eq p1ProdP1Rays S hS 2
      (show toricSupportMin S hS (p1ProdP1Rays 1) = 0 from hm1)
      (show toricSupportMin S hS (p1ProdP1Rays 2) = 0 from hm2)
      (show toricSupportMin S hS (p1ProdP1Rays 3) = -1 from hm3)]; decide
  have he3 : cyclicEdgeDist p1ProdP1Rays S hS 3 = 0 := by
    rw [cyclicEdgeDist_eq p1ProdP1Rays S hS 3
      (show toricSupportMin S hS (p1ProdP1Rays 2) = 0 from hm2)
      (show toricSupportMin S hS (p1ProdP1Rays 3) = -1 from hm3)
      (show toricSupportMin S hS (p1ProdP1Rays 0) = 0 from hm0)]; decide
  have hdeg : toricAnticanonicalDeg p1ProdP1Rays S hS = 2 := by
    rw [toricAnticanonicalDeg_eq_sum_edgeDist isCyclicPlanarFanRays_p1ProdP1
      isRegular_planarCyclicFan_p1ProdP1 S hS, Fin.sum_univ_four, he0, he1, he2, he3]
  exact ⟨hS, hdeg, he0, he2⟩

/-- Negative witness for `IsInFakeProjPlanePrimitiveSystem`: the conic $1 + x + y + x y$ on
$\mathbb{P}^2$ has support minima summing to $-2 \ne -1 = -\det((1,0), (0,1))$, so it does not lie
in the primitive linear system of $\mathbb{P}^2$. -/
theorem not_isInFakeProjPlanePrimitiveSystem_stdProjPlane_conic :
    let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
    ∀ hS : S.Nonempty,
      ¬ IsInFakeProjPlanePrimitiveSystem ![1, 0] ![0, 1] ![-1, -1] S hS := by
  intro S hS hp
  have hsum := hp.sum_toricSupportMin_eq_neg_det isFakeProjPlaneRays_stdProjPlane
  have hm0 : toricSupportMin S hS ![1, 0] = 0 :=
    toricSupportMin_eq_of_mem S hS ![1, 0] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm1 : toricSupportMin S hS ![0, 1] = 0 :=
    toricSupportMin_eq_of_mem S hS ![0, 1] ![0, 0] 0 (by simp [S]) (by simp) (by simp [S])
  have hm2 : toricSupportMin S hS ![-1, -1] = -2 :=
    toricSupportMin_eq_of_mem S hS ![-1, -1] ![1, 1] (-2) (by simp [S]) (by simp) (by simp [S])
  have hdet : finTwoDet (![1, 0] : Fin 2 → ℤ) ![0, 1] = 1 := by decide
  omega

end LowPerimeterClassification

end TauCeti.Toric
