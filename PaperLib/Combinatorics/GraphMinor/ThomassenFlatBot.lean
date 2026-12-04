module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBase

/-!
# Flatness Reduction — Two-Chord Cuts and Bottom Map Construction

This helper module provides the two planar-map surgeries used by `ThomassenFlatBoundary`:
1. `exists_deleteFixedDart_dartCycle` and `exists_deleteFourFixedDarts`: splice fixed-point darts
   out of a `facePerm` dart cycle.
2. `exists_twoChordCut_sep`: adds chords between `x ≠ w` in two distinct faces and cuts along the
   resulting 2-cycle, returning a separation `(V_L, V_R)` with `V_L ∩ V_R = {x, w}` and a boolean
   dart side-coloring `isL`.
3. `exists_bottomMap_of_starCycle`: cuts `M₀` along the simple neighbor cycle `C_Q` around
   `x = C i₀`, deletes one edge at `x`, contracts the other into `x_prev`, and splices out the
   four resulting fixed darts to yield a planar map `M_bot` on `{w : W // w ≠ C i₀}` containing
   `M₀[W \ {x}]` with injective outer face `C_bot`.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 1. Fixed-Dart Splicing on a Face Cycle -/

private lemma finRotate_val_if {k : ℕ} (a : Fin k) :
    (finRotate k a).1 = if a.1 + 1 < k then a.1 + 1 else 0 := by
  rw [Q4CMap.finRotate_val_eq]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a.1 + 1 = k := by omega
    rw [heq, Nat.mod_self]

private lemma finRotate_succAbove_eq {k : ℕ} (hk : 1 ≤ k) (i₀ : Fin (k + 1)) (j : Fin k) :
    (finRotate (k + 1) (i₀.succAbove j) = i₀ →
      finRotate (k + 1) i₀ = i₀.succAbove (finRotate k j)) ∧
    (finRotate (k + 1) (i₀.succAbove j) ≠ i₀ →
      finRotate (k + 1) (i₀.succAbove j) = i₀.succAbove (finRotate k j)) := by
  have h1 := finRotate_val_if (i₀.succAbove j)
  have h2 := finRotate_val_if i₀
  have h3 := finRotate_val_if j
  have hsa : ∀ a : Fin k, (i₀.succAbove a).1 = if a.1 < i₀.1 then a.1 else a.1 + 1 := by
    intro a
    by_cases h : a.castSucc < i₀
    · have hlt : a.1 < i₀.1 := Fin.lt_def.mp h
      rw [Fin.succAbove_of_castSucc_lt i₀ a h]
      simp only [hlt, ↓reduceIte]; rfl
    · have hge : ¬ a.1 < i₀.1 := not_lt.mpr (Fin.le_def.mp (not_lt.mp h))
      rw [Fin.succAbove_of_le_castSucc i₀ a (not_lt.mp h)]
      simp only [hge, ↓reduceIte]; rfl
  have hsj := hsa j
  have hsr := hsa (finRotate k j)
  constructor
  · intro heq
    apply Fin.ext
    have hval : (finRotate (k + 1) (i₀.succAbove j)).1 = i₀.1 := congrArg Fin.val heq
    split_ifs at h1 h2 h3 hsj hsr <;> omega
  · intro hne
    apply Fin.ext
    have hval : (finRotate (k + 1) (i₀.succAbove j)).1 ≠ i₀.1 := fun h ↦ hne (Fin.ext h)
    split_ifs at h1 h2 h3 hsj hsr <;> omega

/-- Splice a fixed-point dart `c i₀` (`M.α (c i₀) = c i₀`, `M.ρ (c i₀) ≠ c i₀`) out of
an injective `facePerm`-cycle `c : Fin (k + 1) → Fin M.n` (`1 ≤ k`). -/
private lemma exists_deleteFixedDart_dartCycle (M : Q4CMap W) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin (k + 1) → Fin M.n) (hc_inj : Function.Injective c)
    (hc_rot : ∀ i : Fin (k + 1), c (finRotate (k + 1) i) = M.facePerm (c i))
    (i₀ : Fin (k + 1)) (hα : M.α (c i₀) = c i₀) (hρ : M.ρ (c i₀) ≠ c i₀) :
    ∃ (M' : Q4CMap W) (ι : Fin M'.n ↪ Fin M.n) (c' : Fin k → Fin M'.n),
      (∀ d', M'.vtx d' = M.vtx (ι d')) ∧
      (∀ d', ι (M'.α d') = M.α (ι d')) ∧
      (∀ j : Fin k, ι (c' j) = c (i₀.succAbove j)) ∧
      Function.Injective c' ∧
      (∀ j : Fin k, c' (finRotate k j) = M'.facePerm (c' j)) ∧
      M'.toSimpleGraph = M.toSimpleGraph := by
  classical
  obtain ⟨M', ι, _, _, hcov, hvtx, hα', _, hface', hgr, _⟩ :=
    M.exists_deleteFixedDart (c i₀) hα hρ
  have hne_c : ∀ j : Fin k, c (i₀.succAbove j) ≠ c i₀ :=
    fun j h ↦ Fin.succAbove_ne i₀ j (hc_inj h)
  let c' : Fin k → Fin M'.n := fun j ↦ (hcov (c (i₀.succAbove j)) (hne_c j)).choose
  have hc'_eq : ∀ j : Fin k, ι (c' j) = c (i₀.succAbove j) :=
    fun j ↦ (hcov (c (i₀.succAbove j)) (hne_c j)).choose_spec
  have hc'_inj : Function.Injective c' := fun j₁ j₂ h ↦
    Fin.succAbove_right_injective (hc_inj (by rw [← hc'_eq j₁, ← hc'_eq j₂, h]))
  have hρ_inv_iff :
      ∀ i : Fin (k + 1), c i = M.ρ⁻¹ (c i₀) ↔ finRotate (k + 1) i = i₀ := by
    intro i
    constructor
    · intro h
      have h1 : M.facePerm (c i) = c i₀ := by
        change M.α (M.ρ (c i)) = c i₀
        rw [h, show M.ρ (M.ρ⁻¹ (c i₀)) = c i₀ from by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply], hα]
      exact hc_inj ((hc_rot i).trans h1)
    · intro h
      have h1 : M.facePerm (c i) = c i₀ := by rw [← hc_rot i, h]
      change M.α (M.ρ (c i)) = c i₀ at h1
      have h2 : M.ρ (c i) = c i₀ := by
        have := congrArg M.α h1
        rwa [M.hα (M.ρ (c i)), hα] at this
      exact (M.ρ.eq_symm_apply).mpr h2
  refine ⟨M', ι, c', hvtx, hα', hc'_eq, hc'_inj, fun j ↦ ?_, hgr⟩
  apply ι.injective
  rw [hc'_eq (finRotate k j), hface' (c' j), hc'_eq j]
  have hfin := finRotate_succAbove_eq hk i₀ j
  by_cases h : c (i₀.succAbove j) = M.ρ⁻¹ (c i₀)
  · simp only [h, ↓reduceIte]
    rw [← hc_rot i₀, hfin.1 ((hρ_inv_iff _).mp h)]
  · simp only [h, ↓reduceIte]
    rw [← hc_rot (i₀.succAbove j), hfin.2 (mt (hρ_inv_iff _).mpr h)]

/-- Helper: if two distinct darts share the same vertex, then `M.ρ d₁ ≠ d₁`. -/
private lemma rot_ne_self_of_ne_same_vtx (M : Q4CMap W) {d₁ d₂ : Fin M.n}
    (hne : d₁ ≠ d₂) (hv : M.vtx d₁ = M.vtx d₂) : M.ρ d₁ ≠ d₁ := by
  intro hfix
  have hsc : M.ρ.SameCycle d₁ d₂ := (M.hvtx_sameCycle d₁ d₂).mpr hv
  obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
  have hpow : ∀ n : ℕ, (M.ρ ^ n) d₁ = d₁ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hfix]
  exact hne (by rw [← ht, hpow t])

/-- Splice four fixed-point darts at indices `1, 2, 3` and `L + 2` out of an `(L + m)`-dart
`facePerm`-cycle (`4 ≤ L`, `4 ≤ m`), preserving `toSimpleGraph` and tracking vertices. -/
private lemma exists_deleteFourFixedDarts (M₀ : Q4CMap W) {L m : ℕ}
    (hL : 4 ≤ L) (hm : 4 ≤ m)
    (c0 : Fin (L + m) → Fin M₀.n) (hc0_inj : Function.Injective c0)
    (hc0_rot : ∀ t : Fin (L + m), c0 (finRotate (L + m) t) = M₀.facePerm (c0 t))
    (hα1 : M₀.α (c0 ⟨1, by omega⟩) = c0 ⟨1, by omega⟩)
    (hα2 : M₀.α (c0 ⟨2, by omega⟩) = c0 ⟨2, by omega⟩)
    (hα3 : M₀.α (c0 ⟨3, by omega⟩) = c0 ⟨3, by omega⟩)
    (hαA : M₀.α (c0 ⟨L + 2, by omega⟩) = c0 ⟨L + 2, by omega⟩)
    (hv1 : M₀.vtx (c0 ⟨1, by omega⟩) = M₀.vtx (c0 ⟨0, by omega⟩))
    (hv2 : M₀.vtx (c0 ⟨2, by omega⟩) = M₀.vtx (c0 ⟨0, by omega⟩))
    (hv3 : M₀.vtx (c0 ⟨3, by omega⟩) = M₀.vtx (c0 ⟨0, by omega⟩))
    (hvA : M₀.vtx (c0 ⟨L + 2, by omega⟩) = M₀.vtx (c0 ⟨L + 1, by omega⟩)) :
    let L_bot := (L - 1) + (m - 3)
    ∃ (M_bot : Q4CMap W) (c_bot : Fin L_bot → Fin M_bot.n),
      Function.Injective c_bot ∧
      (∀ t : Fin L_bot, c_bot (finRotate L_bot t) = M_bot.facePerm (c_bot t)) ∧
      (∀ t : Fin L_bot,
        M_bot.vtx (c_bot t) =
          M₀.vtx (c0 ⟨if t.1 = 0 then 0 else if t.1 < L - 1 then t.1 + 3 else t.1 + 4,
            by split_ifs <;> omega⟩)) ∧
      M_bot.toSimpleGraph = M₀.toSimpleGraph := by
  classical
  let N0 : ℕ := L + m
  have hcast_rot : ∀ {a b : ℕ} (hab : a = b) (i : Fin a),
      (finRotate a i).cast hab = finRotate b (i.cast hab) := by
    intro a b hab i
    apply Fin.ext
    rw [Fin.val_cast, finRotate_val_if, finRotate_val_if, Fin.val_cast]
    split_ifs <;> omega
  -- Step 1: delete index `L + 2`.
  let idxA : Fin N0 := ⟨L + 2, by omega⟩
  have hρA : M₀.ρ (c0 idxA) ≠ c0 idxA :=
    rot_ne_self_of_ne_same_vtx M₀
      (fun h ↦ absurd (congrArg Fin.val (hc0_inj h)) (by dsimp only [idxA]; omega)) hvA
  have hN0 : N0 = (N0 - 1) + 1 := by omega
  let c0' : Fin ((N0 - 1) + 1) → Fin M₀.n := fun t ↦ c0 (t.cast hN0.symm)
  obtain ⟨M1, ι1, c1, hvM1, hαM1, hc1_eq, hc1_inj, hc1_rot, hgr1⟩ :=
    exists_deleteFixedDart_dartCycle M₀ (k := N0 - 1) (by omega) c0'
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (hc0_inj h)))
      (fun i ↦ by dsimp only [c0']; rw [hcast_rot hN0.symm i, hc0_rot])
      (idxA.cast hN0) (by simpa [c0'] using hαA) (by simpa [c0'] using hρA)
  have hc1_val : ∀ j : Fin (N0 - 1),
      ι1 (c1 j) = c0 ⟨if j.1 < L + 2 then j.1 else j.1 + 1, by split_ifs <;> omega⟩ := by
    intro j; rw [hc1_eq j]; dsimp only [c0']; congr 1; apply Fin.ext
    by_cases hlt : j.castSucc < idxA.cast hN0
    · have h1 : j.1 < L + 2 := Fin.lt_def.mp hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp only [Fin.val_cast, h1, ↓reduceIte]; rfl
    · have h1 : ¬ j.1 < L + 2 := not_lt.mpr (Fin.le_def.mp (not_lt.mp hlt))
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]
      simp only [Fin.val_cast, h1, ↓reduceIte]; rfl
  -- Step 2: delete index `3`.
  have hN1 : N0 - 1 = (N0 - 2) + 1 := by omega
  let c1' : Fin ((N0 - 2) + 1) → Fin M1.n := fun t ↦ c1 (t.cast hN1.symm)
  let idxB : Fin ((N0 - 2) + 1) := ⟨3, by omega⟩
  have hαB : M1.α (c1' idxB) = c1' idxB := by
    apply ι1.injective; rw [hαM1]; dsimp only [c1']; rw [hc1_val]
    have hlt : 3 < L + 2 := by omega
    simp only [idxB, Fin.val_cast, hlt, ↓reduceIte]; exact hα3
  have hρB : M1.ρ (c1' idxB) ≠ c1' idxB :=
    rot_ne_self_of_ne_same_vtx M1 (d₂ := c1' ⟨0, by omega⟩)
      (fun h ↦ by
        have hv := congrArg Fin.val (hc1_inj h)
        dsimp only [idxB] at hv; simp only [Fin.val_cast] at hv; omega)
      (by
        dsimp only [c1']; rw [hvM1, hvM1, hc1_val, hc1_val]
        have hlt3 : 3 < L + 2 := by omega
        have hlt0 : 0 < L + 2 := by omega
        simp only [idxB, Fin.val_cast, hlt3, hlt0, ↓reduceIte]; exact hv3)
  obtain ⟨M2, ι2, c2, hvM2, hαM2, hc2_eq, hc2_inj, hc2_rot, hgr2⟩ :=
    exists_deleteFixedDart_dartCycle M1 (k := N0 - 2) (by omega) c1'
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (hc1_inj h)))
      (fun i ↦ by dsimp only [c1']; rw [hcast_rot hN1.symm i, hc1_rot])
      idxB hαB hρB
  have hc2_val : ∀ j : Fin (N0 - 2),
      ι1 (ι2 (c2 j)) =
        c0 ⟨if j.1 < 3 then j.1 else if j.1 + 1 < L + 2 then j.1 + 1 else j.1 + 2,
          by split_ifs <;> omega⟩ := by
    intro j; rw [hc2_eq j]; dsimp only [c1']; rw [hc1_val]; congr 1; apply Fin.ext
    by_cases hlt : j.castSucc < idxB
    · have h1 : (idxB.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      have h2 : j.1 < 3 := Fin.lt_def.mp hlt
      have h3 : j.1 < L + 2 := by omega
      simp only [Fin.val_cast, h1, h2, h3, ↓reduceIte]
    · have h1 : (idxB.succAbove j).1 = j.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; rfl
      have h2 : ¬ j.1 < 3 := not_lt.mpr (Fin.le_def.mp (not_lt.mp hlt))
      simp only [Fin.val_cast, h1, h2, ↓reduceIte]
  -- Step 3: delete index `2`.
  have hN2 : N0 - 2 = (N0 - 3) + 1 := by omega
  let c2' : Fin ((N0 - 3) + 1) → Fin M2.n := fun t ↦ c2 (t.cast hN2.symm)
  let idxC : Fin ((N0 - 3) + 1) := ⟨2, by omega⟩
  have hαC : M2.α (c2' idxC) = c2' idxC := by
    apply ι2.injective; apply ι1.injective; rw [hαM2, hαM1]; dsimp only [c2']; rw [hc2_val]
    simp only [idxC, Fin.val_cast, show 2 < 3 by omega, ↓reduceIte]; exact hα2
  have hρC : M2.ρ (c2' idxC) ≠ c2' idxC :=
    rot_ne_self_of_ne_same_vtx M2 (d₂ := c2' ⟨0, by omega⟩)
      (fun h ↦ by
        have hv := congrArg Fin.val (hc2_inj h)
        dsimp only [idxC] at hv; simp only [Fin.val_cast] at hv; omega)
      (by
        dsimp only [c2']; rw [hvM2, hvM1, hvM2, hvM1, hc2_val, hc2_val]
        simp only [idxC, Fin.val_cast, show 2 < 3 by omega, show 0 < 3 by omega, ↓reduceIte]
        exact hv2)
  obtain ⟨M3, ι3, c3, hvM3, hαM3, hc3_eq, hc3_inj, hc3_rot, hgr3⟩ :=
    exists_deleteFixedDart_dartCycle M2 (k := N0 - 3) (by omega) c2'
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (hc2_inj h)))
      (fun i ↦ by dsimp only [c2']; rw [hcast_rot hN2.symm i, hc2_rot])
      idxC hαC hρC
  have hc3_val : ∀ j : Fin (N0 - 3),
      ι1 (ι2 (ι3 (c3 j))) =
        c0 ⟨if j.1 < 2 then j.1 else if j.1 + 2 < L + 2 then j.1 + 2 else j.1 + 3,
          by split_ifs <;> omega⟩ := by
    intro j; rw [hc3_eq j]; dsimp only [c2']; rw [hc2_val]; congr 1; apply Fin.ext
    by_cases hlt : j.castSucc < idxC
    · have h1 : (idxC.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      have h2 : j.1 < 2 := Fin.lt_def.mp hlt
      have h3 : j.1 < 3 := by omega
      simp only [Fin.val_cast, h1, h2, h3, ↓reduceIte]
    · have h1 : (idxC.succAbove j).1 = j.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; rfl
      have h2 : ¬ j.1 < 2 := not_lt.mpr (Fin.le_def.mp (not_lt.mp hlt))
      have h3 : ¬ j.1 + 1 < 3 := by omega
      simp only [Fin.val_cast, h1, h2, h3, ↓reduceIte]
  -- Step 4: delete index `1`.
  let L_bot : ℕ := (L - 1) + (m - 3)
  have hN3 : N0 - 3 = L_bot + 1 := by omega
  let c3' : Fin (L_bot + 1) → Fin M3.n := fun t ↦ c3 (t.cast hN3.symm)
  let idxD : Fin (L_bot + 1) := ⟨1, by omega⟩
  have hαD : M3.α (c3' idxD) = c3' idxD := by
    apply ι3.injective; apply ι2.injective; apply ι1.injective
    rw [hαM3, hαM2, hαM1]; dsimp only [c3']; rw [hc3_val]
    simp only [idxD, Fin.val_cast, show 1 < 2 by omega, ↓reduceIte]; exact hα1
  have hρD : M3.ρ (c3' idxD) ≠ c3' idxD :=
    rot_ne_self_of_ne_same_vtx M3 (d₂ := c3' ⟨0, by omega⟩)
      (fun h ↦ by
        have hv := congrArg Fin.val (hc3_inj h)
        dsimp only [idxD] at hv; simp only [Fin.val_cast] at hv; omega)
      (by
        dsimp only [c3']; rw [hvM3, hvM2, hvM1, hvM3, hvM2, hvM1, hc3_val, hc3_val]
        simp only [idxD, Fin.val_cast, show 1 < 2 by omega, show 0 < 2 by omega, ↓reduceIte]
        exact hv1)
  obtain ⟨M_bot, ι4, c_bot, hvM4, _, hc4_eq, hc4_inj, hc4_rot, hgr4⟩ :=
    exists_deleteFixedDart_dartCycle M3 (k := L_bot) (by omega) c3'
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (hc3_inj h)))
      (fun i ↦ by dsimp only [c3']; rw [hcast_rot hN3.symm i, hc3_rot])
      idxD hαD hρD
  refine ⟨M_bot, c_bot, hc4_inj, hc4_rot, fun t ↦ ?_, by rw [hgr4, hgr3, hgr2, hgr1]⟩
  rw [hvM4, hvM3, hvM2, hvM1, hc4_eq t]
  dsimp only [c3']
  rw [hc3_val]
  congr 2; apply Fin.ext
  by_cases hlt : t.castSucc < idxD
  · have h1 : (idxD.succAbove t).1 = t.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    have h2 : t.1 = 0 := by
      have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc, idxD] at this; omega
    simp only [Fin.val_cast, h1, h2, show 0 < 2 by omega, ↓reduceIte]
  · have h1 : (idxD.succAbove t).1 = t.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; rfl
    have h2 : t.1 ≠ 0 := by
      have := Fin.le_def.mp (not_lt.mp hlt); simp only [Fin.val_castSucc, idxD] at this; omega
    have h3 : ¬ t.1 + 1 < 2 := by omega
    simp only [Fin.val_cast, h1, h2, h3, ↓reduceIte]
    split_ifs <;> omega

/-! ### 2. Two-Chord Cycle-Cut Separation (`exists_twoChordCut_sep`) -/

/-- Given two distinct faces of `M₀` each meeting both `x` and `w` (`x ≠ w`), adding a chord
between `x` and `w` in each face and cutting along the resulting 2-cycle yields a separation
`(V_L, V_R)` of `M₀.toSimpleGraph` with `V_L ∩ V_R = {x, w}` and a boolean side-coloring `isL`
on darts of `M₀`. -/
theorem exists_twoChordCut_sep (M₀ : Q4CMap W) {x w : W} (hxw : x ≠ w)
    (d_ax d_aw d_bx d_bw : Fin M₀.n)
    (hv_ax : M₀.vtx d_ax = x) (hv_aw : M₀.vtx d_aw = w)
    (hv_bx : M₀.vtx d_bx = x) (hv_bw : M₀.vtx d_bw = w)
    (hsc_a : M₀.facePerm.SameCycle d_ax d_aw)
    (hsc_b : M₀.facePerm.SameCycle d_bx d_bw)
    (hdiff : ¬ M₀.facePerm.SameCycle d_ax d_bx) :
    ∃ (V_L V_R : Set W) (isL : Fin M₀.n → Bool),
      M₀.toSimpleGraph.IsSeparation V_L V_R ∧
      V_L ∩ V_R = {x, w} ∧
      (∀ d, isL (M₀.α d) = isL d) ∧
      (∀ d, d ≠ d_ax → d ≠ d_aw → d ≠ d_bx → d ≠ d_bw →
        isL (M₀.facePerm d) = isL d) ∧
      (∀ d, isL d = true → M₀.vtx d ∈ V_L) ∧
      (∀ d, isL d = false → M₀.vtx d ∈ V_R) ∧
      isL d_ax = false ∧ isL (M₀.ρ d_ax) = true ∧
      isL d_bx = true ∧ isL (M₀.ρ d_bx) = false := by
  classical
  have hax_aw : d_ax ≠ d_aw := fun h ↦
    hxw (hv_ax.symm.trans ((congrArg M₀.vtx h).trans hv_aw))
  have hbx_bw : d_bx ≠ d_bw := fun h ↦
    hxw (hv_bx.symm.trans ((congrArg M₀.vtx h).trans hv_bw))
  have hax_bx : d_ax ≠ d_bx := fun h ↦ hdiff (h ▸ Perm.SameCycle.refl _ _)
  have hax_bw : d_ax ≠ d_bw := fun h ↦
    hxw (hv_ax.symm.trans ((congrArg M₀.vtx h).trans hv_bw))
  have haw_bx : d_aw ≠ d_bx := fun h ↦
    hxw (hv_bx.symm.trans ((congrArg M₀.vtx h.symm).trans hv_aw))
  have haw_bw : d_aw ≠ d_bw := fun h ↦ hdiff (hsc_a.trans (h ▸ hsc_b.symm))
  obtain ⟨M₁, ι₁, p₁, q₁, hp₁_out, hq₁_out, _, _, hv₁, hvp₁, hvq₁,
    hαp₁, _, hα₁, _, _, _, _, _, hle₁, _, hf₁_ax, _, _, hf₁_p₁, hf₁_other,
    _, _, hsc₁_other⟩ := M₀.exists_addChordInSameFace d_ax d_aw hax_aw hsc_a
  have hsc₁_b : M₁.facePerm.SameCycle (ι₁ d_bx) (ι₁ d_bw) :=
    (hsc₁_other d_bx d_bw hdiff).mpr hsc_b
  obtain ⟨M₂, ι₂, p₂, q₂, hp₂_out, hq₂_out, _, _, hv₂, hvp₂, hvq₂,
    _, hαq₂, hα₂, _, _, _, _, _, hle₂, _, hf₂_bx, _, _, hf₂_p₂, hf₂_other,
    _, _, _⟩ := M₁.exists_addChordInSameFace (ι₁ d_bx) (ι₁ d_bw)
      (fun h ↦ hbx_bw (ι₁.injective h)) hsc₁_b
  let ι : Fin M₀.n ↪ Fin M₂.n := ι₁.trans ι₂
  let p₁' : Fin M₂.n := ι₂ p₁
  let q₁' : Fin M₂.n := ι₂ q₁
  have hι_def : ∀ d, ι d = ι₂ (ι₁ d) := fun _ ↦ rfl
  have hC2_inj : Function.Injective (![x, w] : Fin 2 → W) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hij
    · rfl
    · exact (hxw hij).elim
    · exact (hxw hij.symm).elim
    · rfl
  let a2 : Fin 2 → Fin M₂.n := ![p₁', q₂]
  let b2 : Fin 2 → Fin M₂.n := ![p₂, q₁']
  have hα2 : ∀ i : Fin 2, M₂.α (a2 i) = b2 (finRotate 2 i) := by
    intro i; fin_cases i
    · change M₂.α (ι₂ p₁) = ι₂ q₁; rw [hα₂, hαp₁]
    · change M₂.α q₂ = p₂; exact hαq₂
  have hva2 : ∀ i : Fin 2, M₂.vtx (a2 i) = ![x, w] i := by
    intro i; fin_cases i
    · change M₂.vtx (ι₂ p₁) = x; rw [hv₂, hvp₁, hv_ax]
    · change M₂.vtx q₂ = w; rw [hvq₂, hv₁, hv_bw]
  have hvb2 : ∀ i : Fin 2, M₂.vtx (b2 i) = ![x, w] i := by
    intro i; fin_cases i
    · change M₂.vtx p₂ = x; rw [hvp₂, hv₁, hv_bx]
    · change M₂.vtx (ι₂ q₁) = w; rw [hv₂, hvq₁, hv_aw]
  have hab2 : ∀ i : Fin 2, a2 i ≠ b2 i := by
    intro i; fin_cases i
    · exact fun h ↦ hp₂_out ⟨p₁, h⟩
    · exact fun h ↦ hq₂_out ⟨q₁, h.symm⟩
  obtain ⟨V_L, V_R, _, _, M_L, M_R, fc_L, fc_R, toLR, hcov, hinter,
    _, _, hpart, _, hL_spec, hR_spec, _, _, hLR_ab, hLR_b⟩ :=
    M₂.exists_cutCycle (k := 2) (by omega) hC2_inj a2 b2 hα2 hva2 hvb2
  obtain ⟨hLR_a, hLR_αL, hLR_αR⟩ := hLR_ab hab2
  have hι_ne_a : ∀ d i, ι d ≠ a2 i := by
    intro d i; fin_cases i
    · exact fun h ↦ hp₁_out ⟨d, ι₂.injective h⟩
    · exact fun h ↦ hq₂_out ⟨ι₁ d, h⟩
  have hι_ne_b : ∀ d i, ι d ≠ b2 i := by
    intro d i; fin_cases i
    · exact fun h ↦ hp₂_out ⟨ι₁ d, h⟩
    · exact fun h ↦ hq₁_out ⟨d, ι₂.injective h⟩
  have hsep_M₀ : M₀.toSimpleGraph.IsSeparation V_L V_R := by
    refine ⟨hcov, fun u hu v hv huv ↦ ?_⟩
    have huv2 : M₂.toSimpleGraph.Adj u v := hle₂ (hle₁ huv)
    rcases hpart u v huv2 with ⟨_, hvL, _⟩ | ⟨huR, _, _⟩
    · exact hv.2 hvL
    · exact hu.2 huR
  have hinter_eq : V_L ∩ V_R = {x, w} := by
    rw [hinter]
    ext z; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · intro hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact ⟨0, rfl⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hz').symm⟩
  let isL : Fin M₀.n → Bool := fun d ↦ (toLR (ι d)).isLeft
  have hisL_true : ∀ d, isL d = true ↔ ∃ dL, toLR (ι d) = Sum.inl dL := by
    intro d; cases h : toLR (ι d) <;> simp [isL, h]
  have hisL_false : ∀ d, isL d = false ↔ ∃ dR, toLR (ι d) = Sum.inr dR := by
    intro d; cases h : toLR (ι d) <;> simp [isL, h]
  have hisL_α : ∀ d, isL (M₀.α d) = isL d := by
    intro d
    have hα_eq : M₂.α (ι d) = ι (M₀.α d) := by rw [hι_def, hα₂, hα₁]; rfl
    cases h : toLR (ι d) with
    | inl dL =>
      have h1 := hLR_αL (ι d) dL h (hι_ne_a d)
      rw [hα_eq] at h1
      dsimp only [isL]; rw [h, h1]; rfl
    | inr dR =>
      have h1 := hLR_αR (ι d) dR h (hι_ne_b d)
      rw [hα_eq] at h1
      dsimp only [isL]; rw [h, h1]; rfl
  have hisL_face_step : ∀ d₁ d₂ : Fin M₂.n, M₂.facePerm d₁ = d₂ →
      (toLR d₁).isLeft = (toLR d₂).isLeft := by
    intro d₁ d₂ hstep
    cases h : toLR d₁ with
    | inl dL =>
      have h1 := (hL_spec d₁ dL h).2.2
      rw [hstep] at h1; rw [h1]; rfl
    | inr dR =>
      have h1 := (hR_spec d₁ dR h).2.2
      rw [hstep] at h1; rw [h1]; rfl
  have hisL_face : ∀ d, d ≠ d_ax → d ≠ d_aw → d ≠ d_bx → d ≠ d_bw →
      isL (M₀.facePerm d) = isL d := by
    intro d h1 h2 h3 h4
    have hstep : M₂.facePerm (ι d) = ι (M₀.facePerm d) := by
      rw [hι_def,
        hf₂_other (ι₁ d) (fun h ↦ h3 (ι₁.injective h)) (fun h ↦ h4 (ι₁.injective h)),
        hf₁_other d h1 h2]; rfl
    exact (hisL_face_step (ι d) (ι (M₀.facePerm d)) hstep).symm
  have hvtx_L : ∀ d, isL d = true → M₀.vtx d ∈ V_L := by
    intro d hd
    obtain ⟨dL, hdL⟩ := (hisL_true d).mp hd
    have hv := (hL_spec (ι d) dL hdL).1
    rw [hι_def, hv₂, hv₁] at hv
    exact hv ▸ (M_L.vtx dL).2
  have hvtx_R : ∀ d, isL d = false → M₀.vtx d ∈ V_R := by
    intro d hd
    obtain ⟨dR, hdR⟩ := (hisL_false d).mp hd
    have hv := (hR_spec (ι d) dR hdR).1
    rw [hι_def, hv₂, hv₁] at hv
    exact hv ▸ (M_R.vtx dR).2
  have hax_false : isL d_ax = false := by
    have hstep : M₂.facePerm (ι d_ax) = q₁' := by
      rw [hι_def, hf₂_other (ι₁ d_ax) (fun h ↦ hax_bx (ι₁.injective h))
        (fun h ↦ hax_bw (ι₁.injective h)), hf₁_ax]
    have h1 := hisL_face_step (ι d_ax) q₁' hstep
    have hq1 : toLR q₁' = Sum.inr (M_R.α (fc_R.dart (Fin.rev ((finRotate 2)⁻¹ 1)))) := hLR_b 1
    dsimp only [isL]; rw [h1, hq1]; rfl
  have hρax_true : isL (M₀.ρ d_ax) = true := by
    rw [← hisL_α (M₀.ρ d_ax)]
    change isL (M₀.facePerm d_ax) = true
    have hstep : M₂.facePerm p₁' = ι (M₀.facePerm d_ax) := by
      rw [hf₂_other p₁ (fun h ↦ hp₁_out ⟨d_bx, h.symm⟩)
        (fun h ↦ hp₁_out ⟨d_bw, h.symm⟩), hf₁_p₁]; rfl
    have h1 := hisL_face_step p₁' (ι (M₀.facePerm d_ax)) hstep
    have hp1 : toLR p₁' = Sum.inl (M_L.α (fc_L.dart (finRotate 2 0))) := hLR_a 0
    dsimp only [isL]; rw [← h1, hp1]; rfl
  have hbx_true : isL d_bx = true := by
    have h1 := hisL_face_step (ι d_bx) q₂ hf₂_bx
    have hq2 : toLR q₂ = Sum.inl (M_L.α (fc_L.dart (finRotate 2 1))) := hLR_a 1
    dsimp only [isL]; rw [h1, hq2]; rfl
  have hρbx_false : isL (M₀.ρ d_bx) = false := by
    rw [← hisL_α (M₀.ρ d_bx)]
    change isL (M₀.facePerm d_bx) = false
    have hstep : M₂.facePerm p₂ = ι (M₀.facePerm d_bx) := by
      rw [hf₂_p₂, hf₁_other d_bx hax_bx.symm haw_bx.symm]; rfl
    have h1 := hisL_face_step p₂ (ι (M₀.facePerm d_bx)) hstep
    have hp2 : toLR p₂ = Sum.inr (M_R.α (fc_R.dart (Fin.rev ((finRotate 2)⁻¹ 0)))) := hLR_b 0
    dsimp only [isL]; rw [← h1, hp2]; rfl
  exact ⟨V_L, V_R, isL, hsep_M₀, hinter_eq, hisL_α, hisL_face, hvtx_L, hvtx_R,
    hax_false, hρax_true, hbx_true, hρbx_false⟩

/-! ### 3. Cutting Along `C_Q` and Constructing the Contracted Bottom Map `M_bot` -/

/-- Helper: if a nonempty set of darts `S` in a `Q4CMap` is closed under `M.facePerm` and
`M.α`, then `S = Set.univ`. -/
private lemma dart_set_eq_univ_of_closed (M : Q4CMap W) (S : Set (Fin M.n))
    (hne : S.Nonempty)
    (hface : ∀ d ∈ S, M.facePerm d ∈ S)
    (hα : ∀ d ∈ S, M.α d ∈ S) : S = Set.univ := by
  have hρ : ∀ d ∈ S, M.ρ d ∈ S := fun d hd ↦ by
    have := hα _ (hface d hd)
    rwa [Q4CMap.facePerm_def, Perm.mul_apply, M.hα] at this
  have hcl : ∀ g ∈ Subgroup.closure ({M.ρ, M.α} : Set (Perm (Fin M.n))),
      ∀ d ∈ S, g d ∈ S := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ ↦ ∀ d ∈ S, g d ∈ S)
      (fun x hx d hd ↦ ?_) (fun d hd ↦ hd) (fun x y _ _ hx hy d hd ↦ hx _ (hy d hd))
      (fun x _ hx ↦ ?_) hg
    · rcases hx with rfl | rfl
      · exact hρ d hd
      · exact hα d hd
    · intro d hd
      obtain ⟨k, hk_pos, hk⟩ := x.injective.mem_periodicPts d
      have hpow : ∀ n : ℕ, (x ^ n) d ∈ S := by
        intro n
        induction n with
        | zero => exact hd
        | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hx _ ih
      have heq : x⁻¹ d = (x ^ (k - 1)) d := by
        apply x.injective
        rw [show x (x⁻¹ d) = d from by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply],
          ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos, Perm.coe_pow, hk.eq]
      rw [heq]; exact hpow (k - 1)
  obtain ⟨d₀, hd₀⟩ := hne
  ext d
  simp only [Set.mem_univ, iff_true]
  obtain ⟨⟨g, hg⟩, rfl⟩ := M.hconn.exists_smul_eq d₀ d
  exact hcl g hg d₀ hd₀

private lemma deleteInvolution_self {X : Type*} [DecidableEq X] {α : Perm X} (d : X) :
    deleteInvolution α d d = d := by
  rw [deleteInvolution_def, Perm.mul_apply, Equiv.swap_apply_right]

private lemma deleteInvolution_alpha {X : Type*} [DecidableEq X] {α : Perm X}
    (hα : Function.Involutive α) (d : X) :
    deleteInvolution α d (α d) = α d := by
  rw [deleteInvolution_def, Perm.mul_apply, hα d, Equiv.swap_apply_left]

/-- Cutting `M₀` along the star-neighbor cycle `C_Q`, deleting one of the two remaining edges at
`x = C i₀`, contracting the other into `x_prev`, and splicing out the four resulting fixed darts
yields a planar map `M_bot` on `{w : W // w ≠ C i₀}` containing `M₀[W \ {x}]` with injective
outer face `C_bot` tracing `x_prev, Q_1, ..., Q_{L-3}, x_next, C(i_next + 1), ..., C(i_prev - 1)`.
-/
theorem exists_bottomMap_of_starCycle (M₀ : Q4CMap W)
    {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W} (hC : Function.Injective C)
    (fc₀ : M₀.FaceCycle C) (i₀ : Fin m)
    (h2conn_x : (M₀.toSimpleGraph.induce ({C i₀}ᶜ : Set W)).Connected)
    {L : ℕ} (hL : 4 ≤ L) {C_Q : Fin L → W} (hC_Q : Function.Injective C_Q)
    (a_Q b_Q : Fin L → Fin M₀.n)
    (hα_Q : ∀ i, M₀.α (a_Q i) = b_Q (finRotate L i))
    (hvtx_aQ : ∀ i, M₀.vtx (a_Q i) = C_Q i)
    (hvtx_bQ : ∀ i, M₀.vtx (b_Q i) = C_Q i)
    (hab_Q : ∀ i, a_Q i ≠ b_Q i)
    (hC_Q0 : C_Q ⟨0, by omega⟩ = C i₀)
    (hC_Q1 : C_Q ⟨1, by omega⟩ = C ((finRotate m)⁻¹ i₀))
    (hC_Qlast : C_Q ⟨L - 1, by omega⟩ = C (finRotate m i₀))
    (ha_Q0 : a_Q ⟨0, by omega⟩ = fc₀.dart i₀)
    (ha_Qlast : a_Q ⟨L - 1, by omega⟩ = fc₀.dart (finRotate m i₀))
    (hC_Q_disj : ∀ j : Fin L, 1 < j.1 → j.1 + 1 < L → C_Q j ∉ Set.range C)
    (T_R : Set (Fin M₀.n))
    (hTR_face : ∀ d ∈ T_R, M₀.facePerm d ∈ T_R)
    (hTR_b : ∀ i : Fin L, b_Q i ∈ T_R)
    (hTR_alpha : ∀ d ∈ T_R, (∀ i : Fin L, d ≠ b_Q i) → M₀.α d ∈ T_R)
    (hTR_vtx : ∀ d ∈ T_R, M₀.vtx d ∈ Set.range C_Q)
    (hTR_nonb_x : ∀ d ∈ T_R, (∀ i : Fin L, d ≠ b_Q i) →
      M₀.vtx d = C i₀ ∨ M₀.vtx (M₀.α d) = C i₀) :
    let L_bot := (L - 1) + (m - 3)
    ∃ (M_bot : Q4CMap {w : W // w ≠ C i₀})
      (C_bot : Fin L_bot → {w : W // w ≠ C i₀}),
      Nonempty (M_bot.FaceCycle C_bot) ∧
      Function.Injective C_bot ∧
      (∀ t : Fin L_bot, (ht : t.1 < L - 1) → (C_bot t).1 = C_Q ⟨t.1 + 1, by omega⟩) ∧
      (∀ t : Fin L_bot, (ht : L - 1 ≤ t.1) →
        (C_bot t).1 = C ((finRotate m ^ (t.1 - (L - 1) + 2)) i₀)) ∧
      (∀ a b : {w : W // w ≠ C i₀},
        M₀.toSimpleGraph.Adj a.1 b.1 → M_bot.toSimpleGraph.Adj a b) := by
  classical
  let _ : Nonempty W := M₀.nonempty_vertex
  set x := C i₀
  let j0 : Fin L := ⟨0, by omega⟩
  let j1 : Fin L := ⟨1, by omega⟩
  let jlast : Fin L := ⟨L - 1, by omega⟩
  have hrot_j0 : finRotate L j0 = j1 := by
    apply Fin.ext; rw [finRotate_val_if]; dsimp only [j0, j1]; split_ifs <;> omega
  have hrot_jlast : finRotate L jlast = j0 := by
    apply Fin.ext; rw [finRotate_val_if]; dsimp only [jlast, j0]; split_ifs <;> omega
  obtain ⟨V_L, V_R, hCL, hCR, M_L, M_R, fc_L, fc_R, toLR, hcov, _,
    _, _, _, htoLR_inj, hL_spec, hR_spec, _, _, hLR_ab, hLR_b⟩ :=
    M₀.exists_cutCycle (k := L) (by omega) hC_Q a_Q b_Q hα_Q hvtx_aQ hvtx_bQ
  obtain ⟨hLR_a, hLR_αL, hLR_αR⟩ := hLR_ab hab_Q
  have hpow_R : ∀ (n : ℕ) (d : Fin M₀.n) (dR : Fin M_R.n), toLR d = Sum.inr dR →
      toLR ((M₀.facePerm ^ n) d) = Sum.inr ((M_R.facePerm ^ n) dR) := by
    intro n
    induction n with
    | zero => intro d dR h; exact h
    | succ n ih =>
      intro d dR h
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      exact (hR_spec _ _ (ih d dR h)).2.2
  have hpow_L : ∀ (n : ℕ) (d : Fin M₀.n) (dL : Fin M_L.n), toLR d = Sum.inl dL →
      toLR ((M₀.facePerm ^ n) d) = Sum.inl ((M_L.facePerm ^ n) dL) := by
    intro n
    induction n with
    | zero => intro d dL h; exact h
    | succ n ih =>
      intro d dL h
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      exact (hL_spec _ _ (ih d dL h)).2.2
  let S_R : Set (Fin M_R.n) := Set.range fc_R.dart ∪ {dR | ∃ d ∈ T_R, toLR d = Sum.inr dR}
  have hSR_univ : S_R = Set.univ := by
    refine dart_set_eq_univ_of_closed M_R S_R ⟨fc_R.dart j0, Or.inl ⟨j0, rfl⟩⟩ ?_ ?_
    · intro dR hdR
      rcases hdR with ⟨j, rfl⟩ | ⟨d, hd, hto⟩
      · exact Or.inl ⟨finRotate L j, (fc_R.hstep j).symm⟩
      · exact Or.inr ⟨M₀.facePerm d, hTR_face d hd, (hR_spec d dR hto).2.2⟩
    · intro dR hdR
      rcases hdR with ⟨j, rfl⟩ | ⟨d, hd, hto⟩
      · let i : Fin L := finRotate L j.rev
        have hi : Fin.rev ((finRotate L)⁻¹ i) = j := by
          dsimp only [i]
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply, Fin.rev_rev]
        have h1 := hLR_b i
        rw [hi] at h1
        exact Or.inr ⟨b_Q i, hTR_b i, h1⟩
      · by_cases hb : ∃ i : Fin L, d = b_Q i
        · obtain ⟨i, rfl⟩ := hb
          have h1 := hLR_b i
          rw [hto] at h1
          have h2 : dR = M_R.α (fc_R.dart (Fin.rev ((finRotate L)⁻¹ i))) := Sum.inr.inj h1
          rw [h2, M_R.hα]
          exact Or.inl ⟨_, rfl⟩
        · push Not at hb
          exact Or.inr ⟨M₀.α d, hTR_alpha d hd hb, hLR_αR d dR hto hb⟩
  have hVR_eq : V_R = Set.range C_Q := by
    apply Set.Subset.antisymm
    · intro w hw
      obtain ⟨dR, hdR⟩ := M_R.hvtx_surj ⟨w, hw⟩
      have hmem : dR ∈ S_R := hSR_univ ▸ Set.mem_univ dR
      rcases hmem with ⟨j, rfl⟩ | ⟨d, hd, hto⟩
      · have h1 : (M_R.vtx (fc_R.dart j)).1 = C_Q j.rev := congrArg Subtype.val (fc_R.hvtx j)
        rw [hdR] at h1
        exact ⟨j.rev, h1.symm⟩
      · have h1 : w = M₀.vtx d := by
          have := (hR_spec d dR hto).1
          rwa [hdR] at this
        rw [h1]; exact hTR_vtx d hd
    · rintro w ⟨i, rfl⟩; exact hCR i
  have hVL_univ : V_L = Set.univ := by
    ext w
    simp only [Set.mem_univ, iff_true]
    have hmem : w ∈ V_L ∪ V_R := hcov ▸ Set.mem_univ w
    rcases hmem with h | h
    · exact h
    · rw [hVR_eq] at h
      rcases h with ⟨i, rfl⟩
      exact hCL i
  have hM0_adj_ML : ∀ u v : W, u ≠ x → v ≠ x → M₀.toSimpleGraph.Adj u v →
      M_L.toSimpleGraph.Adj ⟨u, hVL_univ ▸ Set.mem_univ u⟩
        ⟨v, hVL_univ ▸ Set.mem_univ v⟩ := by
    intro u v hux hvx huv
    obtain ⟨hne, d, hd1, hd2⟩ := huv
    cases hto : toLR d with
    | inl dL =>
      have hv1 : (M_L.vtx dL).1 = u := (hL_spec d dL hto).1.trans hd1
      by_cases ha : ∃ i : Fin L, d = a_Q i
      · obtain ⟨i, rfl⟩ := ha
        have h1 := hLR_a i
        rw [hto] at h1
        have hdL : dL = M_L.α (fc_L.dart (finRotate L i)) := Sum.inl.inj h1
        refine ⟨fun h ↦ hne (congrArg Subtype.val h), dL, Subtype.ext hv1, ?_⟩
        rw [hdL, M_L.hα]
        apply Subtype.ext
        have h2 : (M_L.vtx (fc_L.dart (finRotate L i))).1 = C_Q (finRotate L i) :=
          congrArg Subtype.val (fc_L.hvtx (finRotate L i))
        rw [h2, ← hvtx_bQ (finRotate L i), ← hα_Q i, hd2]
      · push Not at ha
        have hαL := hLR_αL d dL hto ha
        have hv2 : (M_L.vtx (M_L.α dL)).1 = v := (hL_spec (M₀.α d) (M_L.α dL) hαL).1.trans hd2
        exact ⟨fun h ↦ hne (congrArg Subtype.val h), dL, Subtype.ext hv1, Subtype.ext hv2⟩
    | inr dR =>
      have hmem : dR ∈ S_R := hSR_univ ▸ Set.mem_univ dR
      rcases hmem with ⟨j, rfl⟩ | ⟨d', hd', hto'⟩
      · exact ((hR_spec d (fc_R.dart j) hto).2.1 (fc_R.sameCycle_dart j0 j)).elim
      · have hdd' : d = d' := htoLR_inj (hto.trans hto'.symm)
        subst hdd'
        by_cases hb : ∃ i : Fin L, d = b_Q i
        · obtain ⟨i, rfl⟩ := hb
          let i' : Fin L := (finRotate L)⁻¹ i
          have hi' : finRotate L i' = i := by
            dsimp only [i']; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          have hαb : M₀.α (b_Q i) = a_Q i' := by rw [← hi', ← hα_Q i', M₀.hα]
          have hu_eq : u = C_Q i := hd1.symm.trans (hvtx_bQ i)
          have hv_eq : v = C_Q i' := hd2.symm.trans (by rw [hαb, hvtx_aQ i'])
          refine ⟨fun h ↦ hne (congrArg Subtype.val h), fc_L.dart i, ?_, ?_⟩
          · apply Subtype.ext; rw [fc_L.hvtx, hu_eq]
          · apply Subtype.ext
            exact (congrArg Subtype.val (fc_L.vtx_alpha_dart i)).trans hv_eq.symm
        · push Not at hb
          rcases hTR_nonb_x d hd' hb with hx1 | hx2
          · exact (hux (hd1.symm.trans hx1)).elim
          · exact (hvx (hd2.symm.trans hx2)).elim
  let eU : V_L ≃ W :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, hVL_univ ▸ Set.mem_univ w⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  let M₁ : Q4CMap W := M_L.relabel eU
  let d_x0 : Fin M₁.n := fc_L.dart j0
  let d_x1 : Fin M₁.n := M₁.α (fc_L.dart j1)
  have hd_x1_toLR : toLR (fc₀.dart i₀) = Sum.inl d_x1 := by
    rw [← ha_Q0, hLR_a j0, hrot_j0]; rfl
  have hd_x0_α_toLR : toLR (fc₀.dart (finRotate m i₀)) = Sum.inl (M₁.α d_x0) := by
    rw [← ha_Qlast, hLR_a jlast, hrot_jlast]; rfl
  have hv_dx0 : M₁.vtx d_x0 = x := (congrArg Subtype.val (fc_L.hvtx j0)).trans hC_Q0
  have hv_dx1 : M₁.vtx d_x1 = x :=
    (hL_spec (fc₀.dart i₀) d_x1 hd_x1_toLR).1.trans (fc₀.hvtx i₀)
  have hv_αdx0 : M₁.vtx (M₁.α d_x0) = C (finRotate m i₀) :=
    (hL_spec (fc₀.dart (finRotate m i₀)) (M₁.α d_x0) hd_x0_α_toLR).1.trans
      (fc₀.hvtx (finRotate m i₀))
  have hv_fcL1 : M₁.vtx (fc_L.dart j1) = C ((finRotate m)⁻¹ i₀) :=
    (congrArg Subtype.val (fc_L.hvtx j1)).trans hC_Q1
  have hfc0_L : ∀ i : Fin m, ∃ dL : Fin M₁.n, toLR (fc₀.dart i) = Sum.inl dL := by
    intro i
    obtain ⟨t, ht⟩ := (fc₀.sameCycle_dart i₀ i).exists_nat_pow_eq
    rw [← ht]
    exact ⟨_, hpow_L t (fc₀.dart i₀) d_x1 hd_x1_toLR⟩
  let fc_out : Fin m → Fin M₁.n := fun i ↦ (hfc0_L i).choose
  have hfc_out_toLR : ∀ i : Fin m, toLR (fc₀.dart i) = Sum.inl (fc_out i) :=
    fun i ↦ (hfc0_L i).choose_spec
  have hfc_out_vtx : ∀ i : Fin m, M₁.vtx (fc_out i) = C i := fun i ↦
    (hL_spec (fc₀.dart i) (fc_out i) (hfc_out_toLR i)).1.trans (fc₀.hvtx i)
  have hfc_out_face : ∀ i : Fin m, fc_out (finRotate m i) = M₁.facePerm (fc_out i) := by
    intro i
    have h1 := (hL_spec (fc₀.dart i) (fc_out i) (hfc_out_toLR i)).2.2
    rw [fc₀.hstep i, hfc_out_toLR (finRotate m i)] at h1
    exact Sum.inl.inj h1
  have hfc_out_inj : Function.Injective fc_out := fun i j h ↦
    hC (by rw [← hfc_out_vtx i, ← hfc_out_vtx j, h])
  have hfc_out_i0 : fc_out i₀ = d_x1 :=
    Sum.inl.inj ((hfc_out_toLR i₀).symm.trans hd_x1_toLR)
  have hfc_out_inext : fc_out (finRotate m i₀) = M₁.α d_x0 :=
    Sum.inl.inj ((hfc_out_toLR (finRotate m i₀)).symm.trans hd_x0_α_toLR)
  have hfc_out_not_fcL : ∀ i : Fin m, ∀ j : Fin L, fc_out i ≠ fc_L.dart j := by
    intro i j h
    have hsc := (hL_spec (fc₀.dart i) (fc_out i) (hfc_out_toLR i)).2.1
    rw [h] at hsc
    exact hsc (fc_L.sameCycle_dart j0 j)
  have hdx0_ne_dx1 : d_x0 ≠ d_x1 := fun h ↦ hfc_out_not_fcL i₀ j0 (hfc_out_i0.trans h.symm)
  have hαdx0_ne_dx0 : M₁.α d_x0 ≠ d_x0 := by
    intro h
    have h1 := congrArg M₁.vtx h
    rw [hv_αdx0, hv_dx0] at h1
    exact Q4CMap.finRotate_ne_self (by omega) i₀ (hC h1)
  have hfcL1_ne_dx0 : fc_L.dart j1 ≠ d_x0 := fun h ↦ by
    have := congrArg Fin.val (fc_L.hinj h); dsimp only [j0, j1] at this; omega
  -- Delete edge `{d_x0, M₁.α d_x0}` from `M₁` to get `M₂`.
  have hM1_adj_compl : ∀ u v : W, u ≠ x → v ≠ x → M₀.toSimpleGraph.Adj u v →
      M₁.toSimpleGraph.Adj u v := by
    intro u v hux hvx huv
    exact (M_L.relabel_toSimpleGraph_adj eU).mpr (by simpa [eU] using hM0_adj_ML u v hux hvx huv)
  have hconn2 :
      IsPretransitive (Subgroup.closure {M₁.ρ, deleteInvolution M₁.α d_x0}) (Fin M₁.n) := by
    let α₂ := deleteInvolution M₁.α d_x0
    have hα₂ : Function.Involutive α₂ := involutive_deleteInvolution M₁.hα d_x0
    let G₂ : SimpleGraph W :=
      { Adj := fun u v ↦ u ≠ v ∧ ∃ d : Fin M₁.n, M₁.vtx d = u ∧ M₁.vtx (α₂ d) = v
        symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ ↦
          ⟨hne.symm, α₂ d, h2, by rw [hα₂ d]; exact h1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hG2_compl : ∀ u v : W, u ≠ x → v ≠ x →
        M₀.toSimpleGraph.Adj u v → G₂.Adj u v := by
      intro u v hux hvx huv
      obtain ⟨hne, d, h1, h2⟩ := hM1_adj_compl u v hux hvx huv
      have hd_ne1 : d ≠ d_x0 := fun h ↦ hux (h1.symm.trans (h ▸ hv_dx0))
      have hd_ne2 : d ≠ M₁.α d_x0 := fun h ↦
        hvx (h2.symm.trans (by rw [h, M₁.hα d_x0, hv_dx0]))
      refine ⟨hne, d, h1, ?_⟩
      change M₁.vtx (deleteInvolution M₁.α d_x0 d) = v
      rw [deleteInvolution_apply_of_ne M₁.hα hd_ne1 hd_ne2, h2]
    have hxprev_ne : C ((finRotate m)⁻¹ i₀) ≠ x := fun h ↦
      Q4CMap.finRotate_ne_self (by omega) ((finRotate m)⁻¹ i₀)
        (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact (hC h).symm)
    have hG2_x : G₂.Adj x (C ((finRotate m)⁻¹ i₀)) := by
      have hne1 : d_x1 ≠ d_x0 := hdx0_ne_dx1.symm
      have hne2 : d_x1 ≠ M₁.α d_x0 := fun h ↦ by
        have hv := congrArg M₁.vtx h
        rw [hv_dx1, hv_αdx0] at hv
        exact Q4CMap.finRotate_ne_self (by omega) i₀ (hC hv.symm)
      refine ⟨hxprev_ne.symm, d_x1, hv_dx1, ?_⟩
      change M₁.vtx (deleteInvolution M₁.α d_x0 d_x1) = C ((finRotate m)⁻¹ i₀)
      rw [deleteInvolution_apply_of_ne M₁.hα hne1 hne2]
      dsimp only [d_x1]; rw [M₁.hα (fc_L.dart j1)]; exact hv_fcL1
    have hG2_conn : G₂.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      have hreach_xprev : ∀ w : W, G₂.Reachable w (C ((finRotate m)⁻¹ i₀)) := by
        intro w
        by_cases hw : w = x
        · subst hw; exact hG2_x.reachable
        · obtain ⟨p⟩ := h2conn_x ⟨w, hw⟩ ⟨C ((finRotate m)⁻¹ i₀), hxprev_ne⟩
          exact ⟨p.map ⟨Subtype.val, fun {a b} hab ↦ hG2_compl a.1 b.1 a.2 b.2 hab⟩⟩
      exact (hreach_xprev u).trans (hreach_xprev v).symm
    exact isPretransitive_of_connected_covered M₁.hvtx_sameCycle hG2_conn
      (fun u v ⟨_, d, h1, h2⟩ ↦ ⟨d, h1, h2⟩)
  let M₂ : Q4CMap W := M₁.deleteEdge d_x0 hαdx0_ne_dx0 hconn2
  have hM2_face : ∀ d : Fin M₁.n,
      M₂.facePerm d =
        if M₁.facePerm d = d_x0 then M₁.α d_x0
        else if M₁.facePerm d = M₁.α d_x0 then d_x0
        else M₁.facePerm d := by
    intro d
    change deleteInvolution M₁.α d_x0 (M₁.ρ d) = _
    by_cases h1 : M₁.facePerm d = d_x0
    · simp only [h1, ↓reduceIte]
      have hρd : M₁.ρ d = M₁.α d_x0 := by
        have := congrArg M₁.α h1
        change M₁.α (M₁.α (M₁.ρ d)) = M₁.α d_x0 at this
        rwa [M₁.hα (M₁.ρ d)] at this
      rw [hρd, deleteInvolution_alpha M₁.hα]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : M₁.facePerm d = M₁.α d_x0
      · simp only [h2, ↓reduceIte]
        have hρd : M₁.ρ d = d_x0 := by
          have := congrArg M₁.α h2
          change M₁.α (M₁.α (M₁.ρ d)) = M₁.α (M₁.α d_x0) at this
          rwa [M₁.hα (M₁.ρ d), M₁.hα d_x0] at this
        rw [hρd, deleteInvolution_self]
      · simp only [h2, ↓reduceIte]
        have hne1 : M₁.ρ d ≠ d_x0 := fun h ↦ h2 (by change M₁.α (M₁.ρ d) = _; rw [h])
        have hne2 : M₁.ρ d ≠ M₁.α d_x0 := fun h ↦
          h1 (by change M₁.α (M₁.ρ d) = _; rw [h, M₁.hα d_x0])
        exact deleteInvolution_apply_of_ne M₁.hα hne1 hne2
  have hM2_adj_compl : ∀ u v : W, u ≠ x → v ≠ x → M₀.toSimpleGraph.Adj u v →
      M₂.toSimpleGraph.Adj u v := by
    intro u v hux hvx huv
    obtain ⟨hne, d, h1, h2⟩ := hM1_adj_compl u v hux hvx huv
    have hd_ne1 : d ≠ d_x0 := fun h ↦ hux (h1.symm.trans (h ▸ hv_dx0))
    have hd_ne2 : d ≠ M₁.α d_x0 := fun h ↦
      hvx (h2.symm.trans (by rw [h, M₁.hα d_x0, hv_dx0]))
    refine ⟨hne, d, h1, ?_⟩
    change M₁.vtx (deleteInvolution M₁.α d_x0 d) = v
    rw [deleteInvolution_apply_of_ne M₁.hα hd_ne1 hd_ne2, h2]
  -- Contract edge `{fc_L.dart j1, d_x1}` in `M₂` (identifying `x` into `x_prev`).
  have hM2_α_fcL1 : M₂.α (fc_L.dart j1) = d_x1 := by
    have hne2 : fc_L.dart j1 ≠ M₁.α d_x0 := fun h ↦
      hfc_out_not_fcL (finRotate m i₀) j1 (hfc_out_inext.trans h.symm)
    change deleteInvolution M₁.α d_x0 (fc_L.dart j1) = d_x1
    exact deleteInvolution_apply_of_ne M₁.hα hfcL1_ne_dx0 hne2
  have hM2_vtx_ne : M₂.vtx (fc_L.dart j1) ≠ M₂.vtx (M₂.α (fc_L.dart j1)) := by
    rw [hM2_α_fcL1]
    change M₁.vtx (fc_L.dart j1) ≠ M₁.vtx d_x1
    rw [hv_fcL1, hv_dx1]
    intro h
    exact Q4CMap.finRotate_ne_self (by omega) ((finRotate m)⁻¹ i₀)
      (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact (hC h).symm)
  have hM2_vtx_α_eq : M₂.vtx (M₂.α (fc_L.dart j1)) = x := by
    rw [hM2_α_fcL1]; exact hv_dx1
  obtain ⟨M₃_raw, e₃, he₃_face, _, he₃_α, he₃_vtx_ne, he₃_vtx_eq, hM3_adj_raw⟩ :=
    M₂.exists_contractEdge_facePerm (fc_L.dart j1) hM2_vtx_ne
  let eW : {w : W // w ≠ M₂.vtx (M₂.α (fc_L.dart j1))} ≃ {w : W // w ≠ x} :=
    Equiv.subtypeEquivRight (fun _ ↦ by rw [hM2_vtx_α_eq])
  let M₃ : Q4CMap {w : W // w ≠ x} := M₃_raw.relabel eW
  have hM3_adj : ∀ a b : {w : W // w ≠ x}, M₀.toSimpleGraph.Adj a.1 b.1 →
      M₃.toSimpleGraph.Adj a b := by
    intro a b hab
    exact (M₃_raw.relabel_toSimpleGraph_adj eW).mpr
      (hM3_adj_raw (eW.symm a) (eW.symm b) (hM2_adj_compl a.1 b.1 a.2 b.2 hab))
  -- Build the merged `(L + m)`-dart `facePerm`-cycle `c0` in `M₃`.
  let N0 : ℕ := L + m
  let iprev : Fin m := (finRotate m)⁻¹ i₀
  have hpow_m_sub1 : (finRotate m ^ (m - 1)) i₀ = iprev := by
    apply (finRotate m).injective
    dsimp only [iprev]
    rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega,
      ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    apply Fin.ext
    rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
  have hpow_inj : ∀ a b : ℕ, a < m → b < m →
      (finRotate m ^ a) i₀ = (finRotate m ^ b) i₀ → a = b := by
    intro a b ha hb h
    have h1 := congrArg Fin.val h
    rw [finRotate_pow_val, finRotate_pow_val] at h1
    have hmod : ∀ u : ℕ, u < m →
        (i₀.1 + u) % m = if i₀.1 + u < m then i₀.1 + u else i₀.1 + u - m := by
      intro u hu
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod a ha, hmod b hb] at h1
    split_ifs at h1 <;> omega
  have hpow_ne_0 : ∀ t : ℕ, 0 < t → t < m → (finRotate m ^ t) i₀ ≠ i₀ :=
    fun t ht1 ht2 h ↦ by have := hpow_inj t 0 ht2 (by omega) (by simpa using h); omega
  let fL : Fin L → Fin M₁.n := fc_L.dart
  have hfL_step : ∀ j : Fin L, M₁.facePerm (fL j) = fL (finRotate L j) := fc_L.hstep
  have hfL_inj : Function.Injective fL := fc_L.hinj
  let c0_raw : Fin N0 → Fin M₁.n := fun t ↦
    if t.1 = 0 then fc_out iprev
    else if t.1 = 1 then d_x1
    else if t.1 = 2 then d_x0
    else if t.1 = 3 then fL j1
    else if t.1 ≤ L + 1 then fL ⟨(t.1 - 2) % L, Nat.mod_lt _ (by omega)⟩
    else if t.1 = L + 2 then M₁.α d_x0
    else fc_out ((finRotate m ^ (t.1 - (L + 3) + 2)) i₀)
  have hraw0 : ∀ t : Fin N0, t.1 = 0 → c0_raw t = fc_out iprev := fun t h ↦ by
    dsimp only [c0_raw]; simp [h]
  have hraw1 : ∀ t : Fin N0, t.1 = 1 → c0_raw t = d_x1 := fun t h ↦ by
    dsimp only [c0_raw]; split_ifs <;> first | rfl | omega
  have hraw2 : ∀ t : Fin N0, t.1 = 2 → c0_raw t = d_x0 := fun t h ↦ by
    dsimp only [c0_raw]; split_ifs <;> first | rfl | omega
  have hraw3 : ∀ t : Fin N0, t.1 = 3 → c0_raw t = fL j1 := fun t h ↦ by
    dsimp only [c0_raw]; split_ifs <;> first | rfl | omega
  have hraw4 : ∀ t : Fin N0, 4 ≤ t.1 → (hb : t.1 ≤ L + 1) →
      c0_raw t = fL ⟨t.1 - 2, by omega⟩ := fun t ha hb ↦ by
    dsimp only [c0_raw]
    split_ifs <;> try omega
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hrawA : ∀ t : Fin N0, t.1 = L + 2 → c0_raw t = M₁.α d_x0 := fun t h ↦ by
    dsimp only [c0_raw]; split_ifs <;> first | rfl | omega
  have hrawO : ∀ t : Fin N0, L + 3 ≤ t.1 →
      c0_raw t = fc_out ((finRotate m ^ (t.1 - (L + 3) + 2)) i₀) := fun t h ↦ by
    dsimp only [c0_raw]; split_ifs <;> first | rfl | omega
  let c0 : Fin N0 → Fin M₃.n := fun t ↦ e₃ (c0_raw t)
  have hc0_raw_inj : Function.Injective c0_raw := by
    intro t₁ t₂ heq
    have hraw_cls : ∀ t : Fin N0,
        (∃ j : Fin L, c0_raw t = fL j ∧
          ((t.1 = 2 ∧ j.1 = 0) ∨ (t.1 = 3 ∧ j.1 = 1) ∨
            (4 ≤ t.1 ∧ t.1 ≤ L + 1 ∧ j.1 = t.1 - 2))) ∨
        (∃ s : ℕ, s < m ∧ c0_raw t = fc_out ((finRotate m ^ s) i₀) ∧
          ((t.1 = 0 ∧ s = m - 1) ∨ (t.1 = 1 ∧ s = 0) ∨ (t.1 = L + 2 ∧ s = 1) ∨
            (L + 3 ≤ t.1 ∧ s = t.1 - (L + 3) + 2))) := by
      intro t
      by_cases h0 : t.1 = 0
      · exact Or.inr ⟨m - 1, by omega, (hraw0 t h0).trans (by rw [hpow_m_sub1]),
          Or.inl ⟨h0, rfl⟩⟩
      · by_cases h1 : t.1 = 1
        · exact Or.inr ⟨0, by omega,
            (hraw1 t h1).trans (by rw [pow_zero, Perm.one_apply, hfc_out_i0]),
            Or.inr (Or.inl ⟨h1, rfl⟩)⟩
        · by_cases h2 : t.1 = 2
          · exact Or.inl ⟨j0, hraw2 t h2, Or.inl ⟨h2, rfl⟩⟩
          · by_cases h3 : t.1 = 3
            · exact Or.inl ⟨j1, hraw3 t h3, Or.inr (Or.inl ⟨h3, rfl⟩)⟩
            · by_cases h4 : t.1 ≤ L + 1
              · exact Or.inl ⟨⟨t.1 - 2, by omega⟩, hraw4 t (by omega) h4,
                  Or.inr (Or.inr ⟨by omega, h4, rfl⟩)⟩
              · by_cases h5 : t.1 = L + 2
                · exact Or.inr ⟨1, by omega,
                    (hrawA t h5).trans (by rw [pow_one, hfc_out_inext]),
                    Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))⟩
                · exact Or.inr ⟨t.1 - (L + 3) + 2, by omega, hrawO t (by omega),
                    Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
    rcases hraw_cls t₁ with ⟨j₁, hj₁, hc₁⟩ | ⟨s₁, hs₁, he₁, hc₁⟩ <;>
      rcases hraw_cls t₂ with ⟨j₂, hj₂, hc₂⟩ | ⟨s₂, hs₂, he₂, hc₂⟩
    · have hjv : j₁.1 = j₂.1 :=
        congrArg Fin.val (hfL_inj (hj₁.symm.trans (heq.trans hj₂)))
      apply Fin.ext
      rcases hc₁ with ⟨ht1, hj1⟩ | ⟨ht1, hj1⟩ | ⟨ht1a, ht1b, hj1⟩ <;>
        rcases hc₂ with ⟨ht2, hj2⟩ | ⟨ht2, hj2⟩ | ⟨ht2a, ht2b, hj2⟩ <;> omega
    · exact (hfc_out_not_fcL _ j₁ (he₂.symm.trans (heq.symm.trans hj₁))).elim
    · exact (hfc_out_not_fcL _ j₂ (he₁.symm.trans (heq.trans hj₂))).elim
    · have hs : s₁ = s₂ :=
        hpow_inj s₁ s₂ hs₁ hs₂ (hfc_out_inj (he₁.symm.trans (heq.trans he₂)))
      apply Fin.ext
      rcases hc₁ with ⟨ht1, hs1⟩ | ⟨ht1, hs1⟩ | ⟨ht1, hs1⟩ | ⟨ht1, hs1⟩ <;>
        rcases hc₂ with ⟨ht2, hs2⟩ | ⟨ht2, hs2⟩ | ⟨ht2, hs2⟩ | ⟨ht2, hs2⟩ <;>
        omega
  have hc0_inj : Function.Injective c0 := fun t₁ t₂ h ↦ hc0_raw_inj (e₃.injective h)
  have hc0_rot : ∀ t : Fin N0, c0 (finRotate N0 t) = M₃.facePerm (c0 t) := by
    intro t
    change e₃ (c0_raw (finRotate N0 t)) = M₃_raw.facePerm (e₃ (c0_raw t))
    rw [he₃_face (c0_raw t)]; congr 1
    rw [hM2_face (c0_raw t)]
    have hrv := finRotate_val_if t
    have hM1_ne_dx0_of_out : ∀ i : Fin m, M₁.facePerm (fc_out i) ≠ d_x0 := fun i h ↦
      hfc_out_not_fcL (finRotate m i) j0 ((hfc_out_face i).trans h)
    have hM1_ne_αdx0_of_fcL : ∀ j : Fin L, M₁.facePerm (fL j) ≠ M₁.α d_x0 :=
      fun j h ↦ hfc_out_not_fcL (finRotate m i₀) (finRotate L j)
        (hfc_out_inext.trans (h.symm.trans (hfL_step j)))
    by_cases h0 : t.1 = 0
    · have hr : (finRotate N0 t).1 = 1 := by split_ifs at hrv <;> omega
      rw [hraw0 t h0, hraw1 _ hr]
      have hf : M₁.facePerm (fc_out iprev) = d_x1 := by
        rw [← hfc_out_face iprev, show finRotate m iprev = i₀ by
          dsimp only [iprev]; rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply], hfc_out_i0]
      have hne_α : d_x1 ≠ M₁.α d_x0 := fun h ↦
        Q4CMap.finRotate_ne_self (by omega) i₀
          (hfc_out_inj (hfc_out_i0.trans (h.trans hfc_out_inext.symm))).symm
      simp only [hf, hdx0_ne_dx1.symm, hne_α, ↓reduceIte]; rfl
    · by_cases h1 : t.1 = 1
      · have hr : (finRotate N0 t).1 = 2 := by split_ifs at hrv <;> omega
        rw [hraw1 t h1, hraw2 _ hr]
        have hf : M₁.facePerm d_x1 = M₁.α d_x0 := by
          rw [← hfc_out_i0, ← hfc_out_face i₀, hfc_out_inext]
        simp only [hf, hαdx0_ne_dx0, ↓reduceIte]; rfl
      · by_cases h2 : t.1 = 2
        · have hr : (finRotate N0 t).1 = 3 := by split_ifs at hrv <;> omega
          rw [hraw2 t h2, hraw3 _ hr]
          have hf : M₁.facePerm d_x0 = fL j1 :=
            (hfL_step j0).trans (congrArg fL hrot_j0)
          have hne1 : fL j1 ≠ d_x0 := hfcL1_ne_dx0
          have hne2 : fL j1 ≠ M₁.α d_x0 := fun h ↦
            hfc_out_not_fcL (finRotate m i₀) j1 (hfc_out_inext.trans h.symm)
          simp only [hf, hne1, hne2, ↓reduceIte]; rfl
        · by_cases h3 : t.1 = 3
          · have hr : (finRotate N0 t).1 = 4 := by split_ifs at hrv <;> omega
            rw [hraw3 t h3, hraw4 _ (by omega) (by omega)]
            have hrot1 : finRotate L j1 = ⟨2, by omega⟩ := by
              apply Fin.ext; rw [finRotate_val_if]; dsimp only [j1]; split_ifs <;> omega
            have hf : M₁.facePerm (fL j1) = fL ⟨2, by omega⟩ :=
              (hfL_step j1).trans (congrArg fL hrot1)
            have hne1 : fL ⟨2, by omega⟩ ≠ d_x0 := fun h ↦ by
              have := congrArg Fin.val (hfL_inj h); dsimp only [j0] at this; omega
            have hne2 : fL ⟨2, by omega⟩ ≠ M₁.α d_x0 :=
              hf ▸ hM1_ne_αdx0_of_fcL j1
            simp only [hf, hne1, hne2, ↓reduceIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · by_cases h4 : t.1 ≤ L
            · have hr : (finRotate N0 t).1 = t.1 + 1 := by split_ifs at hrv <;> omega
              rw [hraw4 t (by omega) (by omega), hraw4 _ (by omega) (by omega)]
              have hrot_t : finRotate L ⟨t.1 - 2, by omega⟩ = ⟨t.1 - 1, by omega⟩ := by
                apply Fin.ext; rw [finRotate_val_if]; dsimp only; split_ifs <;> omega
              have hf : M₁.facePerm (fL ⟨t.1 - 2, by omega⟩) = fL ⟨t.1 - 1, by omega⟩ :=
                (hfL_step ⟨t.1 - 2, by omega⟩).trans (congrArg fL hrot_t)
              have hne1 : fL ⟨t.1 - 1, by omega⟩ ≠ d_x0 := fun h ↦ by
                have := congrArg Fin.val (hfL_inj h); dsimp only [j0] at this; omega
              have hne2 : fL ⟨t.1 - 1, by omega⟩ ≠ M₁.α d_x0 :=
                hf ▸ hM1_ne_αdx0_of_fcL ⟨t.1 - 2, by omega⟩
              simp only [hf, hne1, hne2, ↓reduceIte]
              congr 1; apply Fin.ext; dsimp only; omega
            · by_cases h5 : t.1 = L + 1
              · have hr : (finRotate N0 t).1 = L + 2 := by split_ifs at hrv <;> omega
                rw [hraw4 t (by omega) (by omega), hrawA _ hr]
                have heq_jlast : (⟨t.1 - 2, by omega⟩ : Fin L) = jlast := by
                  apply Fin.ext; dsimp only [jlast]; omega
                rw [heq_jlast]
                have hf : M₁.facePerm (fL jlast) = d_x0 :=
                  (hfL_step jlast).trans (congrArg fL hrot_jlast)
                simp only [hf, ↓reduceIte]; rfl
              · by_cases h6 : t.1 = L + 2
                · have hr : (finRotate N0 t).1 = L + 3 := by split_ifs at hrv <;> omega
                  rw [hrawA t h6, hrawO _ (by omega)]
                  have hf : M₁.facePerm (M₁.α d_x0) = fc_out ((finRotate m ^ 2) i₀) := by
                    rw [← hfc_out_inext, ← hfc_out_face (finRotate m i₀),
                      pow_two, Perm.mul_apply]
                  have hne1 : M₁.facePerm (M₁.α d_x0) ≠ d_x0 := by
                    rw [← hfc_out_inext]; exact hM1_ne_dx0_of_out _
                  have hne2 : M₁.facePerm (M₁.α d_x0) ≠ M₁.α d_x0 := fun h ↦ by
                    rw [hf, ← hfc_out_inext] at h
                    have h1 := hfc_out_inj h
                    rw [pow_two, Perm.mul_apply] at h1
                    exact Q4CMap.finRotate_ne_self (by omega) (finRotate m i₀) h1
                  simp only [hne1, hne2, ↓reduceIte]
                  rw [hf, hr]; congr 3; omega
                · rw [hrawO t (by omega)]
                  have hf : M₁.facePerm (fc_out ((finRotate m ^ (t.1 - (L + 3) + 2)) i₀)) =
                      fc_out ((finRotate m ^ (t.1 - (L + 3) + 3)) i₀) := by
                    rw [← hfc_out_face, ← Perm.mul_apply, ← pow_succ']
                  have hne1 : M₁.facePerm (fc_out ((finRotate m ^ (t.1 - (L + 3) + 2)) i₀)) ≠
                      d_x0 := hM1_ne_dx0_of_out _
                  have hne2 : M₁.facePerm (fc_out ((finRotate m ^ (t.1 - (L + 3) + 2)) i₀)) ≠
                      M₁.α d_x0 := by
                    rw [hf, ← hfc_out_inext]
                    intro h
                    have h2 : (finRotate m ^ (t.1 - (L + 3) + 2)) i₀ = i₀ := by
                      apply (finRotate m).injective
                      rw [← Perm.mul_apply, ← pow_succ']; exact hfc_out_inj h
                    exact hpow_ne_0 (t.1 - (L + 3) + 2) (by omega) (by omega) h2
                  simp only [hne1, hne2, ↓reduceIte]
                  rw [hf]
                  by_cases hlast : t.1 + 1 < N0
                  · have hr : (finRotate N0 t).1 = t.1 + 1 := by
                      simp only [hlast, ↓reduceIte] at hrv; exact hrv
                    rw [hrawO _ (by omega), hr]; congr 3; omega
                  · have hr : (finRotate N0 t).1 = 0 := by
                      simp only [hlast, ↓reduceIte] at hrv; exact hrv
                    rw [hraw0 _ hr, ← hpow_m_sub1]; congr 3; omega
  have hc0_vtx : ∀ t : Fin N0,
      (M₃.vtx (c0 t)).1 =
        if M₂.vtx (c0_raw t) = x then C iprev else M₂.vtx (c0_raw t) := by
    intro t
    change (M₃_raw.vtx (e₃ (c0_raw t))).1 = _
    by_cases hx : M₂.vtx (c0_raw t) = x
    · simp only [hx, ↓reduceIte]
      rw [he₃_vtx_eq (c0_raw t) (hx.trans hM2_vtx_α_eq.symm)]
      exact hv_fcL1
    · simp only [hx, ↓reduceIte]
      exact he₃_vtx_ne (c0_raw t) (fun h ↦ hx (h.trans hM2_vtx_α_eq))
  have hfix_α : ∀ d : Fin M₂.n,
      (d = M₁.α d_x0 ∨ d = fc_L.dart j1 ∨ d = d_x0 ∨ d = d_x1) →
      M₃.α (e₃ d) = e₃ d := by
    intro d hd
    change M₃_raw.α (e₃ d) = e₃ d
    rw [he₃_α]; congr 1
    rcases hd with rfl | rfl | rfl | rfl
    · have h1 : M₂.α (M₁.α d_x0) = M₁.α d_x0 := deleteInvolution_alpha M₁.hα d_x0
      have hne1 : M₁.α d_x0 ≠ fc_L.dart j1 := fun h ↦
        hfc_out_not_fcL (finRotate m i₀) j1 (hfc_out_inext.trans h)
      have hne2 : M₁.α d_x0 ≠ M₂.α (fc_L.dart j1) := by
        rw [hM2_α_fcL1]
        intro h
        exact Q4CMap.finRotate_ne_self (by omega) i₀
          (hfc_out_inj (hfc_out_inext.trans (h.trans hfc_out_i0.symm)))
      rw [deleteInvolution_apply_of_ne M₂.hα hne1 hne2, h1]
    · exact deleteInvolution_self (fc_L.dart j1)
    · have h1 : M₂.α d_x0 = d_x0 := deleteInvolution_self d_x0
      have hne2 : d_x0 ≠ M₂.α (fc_L.dart j1) := by rw [hM2_α_fcL1]; exact hdx0_ne_dx1
      rw [deleteInvolution_apply_of_ne M₂.hα hfcL1_ne_dx0.symm hne2, h1]
    · rw [← hM2_α_fcL1]; exact deleteInvolution_alpha M₂.hα (fc_L.dart j1)
  have hc0_vtx0 : (M₃.vtx (c0 ⟨0, by omega⟩)).1 = C iprev := by
    rw [hc0_vtx, hraw0 _ rfl]
    change (if M₁.vtx (fc_out iprev) = x then C iprev else M₁.vtx (fc_out iprev)) = C iprev
    rw [hfc_out_vtx iprev]; split_ifs <;> rfl
  -- Splice out the 4 fixed darts at indices `1, 2, 3, L + 2`.
  obtain ⟨M_bot, c_bot, hcbot_inj, hcbot_rot, hcbot_vtx, hgr_bot⟩ :=
    exists_deleteFourFixedDarts M₃ hL hm c0 hc0_inj hc0_rot
      (by dsimp only [c0]; rw [hraw1 _ rfl]; exact hfix_α _ (Or.inr (Or.inr (Or.inr rfl))))
      (by dsimp only [c0]; rw [hraw2 _ rfl]; exact hfix_α _ (Or.inr (Or.inr (Or.inl rfl))))
      (by dsimp only [c0]; rw [hraw3 _ rfl]; exact hfix_α _ (Or.inr (Or.inl rfl)))
      (by dsimp only [c0]; rw [hrawA _ rfl]; exact hfix_α _ (Or.inl rfl))
      (Subtype.ext (by
        rw [hc0_vtx0, hc0_vtx, hraw1 _ rfl]
        change (if M₁.vtx d_x1 = x then C iprev else _) = C iprev
        simp only [hv_dx1, ↓reduceIte]))
      (Subtype.ext (by
        rw [hc0_vtx0, hc0_vtx, hraw2 _ rfl]
        change (if M₁.vtx d_x0 = x then C iprev else _) = C iprev
        simp only [hv_dx0, ↓reduceIte]))
      (Subtype.ext (by
        rw [hc0_vtx0, hc0_vtx, hraw3 _ rfl]
        change (if M₁.vtx (fc_L.dart j1) = x then C iprev else M₁.vtx (fc_L.dart j1)) = C iprev
        rw [hv_fcL1]; split_ifs <;> rfl))
      (Subtype.ext (by
        rw [hc0_vtx, hc0_vtx, hrawA _ rfl, hraw4 _ (by dsimp only; omega) le_rfl]
        have h1 : M₂.vtx (M₁.α d_x0) = C (finRotate m i₀) := hv_αdx0
        have h2 : M₂.vtx (fc_L.dart ⟨L + 1 - 2, by omega⟩) = C (finRotate m i₀) := by
          have heq : (⟨L + 1 - 2, by omega⟩ : Fin L) = jlast := by
            apply Fin.ext; dsimp only [jlast]; omega
          rw [heq]; exact (congrArg Subtype.val (fc_L.hvtx jlast)).trans hC_Qlast
        rw [h1, h2]))
  let L_bot : ℕ := (L - 1) + (m - 3)
  let C_bot : Fin L_bot → {w : W // w ≠ x} := fun t ↦ M_bot.vtx (c_bot t)
  have hCbot_lt : ∀ t : Fin L_bot, (ht : t.1 < L - 1) →
      (C_bot t).1 = C_Q ⟨t.1 + 1, by omega⟩ := by
    intro t ht
    dsimp only [C_bot]
    rw [hcbot_vtx t, hc0_vtx]
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte]
      rw [hraw0 _ rfl]
      change (if M₁.vtx (fc_out iprev) = x then C iprev else M₁.vtx (fc_out iprev)) = _
      rw [hfc_out_vtx iprev]
      have hq1 : C_Q ⟨0 + 1, by omega⟩ = C iprev := hC_Q1
      rw [hq1]; split_ifs <;> rfl
    · simp only [h0, ht, ↓reduceIte]
      rw [hraw4 _ (by dsimp only; omega) (by dsimp only; omega)]
      have heq : (⟨t.1 + 3 - 2, by omega⟩ : Fin L) = ⟨t.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]
      have hv_q : M₂.vtx (fL ⟨t.1 + 1, by omega⟩) = C_Q ⟨t.1 + 1, by omega⟩ :=
        congrArg Subtype.val (fc_L.hvtx ⟨t.1 + 1, by omega⟩)
      have hne_x : C_Q ⟨t.1 + 1, by omega⟩ ≠ x := fun h ↦ by
        have h1 := congrArg Fin.val (hC_Q (h.trans hC_Q0.symm))
        dsimp only at h1; omega
      simp only [hv_q, hne_x, ↓reduceIte]
  have hCbot_ge : ∀ t : Fin L_bot, (ht : L - 1 ≤ t.1) →
      (C_bot t).1 = C ((finRotate m ^ (t.1 - (L - 1) + 2)) i₀) := by
    intro t ht
    dsimp only [C_bot]
    rw [hcbot_vtx t, hc0_vtx]
    have hne0 : t.1 ≠ 0 := by omega
    have hnot : ¬ t.1 < L - 1 := by omega
    simp only [hne0, hnot, ↓reduceIte]
    rw [hrawO _ (by dsimp only; omega)]
    have hexp : t.1 + 4 - (L + 3) + 2 = t.1 - (L - 1) + 2 := by omega
    rw [hexp]
    have hv_o : M₂.vtx (fc_out ((finRotate m ^ (t.1 - (L - 1) + 2)) i₀)) =
        C ((finRotate m ^ (t.1 - (L - 1) + 2)) i₀) := hfc_out_vtx _
    have hne_x : C ((finRotate m ^ (t.1 - (L - 1) + 2)) i₀) ≠ x := fun h ↦
      hpow_ne_0 (t.1 - (L - 1) + 2) (by omega) (by omega) (hC h)
    simp only [hv_o, hne_x, ↓reduceIte]
  have hCbot_inj : Function.Injective C_bot := by
    intro t₁ t₂ heq
    have hval : (C_bot t₁).1 = (C_bot t₂).1 := congrArg Subtype.val heq
    by_cases h1 : t₁.1 < L - 1 <;> by_cases h2 : t₂.1 < L - 1
    · rw [hCbot_lt t₁ h1, hCbot_lt t₂ h2] at hval
      have hv := congrArg Fin.val (hC_Q hval)
      dsimp only at hv; exact Fin.ext (by omega)
    · rw [hCbot_lt t₁ h1, hCbot_ge t₂ (by omega)] at hval
      exfalso
      by_cases ht10 : t₁.1 = 0
      · have hq1 : C_Q ⟨t₁.1 + 1, by omega⟩ = C ((finRotate m ^ (m - 1)) i₀) := by
          rw [hpow_m_sub1, show (⟨t₁.1 + 1, by omega⟩ : Fin L) = ⟨1, by omega⟩ from
            Fin.ext (by dsimp only; omega)]
          exact hC_Q1
        rw [hq1] at hval
        have := hpow_inj (m - 1) (t₂.1 - (L - 1) + 2) (by omega) (by omega) (hC hval); omega
      · by_cases ht1last : t₁.1 = L - 2
        · have hql : C_Q ⟨t₁.1 + 1, by omega⟩ = C ((finRotate m ^ 1) i₀) := by
            rw [pow_one, show (⟨t₁.1 + 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from
              Fin.ext (by dsimp only; omega)]
            exact hC_Qlast
          rw [hql] at hval
          have := hpow_inj 1 (t₂.1 - (L - 1) + 2) (by omega) (by omega) (hC hval); omega
        · exact hC_Q_disj ⟨t₁.1 + 1, by omega⟩ (by dsimp only; omega)
            (by dsimp only; omega) ⟨_, hval.symm⟩
    · rw [hCbot_ge t₁ (by omega), hCbot_lt t₂ h2] at hval
      exfalso
      by_cases ht20 : t₂.1 = 0
      · have hq1 : C_Q ⟨t₂.1 + 1, by omega⟩ = C ((finRotate m ^ (m - 1)) i₀) := by
          rw [hpow_m_sub1, show (⟨t₂.1 + 1, by omega⟩ : Fin L) = ⟨1, by omega⟩ from
            Fin.ext (by dsimp only; omega)]
          exact hC_Q1
        rw [hq1] at hval
        have := hpow_inj (t₁.1 - (L - 1) + 2) (m - 1) (by omega) (by omega) (hC hval); omega
      · by_cases ht2last : t₂.1 = L - 2
        · have hql : C_Q ⟨t₂.1 + 1, by omega⟩ = C ((finRotate m ^ 1) i₀) := by
            rw [pow_one, show (⟨t₂.1 + 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from
              Fin.ext (by dsimp only; omega)]
            exact hC_Qlast
          rw [hql] at hval
          have := hpow_inj (t₁.1 - (L - 1) + 2) 1 (by omega) (by omega) (hC hval); omega
        · exact hC_Q_disj ⟨t₂.1 + 1, by omega⟩ (by dsimp only; omega)
            (by dsimp only; omega) ⟨_, hval⟩
    · rw [hCbot_ge t₁ (by omega), hCbot_ge t₂ (by omega)] at hval
      have := hpow_inj (t₁.1 - (L - 1) + 2) (t₂.1 - (L - 1) + 2) (by omega) (by omega) (hC hval)
      exact Fin.ext (by omega)
  let fc_bot : M_bot.FaceCycle C_bot :=
    { dart := c_bot
      hinj := hcbot_inj
      hvtx := fun _ ↦ rfl
      hstep := fun j ↦ (hcbot_rot j).symm }
  refine ⟨M_bot, C_bot, ⟨fc_bot⟩, hCbot_inj, hCbot_lt, hCbot_ge, fun a b hab ↦ ?_⟩
  rw [hgr_bot]
  exact hM3_adj a b hab

end SimpleGraph
