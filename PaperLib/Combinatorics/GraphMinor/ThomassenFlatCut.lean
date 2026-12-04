module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBase

/-!
# Three-Separation Reduction for the Flatness Theorem

This module proves Reduction 3 of the planar flatness / 2-paths theorem:

* `SimpleGraph.exists_cross_or_flatDecomp_of_sep3`: any `≤ 3`-separation `(A, B)` with
  `Set.range C ⊆ B` and `(A \ B).Nonempty` reduces to `Kᶜ` (for a connected component
  `K ⊆ A \ B`) with a clique on `T = N_F(K)`; crosses lift by detouring at most one path through
  `K`, and `FlatDecomp`s lift via flap absorption, `Q4CMap.exists_doubleEdge` (`|T| ≤ 2`), or
  `Q4CMap.exists_cutCycle` (`|T| = 3`).
-/

@[expose] public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 3. Reduction 3 (`≤ 3`-Separation Separating a Nonempty Set from `C`) -/

/-- Helper for Reduction 3 (`|T| = 3`): given one side `M_S` of `Q4CMap.exists_cutCycle`
that receives the outer face `fd'.fc`, assemble a `FlatDecomp F C` by keeping the flaps on the
`M_S`-side and absorbing `K`, `V_O \ V_S`, and all `V_O`-side flaps into a single new flap on
the cut triangle face `d_cut`. -/
private theorem liftFlatDecomp_of_cutSide {F : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} {K T : Set W}
    (hTK : Disjoint T K)
    (hK_adj : ∀ k ∈ K, ∀ w, F.Adj k w → w ∈ K ∨ w ∈ T)
    (hCK : ∀ i : Fin m, C i ∈ Kᶜ)
    {F' : SimpleGraph (Kᶜ : Set W)}
    (hF'_le : ∀ u v : (Kᶜ : Set W), F.Adj u.1 v.1 → F'.Adj u v)
    (fd' : FlatDecomp F' (fun i ↦ ⟨C i, hCK i⟩))
    (hT_in_U : ∀ u : (Kᶜ : Set W), u.1 ∈ T → u ∈ fd'.U)
    {t : Fin 3 → fd'.U}
    (ht_range : Set.range t = {u : fd'.U | u.1.1 ∈ T})
    {V_S V_O : Set fd'.U} (hCS : ∀ i : Fin 3, t i ∈ V_S)
    (M_S : Q4CMap V_S) (d_cut : Fin M_S.n)
    (ht_face : ∀ i : Fin 3, (⟨t i, hCS i⟩ : V_S) ∈ M_S.faceVerts d_cut)
    (_hSO_union : V_S ∪ V_O = Set.univ) (hSO_inter : V_S ∩ V_O = Set.range t)
    (hadj_S : ∀ u v : V_S, fd'.M.toSimpleGraph.Adj u.1 v.1 → M_S.toSimpleGraph.Adj u v)
    (hadj_split : ∀ u v : fd'.U, fd'.M.toSimpleGraph.Adj u v →
      (u ∈ V_S ∧ v ∈ V_S) ∨ (u ∈ V_O ∧ v ∈ V_O))
    (toS : Fin fd'.M.n → Option (Fin M_S.n))
    (htoS_inj : ∀ d₁ d₂ dS, toS d₁ = some dS → toS d₂ = some dS → d₁ = d₂)
    (htoS_some : ∀ d dS, toS d = some dS →
      (M_S.vtx dS).1 = fd'.M.vtx d ∧
      ¬ M_S.facePerm.SameCycle d_cut dS ∧
      toS (fd'.M.facePerm d) = some (M_S.facePerm dS))
    (htoS_none : ∀ d, toS d = none →
      fd'.M.vtx d ∈ V_O ∧ toS (fd'.M.facePerm d) = none)
    (hfc0 : ∃ d0S : Fin M_S.n, toS (fd'.fc.dart ⟨0, by omega⟩) = some d0S) :
    Nonempty (FlatDecomp F C) := by
  classical
  have htoS_pow_some : ∀ (k : ℕ) (d : Fin fd'.M.n) (dS : Fin M_S.n),
      toS d = some dS → toS ((fd'.M.facePerm ^ k) d) = some ((M_S.facePerm ^ k) dS) := by
    intro k
    induction k with
    | zero => intro d dS h; simpa using h
    | succ k ih =>
      intro d dS h
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      exact (htoS_some _ _ (ih d dS h)).2.2
  have htoS_pow_none : ∀ (k : ℕ) (d : Fin fd'.M.n),
      toS d = none → toS ((fd'.M.facePerm ^ k) d) = none := by
    intro k
    induction k with
    | zero => intro d h; simpa using h
    | succ k ih =>
      intro d h
      rw [pow_succ', Perm.mul_apply]
      exact (htoS_none _ (ih d h)).2
  have htoS_sc_back : ∀ {d₁ d₂ : Fin fd'.M.n} {dS₁ dS₂ : Fin M_S.n},
      toS d₁ = some dS₁ → toS d₂ = some dS₂ →
      M_S.facePerm.SameCycle dS₁ dS₂ → fd'.M.facePerm.SameCycle d₁ d₂ := by
    intro d₁ d₂ dS₁ dS₂ h1 h2 hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hpow := htoS_pow_some k d₁ dS₁ h1
    rw [hk] at hpow
    have heq := htoS_inj _ _ _ hpow h2
    exact ⟨(k : ℤ), by simpa [zpow_natCast] using heq⟩
  have htoS_faceVerts_some : ∀ {d : Fin fd'.M.n} {dS : Fin M_S.n},
      toS d = some dS → ∀ u ∈ fd'.M.faceVerts d,
        ∃ hu : u ∈ V_S, (⟨u, hu⟩ : V_S) ∈ M_S.faceVerts dS := by
    intro d dS hd u ⟨e, hsc, hve⟩
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hpow := htoS_pow_some k d dS hd
    rw [hk] at hpow
    have hv := (htoS_some e ((M_S.facePerm ^ k) dS) hpow).1
    have hu_mem : u ∈ V_S := by rw [← hve, ← hv]; exact (M_S.vtx _).2
    refine ⟨hu_mem, (M_S.facePerm ^ k) dS, ⟨(k : ℤ), by simp [zpow_natCast]⟩, ?_⟩
    exact Subtype.ext (hv.trans hve)
  have htoS_faceVerts_none : ∀ {d : Fin fd'.M.n},
      toS d = none → ∀ u ∈ fd'.M.faceVerts d, u ∈ V_O := by
    intro d hd u ⟨e, hsc, hve⟩
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hpow := htoS_pow_none k d hd
    rw [hk] at hpow
    exact hve ▸ (htoS_none e hpow).1
  -- Build the outer face cycle on `M_S`.
  obtain ⟨d0S, hd0S⟩ := hfc0
  have hfc_pow : ∀ (k : ℕ) (hk : k < m),
      (fd'.M.facePerm ^ k) (fd'.fc.dart ⟨0, by omega⟩) = fd'.fc.dart ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, ih (by omega), fd'.fc.hstep]
      congr 1
      apply Fin.ext
      rw [Q4CMap.finRotate_val_eq, Nat.mod_eq_of_lt hk]
  have hfc_toS : ∀ i : Fin m, toS (fd'.fc.dart i) = some ((M_S.facePerm ^ i.1) d0S) := by
    intro i
    have h1 := htoS_pow_some i.1 (fd'.fc.dart ⟨0, by omega⟩) d0S hd0S
    rwa [hfc_pow i.1 i.2] at h1
  have hfc_vtx : ∀ i : Fin m, (M_S.vtx ((M_S.facePerm ^ i.1) d0S)).1 = ⟨⟨C i, hCK i⟩, fd'.hCU i⟩ :=
    fun i ↦ ((htoS_some _ _ (hfc_toS i)).1).trans (fd'.fc.hvtx i)
  have hfc_VS : ∀ i : Fin m, (⟨⟨C i, hCK i⟩, fd'.hCU i⟩ : fd'.U) ∈ V_S := fun i ↦ by
    rw [← hfc_vtx i]; exact (M_S.vtx _).2
  let fc_S : M_S.FaceCycle (fun i ↦ ⟨⟨⟨C i, hCK i⟩, fd'.hCU i⟩, hfc_VS i⟩) :=
    { dart := fun i ↦ (M_S.facePerm ^ i.1) d0S
      hstep := fun i ↦ by
        have h1 := (htoS_some _ _ (hfc_toS i)).2.2
        rw [fd'.fc.hstep i, hfc_toS (finRotate m i)] at h1
        exact Option.some.inj h1.symm
      hvtx := fun i ↦ Subtype.ext (hfc_vtx i)
      hinj := fun i j h ↦ by
        dsimp only at h
        have hj := hfc_toS j
        rw [← h] at hj
        exact fd'.fc.hinj (htoS_inj _ _ _ (hfc_toS i) hj) }
  -- Relabel `M_S` from `V_S` to `U_new ⊆ W`.
  let U_new : Set W :=
    {w | ∃ (hw : w ∈ (Kᶜ : Set W)) (hu : ⟨w, hw⟩ ∈ fd'.U), ⟨⟨w, hw⟩, hu⟩ ∈ V_S}
  let eU : V_S ≃ U_new :=
    { toFun := fun v ↦ ⟨v.1.1.1, v.1.1.2, v.1.2, v.2⟩
      invFun := fun w ↦ ⟨⟨⟨w.1, w.2.1⟩, w.2.2.1⟩, w.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let M_new : Q4CMap U_new := M_S.relabel eU
  have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦ ⟨hCK i, fd'.hCU i, hfc_VS i⟩
  let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
    { dart := fc_S.dart
      hstep := fc_S.hstep
      hvtx := fun i ↦ by
        change eU (M_S.vtx (fc_S.dart i)) = ⟨C i, hCU_new i⟩
        rw [fc_S.hvtx i]
        rfl
      hinj := fc_S.hinj }
  -- Separate original flaps into `J_S` (`toS = some _`) and `J_O` (`toS = none`).
  let J_S := {j : Fin fd'.r // (toS (fd'.fdart j)).isSome}
  let eJS : Fin (Fintype.card J_S) ≃ J_S := (Fintype.equivFin J_S).symm
  let r_S : ℕ := Fintype.card J_S
  let fdart_S : J_S → Fin M_S.n := fun j ↦ Option.get _ j.2
  have hfdart_S_eq : ∀ j : J_S, toS (fd'.fdart j.1) = some (fdart_S j) :=
    fun j ↦ (Option.some_get j.2).symm
  let flap_big : Set W :=
    K ∪ {w | ∃ (hw : w ∈ (Kᶜ : Set W)) (hu : ⟨w, hw⟩ ∈ fd'.U), ⟨⟨w, hw⟩, hu⟩ ∉ V_S} ∪
      ⋃ (j : Fin fd'.r) (_ : toS (fd'.fdart j) = none), Subtype.val '' fd'.flap j
  let Ω_big : Set U_new := Set.range (fun i : Fin 3 ↦ eU ⟨t i, hCS i⟩)
  refine ⟨{
    U := U_new
    hCU := hCU_new
    M := M_new
    fc := fc_new
    hle := fun u v huv ↦ by
      have hF' : F'.Adj (eU.symm u).1.1 (eU.symm v).1.1 := hF'_le _ _ huv
      have hM' : fd'.M.toSimpleGraph.Adj (eU.symm u).1 (eU.symm v).1 := fd'.hle _ _ hF'
      have hMS : M_S.toSimpleGraph.Adj (eU.symm u) (eU.symm v) := hadj_S _ _ hM'
      obtain ⟨hne, d, hd1, hd2⟩ := hMS
      refine ⟨fun h ↦ hne (congrArg eU.symm h), d, ?_, ?_⟩
      · change eU (M_S.vtx d) = u; rw [hd1, eU.apply_symm_apply]
      · change eU (M_S.vtx (M_S.α d)) = v; rw [hd2, eU.apply_symm_apply]
    r := r_S + 1
    flap := fun k ↦ if h : k.1 < r_S then Subtype.val '' fd'.flap (eJS ⟨k.1, h⟩).1 else flap_big
    fdart := fun k ↦ if h : k.1 < r_S then fdart_S (eJS ⟨k.1, h⟩) else d_cut
    Ω := fun k ↦ if h : k.1 < r_S then
        {w : U_new | (eU.symm w).1 ∈ fd'.Ω (eJS ⟨k.1, h⟩).1}
      else Ω_big
    hflap_sub := fun k ↦ by
      by_cases hk : k.1 < r_S <;> simp only [hk, ↓reduceDIte]
      · rintro _ ⟨x, hx, rfl⟩ hwU
        exact fd'.hflap_sub _ hx hwU.2.1
      · intro w hw hwU
        rcases hw with (hwK | ⟨hw', hu', hnotVS⟩) | hwR
        · exact hwU.1 hwK
        · exact hnotVS hwU.2.2
        · simp only [Set.mem_iUnion] at hwR
          obtain ⟨j, _, x, hx, rfl⟩ := hwR
          exact fd'.hflap_sub j hx hwU.2.1
    hflap_disj := fun k₁ k₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro w hw1 hw2
      by_cases h1 : k₁.1 < r_S <;> by_cases h2 : k₂.1 < r_S <;>
        simp only [h1, h2, ↓reduceDIte] at hw1 hw2
      · obtain ⟨x₁, hx₁, rfl⟩ := hw1
        obtain ⟨x₂, hx₂, heq⟩ := hw2
        have hjj : (eJS ⟨k₁.1, h1⟩).1 ≠ (eJS ⟨k₂.1, h2⟩).1 := fun h ↦ by
          have hk : k₁.1 = k₂.1 := congrArg (Fin.val : Fin r_S → ℕ) (eJS.injective (Subtype.ext h))
          exact hne (Fin.ext hk)
        exact Set.disjoint_left.mp (fd'.hflap_disj hjj) hx₁ (Subtype.ext heq.symm ▸ hx₂)
      · obtain ⟨x₁, hx₁, rfl⟩ := hw1
        rcases hw2 with (hxK | ⟨_, hu', _⟩) | hwR
        · exact x₁.2 hxK
        · exact fd'.hflap_sub _ hx₁ hu'
        · simp only [Set.mem_iUnion] at hwR
          obtain ⟨j, hj_none, x₂, hx₂, heq⟩ := hwR
          have hjj : (eJS ⟨k₁.1, h1⟩).1 ≠ j := by
            intro h
            have hsome := hfdart_S_eq (eJS ⟨k₁.1, h1⟩)
            rw [h, hj_none] at hsome
            exact absurd hsome (by simp)
          exact Set.disjoint_left.mp (fd'.hflap_disj hjj) hx₁ (Subtype.ext heq.symm ▸ hx₂)
      · obtain ⟨x₂, hx₂, rfl⟩ := hw2
        rcases hw1 with (hxK | ⟨_, hu', _⟩) | hwR
        · exact x₂.2 hxK
        · exact fd'.hflap_sub _ hx₂ hu'
        · simp only [Set.mem_iUnion] at hwR
          obtain ⟨j, hj_none, x₁, hx₁, heq⟩ := hwR
          have hjj : j ≠ (eJS ⟨k₂.1, h2⟩).1 := by
            intro h
            have hsome := hfdart_S_eq (eJS ⟨k₂.1, h2⟩)
            rw [← h, hj_none] at hsome
            exact absurd hsome (by simp)
          exact Set.disjoint_left.mp (fd'.hflap_disj hjj) hx₁ (Subtype.ext heq ▸ hx₂)
      · exact hne (Fin.ext (by omega))
    hcov := fun w ↦ by
      by_cases hwK : w ∈ K
      · refine Or.inr ⟨⟨r_S, by omega⟩, ?_⟩
        simp only [lt_irrefl, ↓reduceDIte]
        exact Or.inl (Or.inl hwK)
      · rcases fd'.hcov ⟨w, hwK⟩ with hu | ⟨j, hj⟩
        · by_cases hVS : (⟨⟨w, hwK⟩, hu⟩ : fd'.U) ∈ V_S
          · exact Or.inl ⟨hwK, hu, hVS⟩
          · refine Or.inr ⟨⟨r_S, by omega⟩, ?_⟩
            simp only [lt_irrefl, ↓reduceDIte]
            exact Or.inl (Or.inr ⟨hwK, hu, hVS⟩)
        · cases hto : toS (fd'.fdart j) with
          | none =>
            refine Or.inr ⟨⟨r_S, by omega⟩, ?_⟩
            simp only [lt_irrefl, ↓reduceDIte]
            right
            simp only [Set.mem_iUnion]
            exact ⟨j, hto, ⟨w, hwK⟩, hj, rfl⟩
          | some dS =>
            let jS : J_S := ⟨j, by simp [hto]⟩
            let k : Fin (r_S + 1) := ⟨(eJS.symm jS).1, by omega⟩
            refine Or.inr ⟨k, ?_⟩
            have hk : k.1 < r_S := (eJS.symm jS).2
            simp only [hk, ↓reduceDIte]
            have heq : (eJS ⟨k.1, hk⟩).1 = j := congrArg Subtype.val (eJS.apply_symm_apply jS)
            exact ⟨⟨w, hwK⟩, heq.symm ▸ hj, rfl⟩
    hfdart_not_out := fun k _ ↦ by
      by_cases hk : k.1 < r_S <;> simp only [hk, ↓reduceDIte]
      · intro hsc
        exact fd'.hfdart_not_out (eJS ⟨k.1, hk⟩).1 (by omega)
          (htoS_sc_back hd0S (hfdart_S_eq _) hsc)
      · intro hsc
        exact (htoS_some _ _ hd0S).2.1 hsc.symm
    hfdart_disj := fun k₁ k₂ hne ↦ by
      dsimp only
      by_cases h1 : k₁.1 < r_S <;> by_cases h2 : k₂.1 < r_S <;> simp only [h1, h2, ↓reduceDIte]
      · intro hsc
        have hjj : (eJS ⟨k₁.1, h1⟩).1 ≠ (eJS ⟨k₂.1, h2⟩).1 := fun h ↦ by
          have hk : k₁.1 = k₂.1 := congrArg (Fin.val : Fin r_S → ℕ) (eJS.injective (Subtype.ext h))
          exact hne (Fin.ext hk)
        exact fd'.hfdart_disj hjj (htoS_sc_back (hfdart_S_eq _) (hfdart_S_eq _) hsc)
      · intro hsc
        exact (htoS_some _ _ (hfdart_S_eq _)).2.1 hsc.symm
      · intro hsc
        exact (htoS_some _ _ (hfdart_S_eq _)).2.1 hsc
      · exact (hne (Fin.ext (by omega))).elim
    hΩ_card := fun k ↦ by
      by_cases hk : k.1 < r_S <;> simp only [hk, ↓reduceDIte]
      · let j := (eJS ⟨k.1, hk⟩).1
        have hsub : {w : U_new | (eU.symm w).1 ∈ fd'.Ω j} ⊆
            (fun u : V_S ↦ eU u) '' ((Subtype.val : V_S → fd'.U) ⁻¹' fd'.Ω j) := by
          intro w hw
          exact ⟨eU.symm w, hw, eU.apply_symm_apply w⟩
        have hle1 := Set.encard_le_encard hsub
        rw [eU.injective.encard_image] at hle1
        have hle2 : ((Subtype.val : V_S → fd'.U) ⁻¹' fd'.Ω j).encard ≤ (fd'.Ω j).encard := by
          have hsub2 : Subtype.val '' ((Subtype.val : V_S → fd'.U) ⁻¹' fd'.Ω j) ⊆ fd'.Ω j :=
            Set.image_preimage_subset _ _
          rw [← Subtype.val_injective.encard_image]
          exact Set.encard_le_encard hsub2
        exact hle1.trans (hle2.trans (fd'.hΩ_card j))
      · have hsub : Ω_big ⊆ {eU ⟨t 0, hCS 0⟩, eU ⟨t 1, hCS 1⟩, eU ⟨t 2, hCS 2⟩} := by
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> simp
        have hle2 : ({eU ⟨t 1, hCS 1⟩, eU ⟨t 2, hCS 2⟩} : Set U_new).encard ≤ 2 :=
          (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)
        exact (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans
          (by rw [show (3 : ENat) = 1 + 2 by norm_num, add_comm]; exact add_le_add_right hle2 1))
    hΩ_sub := fun k ↦ by
      by_cases hk : k.1 < r_S <;> simp only [hk, ↓reduceDIte]
      · intro w hw
        have hw_fv : (eU.symm w).1 ∈ fd'.M.faceVerts (fd'.fdart (eJS ⟨k.1, hk⟩).1) :=
          fd'.hΩ_sub _ hw
        obtain ⟨hu, hmem⟩ := htoS_faceVerts_some (hfdart_S_eq _) _ hw_fv
        obtain ⟨d, hsc, hvd⟩ := hmem
        exact ⟨d, hsc, by
          change eU (M_S.vtx d) = w
          rw [show M_S.vtx d = eU.symm w from Subtype.ext (congrArg Subtype.val hvd),
            eU.apply_symm_apply]⟩
      · rintro _ ⟨i, rfl⟩
        obtain ⟨d, hsc, hvd⟩ := ht_face i
        exact ⟨d, hsc, by change eU (M_S.vtx d) = eU ⟨t i, hCS i⟩; rw [hvd]⟩
    hflap_adj := fun k v w hv hvw ↦ by
      split_ifs at hv ⊢ with hk
      · obtain ⟨x, hx, rfl⟩ := hv
        have hwK : w ∈ (Kᶜ : Set W) := by
          intro hw_in_K
          rcases hK_adj w hw_in_K x.1 hvw.symm with hxK | hxT
          · exact x.2 hxK
          · exact fd'.hflap_sub _ hx (hT_in_U x hxT)
        rcases fd'.hflap_adj _ x ⟨w, hwK⟩ hx (hF'_le _ _ hvw) with hfl | ⟨u, hu, heq⟩
        · exact Or.inl ⟨⟨w, hwK⟩, hfl, rfl⟩
        · obtain ⟨huVS, _⟩ := htoS_faceVerts_some (hfdart_S_eq _) u (fd'.hΩ_sub _ hu)
          refine Or.inr ⟨eU ⟨u, huVS⟩, ?_, congrArg Subtype.val heq⟩
          exact hu
      · rcases hv with (hvK | ⟨hv', hu', hnotVS⟩) | hvR
        · rcases hK_adj v hvK w hvw with hwK | hwT
          · exact Or.inl (Or.inl (Or.inl hwK))
          · have hwK : w ∈ (Kᶜ : Set W) := Set.disjoint_left.mp hTK hwT
            have hwU : ⟨w, hwK⟩ ∈ fd'.U := hT_in_U ⟨w, hwK⟩ hwT
            have hmem_t : (⟨⟨w, hwK⟩, hwU⟩ : fd'.U) ∈ Set.range t := by
              rw [ht_range]; exact hwT
            obtain ⟨i, hi⟩ := hmem_t
            refine Or.inr ⟨eU ⟨t i, hCS i⟩, ⟨i, rfl⟩, ?_⟩
            exact (congrArg (fun z : fd'.U ↦ z.1.1) hi).symm
        · by_cases hwK : w ∈ K
          · exact Or.inl (Or.inl (Or.inl hwK))
          · rcases fd'.hcov ⟨w, hwK⟩ with hwU | ⟨j, hj⟩
            · have hadjM : fd'.M.toSimpleGraph.Adj ⟨⟨v, hv'⟩, hu'⟩ ⟨⟨w, hwK⟩, hwU⟩ :=
                fd'.hle _ _ (hF'_le _ _ hvw)
              rcases hadj_split _ _ hadjM with ⟨hvVS, _⟩ | ⟨_, hwVO⟩
              · exact (hnotVS hvVS).elim
              · by_cases hwVS : (⟨⟨w, hwK⟩, hwU⟩ : fd'.U) ∈ V_S
                · have hmem_t : (⟨⟨w, hwK⟩, hwU⟩ : fd'.U) ∈ Set.range t :=
                    hSO_inter ▸ ⟨hwVS, hwVO⟩
                  obtain ⟨i, hi⟩ := hmem_t
                  refine Or.inr ⟨eU ⟨t i, hCS i⟩, ⟨i, rfl⟩, ?_⟩
                  exact (congrArg (fun z : fd'.U ↦ z.1.1) hi).symm
                · exact Or.inl (Or.inl (Or.inr ⟨hwK, hwU, hwVS⟩))
            · rcases fd'.hflap_adj j ⟨w, hwK⟩ ⟨v, hv'⟩ hj (hF'_le _ _ hvw.symm) with
                hvf | ⟨u, hu, heq⟩
              · exact (fd'.hflap_sub j hvf hu').elim
              · cases hto : toS (fd'.fdart j) with
                | none =>
                  left; right
                  simp only [Set.mem_iUnion]
                  exact ⟨j, hto, ⟨w, hwK⟩, hj, rfl⟩
                | some dS =>
                  obtain ⟨huVS, _⟩ := htoS_faceVerts_some hto u (fd'.hΩ_sub j hu)
                  have hueq : u = ⟨⟨v, hv'⟩, hu'⟩ := Subtype.ext heq.symm
                  exact (hnotVS (hueq ▸ huVS)).elim
        · simp only [Set.mem_iUnion] at hvR
          obtain ⟨j, hj_none, x, hx, rfl⟩ := hvR
          have hwK : w ∈ (Kᶜ : Set W) := by
            intro hw_in_K
            rcases hK_adj w hw_in_K x.1 hvw.symm with hxK | hxT
            · exact x.2 hxK
            · exact fd'.hflap_sub j hx (hT_in_U x hxT)
          rcases fd'.hflap_adj j x ⟨w, hwK⟩ hx (hF'_le _ _ hvw) with hfl | ⟨u, hu, heq⟩
          · left; right
            simp only [Set.mem_iUnion]
            exact ⟨j, hj_none, ⟨w, hwK⟩, hfl, rfl⟩
          · have huVO : u ∈ V_O := htoS_faceVerts_none hj_none u (fd'.hΩ_sub j hu)
            by_cases huVS : u ∈ V_S
            · have hmem_t : u ∈ Set.range t := hSO_inter ▸ ⟨huVS, huVO⟩
              obtain ⟨i, hi⟩ := hmem_t
              refine Or.inr ⟨eU ⟨t i, hCS i⟩, ⟨i, rfl⟩, ?_⟩
              change w = (t i).1.1
              rw [hi, ← congrArg Subtype.val heq]
            · left; left; right
              have hw_eq : w = u.1.1 := congrArg Subtype.val heq
              refine ⟨hwK, ?_, ?_⟩
              · have : (⟨w, hwK⟩ : (Kᶜ : Set W)) = u.1 := Subtype.ext hw_eq
                rw [this]; exact u.2
              · intro hVS
                have : (⟨⟨w, hwK⟩, by
                    have : (⟨w, hwK⟩ : (Kᶜ : Set W)) = u.1 := Subtype.ext hw_eq
                    rw [this]; exact u.2⟩ : fd'.U) = u := Subtype.ext (Subtype.ext hw_eq)
                exact huVS (this ▸ hVS)
  }⟩

/-- **Reduction 3 (`≤ 3`-Separation from `C`)**: If `(A, B)` is a `≤ 3`-separation of `F` with
`Set.range C ⊆ B` and `(A \ B).Nonempty`, then shrinking `A \ B` to a connected component `K`,
adding a clique on `T = N_F(K)` in `Kᶜ`, and applying the inductive hypothesis yields either
`HasCross F C` or `Nonempty (FlatDecomp F C)`. -/
theorem exists_cross_or_flatDecomp_of_sep3 {F : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (hCadj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i)))
    {A B : Set W} (hsep : F.IsSeparation A B) (hCB : Set.range C ⊆ B)
    (hcard : (A ∩ B).encard ≤ 3) (hne : (A \ B).Nonempty)
    (ih : ∀ (S : Set W), (∃ z, z ∉ S) → ∀ (G' : SimpleGraph S) {k : ℕ}, 3 ≤ k →
      ∀ (C' : Fin k → S), Function.Injective C' →
      (∀ i, G'.Adj (C' i) (C' (finRotate k i))) →
      HasCross G' C' ∨ Nonempty (FlatDecomp G' C')) :
    HasCross F C ∨ Nonempty (FlatDecomp F C) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hne
  let K : Set W := {w | ∃ hw : w ∈ A \ B, (F.induce (A \ B)).Reachable ⟨v₀, hv₀⟩ ⟨w, hw⟩}
  have hv₀K : v₀ ∈ K := ⟨hv₀, Reachable.rfl⟩
  have hK_sub : K ⊆ A \ B := fun _ hw ↦ hw.1
  have hK_conn : (F.induce K).Connected := by
    refine @Connected.mk _ _ (fun x y ↦ ?_) ⟨⟨v₀, hv₀K⟩⟩
    have hto : ∀ z : K, (F.induce K).Reachable ⟨v₀, hv₀K⟩ z := by
      rintro ⟨z, hzAB, ⟨p⟩⟩
      have hpK : ∀ u ∈ p.support, u.1 ∈ K := by
        intro u hu
        exact ⟨u.2, ⟨p.takeUntil u hu⟩⟩
      have hwalk : (F.induce K).Walk ⟨v₀, hv₀K⟩ ⟨z, hzAB, ⟨p⟩⟩ :=
        liftWalkInduce (p.map ⟨Subtype.val, id⟩) fun w hw ↦ by
          rw [Walk.support_map] at hw
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          exact hpK u hu
      exact ⟨hwalk⟩
    exact (hto x).symm.trans (hto y)
  let T : Set W := {t | t ∈ Kᶜ ∧ ∃ k ∈ K, F.Adj k t}
  have hTK : Disjoint T K := Set.disjoint_left.mpr fun _ ht ↦ ht.1
  have hT_sub : T ⊆ A ∩ B := by
    rintro t ⟨htK, k, hkK, hkt⟩
    have hkAB := hK_sub hkK
    have htA : t ∈ A := by
      by_contra htA'
      have htB : t ∈ B := (show t ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ _).elim
        (fun h ↦ (htA' h).elim) id
      exact hsep.2 hkAB ⟨htB, htA'⟩ hkt
    refine ⟨htA, ?_⟩
    by_contra htB'
    have hrt : (F.induce (A \ B)).Reachable ⟨v₀, hv₀⟩ ⟨t, htA, htB'⟩ :=
      hkK.2.trans (Adj.reachable hkt)
    exact htK ⟨⟨htA, htB'⟩, hrt⟩
  have hT_card : T.encard ≤ 3 := (Set.encard_le_encard hT_sub).trans hcard
  have hT_fin : T.Finite := Set.finite_of_encard_le_coe hT_card
  have hK_adj : ∀ k ∈ K, ∀ w, F.Adj k w → w ∈ K ∨ w ∈ T := by
    intro k hk w hkw
    by_cases hwK : w ∈ K
    · exact Or.inl hwK
    · exact Or.inr ⟨hwK, k, hk, hkw⟩
  -- Build `(Kᶜ, F', C')` with a clique on `T`.
  let W' : Set W := Kᶜ
  have hCK : ∀ i : Fin m, C i ∈ W' := fun i hiK ↦ (hK_sub hiK).2 (hCB ⟨i, rfl⟩)
  let C' : Fin m → W' := fun i ↦ ⟨C i, hCK i⟩
  have hC'_inj : Function.Injective C' := fun i j h ↦ hC (congrArg Subtype.val h)
  let F' : SimpleGraph W' :=
    { Adj := fun u v ↦ F.Adj u.1 v.1 ∨ (u.1 ∈ T ∧ v.1 ∈ T ∧ u ≠ v)
      symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
        (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩)⟩
      loopless := ⟨fun u h ↦ h.elim (fun h ↦ F.loopless.irrefl u.1 h)
        (fun ⟨_, _, h3⟩ ↦ h3 rfl)⟩ }
  have hF'_adj : ∀ i : Fin m, F'.Adj (C' i) (C' (finRotate m i)) :=
    fun i ↦ Or.inl (hCadj i)
  -- Recurse on `W' = Kᶜ` (strictly smaller since `v₀ ∉ W'`).
  rcases ih W' ⟨v₀, fun h ↦ h hv₀K⟩ F' hm C' hC'_inj hF'_adj with hcross' | hfd'
  · -- Case A: lift `HasCross F' C'` to `HasCross F C`.
    left
    have hdetour : ∀ {u v : W'}, F'.Adj u v →
        ∃ q : F.Walk u.1 v.1, ∀ w ∈ q.support, w = u.1 ∨ w = v.1 ∨ w ∈ K := by
      intro u v huv
      rcases huv with hreal | ⟨huT, hvT, _⟩
      · refine ⟨.cons hreal .nil, fun w hw ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · obtain ⟨_, ku, hkuK, huku⟩ := huT
        obtain ⟨_, kv, hkvK, hvkv⟩ := hvT
        obtain ⟨r⟩ := hK_conn ⟨ku, hkuK⟩ ⟨kv, hkvK⟩
        let ιK : F.induce K →g F := { toFun := Subtype.val, map_rel' := id }
        let q : F.Walk u.1 v.1 := .cons huku.symm ((r.map ιK).concat hvkv)
        refine ⟨q, fun w hw ↦ ?_⟩
        simp only [q, Walk.support_cons, Walk.support_concat, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | hmid | rfl
        · exact Or.inl rfl
        · rw [Walk.support_map] at hmid
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hmid
          exact Or.inr (Or.inr z.2)
        · exact Or.inr (Or.inl rfl)
    have hlift_detour : ∀ {x y : W'} (p : F'.Walk x y),
        ∃ q : F.Walk x.1 y.1, ∀ w ∈ q.support, w ∈ p.support.map Subtype.val ∨ w ∈ K := by
      intro x y p
      induction p with
      | nil =>
        refine ⟨.nil, fun w hw ↦ Or.inl ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hw
        subst hw; simp
      | @cons u v z huv p' ihp =>
        obtain ⟨q₁, hq₁⟩ := hdetour huv
        obtain ⟨q₂, hq₂⟩ := ihp
        refine ⟨q₁.append q₂, fun w hw ↦ ?_⟩
        rw [Walk.support_append, List.mem_append] at hw
        rcases hw with h1 | h2
        · rcases hq₁ w h1 with rfl | rfl | hwK
          · exact Or.inl (by simp)
          · exact Or.inl (List.mem_map.mpr ⟨v, List.mem_cons_of_mem _ p'.start_mem_support, rfl⟩)
          · exact Or.inr hwK
        · rcases hq₂ w (List.mem_of_mem_tail h2) with h2' | hwK
          · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp h2'
            exact Or.inl (List.mem_map.mpr ⟨a', List.mem_cons_of_mem _ ha', rfl⟩)
          · exact Or.inr hwK
    have hlift_plain : ∀ {x y : W'} (p : F'.Walk x y),
        (∀ u ∈ p.support, ∀ v ∈ p.support, u.1 ∈ T → v.1 ∈ T → u = v) →
        ∃ q : F.Walk x.1 y.1, q.support = p.support.map Subtype.val := by
      intro x y p hsub
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons u v z huv p' ihp =>
        have hreal : F.Adj u.1 v.1 := by
          rcases huv with h | ⟨huT, hvT, hne⟩
          · exact h
          · exact (hne (hsub u (Walk.start_mem_support _) v
              (List.mem_cons_of_mem _ p'.start_mem_support) huT hvT)).elim
        obtain ⟨q', hq'⟩ := ihp fun a ha b hb ↦
          hsub a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
        exact ⟨.cons hreal q', by simp [hq']⟩
    obtain ⟨a, b, c, d, hord, p₁, p₂, hdisj⟩ := hcross'
    let S₁ : Finset W := hT_fin.toFinset.filter (fun t ↦ ∃ u ∈ p₁.support, u.1 = t)
    let S₂ : Finset W := hT_fin.toFinset.filter (fun t ↦ ∃ u ∈ p₂.support, u.1 = t)
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨_, u₁, hu₁, rfl⟩ := Finset.mem_filter.mp ht1
      obtain ⟨_, u₂, hu₂, heq⟩ := Finset.mem_filter.mp ht2
      exact hdisj hu₁ (Subtype.ext heq ▸ hu₂)
    have hT_fcard : hT_fin.toFinset.card ≤ 3 := by
      rw [hT_fin.encard_eq_coe_toFinset_card] at hT_card
      exact Nat.cast_le.mp hT_card
    have hsum_le : S₁.card + S₂.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hS_disj]
      exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans hT_fcard
    have hcard_le1 : ∀ {x y : W'} {p : F'.Walk x y},
        (hT_fin.toFinset.filter (fun t ↦ ∃ u ∈ p.support, u.1 = t)).card ≤ 1 →
        ∀ u ∈ p.support, ∀ v ∈ p.support, u.1 ∈ T → v.1 ∈ T → u = v := by
      intro x y p hle u hu v hv huT hvT
      have huS : u.1 ∈ hT_fin.toFinset.filter (fun t ↦ ∃ w ∈ p.support, w.1 = t) :=
        Finset.mem_filter.mpr ⟨hT_fin.mem_toFinset.mpr huT, u, hu, rfl⟩
      have hvS : v.1 ∈ hT_fin.toFinset.filter (fun t ↦ ∃ w ∈ p.support, w.1 = t) :=
        Finset.mem_filter.mpr ⟨hT_fin.mem_toFinset.mpr hvT, v, hv, rfl⟩
      exact Subtype.ext (Finset.card_le_one.mp hle _ huS _ hvS)
    by_cases hS2 : S₂.card ≤ 1
    · obtain ⟨q₁, hq₁⟩ := hlift_detour p₁
      obtain ⟨q₂, hq₂⟩ := hlift_plain p₂ (hcard_le1 hS2)
      refine ⟨a, b, c, d, hord, q₁, q₂, ?_⟩
      rw [List.disjoint_left]
      intro w hw1 hw2
      rw [hq₂] at hw2
      obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hw2
      rcases hq₁ u₂.1 hw1 with h1 | hu2K
      · obtain ⟨u₁, hu₁, heq⟩ := List.mem_map.mp h1
        exact hdisj hu₁ (Subtype.ext heq ▸ hu₂)
      · exact u₂.2 hu2K
    · have hS1 : S₁.card ≤ 1 := by omega
      obtain ⟨q₁, hq₁⟩ := hlift_plain p₁ (hcard_le1 hS1)
      obtain ⟨q₂, hq₂⟩ := hlift_detour p₂
      refine ⟨a, b, c, d, hord, q₁, q₂, ?_⟩
      rw [List.disjoint_left]
      intro w hw1 hw2
      rw [hq₁] at hw1
      obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hw1
      rcases hq₂ u₁.1 hw2 with h2 | hu1K
      · obtain ⟨u₂, hu₂, heq⟩ := List.mem_map.mp h2
        exact hdisj hu₁ (Subtype.ext heq.symm ▸ hu₂)
      · exact u₁.2 hu1K
  · -- Case B: lift `fd' : FlatDecomp F' C'` to `FlatDecomp F C`.
    obtain ⟨fd'⟩ := hfd'
    right
    by_cases hT_flap : ∃ (t₀ : W') (j₀ : Fin fd'.r), t₀.1 ∈ T ∧ t₀ ∈ fd'.flap j₀
    · -- Subcase B1: some `t₀ ∈ T` lies in `fd'.flap j₀`; absorb `K` into `fd'.flap j₀`.
      obtain ⟨t₀, j₀, ht₀T, ht₀_fl⟩ := hT_flap
      have hT_in_j₀ : ∀ t : W', t.1 ∈ T →
          t ∈ fd'.flap j₀ ∨ ∃ u ∈ fd'.Ω j₀, t = u.1 := by
        intro t htT
        by_cases heq : t = t₀
        · exact Or.inl (heq ▸ ht₀_fl)
        · exact fd'.hflap_adj j₀ t₀ t ht₀_fl (Or.inr ⟨ht₀T, htT, Ne.symm heq⟩)
      let U_new : Set W := {w | ∃ hw : w ∈ W', ⟨w, hw⟩ ∈ fd'.U}
      let eU : fd'.U ≃ U_new :=
        { toFun := fun u ↦ ⟨u.1.1, u.1.2, u.2⟩
          invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let M_new : Q4CMap U_new := fd'.M.relabel eU
      have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦ ⟨hCK i, fd'.hCU i⟩
      let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
        { dart := fd'.fc.dart
          hstep := fd'.fc.hstep
          hvtx := fun i ↦ by
            change eU (fd'.M.vtx (fd'.fc.dart i)) = ⟨C i, hCU_new i⟩
            rw [fd'.fc.hvtx i]; rfl
          hinj := fd'.fc.hinj }
      refine ⟨{
        U := U_new
        hCU := hCU_new
        M := M_new
        fc := fc_new
        hle := fun u v huv ↦ by
          have hM := fd'.hle (eU.symm u) (eU.symm v) (Or.inl huv)
          obtain ⟨hne, d, hd1, hd2⟩ := hM
          refine ⟨fun h ↦ hne (congrArg eU.symm h), d, ?_, ?_⟩
          · change eU (fd'.M.vtx d) = u; rw [hd1, eU.apply_symm_apply]
          · change eU (fd'.M.vtx (fd'.M.α d)) = v; rw [hd2, eU.apply_symm_apply]
        r := fd'.r
        flap := fun j ↦
          if j = j₀ then (Subtype.val '' fd'.flap j₀) ∪ K else Subtype.val '' fd'.flap j
        fdart := fd'.fdart
        Ω := fun j ↦ eU '' fd'.Ω j
        hflap_sub := fun j ↦ by
          split_ifs with hj
          · rintro w (⟨x, hx, rfl⟩ | hwK) hwU
            · exact fd'.hflap_sub j₀ hx hwU.2
            · exact hwU.1 hwK
          · rintro _ ⟨x, hx, rfl⟩ hwU
            exact fd'.hflap_sub j hx hwU.2
        hflap_disj := fun j₁ j₂ hne ↦ by
          dsimp only
          rw [Set.disjoint_left]
          intro w hw1 hw2
          by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀ <;>
            simp only [h1, h2, ↓reduceIte] at hw1 hw2
          · exact hne (h1.trans h2.symm)
          · obtain ⟨x₂, hx₂, rfl⟩ := hw2
            rcases hw1 with ⟨x₁, hx₁, heq⟩ | hxK
            · exact Set.disjoint_left.mp (fd'.hflap_disj (h1 ▸ hne)) hx₁
                (Subtype.ext heq.symm ▸ hx₂)
            · exact x₂.2 hxK
          · obtain ⟨x₁, hx₁, rfl⟩ := hw1
            rcases hw2 with ⟨x₂, hx₂, heq⟩ | hxK
            · exact Set.disjoint_left.mp (fd'.hflap_disj (h2 ▸ hne)) hx₁
                (Subtype.ext heq ▸ hx₂)
            · exact x₁.2 hxK
          · obtain ⟨x₁, hx₁, rfl⟩ := hw1
            obtain ⟨x₂, hx₂, heq⟩ := hw2
            exact Set.disjoint_left.mp (fd'.hflap_disj hne) hx₁ (Subtype.ext heq.symm ▸ hx₂)
        hcov := fun w ↦ by
          by_cases hwK : w ∈ K
          · refine Or.inr ⟨j₀, ?_⟩
            simp only [↓reduceIte]
            exact Or.inr hwK
          · rcases fd'.hcov ⟨w, hwK⟩ with hu | ⟨j, hj⟩
            · exact Or.inl ⟨hwK, hu⟩
            · refine Or.inr ⟨j, ?_⟩
              split_ifs with hjj
              · subst hjj; exact Or.inl ⟨⟨w, hwK⟩, hj, rfl⟩
              · exact ⟨⟨w, hwK⟩, hj, rfl⟩
        hfdart_not_out := fd'.hfdart_not_out
        hfdart_disj := fd'.hfdart_disj
        hΩ_card := fun j ↦ by rw [eU.injective.encard_image]; exact fd'.hΩ_card j
        hΩ_sub := fun j ↦ by
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨d, hsc, hvd⟩ := fd'.hΩ_sub j hu
          exact ⟨d, hsc, by change eU (fd'.M.vtx d) = eU u; rw [hvd]⟩
        hflap_adj := fun j v w hv hvw ↦ by
          split_ifs at hv ⊢ with hj
          · subst hj
            rcases hv with ⟨x, hx, rfl⟩ | hvK
            · by_cases hwK : w ∈ K
              · exact Or.inl (Or.inr hwK)
              · rcases fd'.hflap_adj j x ⟨w, hwK⟩ hx (Or.inl hvw) with hfl | ⟨u, hu, heq⟩
                · exact Or.inl (Or.inl ⟨⟨w, hwK⟩, hfl, rfl⟩)
                · exact Or.inr ⟨eU u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
            · rcases hK_adj v hvK w hvw with hwK | hwT
              · exact Or.inl (Or.inr hwK)
              · have hwW : w ∈ W' := Set.disjoint_left.mp hTK hwT
                rcases hT_in_j₀ ⟨w, hwW⟩ hwT with hfl | ⟨u, hu, heq⟩
                · exact Or.inl (Or.inl ⟨⟨w, hwW⟩, hfl, rfl⟩)
                · exact Or.inr ⟨eU u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
          · obtain ⟨x, hx, rfl⟩ := hv
            have hwW : w ∈ W' := by
              intro hwK
              rcases hK_adj w hwK x.1 hvw.symm with hxK | hxT
              · exact x.2 hxK
              · rcases hT_in_j₀ x hxT with hx0 | ⟨u, _, heq⟩
                · exact Set.disjoint_left.mp (fd'.hflap_disj hj) hx hx0
                · exact fd'.hflap_sub j hx (heq ▸ u.2)
            rcases fd'.hflap_adj j x ⟨w, hwW⟩ hx (Or.inl hvw) with hfl | ⟨u, hu, heq⟩
            · exact Or.inl ⟨⟨w, hwW⟩, hfl, rfl⟩
            · exact Or.inr ⟨eU u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
      }⟩
    · -- Subcase B2: every vertex of `T` lies in `fd'.U`.
      have hT_in_U : ∀ u : W', u.1 ∈ T → u ∈ fd'.U := fun u huT ↦
        (fd'.hcov u).elim id fun ⟨j, hj⟩ ↦ (hT_flap ⟨u, j, huT, hj⟩).elim
      let T_U : Set fd'.U := {u | u.1.1 ∈ T}
      have hTU_card : T_U.encard ≤ 3 := by
        have hinj : Function.Injective (fun u : fd'.U ↦ u.1.1) :=
          fun _ _ h ↦ Subtype.ext (Subtype.ext h)
        rw [← hinj.encard_image T_U]
        have hsub : (fun u : fd'.U ↦ u.1.1) '' T_U ⊆ T := by
          rintro _ ⟨u, hu, rfl⟩; exact hu
        exact (Set.encard_le_encard hsub).trans hT_card
      have hTU_fin : T_U.Finite := Set.finite_of_encard_le_coe hTU_card
      have hTU_fcard : hTU_fin.toFinset.card ≤ 3 := by
        rw [hTU_fin.encard_eq_coe_toFinset_card] at hTU_card
        exact Nat.cast_le.mp hTU_card
      by_cases hcard2 : hTU_fin.toFinset.card ≤ 2
      · -- Subcase B2a (`|T| ≤ 2`): double an edge covering `T_U` to create a fresh digon face.
        have hex_dart : ∃ a : Fin fd'.M.n, fd'.M.α a ≠ a ∧
            ∀ u ∈ T_U, u = fd'.M.vtx a ∨ u = fd'.M.vtx (fd'.M.α a) := by
          have hcard_cases : hTU_fin.toFinset.card = 0 ∨ hTU_fin.toFinset.card = 1 ∨
              hTU_fin.toFinset.card = 2 := by omega
          rcases hcard_cases with h0 | h1 | h2
          · let a : Fin fd'.M.n := fd'.M.ρ (fd'.fc.dart ⟨0, by omega⟩)
            have ha_step := fd'.fc.hstep ⟨0, by omega⟩
            rw [Q4CMap.facePerm_def, Perm.mul_apply] at ha_step
            have ha_ne : fd'.M.α a ≠ a := by
              intro h
              have hv := congrArg fd'.M.vtx h
              rw [ha_step, fd'.fc.hvtx, fd'.M.vtx_rot, fd'.fc.hvtx] at hv
              have hrot : finRotate m ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
                hC'_inj (congrArg Subtype.val hv)
              have hval : (finRotate m ⟨0, by omega⟩).1 = 0 := congrArg Fin.val hrot
              rw [Q4CMap.finRotate_val_eq] at hval
              change (0 + 1) % m = 0 at hval
              rw [Nat.mod_eq_of_lt (by omega)] at hval
              omega
            refine ⟨a, ha_ne, fun u hu ↦ ?_⟩
            have hmem : u ∈ hTU_fin.toFinset := hTU_fin.mem_toFinset.mpr hu
            rw [Finset.card_eq_zero.mp h0] at hmem
            exact (Finset.notMem_empty u hmem).elim
          · obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp h1
            have hu₁_ne : ∃ u₂ : fd'.U, u₂ ≠ u₁ := by
              by_cases h01 : (⟨C' ⟨0, by omega⟩, fd'.hCU _⟩ : fd'.U) = u₁
              · refine ⟨⟨C' ⟨1, by omega⟩, fd'.hCU _⟩, fun h ↦ ?_⟩
                have h10 := hC'_inj (congrArg Subtype.val (h.trans h01.symm))
                have hval : (1 : ℕ) = 0 := congrArg Fin.val h10
                omega
              · exact ⟨⟨C' ⟨0, by omega⟩, fd'.hCU _⟩, h01⟩
            obtain ⟨u₂, hu₂_ne⟩ := hu₁_ne
            obtain ⟨p⟩ := fd'.M.connected_toSimpleGraph u₁ u₂
            cases p with
            | nil => exact (hu₂_ne rfl).elim
            | @cons _ w _ huw _ =>
              obtain ⟨hne, a, ha1, ha2⟩ := huw
              have ha_ne : fd'.M.α a ≠ a := fun h ↦ hne (ha1.symm.trans (by rw [← ha2, h]))
              refine ⟨a, ha_ne, fun u hu ↦ ?_⟩
              have hmem : u ∈ hTU_fin.toFinset := hTU_fin.mem_toFinset.mpr hu
              rw [hu₁_eq, Finset.mem_singleton] at hmem
              exact Or.inl (hmem.trans ha1.symm)
          · obtain ⟨u₁, u₂, hu12, hpair⟩ := Finset.card_eq_two.mp h2
            have hu₁T : u₁.1.1 ∈ T := hTU_fin.mem_toFinset.mp (hpair ▸ Finset.mem_insert_self _ _)
            have hu₂T : u₂.1.1 ∈ T := hTU_fin.mem_toFinset.mp
              (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hadjF' : F'.Adj u₁.1 u₂.1 :=
              Or.inr ⟨hu₁T, hu₂T, fun h ↦ hu12 (Subtype.ext h)⟩
            obtain ⟨hne, a, ha1, ha2⟩ := fd'.hle u₁ u₂ hadjF'
            have ha_ne : fd'.M.α a ≠ a := fun h ↦ hne (ha1.symm.trans (by rw [← ha2, h]))
            refine ⟨a, ha_ne, fun u hu ↦ ?_⟩
            have hmem : u ∈ hTU_fin.toFinset := hTU_fin.mem_toFinset.mpr hu
            rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact Or.inl ha1.symm
            · exact Or.inr ha2.symm
        obtain ⟨a, ha_ne, hT_cov⟩ := hex_dart
        obtain ⟨M₁, ι, p, _, tr, _, _, _, _, hvι, hvp, _, _, _, _, _, _, _,
          hfp_p, hfp_αa, _, hvtr, hftr, htr_ne, hsg₁⟩ := fd'.M.exists_doubleEdge a ha_ne
        have htr_pow : ∀ (k : ℕ) (d : Fin fd'.M.n),
            (M₁.facePerm ^ k) (tr d) = tr ((fd'.M.facePerm ^ k) d) := by
          intro k
          induction k with
          | zero => intro d; rfl
          | succ k ihk =>
            intro d
            rw [pow_succ', Perm.mul_apply, ihk d, hftr, pow_succ', Perm.mul_apply]
        have htr_sc : ∀ d₁ d₂ : Fin fd'.M.n,
            M₁.facePerm.SameCycle (tr d₁) (tr d₂) ↔ fd'.M.facePerm.SameCycle d₁ d₂ := by
          intro d₁ d₂
          constructor
          · intro hsc
            obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
            rw [htr_pow] at hk
            exact ⟨(k : ℤ), by simpa [zpow_natCast] using tr.injective hk⟩
          · intro hsc
            obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
            exact ⟨(k : ℤ), by simpa [zpow_natCast, htr_pow] using congrArg tr hk⟩
        have hp_orb : ∀ k : ℕ, (M₁.facePerm ^ k) p = p ∨ (M₁.facePerm ^ k) p = ι (fd'.M.α a) := by
          intro k
          induction k with
          | zero => exact Or.inl rfl
          | succ k ihk =>
            rw [pow_succ', Perm.mul_apply]
            rcases ihk with h | h
            · rw [h, hfp_p]; exact Or.inr rfl
            · rw [h, hfp_αa]; exact Or.inl rfl
        have hp_not_tr : ∀ d : Fin fd'.M.n, ¬ M₁.facePerm.SameCycle p (tr d) := by
          intro d hsc
          obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
          rcases hp_orb k with h | h
          · exact (htr_ne d).1 (hk.symm.trans h)
          · exact (htr_ne d).2 (hk.symm.trans h)
        let U_new : Set W := {w | ∃ hw : w ∈ W', ⟨w, hw⟩ ∈ fd'.U}
        let eU : fd'.U ≃ U_new :=
          { toFun := fun u ↦ ⟨u.1.1, u.1.2, u.2⟩
            invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let M_new : Q4CMap U_new := M₁.relabel eU
        have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦ ⟨hCK i, fd'.hCU i⟩
        let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
          { dart := fun i ↦ tr (fd'.fc.dart i)
            hstep := fun i ↦ by change M₁.facePerm _ = _; rw [hftr, fd'.fc.hstep i]
            hvtx := fun i ↦ by
              change eU (M₁.vtx (tr (fd'.fc.dart i))) = ⟨C i, hCU_new i⟩
              rw [hvtr, fd'.fc.hvtx i]; rfl
            hinj := fun i j h ↦ fd'.fc.hinj (tr.injective h) }
        refine ⟨{
          U := U_new
          hCU := hCU_new
          M := M_new
          fc := fc_new
          hle := fun u v huv ↦ by
            have hM : M₁.toSimpleGraph.Adj (eU.symm u) (eU.symm v) := by
              rw [hsg₁]; exact fd'.hle _ _ (Or.inl huv)
            obtain ⟨hne, d, hd1, hd2⟩ := hM
            refine ⟨fun h ↦ hne (congrArg eU.symm h), d, ?_, ?_⟩
            · change eU (M₁.vtx d) = u; rw [hd1, eU.apply_symm_apply]
            · change eU (M₁.vtx (M₁.α d)) = v; rw [hd2, eU.apply_symm_apply]
          r := fd'.r + 1
          flap := fun k ↦ if h : k.1 < fd'.r then Subtype.val '' fd'.flap ⟨k.1, h⟩ else K
          fdart := fun k ↦ if h : k.1 < fd'.r then tr (fd'.fdart ⟨k.1, h⟩) else p
          Ω := fun k ↦ if h : k.1 < fd'.r then eU '' fd'.Ω ⟨k.1, h⟩ else eU '' T_U
          hflap_sub := fun k ↦ by
            by_cases hk : k.1 < fd'.r
            · simp only [hk, ↓reduceDIte]
              rintro _ ⟨x, hx, rfl⟩ hwU
              exact fd'.hflap_sub _ hx hwU.2
            · simp only [hk, ↓reduceDIte]
              intro w hwK hwU
              exact hwU.1 hwK
          hflap_disj := fun k₁ k₂ hne ↦ by
            dsimp only
            rw [Set.disjoint_left]
            intro w hw1 hw2
            by_cases h1 : k₁.1 < fd'.r <;> by_cases h2 : k₂.1 < fd'.r <;>
              simp only [h1, h2, ↓reduceDIte] at hw1 hw2
            · obtain ⟨x₁, hx₁, rfl⟩ := hw1
              obtain ⟨x₂, hx₂, heq⟩ := hw2
              have hjj : (⟨k₁.1, h1⟩ : Fin fd'.r) ≠ ⟨k₂.1, h2⟩ := fun h ↦ by
                have hk : k₁.1 = k₂.1 := congrArg (Fin.val : Fin fd'.r → ℕ) h
                exact hne (Fin.ext hk)
              exact Set.disjoint_left.mp (fd'.hflap_disj hjj) hx₁ (Subtype.ext heq.symm ▸ hx₂)
            · obtain ⟨x₁, _, rfl⟩ := hw1
              exact x₁.2 hw2
            · obtain ⟨x₂, _, rfl⟩ := hw2
              exact x₂.2 hw1
            · exact hne (Fin.ext (by omega))
          hcov := fun w ↦ by
            by_cases hwK : w ∈ K
            · refine Or.inr ⟨⟨fd'.r, by omega⟩, ?_⟩
              simp only [lt_irrefl, ↓reduceDIte]
              exact hwK
            · rcases fd'.hcov ⟨w, hwK⟩ with hu | ⟨j, hj⟩
              · exact Or.inl ⟨hwK, hu⟩
              · refine Or.inr ⟨⟨j.1, by omega⟩, ?_⟩
                simp only [j.2, ↓reduceDIte]
                exact ⟨⟨w, hwK⟩, hj, rfl⟩
          hfdart_not_out := fun k _ ↦ by
            by_cases hk : k.1 < fd'.r <;> simp only [hk, ↓reduceDIte]
            · change ¬ M₁.facePerm.SameCycle (tr _) (tr _)
              rw [htr_sc]
              exact fd'.hfdart_not_out ⟨k.1, hk⟩ (by omega)
            · intro hsc
              exact hp_not_tr (fd'.fc.dart ⟨0, by omega⟩) hsc.symm
          hfdart_disj := fun k₁ k₂ hne ↦ by
            dsimp only
            by_cases h1 : k₁.1 < fd'.r <;> by_cases h2 : k₂.1 < fd'.r <;>
              simp only [h1, h2, ↓reduceDIte]
            · change ¬ M₁.facePerm.SameCycle (tr _) (tr _)
              rw [htr_sc]
              have hjj : (⟨k₁.1, h1⟩ : Fin fd'.r) ≠ ⟨k₂.1, h2⟩ := fun h ↦ by
                have hk : k₁.1 = k₂.1 := congrArg (Fin.val : Fin fd'.r → ℕ) h
                exact hne (Fin.ext hk)
              exact fd'.hfdart_disj hjj
            · intro hsc
              exact hp_not_tr _ hsc.symm
            · exact hp_not_tr _
            · exact (hne (Fin.ext (by omega))).elim
          hΩ_card := fun k ↦ by
            by_cases hk : k.1 < fd'.r <;> simp only [hk, ↓reduceDIte]
            · rw [eU.injective.encard_image]; exact fd'.hΩ_card _
            · rw [eU.injective.encard_image]; exact hTU_card
          hΩ_sub := fun k ↦ by
            by_cases hk : k.1 < fd'.r <;> simp only [hk, ↓reduceDIte]
            · rintro _ ⟨u, hu, rfl⟩
              obtain ⟨d, hsc, hvd⟩ := fd'.hΩ_sub _ hu
              refine ⟨tr d, (htr_sc _ _).mpr hsc, ?_⟩
              change eU (M₁.vtx (tr d)) = eU u
              rw [hvtr, hvd]
            · rintro _ ⟨u, hu, rfl⟩
              rcases hT_cov u hu with rfl | rfl
              · exact ⟨p, Perm.SameCycle.rfl, by change eU (M₁.vtx p) = _; rw [hvp]⟩
              · refine ⟨ι (fd'.M.α a), ⟨(1 : ℤ), by
                  change (M₁.facePerm ^ (1 : ℤ)) p = _; simpa using hfp_p⟩, ?_⟩
                change eU (M₁.vtx (ι (fd'.M.α a))) = _; rw [hvι]
          hflap_adj := fun k v w hv hvw ↦ by
            by_cases hk : k.1 < fd'.r <;> simp only [hk, ↓reduceDIte] at hv ⊢
            · obtain ⟨x, hx, rfl⟩ := hv
              have hwW : w ∈ W' := by
                intro hwK
                rcases hK_adj w hwK x.1 hvw.symm with hxK | hxT
                · exact x.2 hxK
                · exact fd'.hflap_sub _ hx (hT_in_U x hxT)
              rcases fd'.hflap_adj _ x ⟨w, hwW⟩ hx (Or.inl hvw) with hfl | ⟨u, hu, heq⟩
              · exact Or.inl ⟨⟨w, hwW⟩, hfl, rfl⟩
              · exact Or.inr ⟨eU u, ⟨u, hu, rfl⟩, congrArg Subtype.val heq⟩
            · rcases hK_adj v hv w hvw with hwK | hwT
              · exact Or.inl hwK
              · have hwW : w ∈ W' := Set.disjoint_left.mp hTK hwT
                have hwU : ⟨w, hwW⟩ ∈ fd'.U := hT_in_U ⟨w, hwW⟩ hwT
                exact Or.inr ⟨eU ⟨⟨w, hwW⟩, hwU⟩, ⟨⟨⟨w, hwW⟩, hwU⟩, hwT, rfl⟩, rfl⟩
        }⟩
      · -- Subcase B2b (`|T| = 3`): cut `fd'.M` along the 3-cycle on `T_U` via `exists_cutCycle`.
        have hcard3 : hTU_fin.toFinset.card = 3 := by omega
        let eT : Fin 3 ≃ hTU_fin.toFinset :=
          (Fintype.equivFinOfCardEq (by simp [hcard3])).symm
        let t : Fin 3 → fd'.U := fun i ↦ (eT i).1
        have ht_inj : Function.Injective t := fun i j h ↦ eT.injective (Subtype.ext h)
        have ht_range : Set.range t = T_U := by
          ext u
          constructor
          · rintro ⟨i, rfl⟩; exact hTU_fin.mem_toFinset.mp (eT i).2
          · intro hu
            exact ⟨eT.symm ⟨u, hTU_fin.mem_toFinset.mpr hu⟩,
              congrArg Subtype.val (eT.apply_symm_apply _)⟩
        have ht_adj : ∀ i : Fin 3, fd'.M.toSimpleGraph.Adj (t i) (t (finRotate 3 i)) := by
          intro i
          have hne : i ≠ finRotate 3 i := by fin_cases i <;> decide
          have ht1 : (t i).1.1 ∈ T := hTU_fin.mem_toFinset.mp (eT i).2
          have ht2 : (t (finRotate 3 i)).1.1 ∈ T := hTU_fin.mem_toFinset.mp (eT (finRotate 3 i)).2
          exact fd'.hle _ _ (Or.inr ⟨ht1, ht2, fun h ↦ hne (ht_inj (Subtype.ext h))⟩)
        have ha_ex : ∀ i : Fin 3, ∃ d : Fin fd'.M.n,
            fd'.M.vtx d = t i ∧ fd'.M.vtx (fd'.M.α d) = t (finRotate 3 i) := by
          intro i
          obtain ⟨_, d, h1, h2⟩ := ht_adj i
          exact ⟨d, h1, h2⟩
        let a : Fin 3 → Fin fd'.M.n := fun i ↦ Classical.choose (ha_ex i)
        have hvtx_a : ∀ i, fd'.M.vtx (a i) = t i := fun i ↦ (Classical.choose_spec (ha_ex i)).1
        have hvtx_αa : ∀ i, fd'.M.vtx (fd'.M.α (a i)) = t (finRotate 3 i) :=
          fun i ↦ (Classical.choose_spec (ha_ex i)).2
        let b : Fin 3 → Fin fd'.M.n := fun i ↦ fd'.M.α (a ((finRotate 3)⁻¹ i))
        have hα_ab : ∀ i, fd'.M.α (a i) = b (finRotate 3 i) := fun i ↦ by
          dsimp only [b]
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        have hvtx_b : ∀ i, fd'.M.vtx (b i) = t i := fun i ↦ by
          dsimp only [b]
          rw [hvtx_αa, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        obtain ⟨V_L, V_R, hCL, hCR, M_L, M_R, fc_L, fc_R, toLR, hLR_un, hLR_in,
          _, _, hadj_cov, htoLR_inj, htoLR_L, htoLR_R, _, _, _, _⟩ :=
          fd'.M.exists_cutCycle (by omega) ht_inj a b hα_ab hvtx_a hvtx_b
        have hadj_split : ∀ u v : fd'.U, fd'.M.toSimpleGraph.Adj u v →
            (u ∈ V_L ∧ v ∈ V_L) ∨ (u ∈ V_R ∧ v ∈ V_R) := by
          intro u v huv
          rcases hadj_cov u v huv with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
        have hadj_tri : ∀ {S : Set fd'.U} {M_S : Q4CMap S} {C_S : Fin 3 → S},
            M_S.FaceCycle C_S → Function.Injective C_S →
            ∀ u v : S, u ≠ v → u ∈ Set.range C_S → v ∈ Set.range C_S →
              M_S.toSimpleGraph.Adj u v := by
          intro S M_S C_S fc_S hCS_inj u v huv ⟨i, hi⟩ ⟨j, hj⟩
          subst hi; subst hj
          have hij : i ≠ j := fun h ↦ huv (congrArg C_S h)
          have h3 : ∀ a b : Fin 3, a ≠ b → b = finRotate 3 a ∨ a = finRotate 3 b := by decide
          rcases h3 i j hij with rfl | rfl
          · exact fc_S.adj_finRotate (by omega) hCS_inj i
          · exact (fc_S.adj_finRotate (by omega) hCS_inj j).symm
        cases hfc0 : toLR (fd'.fc.dart ⟨0, by omega⟩) with
        | inl d0L =>
          have hadj_L : ∀ u v : V_L, fd'.M.toSimpleGraph.Adj u.1 v.1 →
              M_L.toSimpleGraph.Adj u v := by
            intro u v huv
            rcases hadj_cov u.1 v.1 huv with ⟨_, _, hL⟩ | ⟨huR, hvR, _⟩
            · exact hL
            · have huT : u.1 ∈ Set.range t := hLR_in ▸ ⟨u.2, huR⟩
              have hvT : v.1 ∈ Set.range t := hLR_in ▸ ⟨v.2, hvR⟩
              obtain ⟨i, hi⟩ := huT
              obtain ⟨j, hj⟩ := hvT
              have hCL_inj : Function.Injective (fun x : Fin 3 ↦ (⟨t x, hCL x⟩ : V_L)) :=
                fun x y h ↦ ht_inj (congrArg (Subtype.val : V_L → fd'.U) h)
              exact hadj_tri fc_L hCL_inj
                u v (fun h ↦ fd'.M.toSimpleGraph.ne_of_adj huv (congrArg Subtype.val h))
                ⟨i, Subtype.ext hi⟩ ⟨j, Subtype.ext hj⟩
          exact liftFlatDecomp_of_cutSide hm hTK hK_adj hCK (fun _ _ h ↦ Or.inl h) fd' hT_in_U
            ht_range hCL M_L (fc_L.dart 0)
            (fun i ↦ ⟨fc_L.dart i, fc_L.sameCycle_dart 0 i, fc_L.hvtx i⟩)
            hLR_un hLR_in hadj_L hadj_split
            (fun d ↦ match toLR d with | Sum.inl dL => some dL | Sum.inr _ => none)
            (fun d₁ d₂ dS h1 h2 ↦ by
              cases hd1 : toLR d₁ with
              | inr _ => simp only [hd1, reduceCtorEq] at h1
              | inl x1 =>
                cases hd2 : toLR d₂ with
                | inr _ => simp only [hd2, reduceCtorEq] at h2
                | inl x2 =>
                  simp only [hd1, Option.some.injEq] at h1
                  simp only [hd2, Option.some.injEq] at h2
                  exact htoLR_inj (hd1.trans (by rw [h1, ← h2, hd2])))
            (fun d dS hd ↦ by
              cases hlr : toLR d with
              | inl dL =>
                simp only [hlr, Option.some.injEq] at hd
                subst hd
                obtain ⟨h1, h2, h3⟩ := htoLR_L d dL hlr
                exact ⟨h1, h2, by simp only [h3]⟩
              | inr dR => simp only [hlr, reduceCtorEq] at hd)
            (fun d hd ↦ by
              cases hlr : toLR d with
              | inl dL => simp only [hlr, reduceCtorEq] at hd
              | inr dR =>
                obtain ⟨h1, _, h3⟩ := htoLR_R d dR hlr
                exact ⟨h1 ▸ (M_R.vtx dR).2, by simp only [h3]⟩)
            ⟨d0L, by simp only [hfc0]⟩
        | inr d0R =>
          have hadj_R : ∀ u v : V_R, fd'.M.toSimpleGraph.Adj u.1 v.1 →
              M_R.toSimpleGraph.Adj u v := by
            intro u v huv
            rcases hadj_cov u.1 v.1 huv with ⟨huL, hvL, _⟩ | ⟨_, _, hR⟩
            · have huT : u.1 ∈ Set.range t := hLR_in ▸ ⟨huL, u.2⟩
              have hvT : v.1 ∈ Set.range t := hLR_in ▸ ⟨hvL, v.2⟩
              obtain ⟨i, hi⟩ := huT
              obtain ⟨j, hj⟩ := hvT
              have hCR_inj : Function.Injective (fun x : Fin 3 ↦ (⟨t x.rev, hCR x.rev⟩ : V_R)) :=
                fun x y h ↦ Fin.rev_injective (ht_inj (congrArg (Subtype.val : V_R → fd'.U) h))
              exact hadj_tri fc_R hCR_inj
                u v (fun h ↦ fd'.M.toSimpleGraph.ne_of_adj huv (congrArg Subtype.val h))
                ⟨i.rev, Subtype.ext (by simp only [Fin.rev_rev]; exact hi)⟩
                ⟨j.rev, Subtype.ext (by simp only [Fin.rev_rev]; exact hj)⟩
            · exact hR
          have hRL_un : V_R ∪ V_L = Set.univ := by rw [Set.union_comm]; exact hLR_un
          have hRL_in : V_R ∩ V_L = Set.range t := by rw [Set.inter_comm]; exact hLR_in
          exact liftFlatDecomp_of_cutSide hm hTK hK_adj hCK (fun _ _ h ↦ Or.inl h) fd' hT_in_U
            ht_range hCR M_R (fc_R.dart 0)
            (fun i ↦ ⟨fc_R.dart i.rev, fc_R.sameCycle_dart 0 i.rev, by
              have hv := fc_R.hvtx i.rev
              simp only [Fin.rev_rev] at hv
              exact hv⟩)
            hRL_un hRL_in hadj_R (fun u v huv ↦ (hadj_split u v huv).symm)
            (fun d ↦ match toLR d with | Sum.inr dR => some dR | Sum.inl _ => none)
            (fun d₁ d₂ dS h1 h2 ↦ by
              cases hd1 : toLR d₁ with
              | inl _ => simp only [hd1, reduceCtorEq] at h1
              | inr x1 =>
                cases hd2 : toLR d₂ with
                | inl _ => simp only [hd2, reduceCtorEq] at h2
                | inr x2 =>
                  simp only [hd1, Option.some.injEq] at h1
                  simp only [hd2, Option.some.injEq] at h2
                  exact htoLR_inj (hd1.trans (by rw [h1, ← h2, hd2])))
            (fun d dS hd ↦ by
              cases hlr : toLR d with
              | inr dR =>
                simp only [hlr, Option.some.injEq] at hd
                subst hd
                obtain ⟨h1, h2, h3⟩ := htoLR_R d dR hlr
                exact ⟨h1, h2, by simp only [h3]⟩
              | inl dL => simp only [hlr, reduceCtorEq] at hd)
            (fun d hd ↦ by
              cases hlr : toLR d with
              | inr dR => simp only [hlr, reduceCtorEq] at hd
              | inl dL =>
                obtain ⟨h1, _, h3⟩ := htoLR_L d dL hlr
                exact ⟨h1 ▸ (M_L.vtx dL).2, by simp only [h3]⟩)
            ⟨d0R, by simp only [hfc0]⟩

end SimpleGraph
