module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeSubdirect

/-!
# Burger--Mozes Local-to-Global Theorem for `AltTreeGroup`

This file completes the inductive step (`r → r + 1`) and proves the Burger--Mozes
local-to-global theorem `eq_top_of_alt_local_nondiscrete` (Proposition 3.3.1 of
Burger--Mozes, *Publ. Math. IHÉS* 92, 2000).
-/

@[expose] public section

open scoped Topology commutatorElement

namespace Group.BurgerMozes

namespace AltTreeGroup

section LocalToGlobalStep

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Inductive step (`r → r + 1`, `r ≥ 1`) of the Burger--Mozes local-to-global induction. -/
lemma spherePhi_step_surj (hX : 3 ≤ Fintype.card X) {H : Subgroup (AltTreeGroup X)}
    (hconj : ∀ v : FreeGroup X, ∀ g ∈ H, conjLeftTrans v g ∈ H)
    (hloc : ∀ σ : alternatingGroup (X × Bool), ∃ g ∈ H ⊓ ballStab X 0, locPerm g 1 = σ.1)
    {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ k, (hk : 1 ≤ k) → k ≤ r → Function.Surjective (spherePhi H hk)) :
    Function.Surjective (spherePhi H (by omega : 1 ≤ r + 1)) := by
  have h6 : 6 ≤ Fintype.card (X × Bool) := card_prod_bool_ge hX
  have hr1 : 1 ≤ r + 1 := by omega
  have _ : ∀ u : sphere X (r + 1),
      IsSimpleGroup (altPointStab (parentColor u.1 (ne_one_of_mem_sphere hr1 u.2))) :=
    fun u ↦ isSimpleGroup_altPointStab h6 _
  -- Core claim: for every `w₀ ∈ sphere X (r + 1)` and `τ ∈ altPointStab (parentColor w₀)`,
  -- there exists `g ∈ H ⊓ ballStab X (r + 1)` with `locPerm g w₀ = τ` and `locPerm g w₁ = 1`
  -- for every `w₁ ∈ sphere X (r + 1)` with `firstStep w₁ = firstStep w₀` and `w₁ ≠ w₀`.
  have hbranch_surj : ∀ w₀ : sphere X (r + 1),
      ∀ τ : altPointStab (parentColor w₀.1 (ne_one_of_mem_sphere hr1 w₀.2)),
        ∃ g : ↥(H ⊓ ballStab X (r + 1)),
          spherePhi H hr1 g w₀ = τ ∧
          ∀ w₁ : sphere X (r + 1), w₁ ≠ w₀ →
            firstStep w₁.1 (ne_one_of_mem_sphere hr1 w₁.2) =
              firstStep w₀.1 (ne_one_of_mem_sphere hr1 w₀.2) →
            locPerm g.1 w₁.1 = 1 := by
    intro w₀
    have hw₀_ne := ne_one_of_mem_sphere hr1 w₀.2
    let v₀ : FreeGroup X := firstStep w₀.1 hw₀_ne
    have hv₀_norm : FreeGroup.norm v₀ = 1 := by
      rw [← wordDist_one_left, wordDist_eq_one_iff_adj]
      exact adj_one_firstStep hw₀_ne
    have hv₀_odd : freeGroupParity X v₀ ≠ 1 := by
      rw [freeGroupParity_ne_one_iff_odd_norm, hv₀_norm]; exact odd_one
    have hdw₀ : wordDist v₀ w₀.1 = r := by
      have h1 : wordDist v₀ w₀.1 + 1 = FreeGroup.norm w₀.1 := wordDist_firstStep_add_one hw₀_ne
      have hwn : FreeGroup.norm w₀.1 = r + 1 := mem_sphere_iff.mp w₀.2
      omega
    let w₀' : FreeGroup X := v₀⁻¹ * w₀.1
    have hw₀'_norm : FreeGroup.norm w₀' = r := by
      have h2 : FreeGroup.norm w₀' = wordDist v₀ w₀.1 := by
        rw [← wordDist_one_left, ← wordDist_mul_left v₀, mul_one, mul_inv_cancel_left]
      omega
    have hw₀'_sp : w₀' ∈ sphere X r := mem_sphere_iff.mpr hw₀'_norm
    have hw₀'_ne := ne_one_of_mem_sphere hr hw₀'_sp
    -- `H_v := conjLeftTrans v₀ (H ⊓ ballStab X r)`, `M := (H ⊓ ballStab X r) ⊓ H_v`.
    let H_r : Subgroup (AltTreeGroup X) := H ⊓ ballStab X r
    let H_v : Subgroup (AltTreeGroup X) := H_r.map (conjLeftTrans v₀).toMonoidHom
    let M : Subgroup (AltTreeGroup X) := H_r ⊓ H_v
    have hH_v_mem : ∀ g, g ∈ H_v ↔ g ∈ H ∧ ∀ z, wordDist v₀ z ≤ r → g z = z := by
      intro g
      constructor
      · rintro ⟨g', hg', rfl⟩
        refine ⟨hconj v₀ g' hg'.1, fun z hz ↦ ?_⟩
        have hvz : v₀⁻¹ * z ∈ ball X r := by
          rw [mem_ball_iff, ← wordDist_one_left, ← wordDist_mul_left v₀, mul_one,
            mul_inv_cancel_left]
          exact hz
        change v₀ * g' (v₀⁻¹ * z) = z
        rw [mem_ballStab_iff.mp hg'.2 _ hvz, mul_inv_cancel_left]
      · rintro ⟨hgH, hfix⟩
        refine ⟨conjLeftTrans v₀⁻¹ g, ⟨hconj v₀⁻¹ g hgH, mem_ballStab_iff.mpr fun x hx ↦ ?_⟩, ?_⟩
        · have hvx : wordDist v₀ (v₀ * x) ≤ r := by
            rw [wordDist_mul_left_self]
            exact mem_ball_iff.mp hx
          change v₀⁻¹ * g (v₀⁻¹⁻¹ * x) = x
          rw [inv_inv, hfix (v₀ * x) hvx, inv_mul_cancel_left]
        · ext u; change v₀ * (v₀⁻¹ * g (v₀⁻¹⁻¹ * (v₀⁻¹ * u))) = g u; simp
    -- `G_v₀ := {g ∈ H_v | ∀ y ∈ sphere X r, y ≠ w₀' → locPerm g (v₀ * y) = 1}`.
    let G_v₀ : Subgroup (AltTreeGroup X) :=
      { carrier := {g | g ∈ H_v ∧ ∀ y ∈ sphere X r, y ≠ w₀' → locPerm g (v₀ * y) = 1}
        one_mem' := ⟨H_v.one_mem, fun _ _ _ ↦ locPerm_one _⟩
        mul_mem' := fun {a b} ha hb ↦ by
          refine ⟨H_v.mul_mem ha.1 hb.1, fun y hy hne ↦ ?_⟩
          have hby : b (v₀ * y) = v₀ * y := ((hH_v_mem b).mp hb.1).2 (v₀ * y) (by
            rw [wordDist_mul_left_self]
            exact (mem_sphere_iff.mp hy).le)
          rw [locPerm_mul, hby, ha.2 y hy hne, hb.2 y hy hne, mul_one]
        inv_mem' := fun {a} ha ↦ by
          refine ⟨H_v.inv_mem ha.1, fun y hy hne ↦ ?_⟩
          have hay : a⁻¹ (v₀ * y) = v₀ * y := ((hH_v_mem a⁻¹).mp (H_v.inv_mem ha.1)).2 (v₀ * y) (by
            rw [wordDist_mul_left_self]
            exact (mem_sphere_iff.mp hy).le)
          rw [locPerm_inv, hay, ha.2 y hy hne, inv_one] }
    have hG_v₀_le_M : G_v₀ ≤ M := by
      intro g hg
      refine ⟨⟨((hH_v_mem g).mp hg.1).1, mem_ballStab_iff.mpr fun u hu ↦ ?_⟩, hg.1⟩
      by_cases hdv : wordDist v₀ u ≤ r
      · exact ((hH_v_mem g).mp hg.1).2 u hdv
      · have hun : FreeGroup.norm u ≤ r := mem_ball_iff.mp hu
        have htri : wordDist v₀ u ≤ wordDist v₀ 1 + wordDist 1 u := wordDist_triangle v₀ 1 u
        rw [wordDist_one_right, wordDist_one_left, hv₀_norm] at htri
        have hdu : wordDist v₀ u = r + 1 := by omega
        have hun_eq : FreeGroup.norm u = r := by omega
        have hune : u ≠ 1 := by intro h; subst h; rw [FreeGroup.norm_one] at hun_eq; omega
        let p := parent u
        have hpn : FreeGroup.norm p = r - 1 := by
          have := norm_parent_add_one hune; dsimp only [p]; omega
        have hdp_le : wordDist v₀ p ≤ r := by
          have h1 := wordDist_triangle v₀ 1 p
          rw [wordDist_one_right, wordDist_one_left, hv₀_norm] at h1
          omega
        have hdp_ge : r ≤ wordDist v₀ p := by
          have h1 := wordDist_triangle v₀ p u
          have h2 : wordDist p u = 1 := wordDist_eq_one_iff_adj.mpr (adj_parent hune).symm
          omega
        have hdp : wordDist v₀ p = r := by omega
        let y : FreeGroup X := v₀⁻¹ * p
        have hyn : FreeGroup.norm y = r := by
          rw [← wordDist_one_left, ← wordDist_mul_left v₀, mul_one, mul_inv_cancel_left]
          exact hdp
        have hy_ne : y ≠ w₀' := by
          intro h
          have h1 : v₀ * y = v₀ * w₀' := congrArg (v₀ * ·) h
          have h2 : p = w₀.1 := by simpa [y, w₀'] using h1
          have h3 : FreeGroup.norm p = FreeGroup.norm w₀.1 := congrArg FreeGroup.norm h2
          have hwn : FreeGroup.norm w₀.1 = r + 1 := mem_sphere_iff.mp w₀.2
          omega
        have hgp : g p = p := ((hH_v_mem g).mp hg.1).2 p hdp_le
        have hloc_p : locPerm g p = 1 := by
          have := hg.2 y (mem_sphere_iff.mpr hyn) hy_ne
          simpa [y] using this
        exact apply_adj_eq_of_locPerm (g₁ := g) (g₂ := 1) (adj_parent hune).symm hgp
          (by rw [locPerm_one]; exact hloc_p)
    -- `G_v₀` is normalized by `M`.
    have hG_v₀_conj : ∀ g ∈ G_v₀, ∀ m ∈ M, m * g * m⁻¹ ∈ G_v₀ := by
      intro g hg m hm
      refine ⟨H_v.mul_mem (H_v.mul_mem hm.2 hg.1) (H_v.inv_mem hm.2), fun y hy hne ↦ ?_⟩
      have hdv : wordDist v₀ (v₀ * y) ≤ r := by
        rw [wordDist_mul_left_self]
        exact (mem_sphere_iff.mp hy).le
      have hmy : m (v₀ * y) = v₀ * y := ((hH_v_mem m).mp hm.2).2 (v₀ * y) hdv
      have hminvy : m⁻¹ (v₀ * y) = v₀ * y := ((hH_v_mem m⁻¹).mp (H_v.inv_mem hm.2)).2 (v₀ * y) hdv
      have hgy : g (v₀ * y) = v₀ * y := ((hH_v_mem g).mp hg.1).2 (v₀ * y) hdv
      rw [locPerm_conj (hminvy.symm ▸ hgy), hminvy, hg.2 y hy hne, mul_one, mul_inv_cancel]
    -- `G'(u₁) := {h ∈ H_r | ∀ u ∈ sphere X r, u ≠ u₁ → locPerm h u = 1}` for `firstStep u₁ ≠ v₀`.
    let G' : sphere X r → Subgroup (AltTreeGroup X) := fun u₁ ↦
      { carrier := {h | h ∈ H_r ∧ ∀ u ∈ sphere X r, u ≠ u₁.1 → locPerm h u = 1}
        one_mem' := ⟨H_r.one_mem, fun _ _ _ ↦ locPerm_one _⟩
        mul_mem' := fun {a b} ha hb ↦ by
          refine ⟨H_r.mul_mem ha.1 hb.1, fun u hu hne ↦ ?_⟩
          have hbu : b u = u :=
            mem_ballStab_iff.mp hb.1.2 u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
          rw [locPerm_mul, hbu, ha.2 u hu hne, hb.2 u hu hne, mul_one]
        inv_mem' := fun {a} ha ↦ by
          refine ⟨H_r.inv_mem ha.1, fun u hu hne ↦ ?_⟩
          have hau : a⁻¹ u = u :=
            mem_ballStab_iff.mp (inv_mem ha.1.2) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
          rw [locPerm_inv, hau, ha.2 u hu hne, inv_one] }
    have hG'_le_M : ∀ u₁ : sphere X r, firstStep u₁.1 (ne_one_of_mem_sphere hr u₁.2) ≠ v₀ →
        G' u₁ ≤ M := by
      intro u₁ hu₁_fs h hh
      refine ⟨hh.1, (hH_v_mem h).mpr ⟨hh.1.1, fun z hz ↦ ?_⟩⟩
      by_cases hzn : FreeGroup.norm z ≤ r
      · exact mem_ballStab_iff.mp hh.1.2 z (mem_ball_iff.mpr hzn)
      · have htri : FreeGroup.norm z ≤ FreeGroup.norm v₀ + wordDist v₀ z := by
          have := wordDist_triangle 1 v₀ z
          rwa [wordDist_one_left, wordDist_one_left] at this
        have hzn_eq : FreeGroup.norm z = r + 1 := by omega
        have hz_dv : wordDist v₀ z = r := by omega
        have hzne : z ≠ 1 := by intro h0; subst h0; rw [FreeGroup.norm_one] at hzn_eq; omega
        have hfs_z : firstStep z hzne = v₀ :=
          (firstStep_unique hzne (adj_one_firstStep hw₀_ne) (by
            change wordDist v₀ z < FreeGroup.norm z; omega)).symm
        let p := parent z
        have hpn : FreeGroup.norm p = r := by
          have := norm_parent_add_one hzne; dsimp only [p]; omega
        have hpne : p ≠ 1 := by intro h0; rw [h0, FreeGroup.norm_one] at hpn; omega
        have hfs_p : firstStep p hpne = v₀ := by
          rw [← hfs_z]; exact firstStep_parent hzne hpne
        have hp_ne_u₁ : p ≠ u₁.1 := fun heq ↦ hu₁_fs (by rw [← hfs_p]; congr 1; exact heq.symm)
        have hhp : h p = p := mem_ballStab_iff.mp hh.1.2 p (mem_ball_iff.mpr hpn.le)
        have hloc_p : locPerm h p = 1 := hh.2 p (mem_sphere_iff.mpr hpn) hp_ne_u₁
        exact apply_adj_eq_of_locPerm (g₁ := h) (g₂ := 1) (adj_parent hzne).symm hhp
          (by rw [locPerm_one]; exact hloc_p)
    have hG'_conj : ∀ u₁ : sphere X r, ∀ h ∈ G' u₁, ∀ m ∈ M, m * h * m⁻¹ ∈ G' u₁ := by
      intro u₁ h hh m hm
      refine ⟨H_r.mul_mem (H_r.mul_mem hm.1 hh.1) (H_r.inv_mem hm.1), fun u hu hne ↦ ?_⟩
      have hminvu : m⁻¹ u = u :=
        mem_ballStab_iff.mp (inv_mem hm.1.2) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
      have hhu : h u = u :=
        mem_ballStab_iff.mp hh.1.2 u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
      rw [locPerm_conj (hminvu.symm ▸ hhu), hminvu, hh.2 u hu hne, mul_one, mul_inv_cancel]
    -- Evaluation homomorphism `ψ : G_v₀ →* altPointStab (parentColor w₀)`.
    have hG_v₀_mem_stab : ∀ g ∈ G_v₀,
        (⟨locPerm g w₀.1, g.locPerm_mem w₀.1⟩ : alternatingGroup (X × Bool)) ∈
          altPointStab (parentColor w₀.1 hw₀_ne) := by
      intro g hg
      have hgw : g w₀.1 = w₀.1 := ((hH_v_mem g).mp hg.1).2 w₀.1 hdw₀.le
      have hgp : g (parent w₀.1) = parent w₀.1 :=
        mem_ballStab_iff.mp (hG_v₀_le_M hg).1.2 (parent w₀.1)
          (mem_ball_iff.mpr (by
            have := norm_parent_add_one hw₀_ne; have := mem_sphere_iff.mp w₀.2; omega))
      change locPerm g w₀.1 (parentColor w₀.1 hw₀_ne) = parentColor w₀.1 hw₀_ne
      rw [parentColor_def, ← freeCayleyColor_apply g (adj_parent hw₀_ne)]
      exact freeCayleyColor_congr _ _ hgw hgp
    let ψ : G_v₀ →* altPointStab (parentColor w₀.1 hw₀_ne) :=
      { toFun := fun g ↦ ⟨⟨locPerm g.1 w₀.1, g.1.locPerm_mem w₀.1⟩, hG_v₀_mem_stab g.1 g.2⟩
        map_one' := by apply Subtype.ext; apply Subtype.ext; exact locPerm_one w₀.1
        map_mul' := fun a b ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hbw : b.1 w₀.1 = w₀.1 := ((hH_v_mem b.1).mp b.2.1).2 w₀.1 hdw₀.le
          change locPerm (a.1 * b.1) w₀.1 = locPerm a.1 w₀.1 * locPerm b.1 w₀.1
          rw [locPerm_mul, hbw] }
    have hψ_surj : Function.Surjective ψ := by
      intro τ
      have hpc := parentColor_mul_firstStep hr w₀.2
      let τ' : altPointStab (parentColor w₀' hw₀'_ne) :=
        ⟨⟨invLetterPerm X * τ.1.1 * invLetterPerm X, invLetterPerm_conj_mem_alt τ.1.2⟩, by
          change invLetterPerm X (τ.1.1 (invLetterPerm X (parentColor w₀' hw₀'_ne))) =
            parentColor w₀' hw₀'_ne
          rw [← hpc, τ.2, hpc, invLetterPerm_apply_apply]⟩
      let f : ∀ y : sphere X r, altPointStab (parentColor y.1 (ne_one_of_mem_sphere hr y.2)) :=
        fun y ↦ if hy : y = ⟨w₀', hw₀'_sp⟩ then hy ▸ τ' else 1
      obtain ⟨g', hg'⟩ := ih r hr le_rfl f
      let g := conjLeftTrans v₀ g'.1
      have hg_mem : g ∈ G_v₀ := by
        refine ⟨⟨g'.1, g'.2, rfl⟩, fun y hy hne ↦ ?_⟩
        rw [locPerm_conjLeftTrans]
        simp only [hv₀_odd, ↓reduceIte, inv_mul_cancel_left]
        have hgy : locPerm g'.1 y = 1 := by
          have h1 := congrFun hg' ⟨y, hy⟩
          have hne' : (⟨y, hy⟩ : sphere X r) ≠ ⟨w₀', hw₀'_sp⟩ :=
            fun h ↦ hne (congrArg Subtype.val h)
          dsimp only [f] at h1
          simp only [hne', ↓reduceDIte] at h1
          exact congrArg (fun x ↦ x.1.1) h1
        rw [hgy, mul_one, invLetterPerm_mul_self]
      refine ⟨⟨g, hg_mem⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change locPerm (conjLeftTrans v₀ g'.1) w₀.1 = τ.1.1
      rw [locPerm_conjLeftTrans]
      simp only [hv₀_odd, ↓reduceIte]
      have hgw' : locPerm g'.1 w₀' = invLetterPerm X * τ.1.1 * invLetterPerm X := by
        have h1 := congrFun hg' ⟨w₀', hw₀'_sp⟩
        dsimp only [f] at h1
        simp only [↓reduceDIte] at h1
        exact congrArg (fun x ↦ x.1.1) h1
      change invLetterPerm X * locPerm g'.1 w₀' * invLetterPerm X = τ.1.1
      rw [hgw', ← mul_assoc, ← mul_assoc, invLetterPerm_mul_self, one_mul, mul_assoc,
        invLetterPerm_mul_self, mul_one]
    -- `N_θ := G_v₀ ⊓ ballStab X (r + 1)` as a subgroup of `G_v₀`.
    let N_θ : Subgroup G_v₀ := (ballStab X (r + 1)).comap G_v₀.subtype
    have hN_θ_norm : N_θ.Normal :=
      { conj_mem := fun a ha g ↦
          ballStab_conj_mem (ballStab_antitone (Nat.zero_le r) (hG_v₀_le_M g.2).1.2) ha }
    -- Prove `ψ(N_θ) = ⊤`!
    have hN_θ_surj : N_θ.map ψ = ⊤ := by
      have hmap_norm : (N_θ.map ψ).Normal :=
        { conj_mem := fun n hn g ↦ by
            rcases hn with ⟨a, ha, rfl⟩
            obtain ⟨x, rfl⟩ := hψ_surj g
            exact ⟨x * a * x⁻¹, hN_θ_norm.conj_mem a ha x, by simp⟩ }
      rcases hmap_norm.eq_bot_or_eq_top with hbot | htop
      · exfalso
        have hN_le_ker : ∀ g ∈ G_v₀, g ∈ ballStab X (r + 1) → locPerm g w₀.1 = 1 := by
          intro g hg hgb
          have hmem : ψ ⟨g, hg⟩ ∈ N_θ.map ψ := ⟨⟨g, hg⟩, hgb, rfl⟩
          rw [hbot] at hmem
          exact congrArg (fun x ↦ x.1.1) hmem
        -- `ker ψ` in `AltTreeGroup X` is normalized by `M`.
        have hker_conj : ∀ g ∈ G_v₀, locPerm g w₀.1 = 1 → ∀ m ∈ M,
            m * g * m⁻¹ ∈ G_v₀ ∧ locPerm (m * g * m⁻¹) w₀.1 = 1 := by
          intro g hg hgw m hm
          refine ⟨hG_v₀_conj g hg m hm, ?_⟩
          have hminvw : m⁻¹ w₀.1 = w₀.1 := ((hH_v_mem m⁻¹).mp (H_v.inv_mem hm.2)).2 w₀.1 hdw₀.le
          have hgw_fix : g w₀.1 = w₀.1 := ((hH_v_mem g).mp hg.1).2 w₀.1 hdw₀.le
          rw [locPerm_conj (hminvw.symm ▸ hgw_fix), hminvw, hgw, mul_one, mul_inv_cancel]
        -- Split on whether there exists `u₁ ∈ sphere X r` (`firstStep u₁ ≠ v₀`) with
        -- `G_v₀ ⊓ G' u₁` not contained in `ker ψ`.
        by_cases hex_u₁ : ∃ u₁ : sphere X r,
            firstStep u₁.1 (ne_one_of_mem_sphere hr u₁.2) ≠ v₀ ∧
            ∃ g ∈ G_v₀ ⊓ G' u₁, locPerm g w₀.1 ≠ 1
        · -- Subcase (b): transport `K₁ := G_v₀ ⊓ G' u₁` via `k ∈ H ⊓ ballStab X 0` fixing `w₀`
          -- and moving `firstStep u₁` off itself, getting `⁅K₁, K₂⁆ ≤ N_θ ≤ ker ψ`.
          obtain ⟨u₁, hu₁_fs, g₀, hg₀, hg₀_ne⟩ := hex_u₁
          have hu₁_ne := ne_one_of_mem_sphere hr u₁.2
          let v₁ := firstStep u₁.1 hu₁_ne
          -- Pick `v₂ ∈ sphere X 1 \ {v₀, v₁}` and `k₀ ∈ H ⊓ ballStab X 0`
          -- with `k₀ v₀ = v₀` and `k₀ v₁ = v₂`.
          have hv₀_adj : (freeCayleyTree X).Adj 1 v₀ := adj_one_firstStep hw₀_ne
          have hv₁_adj : (freeCayleyTree X).Adj 1 v₁ := adj_one_firstStep hu₁_ne
          have hcard2 : ({freeCayleyColor X 1 ⟨v₀, hv₀_adj⟩,
              freeCayleyColor X 1 ⟨v₁, hv₁_adj⟩} : Finset (X × Bool)).card <
              Fintype.card (X × Bool) := by
            have hle : ({freeCayleyColor X 1 ⟨v₀, hv₀_adj⟩,
                freeCayleyColor X 1 ⟨v₁, hv₁_adj⟩} : Finset (X × Bool)).card ≤ 2 :=
              Finset.card_le_two
            omega
          obtain ⟨c₂, hc₂⟩ := exists_not_mem_finset_of_card_lt hcard2
          let v₂ := ((freeCayleyColor X 1).symm c₂).1
          have hv₂_adj : (freeCayleyTree X).Adj 1 v₂ := ((freeCayleyColor X 1).symm c₂).2
          have hc₂_eq : freeCayleyColor X 1 ⟨v₂, hv₂_adj⟩ = c₂ :=
            (freeCayleyColor X 1).apply_symm_apply c₂
          have hv₂_ne_v₀ : v₂ ≠ v₀ := fun h ↦ hc₂ (by rw [← hc₂_eq]; simp [h])
          have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ hc₂ (by rw [← hc₂_eq]; simp [h])
          have hc_ne1 : freeCayleyColor X 1 ⟨v₀, hv₀_adj⟩ ≠ freeCayleyColor X 1 ⟨v₁, hv₁_adj⟩ :=
            fun h ↦ hu₁_fs (congrArg (fun x : (freeCayleyTree X).neighborSet 1 ↦ x.1)
              ((freeCayleyColor X 1).injective h)).symm
          have hc_ne2 : freeCayleyColor X 1 ⟨v₀, hv₀_adj⟩ ≠ c₂ :=
            fun h ↦ hc₂ (by simp [h])
          obtain ⟨σ₀, hσ₀_v₀, hσ₀_v₁⟩ := exists_alt_map_two (by omega) hc_ne1 hc_ne2
          obtain ⟨k₀, hk₀, hk₀_loc⟩ := hloc σ₀
          have hk₀1 : k₀ 1 = 1 := mem_ballStab_zero_iff.mp hk₀.2
          have hk₀_v₀ : k₀ v₀ = v₀ :=
            apply_eq_of_freeCayleyColor_eq hv₀_adj hv₀_adj hk₀1 (by rw [hk₀_loc, hσ₀_v₀])
          have hk₀_v₁ : k₀ v₁ = v₂ :=
            apply_eq_of_freeCayleyColor_eq hv₁_adj hv₂_adj hk₀1
              (by rw [hk₀_loc, hσ₀_v₁, ← hc₂_eq])
          -- Build `k ∈ H ⊓ ballStab X 0` fixing `w₀` and `v₀` with `k v₁ = v₂` by adjusting along
          -- the geodesic `p_j := parent^[r + 1 - j] w₀` (`j = 1, ..., r + 1`).
          have hpar_iter_norm : ∀ m ≤ r + 1, FreeGroup.norm (parent^[m] w₀.1) = r + 1 - m := by
            intro m
            induction m with
            | zero => intro _; simpa using mem_sphere_iff.mp w₀.2
            | succ m ihm =>
              intro hm
              have hne : parent^[m] w₀.1 ≠ 1 := by
                intro h0; have := ihm (by omega); rw [h0, FreeGroup.norm_one] at this; omega
              rw [Function.iterate_succ_apply']
              have h1 := norm_parent_add_one hne
              have h2 := ihm (by omega)
              omega
          have hpar_r : parent^[r] w₀.1 = v₀ := by
            suffices ∀ m, (hm : m ≤ r) → firstStep (parent^[m] w₀.1)
                (by intro h0; have := hpar_iter_norm m (by omega)
                    rw [h0, FreeGroup.norm_one] at this; omega) = v₀ by
              have h1 := this r le_rfl
              have hnr := hpar_iter_norm r (by omega)
              have hne : parent^[r] w₀.1 ≠ 1 := by
                intro h0; rw [h0, FreeGroup.norm_one] at hnr; omega
              have hadj : (freeCayleyTree X).Adj 1 (parent^[r] w₀.1) :=
                wordDist_eq_one_iff_adj.mp (by rw [wordDist_one_left]; omega)
              have hfs := firstStep_unique hne hadj (by rw [wordDist_self]; omega)
              rw [← h1, ← hfs]
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm
              have hne1 : parent^[m] w₀.1 ≠ 1 := by
                intro h0; have := hpar_iter_norm m (by omega)
                rw [h0, FreeGroup.norm_one] at this; omega
              have hne2 : parent (parent^[m] w₀.1) ≠ 1 := by
                intro h0; have := hpar_iter_norm (m + 1) (by omega)
                rw [Function.iterate_succ_apply', h0, FreeGroup.norm_one] at this; omega
              have hfp := firstStep_parent hne1 hne2
              simpa [Function.iterate_succ_apply'] using hfp.trans (ihm (by omega))
          have hex_k : ∀ j, 1 ≤ j → j ≤ r + 1 →
              ∃ k ∈ H ⊓ ballStab X 0,
                k v₁ = v₂ ∧ k (parent^[r + 1 - j] w₀.1) = parent^[r + 1 - j] w₀.1 := by
            intro j hj
            induction j with
            | zero => omega
            | succ m ihm =>
              intro hm
              by_cases hm0 : m = 0
              · subst hm0
                refine ⟨k₀, hk₀, hk₀_v₁, ?_⟩
                have hsub : r + 1 - 1 = r := by omega
                rw [hsub, hpar_r]
                exact hk₀_v₀
              · have hm1 : 1 ≤ m := by omega
                obtain ⟨k_m, hk_m, hkm_v₁, hkm_pm⟩ := ihm hm1 (by omega)
                set q := parent^[r + 1 - (m + 1)] w₀.1
                have hq_norm : FreeGroup.norm q = m + 1 := by
                  have h1 : FreeGroup.norm q = r + 1 - (r + 1 - (m + 1)) :=
                    hpar_iter_norm (r + 1 - (m + 1)) (by omega)
                  omega
                have hq_ne : q ≠ 1 := by
                  intro h0; rw [h0, FreeGroup.norm_one] at hq_norm; omega
                have hpq : parent q = parent^[r + 1 - m] w₀.1 := by
                  have hsub : r + 1 - m = (r + 1 - (m + 1)) + 1 := by omega
                  rw [hsub, Function.iterate_succ_apply']
                set p := parent q
                have hp_norm : FreeGroup.norm p = m := by
                  have h1 : FreeGroup.norm p + 1 = FreeGroup.norm q := norm_parent_add_one hq_ne
                  omega
                have hp_sp : p ∈ sphere X m := mem_sphere_iff.mpr hp_norm
                have hp_ne := ne_one_of_mem_sphere hm1 hp_sp
                have hkm_p : k_m p = p := by rw [hpq]; exact hkm_pm
                have hkm_pp : k_m (parent p) = parent p := by
                  have h := parent_unique ((k_m.map_adj).mpr (adj_parent hp_ne))
                    (by
                      rw [norm_eq_of_mem_ballStab_zero hk_m.2,
                        norm_eq_of_mem_ballStab_zero hk_m.2]
                      have := norm_parent_add_one hp_ne; omega)
                  rw [hkm_p] at h
                  exact h
                have hadj_q : (freeCayleyTree X).Adj p q := (adj_parent hq_ne).symm
                have hadj_kq : (freeCayleyTree X).Adj p (k_m q) := by
                  rw [← hkm_p]; exact (k_m.map_adj).mpr hadj_q
                have hq_ne_pp : q ≠ parent p := by
                  intro h0; have := congrArg FreeGroup.norm h0
                  have := norm_parent_add_one hp_ne; omega
                have hkq_ne_pp : k_m q ≠ parent p := by
                  intro h0; rw [← hkm_pp] at h0; exact hq_ne_pp (k_m.toIso.injective h0)
                have hc1_ne : freeCayleyColor X p ⟨k_m q, hadj_kq⟩ ≠ parentColor p hp_ne := by
                  intro h0; rw [parentColor_def] at h0
                  exact hkq_ne_pp (congrArg Subtype.val ((freeCayleyColor X p).injective h0))
                have hc2_ne : freeCayleyColor X p ⟨q, hadj_q⟩ ≠ parentColor p hp_ne := by
                  intro h0; rw [parentColor_def] at h0
                  exact hq_ne_pp (congrArg Subtype.val ((freeCayleyColor X p).injective h0))
                obtain ⟨τ, hτ⟩ := exists_altPointStab_map (by omega) hc1_ne hc2_ne
                let f : ∀ u : sphere X m,
                    altPointStab (parentColor u.1 (ne_one_of_mem_sphere hm1 u.2)) :=
                  fun u ↦ if hu : u = ⟨p, hp_sp⟩ then hu ▸ τ else 1
                obtain ⟨h_m, hh_m⟩ := ih m hm1 (by omega) f
                have hhm_loc : locPerm h_m.1 p = τ.1.1 := by
                  have h1 := congrFun hh_m ⟨p, hp_sp⟩
                  dsimp only [f] at h1
                  simp only [↓reduceDIte] at h1
                  exact congrArg (fun x ↦ x.1.1) h1
                have hhm_p : h_m.1 p = p :=
                  mem_ballStab_iff.mp h_m.2.2 p (mem_ball_iff.mpr hp_norm.le)
                have hhm_kq : h_m.1 (k_m q) = q :=
                  apply_eq_of_freeCayleyColor_eq hadj_kq hadj_q hhm_p (by rw [hhm_loc, hτ])
                have hhm_v₂ : h_m.1 v₂ = v₂ := by
                  have hv₂_norm : FreeGroup.norm v₂ = 1 :=
                    wordDist_one_left v₂ ▸ wordDist_eq_one_iff_adj.mpr hv₂_adj
                  exact mem_ballStab_iff.mp (ballStab_antitone hm1 h_m.2.2) v₂
                    (mem_ball_iff.mpr hv₂_norm.le)
                refine ⟨h_m.1 * k_m, ⟨H.mul_mem h_m.2.1 hk_m.1,
                    Subgroup.mul_mem _ (ballStab_antitone (Nat.zero_le m) h_m.2.2) hk_m.2⟩,
                    by change h_m.1 (k_m v₁) = v₂; rw [hkm_v₁, hhm_v₂],
                    by change h_m.1 (k_m q) = q; exact hhm_kq⟩
          obtain ⟨k, hk, hk_v₁, hk_w₀⟩ := hex_k (r + 1) hr1 le_rfl
          simp only [Nat.sub_self, Function.iterate_zero_apply] at hk_w₀
          have hk_v₀ : k v₀ = v₀ := by
            have := firstStep_map_of_mem_ballStab_zero hk.2 hw₀_ne
            simpa [v₀, hk_w₀] using this.symm
          -- Define `u₂ := k u₁ ∈ sphere X r`, `u₂ ≠ u₁`.
          have hu₂_norm : FreeGroup.norm (k u₁.1) = r := by
            rw [norm_eq_of_mem_ballStab_zero hk.2 u₁.1]; exact mem_sphere_iff.mp u₁.2
          let u₂ : sphere X r := ⟨k u₁.1, mem_sphere_iff.mpr hu₂_norm⟩
          have hu₂_ne_u₁ : u₂.1 ≠ u₁.1 := by
            intro h
            change k u₁.1 = u₁.1 at h
            have hfs := firstStep_map_of_mem_ballStab_zero hk.2 hu₁_ne
            have h1 : k v₁ = v₁ := by simpa [v₁, h] using hfs.symm
            exact hv₂_ne_v₁ (hk_v₁.symm.trans h1)
          -- `K₁ := (G_v₀ ⊓ G' u₁)` inside `G_v₀` is normal in `G_v₀` and `ψ(K₁) = ⊤`.
          let K₁ : Subgroup G_v₀ := (G' u₁).comap G_v₀.subtype
          have hK₁_norm : K₁.Normal :=
            { conj_mem := fun a ha g ↦ hG'_conj u₁ a.1 ha g.1 (hG_v₀_le_M g.2) }
          have hK₁_map_top : K₁.map ψ = ⊤ := by
            have hmn : (K₁.map ψ).Normal :=
              { conj_mem := fun n hn g ↦ by
                  rcases hn with ⟨a, ha, rfl⟩
                  obtain ⟨x, rfl⟩ := hψ_surj g
                  exact ⟨x * a * x⁻¹, hK₁_norm.conj_mem a ha x, by simp⟩ }
            refine (hmn.eq_bot_or_eq_top).resolve_left fun hbot ↦ hg₀_ne ?_
            have hmem : ψ ⟨g₀, hg₀.1⟩ ∈ K₁.map ψ := ⟨⟨g₀, hg₀.1⟩, hg₀.2, rfl⟩
            rw [hbot] at hmem
            exact congrArg (fun x ↦ x.1.1) hmem
          -- Conjugate `K₁` by `k`: `k * g * k⁻¹ ∈ G_v₀ ⊓ G' u₂` and `ψ(k * K₁ * k⁻¹) = ⊤`.
          have hk_conj_G_v₀ : ∀ g ∈ G_v₀, k * g * k⁻¹ ∈ G_v₀ := by
            intro g hg
            have hkv : k * g * k⁻¹ ∈ H_v := by
              rw [hH_v_mem]
              refine ⟨H.mul_mem (H.mul_mem hk.1 ((hH_v_mem g).mp hg.1).1) (H.inv_mem hk.1),
                fun z hz ↦ ?_⟩
              have hdk : wordDist v₀ (k⁻¹ z) ≤ r := by
                rw [← hk_v₀, ← k.apply_inv_apply z, wordDist_map k.toIso] at hz
                exact hz
              change k (g (k⁻¹ z)) = z
              rw [((hH_v_mem g).mp hg.1).2 (k⁻¹ z) hdk, k.apply_inv_apply]
            refine ⟨hkv, fun y hy hne ↦ ?_⟩
            let z := k⁻¹ (v₀ * y)
            have hdz : wordDist v₀ z = r := by
              have h1 : wordDist v₀ (v₀ * y) = r := by
                rw [wordDist_mul_left_self]
                exact mem_sphere_iff.mp hy
              calc wordDist v₀ z = wordDist (k v₀) (k z) := (wordDist_map k.toIso v₀ z).symm
                _ = wordDist v₀ (v₀ * y) := by rw [hk_v₀, k.apply_inv_apply]
                _ = r := h1
            let y' := v₀⁻¹ * z
            have hy'_sp : y' ∈ sphere X r := mem_sphere_iff.mpr (by
              rw [← wordDist_one_left, ← wordDist_mul_left v₀, mul_one, mul_inv_cancel_left]
              exact hdz)
            have hy'_ne : y' ≠ w₀' := by
              intro h0
              have h1 : z = w₀.1 := by
                have := congrArg (v₀ * ·) h0; simpa [y', w₀'] using this
              have h2 : v₀ * y = w₀.1 := by
                rw [← k.apply_inv_apply (v₀ * y)]; change k z = w₀.1; rw [h1, hk_w₀]
              exact hne (by simpa [w₀'] using congrArg (v₀⁻¹ * ·) h2)
            have hgz : g z = z := ((hH_v_mem g).mp hg.1).2 z hdz.le
            have hloc_z : locPerm g z = 1 := by
              have := hg.2 y' hy'_sp hy'_ne; simpa [y'] using this
            rw [locPerm_conj hgz]
            change locPerm k z * locPerm g z * (locPerm k z)⁻¹ = 1
            rw [hloc_z, mul_one, mul_inv_cancel]
          have hk_conj_G' : ∀ g ∈ G' u₁, k * g * k⁻¹ ∈ G' u₂ := by
            intro g hg
            refine ⟨⟨H.mul_mem (H.mul_mem hk.1 hg.1.1) (H.inv_mem hk.1),
              ballStab_conj_mem hk.2 hg.1.2⟩, fun u hu hne ↦ ?_⟩
            have hkinvu_sp : k⁻¹ u ∈ sphere X r := mem_sphere_iff.mpr (by
              rw [norm_eq_of_mem_ballStab_zero (inv_mem hk.2) u]; exact mem_sphere_iff.mp hu)
            have hkinvu_ne : k⁻¹ u ≠ u₁.1 := fun h0 ↦ hne (by
              change u = k u₁.1; rw [← h0, k.apply_inv_apply])
            have hgu : g (k⁻¹ u) = k⁻¹ u :=
              mem_ballStab_iff.mp hg.1.2 (k⁻¹ u) (mem_ball_iff.mpr (mem_sphere_iff.mp hkinvu_sp).le)
            rw [locPerm_conj hgu, hg.2 (k⁻¹ u) hkinvu_sp hkinvu_ne, mul_one, mul_inv_cancel]
          -- Prove `altPointStab (parentColor w₀)` is abelian via `⁅K₁, k K₁ k⁻¹⁆ ≤ N_θ ≤ ker ψ`.
          obtain ⟨a, b, hab⟩ := altPointStab_nonabelian h6 (parentColor w₀.1 hw₀_ne)
          have ha_mem : a ∈ K₁.map ψ := by rw [hK₁_map_top]; trivial
          rcases ha_mem with ⟨g₁, hg₁K₁, hg₁a⟩
          -- For `b`, pull back `locPerm k w₀⁻¹ * b * locPerm k w₀` via `K₁.map ψ = ⊤`!
          have hkw₀_fix : locPerm k w₀.1 (parentColor w₀.1 hw₀_ne) = parentColor w₀.1 hw₀_ne := by
            have := parentColor_apply_of_mem_ballStab_zero hk.2 hw₀_ne
            simpa [hk_w₀] using this
          let ρk : altPointStab (parentColor w₀.1 hw₀_ne) :=
            ⟨⟨locPerm k w₀.1, k.locPerm_mem w₀.1⟩, hkw₀_fix⟩
          have hb_mem : ρk⁻¹ * b * ρk ∈ K₁.map ψ := by rw [hK₁_map_top]; trivial
          rcases hb_mem with ⟨g₂₀, hg₂₀K₁, hg₂₀b⟩
          let g₂ : G_v₀ := ⟨k * g₂₀.1 * k⁻¹, hk_conj_G_v₀ g₂₀.1 g₂₀.2⟩
          have hg₂_G' : g₂.1 ∈ G' u₂ := hk_conj_G' g₂₀.1 hg₂₀K₁
          have hg₂_ψ : ψ g₂ = b := by
            apply Subtype.ext; apply Subtype.ext
            have hkinvw : k⁻¹ w₀.1 = w₀.1 := by
              calc k⁻¹ w₀.1 = k⁻¹ (k w₀.1) := by rw [hk_w₀]
                _ = w₀.1 := k.inv_apply_apply _
            have hg₂₀w : g₂₀.1 w₀.1 = w₀.1 := ((hH_v_mem g₂₀.1).mp g₂₀.2.1).2 w₀.1 hdw₀.le
            change locPerm (k * g₂₀.1 * k⁻¹) w₀.1 = b.1.1
            rw [locPerm_conj (hkinvw.symm ▸ hg₂₀w), hkinvw]
            have h2 := congrArg (fun x ↦ x.1.1) hg₂₀b
            change locPerm g₂₀.1 w₀.1 = (locPerm k w₀.1)⁻¹ * b.1.1 * locPerm k w₀.1 at h2
            rw [h2]; group
          -- Show `⁅g₁.1, g₂.1⁆ ∈ ballStab X (r + 1)`!
          have hcomm_b : ⁅g₁.1, g₂.1⁆ ∈ ballStab X (r + 1) := by
            have hg₁r : g₁.1 ∈ ballStab X r := (hG_v₀_le_M g₁.2).1.2
            have hg₂r : g₂.1 ∈ ballStab X r := (hG_v₀_le_M g₂.2).1.2
            have hcr : ⁅g₁.1, g₂.1⁆ ∈ ballStab X r :=
              Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₁r hg₂r) (inv_mem hg₁r))
                (inv_mem hg₂r)
            rw [mem_ballStab_succ_iff]
            refine ⟨hcr, fun u hu ↦ ?_⟩
            have h1u : g₁.1 u = u :=
              mem_ballStab_iff.mp hg₁r u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            have h2u : g₂.1 u = u :=
              mem_ballStab_iff.mp hg₂r u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            have h1iu : g₁.1⁻¹ u = u :=
              mem_ballStab_iff.mp (inv_mem hg₁r) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            have h2iu : g₂.1⁻¹ u = u :=
              mem_ballStab_iff.mp (inv_mem hg₂r) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            change locPerm (g₁.1 * g₂.1 * g₁.1⁻¹ * g₂.1⁻¹) u = 1
            rw [locPerm_mul, locPerm_mul, locPerm_mul, h2iu, h1iu, h2u, locPerm_inv, locPerm_inv,
              h1iu, h2iu]
            by_cases hu_eq : u = u₁.1
            · have hu_ne2 : u ≠ u₂.1 := hu_eq ▸ hu₂_ne_u₁.symm
              rw [hg₂_G'.2 u hu hu_ne2]; group
            · have h1loc : locPerm g₁.1 u = 1 := hg₁K₁.2 u hu hu_eq
              rw [h1loc]; group
          have hcomm_1 := hN_le_ker ⁅g₁.1, g₂.1⁆ (G_v₀.mul_mem (G_v₀.mul_mem
            (G_v₀.mul_mem g₁.2 g₂.2) (G_v₀.inv_mem g₁.2)) (G_v₀.inv_mem g₂.2)) hcomm_b
          have hψ_comm : ψ ⁅g₁, g₂⁆ = ⁅a, b⁆ := by
            rw [map_commutatorElement, hg₁a, hg₂_ψ]
          exact hab (by rw [← hψ_comm]; exact Subtype.ext (Subtype.ext hcomm_1))
        · -- Subcase (a): for every `u₁` with `firstStep u₁ ≠ v₀`, `G_v₀ ⊓ G' u₁ ≤ ker ψ`.
          push Not at hex_u₁
          obtain ⟨a, b, hab⟩ := altPointStab_nonabelian h6 (parentColor w₀.1 hw₀_ne)
          obtain ⟨g₁, hg₁⟩ := hψ_surj a
          obtain ⟨g₂, hg₂⟩ := hψ_surj b
          -- Approximate `g₂` on `S_out := {u ∈ sphere X r | firstStep u ≠ v₀}` by a product `h`
          -- of elements `h_u ∈ G' u`, so `y := g₂ * h⁻¹ ∈ M ∩ ballStab X (r + 1)`.
          let S_out : Finset (sphere X r) :=
            Finset.univ.filter fun u : sphere X r ↦
              firstStep u.1 (ne_one_of_mem_sphere hr u.2) ≠ v₀
          have hex_hu : ∀ u : sphere X r, u ∈ S_out →
              ∃ h_u ∈ G' u, locPerm h_u u.1 = locPerm g₂.1 u.1 := by
            intro u _
            let τ_u : altPointStab (parentColor u.1 (ne_one_of_mem_sphere hr u.2)) :=
              ⟨⟨locPerm g₂.1 u.1, g₂.1.locPerm_mem u.1⟩,
                locPerm_mem_altPointStab hr (hG_v₀_le_M g₂.2).1.2 u.2⟩
            let f : ∀ z : sphere X r,
                altPointStab (parentColor z.1 (ne_one_of_mem_sphere hr z.2)) :=
              fun z ↦ if hz : z = u then hz ▸ τ_u else 1
            obtain ⟨hu_el, hhu_el⟩ := ih r hr le_rfl f
            refine ⟨hu_el.1, ⟨hu_el.2, fun z hz hne ↦ ?_⟩, ?_⟩
            · have h1 := congrFun hhu_el ⟨z, hz⟩
              have hne' : (⟨z, hz⟩ : sphere X r) ≠ u := fun h0 ↦ hne (congrArg Subtype.val h0)
              dsimp only [f] at h1
              simp only [hne', ↓reduceDIte] at h1
              exact congrArg (fun x ↦ x.1.1) h1
            · have h1 := congrFun hhu_el u
              dsimp only [f] at h1
              simp only [↓reduceDIte] at h1
              exact congrArg (fun x ↦ x.1.1) h1
          -- Induct over `S ⊆ S_out` to build `h ∈ M` with `⁅g₁.1, h⁆ ∈ G_v₀ ∩ ker ψ` and
          -- `locPerm h u = locPerm g₂.1 u` on `S`, `= 1` on `sphere X r \ S`.
          have hbuild : ∀ S : Finset (sphere X r), S ⊆ S_out →
              ∃ h ∈ M, (⁅g₁.1, h⁆ ∈ G_v₀ ∧ locPerm ⁅g₁.1, h⁆ w₀.1 = 1) ∧
                (∀ u : sphere X r, u ∈ S → locPerm h u.1 = locPerm g₂.1 u.1) ∧
                (∀ u : sphere X r, u ∉ S → locPerm h u.1 = 1) := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro _
              refine ⟨1, M.one_mem, ⟨?_, ?_⟩, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
                fun _ _ ↦ locPerm_one _⟩
              · simp
              · simp
            | @insert u S hu ihS =>
              intro hsub
              have hu_out : u ∈ S_out := hsub (Finset.mem_insert_self u S)
              have hu_fs : firstStep u.1 (ne_one_of_mem_sphere hr u.2) ≠ v₀ :=
                (Finset.mem_filter.mp hu_out).2
              obtain ⟨h_S, hh_S_M, ⟨hcomm_S_G, hcomm_S_loc⟩, hS_eq, hS_one⟩ :=
                ihS (Finset.Subset.trans (Finset.subset_insert u S) hsub)
              obtain ⟨h_u, hh_u_G', hhu_eq⟩ := hex_hu u hu_out
              have hh_u_M : h_u ∈ M := hG'_le_M u hu_fs hh_u_G'
              have hcomm_u_G : ⁅g₁.1, h_u⁆ ∈ G_v₀ := by
                change g₁.1 * h_u * g₁.1⁻¹ * h_u⁻¹ ∈ G_v₀
                have h1 : h_u * g₁.1⁻¹ * h_u⁻¹ ∈ G_v₀ :=
                  hG_v₀_conj g₁.1⁻¹ (G_v₀.inv_mem g₁.2) h_u hh_u_M
                have heq : g₁.1 * h_u * g₁.1⁻¹ * h_u⁻¹ = g₁.1 * (h_u * g₁.1⁻¹ * h_u⁻¹) := by group
                rw [heq]; exact G_v₀.mul_mem g₁.2 h1
              have hcomm_u_G' : ⁅g₁.1, h_u⁆ ∈ G' u := by
                change g₁.1 * h_u * g₁.1⁻¹ * h_u⁻¹ ∈ G' u
                exact (G' u).mul_mem (hG'_conj u h_u hh_u_G' g₁.1 (hG_v₀_le_M g₁.2))
                  ((G' u).inv_mem hh_u_G')
              have hcomm_u_loc : locPerm ⁅g₁.1, h_u⁆ w₀.1 = 1 :=
                hex_u₁ u hu_fs ⁅g₁.1, h_u⁆ ⟨hcomm_u_G, hcomm_u_G'⟩
              -- Commutator identity: `⁅g₁, h_u * h_S⁆ = ⁅g₁, h_u⁆ * (h_u * ⁅g₁, h_S⁆ * h_u⁻¹)`.
              have hcid : ⁅g₁.1, h_u * h_S⁆ = ⁅g₁.1, h_u⁆ * (h_u * ⁅g₁.1, h_S⁆ * h_u⁻¹) := by
                change g₁.1 * (h_u * h_S) * g₁.1⁻¹ * (h_u * h_S)⁻¹ =
                  g₁.1 * h_u * g₁.1⁻¹ * h_u⁻¹ * (h_u * (g₁.1 * h_S * g₁.1⁻¹ * h_S⁻¹) * h_u⁻¹)
                group
              have hconj_S := hker_conj ⁅g₁.1, h_S⁆ hcomm_S_G hcomm_S_loc h_u hh_u_M
              refine ⟨h_u * h_S, M.mul_mem hh_u_M hh_S_M, ⟨hcid ▸ G_v₀.mul_mem hcomm_u_G hconj_S.1,
                ?_⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
              · rw [hcid, locPerm_mul]
                have hfix : (h_u * ⁅g₁.1, h_S⁆ * h_u⁻¹) w₀.1 = w₀.1 :=
                  ((hH_v_mem _).mp hconj_S.1.1).2 w₀.1 hdw₀.le
                rw [hfix, hcomm_u_loc, hconj_S.2, mul_one]
              · have hz_fix : h_S z.1 = z.1 :=
                  mem_ballStab_iff.mp hh_S_M.1.2 z.1 (mem_ball_iff.mpr (mem_sphere_iff.mp z.2).le)
                rw [locPerm_mul, hz_fix]
                rcases Finset.mem_insert.mp hz with rfl | hzS
                · rw [hhu_eq, hS_one z hu, mul_one]
                · have hne : z.1 ≠ u.1 := fun h0 ↦ hu (Subtype.ext h0 ▸ hzS)
                  rw [hh_u_G'.2 z.1 z.2 hne, hS_eq z hzS, one_mul]
              · have hz_fix : h_S z.1 = z.1 :=
                  mem_ballStab_iff.mp hh_S_M.1.2 z.1 (mem_ball_iff.mpr (mem_sphere_iff.mp z.2).le)
                have hne : z.1 ≠ u.1 :=
                  fun h0 ↦ hz (Finset.mem_insert.mpr (Or.inl (Subtype.ext h0)))
                have hzS : z ∉ S := fun h0 ↦ hz (Finset.mem_insert_of_mem h0)
                rw [locPerm_mul, hz_fix, hh_u_G'.2 z.1 z.2 hne, hS_one z hzS, mul_one]
          obtain ⟨h, hh_M, ⟨hcomm_h_G, hcomm_h_loc⟩, hh_eq, hh_one⟩ :=
            hbuild S_out Finset.Subset.rfl
          let y : AltTreeGroup X := g₂.1 * h⁻¹
          have hy_M : y ∈ M := M.mul_mem (hG_v₀_le_M g₂.2) (M.inv_mem hh_M)
          have hy_ball : y ∈ ballStab X (r + 1) := by
            rw [mem_ballStab_succ_iff]
            refine ⟨hy_M.1.2, fun u hu ↦ ?_⟩
            have hhu : h⁻¹ u = u :=
              mem_ballStab_iff.mp (inv_mem hh_M.1.2) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            rw [locPerm_mul, hhu, locPerm_inv, hhu]
            by_cases hfs : firstStep u (ne_one_of_mem_sphere hr hu) = v₀
            · -- Both `g₂` and `h` lie in `H_v` with `wordDist v₀ u = r - 1`, so all neighbors
              -- lie in `v₀ · ball X r`, hence `locPerm g₂ u = 1` and `locPerm h u = 1`!
              have hdu : wordDist v₀ u = r - 1 := by
                have h1 := wordDist_firstStep_add_one (ne_one_of_mem_sphere hr hu)
                have h2 : FreeGroup.norm u = r := mem_sphere_iff.mp hu
                rw [hfs] at h1; omega
              have hloc_of_Hv : ∀ k ∈ H_v, locPerm k u = 1 := by
                intro k hk
                apply locPerm_eq_one_of_fix_neighbors (((hH_v_mem k).mp hk).2 u (by omega))
                intro w hadj
                have hdw : wordDist v₀ w ≤ r := by
                  have h1 := wordDist_adj_diff_one hadj v₀
                  rw [wordDist_comm w v₀, wordDist_comm u v₀] at h1
                  omega
                exact ((hH_v_mem k).mp hk).2 w hdw
              rw [hloc_of_Hv g₂.1 g₂.2.1, hloc_of_Hv h hh_M.2]; simp
            · have hu_out : (⟨u, hu⟩ : sphere X r) ∈ S_out :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfs⟩
              rw [hh_eq ⟨u, hu⟩ hu_out, mul_inv_cancel]
          have hcomm_y_G : ⁅g₁.1, y⁆ ∈ G_v₀ := by
            change g₁.1 * y * g₁.1⁻¹ * y⁻¹ ∈ G_v₀
            have h1 : y * g₁.1⁻¹ * y⁻¹ ∈ G_v₀ := hG_v₀_conj g₁.1⁻¹ (G_v₀.inv_mem g₁.2) y hy_M
            have heq : g₁.1 * y * g₁.1⁻¹ * y⁻¹ = g₁.1 * (y * g₁.1⁻¹ * y⁻¹) := by group
            rw [heq]; exact G_v₀.mul_mem g₁.2 h1
          have hcomm_y_b : ⁅g₁.1, y⁆ ∈ ballStab X (r + 1) := by
            change g₁.1 * y * g₁.1⁻¹ * y⁻¹ ∈ ballStab X (r + 1)
            exact Subgroup.mul_mem _
              (ballStab_conj_mem (ballStab_antitone (Nat.zero_le r) (hG_v₀_le_M g₁.2).1.2) hy_ball)
              (inv_mem hy_ball)
          have hcomm_y_loc : locPerm ⁅g₁.1, y⁆ w₀.1 = 1 := hN_le_ker ⁅g₁.1, y⁆ hcomm_y_G hcomm_y_b
          have hg₂_eq : g₂.1 = y * h := by simp [y]
          have hcid : ⁅g₁.1, g₂.1⁆ = ⁅g₁.1, y⁆ * (y * ⁅g₁.1, h⁆ * y⁻¹) := by
            rw [hg₂_eq]
            change g₁.1 * (y * h) * g₁.1⁻¹ * (y * h)⁻¹ =
              g₁.1 * y * g₁.1⁻¹ * y⁻¹ * (y * (g₁.1 * h * g₁.1⁻¹ * h⁻¹) * y⁻¹)
            group
          have hconj_h := hker_conj ⁅g₁.1, h⁆ hcomm_h_G hcomm_h_loc y hy_M
          have hcomm_1 : locPerm ⁅g₁.1, g₂.1⁆ w₀.1 = 1 := by
            rw [hcid, locPerm_mul]
            have hfix : (y * ⁅g₁.1, h⁆ * y⁻¹) w₀.1 = w₀.1 :=
              ((hH_v_mem _).mp hconj_h.1.1).2 w₀.1 hdw₀.le
            rw [hfix, hcomm_y_loc, hconj_h.2, mul_one]
          have hψ_comm : ψ ⁅g₁, g₂⁆ = ⁅a, b⁆ := by
            rw [map_commutatorElement, hg₁, hg₂]
          exact hab (by rw [← hψ_comm]; exact Subtype.ext (Subtype.ext hcomm_1))
      · exact htop
    -- Extract witness for any `τ` from `N_θ.map ψ = ⊤`!
    intro τ
    have hmem : τ ∈ N_θ.map ψ := by rw [hN_θ_surj]; trivial
    rcases hmem with ⟨⟨g, hgG⟩, hgb, hψg⟩
    refine ⟨⟨g, (hG_v₀_le_M hgG).1.1, hgb⟩, hψg, fun w₁ hw₁_ne hfs₁ ↦ ?_⟩
    let y₁ := v₀⁻¹ * w₁.1
    have hy₁_norm : FreeGroup.norm y₁ = r := by
      have h1 : wordDist v₀ w₁.1 + 1 = FreeGroup.norm w₁.1 := by
        have := wordDist_firstStep_add_one (ne_one_of_mem_sphere hr1 w₁.2)
        rwa [hfs₁] at this
      have hwn : FreeGroup.norm w₁.1 = r + 1 := mem_sphere_iff.mp w₁.2
      have h2 : FreeGroup.norm y₁ = wordDist v₀ w₁.1 := by
        rw [← wordDist_one_left, ← wordDist_mul_left v₀, mul_one, mul_inv_cancel_left]
      omega
    have hy₁_ne : y₁ ≠ w₀' := fun h0 ↦ hw₁_ne (Subtype.ext (by
      have := congrArg (v₀ * ·) h0; simpa [y₁, w₀'] using this))
    have hloc := hgG.2 y₁ (mem_sphere_iff.mpr hy₁_norm) hy₁_ne
    simpa [y₁] using hloc
  -- Deduce pairwise surjectivity of `spherePhi H hr1`, then apply Ribet--Goursat.
  have h1 : ∀ w : sphere X (r + 1),
      ∀ τ : altPointStab (parentColor w.1 (ne_one_of_mem_sphere hr1 w.2)),
        ∃ g : ↥(H ⊓ ballStab X (r + 1)), spherePhi H hr1 g w = τ := fun w τ ↦ by
    obtain ⟨g, hgw, _⟩ := hbranch_surj w τ
    exact ⟨g, hgw⟩
  have h2 : ∀ w₀ w₁ : sphere X (r + 1), w₀ ≠ w₁ →
      ∀ (τ₀ : altPointStab (parentColor w₀.1 (ne_one_of_mem_sphere hr1 w₀.2)))
        (τ₁ : altPointStab (parentColor w₁.1 (ne_one_of_mem_sphere hr1 w₁.2))),
        ∃ g : ↥(H ⊓ ballStab X (r + 1)),
          spherePhi H hr1 g w₀ = τ₀ ∧ spherePhi H hr1 g w₁ = τ₁ := by
    intro w₀ w₁ hne τ₀ τ₁
    by_cases hfs : firstStep w₁.1 (ne_one_of_mem_sphere hr1 w₁.2) =
        firstStep w₀.1 (ne_one_of_mem_sphere hr1 w₀.2)
    · obtain ⟨g₀, hg₀0, hg₀1⟩ := hbranch_surj w₀ τ₀
      obtain ⟨g₁, hg₁1, hg₁0⟩ := hbranch_surj w₁ τ₁
      refine ⟨g₀ * g₁, ?_, ?_⟩
      · rw [map_mul, Pi.mul_apply, hg₀0]
        have h10 : spherePhi H hr1 g₁ w₀ = 1 :=
          Subtype.ext (Subtype.ext (hg₁0 w₀ hne hfs.symm))
        rw [h10, mul_one]
      · rw [map_mul, Pi.mul_apply, hg₁1]
        have h01 : spherePhi H hr1 g₀ w₁ = 1 :=
          Subtype.ext (Subtype.ext (hg₀1 w₁ hne.symm hfs))
        rw [h01, one_mul]
    · -- Different branches: rule out coupling by conjugating a same-branch witness at `w₁`
      -- via `k ∈ H ⊓ ballStab X r` fixing `parent w₀` locally and mapping `w₁' ↦ w₁`.
      let pairHom : ↥(H ⊓ ballStab X (r + 1)) →*
          altPointStab (parentColor w₀.1 (ne_one_of_mem_sphere hr1 w₀.2)) ×
          altPointStab (parentColor w₁.1 (ne_one_of_mem_sphere hr1 w₁.2)) :=
        MonoidHom.prod ((Pi.evalMonoidHom _ w₀).comp (spherePhi H hr1))
          ((Pi.evalMonoidHom _ w₁).comp (spherePhi H hr1))
      have hfst : pairHom.range.map (MonoidHom.fst _ _) = ⊤ := by
        rw [eq_top_iff]; intro a _; obtain ⟨g, hg⟩ := h1 w₀ a; exact ⟨pairHom g, ⟨g, rfl⟩, hg⟩
      have hsnd : pairHom.range.map (MonoidHom.snd _ _) = ⊤ := by
        rw [eq_top_iff]; intro b _; obtain ⟨g, hg⟩ := h1 w₁ b; exact ⟨pairHom g, ⟨g, rfl⟩, hg⟩
      rcases subdirect_pair_eq_top_or_coupled hfst hsnd with htop | hcoup
      · have hmem : (τ₀, τ₁) ∈ pairHom.range := by rw [htop]; trivial
        rcases hmem with ⟨g, hg⟩
        exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
      · exfalso
        have hw₁_ne := ne_one_of_mem_sphere hr1 w₁.2
        have hw₀_ne := ne_one_of_mem_sphere hr1 w₀.2
        let p₁ := parent w₁.1
        have hp₁_norm : FreeGroup.norm p₁ = r := by
          have := norm_parent_add_one hw₁_ne; have := mem_sphere_iff.mp w₁.2
          dsimp only [p₁]; omega
        have hp₁_sp : p₁ ∈ sphere X r := mem_sphere_iff.mpr hp₁_norm
        have hp₁_ne := ne_one_of_mem_sphere hr hp₁_sp
        let p₀ := parent w₀.1
        have hp₀_norm : FreeGroup.norm p₀ = r := by
          have := norm_parent_add_one hw₀_ne; have := mem_sphere_iff.mp w₀.2
          dsimp only [p₀]; omega
        have hp₀_sp : p₀ ∈ sphere X r := mem_sphere_iff.mpr hp₀_norm
        have hp₀_ne := ne_one_of_mem_sphere hr hp₀_sp
        have hp_ne : p₁ ≠ p₀ := fun heq ↦ hfs (by
          rw [← firstStep_parent hw₁_ne hp₁_ne, ← firstStep_parent hw₀_ne hp₀_ne]
          congr 1)
        -- Pick a sibling `w₁'` of `w₁` (child of `p₁`, distinct from `w₁` and `parent p₁`).
        have hadj₁ : (freeCayleyTree X).Adj p₁ w₁.1 := (adj_parent hw₁_ne).symm
        have hcard2 : ({parentColor p₁ hp₁_ne,
            freeCayleyColor X p₁ ⟨w₁.1, hadj₁⟩} : Finset (X × Bool)).card <
            Fintype.card (X × Bool) := by
          have hle : ({parentColor p₁ hp₁_ne,
              freeCayleyColor X p₁ ⟨w₁.1, hadj₁⟩} : Finset (X × Bool)).card ≤ 2 :=
            Finset.card_le_two
          omega
        obtain ⟨c', hc'⟩ := exists_not_mem_finset_of_card_lt hcard2
        let w₁' := ((freeCayleyColor X p₁).symm c').1
        have hadj₁' : (freeCayleyTree X).Adj p₁ w₁' := ((freeCayleyColor X p₁).symm c').2
        have hc'_eq : freeCayleyColor X p₁ ⟨w₁', hadj₁'⟩ = c' :=
          (freeCayleyColor X p₁).apply_symm_apply c'
        have hw₁'_ne_w₁ : w₁' ≠ w₁.1 := fun h0 ↦ hc' (by rw [← hc'_eq]; simp [h0])
        have hw₁'_ne_pp : w₁' ≠ parent p₁ := fun h0 ↦ hc' (by
          rw [← hc'_eq, parentColor_def]; simp [h0])
        have hw₁'_norm : FreeGroup.norm w₁' = r + 1 := by
          have hd := wordDist_adj_diff_one hadj₁' 1
          rw [wordDist_one_right, wordDist_one_right] at hd
          rcases hd with h1 | h2
          · omega
          · exfalso; exact hw₁'_ne_pp (parent_unique hadj₁' (by omega))
        have hw₁'_sp : w₁' ∈ sphere X (r + 1) := mem_sphere_iff.mpr hw₁'_norm
        have hw₁'_ne := ne_one_of_mem_sphere hr1 hw₁'_sp
        have hpar_w₁' : parent w₁' = p₁ := (parent_unique hadj₁'.symm (by omega)).symm
        have hfs_w₁' : firstStep w₁' hw₁'_ne = firstStep w₁.1 hw₁_ne := by
          rw [← firstStep_parent hw₁'_ne (hpar_w₁'.symm ▸ hp₁_ne),
            ← firstStep_parent hw₁_ne hp₁_ne]
          congr 1
        -- Pick `g ∈ H ⊓ ballStab X (r + 1)` with `locPerm g w₁ ≠ 1` and `locPerm g w₁' = 1`.
        obtain ⟨σ_ne, hσ_ne⟩ := exists_ne (1 : altPointStab (parentColor w₁.1 hw₁_ne))
        obtain ⟨g, hgw₁, hgw₁'⟩ := hbranch_surj w₁ σ_ne
        have hg_w₁'_one : locPerm g.1 w₁' = 1 :=
          hgw₁' ⟨w₁', hw₁'_sp⟩ (fun h0 ↦ hw₁'_ne_w₁ (congrArg Subtype.val h0)) hfs_w₁'
        have hg_w₀_ne : spherePhi H hr1 g w₀ ≠ 1 := fun h0 ↦
          hσ_ne (hgw₁ ▸ (hcoup (spherePhi H hr1 g w₀) (spherePhi H hr1 g w₁) ⟨g, rfl⟩).mp h0)
        -- Pick `k ∈ H ⊓ ballStab X r` mapping `w₁' ↦ w₁` with `locPerm k p₀ = 1`.
        have hc1_ne : freeCayleyColor X p₁ ⟨w₁', hadj₁'⟩ ≠ parentColor p₁ hp₁_ne := by
          rw [hc'_eq]; exact fun h0 ↦ hc' (by simp [h0])
        have hc2_ne : freeCayleyColor X p₁ ⟨w₁.1, hadj₁⟩ ≠ parentColor p₁ hp₁_ne := by
          intro h0; rw [parentColor_def] at h0
          have hw₁_pp : w₁.1 = parent p₁ :=
            congrArg Subtype.val ((freeCayleyColor X p₁).injective h0)
          have h1 := congrArg FreeGroup.norm hw₁_pp
          have h2 := norm_parent_add_one hp₁_ne
          have h3 : FreeGroup.norm w₁.1 = r + 1 := mem_sphere_iff.mp w₁.2
          omega
        obtain ⟨τk, hτk⟩ := exists_altPointStab_map (by omega) hc1_ne hc2_ne
        let f : ∀ u : sphere X r,
            altPointStab (parentColor u.1 (ne_one_of_mem_sphere hr u.2)) :=
          fun u ↦ if hu : u = ⟨p₁, hp₁_sp⟩ then hu ▸ τk else 1
        obtain ⟨k, hk⟩ := ih r hr le_rfl f
        have hkp₁ : k.1 p₁ = p₁ := mem_ballStab_iff.mp k.2.2 p₁ (mem_ball_iff.mpr hp₁_norm.le)
        have hkp₀ : k.1 p₀ = p₀ := mem_ballStab_iff.mp k.2.2 p₀ (mem_ball_iff.mpr hp₀_norm.le)
        have hk_loc_p₁ : locPerm k.1 p₁ = τk.1.1 := by
          have h1 := congrFun hk ⟨p₁, hp₁_sp⟩
          dsimp only [f] at h1
          simp only [↓reduceDIte] at h1
          exact congrArg (fun x ↦ x.1.1) h1
        have hk_loc_p₀ : locPerm k.1 p₀ = 1 := by
          have h1 := congrFun hk ⟨p₀, hp₀_sp⟩
          have hne' : (⟨p₀, hp₀_sp⟩ : sphere X r) ≠ ⟨p₁, hp₁_sp⟩ :=
            fun h0 ↦ hp_ne (congrArg Subtype.val h0).symm
          dsimp only [f] at h1
          simp only [hne', ↓reduceDIte] at h1
          exact congrArg (fun x ↦ x.1.1) h1
        have hkw₀ : k.1 w₀.1 = w₀.1 :=
          apply_adj_eq_of_locPerm (g₁ := k.1) (g₂ := 1) (adj_parent hw₀_ne).symm hkp₀
            (by rw [locPerm_one]; exact hk_loc_p₀)
        have hkw₁' : k.1 w₁' = w₁.1 :=
          apply_eq_of_freeCayleyColor_eq hadj₁' hadj₁ hkp₁ (by rw [hk_loc_p₁, hτk])
        -- Conjugate `g` by `k`: `g' := k * g * k⁻¹` has `locPerm g' w₁ = 1, locPerm g' w₀ ≠ 1`.
        let g' : ↥(H ⊓ ballStab X (r + 1)) :=
          ⟨k.1 * g.1 * k.1⁻¹, H.mul_mem (H.mul_mem k.2.1 g.2.1) (H.inv_mem k.2.1),
            ballStab_conj_mem (ballStab_antitone (Nat.zero_le r) k.2.2) g.2.2⟩
        have hg'_w₁ : spherePhi H hr1 g' w₁ = 1 := by
          apply Subtype.ext; apply Subtype.ext
          have hkinvw₁ : k.1⁻¹ w₁.1 = w₁' := by rw [← hkw₁', k.1.inv_apply_apply]
          have hgw₁'_fix : g.1 w₁' = w₁' :=
            mem_ballStab_iff.mp g.2.2 w₁' (mem_ball_iff.mpr hw₁'_norm.le)
          change locPerm (k.1 * g.1 * k.1⁻¹) w₁.1 = 1
          rw [locPerm_conj (hkinvw₁.symm ▸ hgw₁'_fix), hkinvw₁, hg_w₁'_one, mul_one, mul_inv_cancel]
        have hg'_w₀ : spherePhi H hr1 g' w₀ = 1 :=
          (hcoup (spherePhi H hr1 g' w₀) (spherePhi H hr1 g' w₁) ⟨g', rfl⟩).mpr hg'_w₁
        have hkinvw₀ : k.1⁻¹ w₀.1 = w₀.1 := by
          calc k.1⁻¹ w₀.1 = k.1⁻¹ (k.1 w₀.1) := by rw [hkw₀]
            _ = w₀.1 := k.1.inv_apply_apply _
        have hgw₀_fix : g.1 w₀.1 = w₀.1 :=
          mem_ballStab_iff.mp g.2.2 w₀.1 (mem_ball_iff.mpr (mem_sphere_iff.mp w₀.2).le)
        have hloc_g'w₀ : locPerm (k.1 * g.1 * k.1⁻¹) w₀.1 = 1 :=
          congrArg (fun x ↦ x.1.1) hg'_w₀
        rw [locPerm_conj (hkinvw₀.symm ▸ hgw₀_fix), hkinvw₀] at hloc_g'w₀
        have hgw₀_one : locPerm g.1 w₀.1 = 1 := by
          calc locPerm g.1 w₀.1 = (locPerm k.1 w₀.1)⁻¹ * (locPerm k.1 w₀.1 * locPerm g.1 w₀.1 *
                (locPerm k.1 w₀.1)⁻¹) * locPerm k.1 w₀.1 := by group
            _ = (locPerm k.1 w₀.1)⁻¹ * 1 * locPerm k.1 w₀.1 := by rw [hloc_g'w₀]
            _ = 1 := by group
        exact hg_w₀_ne (Subtype.ext (Subtype.ext hgw₀_one))
  have hrange : (spherePhi H hr1).range = ⊤ :=
    subdirect_eq_top_of_pairwise_surj (fun u ↦ altPointStab_nonabelian h6 _)
      (fun u a ↦ by obtain ⟨g, hg⟩ := h1 u a; exact ⟨spherePhi H hr1 g, ⟨g, rfl⟩, hg⟩)
      (fun u v huv a b ↦ by
        obtain ⟨g, h1', h2'⟩ := h2 u v huv a b
        exact ⟨spherePhi H hr1 g, ⟨g, rfl⟩, h1', h2'⟩)
  intro f
  have hf : f ∈ (spherePhi H hr1).range := by rw [hrange]; trivial
  exact hf

/-- **Burger--Mozes Local-to-Global Theorem** (Burger--Mozes, *Publ. Math. IHÉS* 92, 2000,
Proposition 3.3.1): if `3 ≤ Fintype.card X` and `H ≤ AltTreeGroup X` is closed, invariant under
`conjLeftTrans v` for all `v`, acts transitively on even vertices, has surjective alternating local
action at `1`, and has infinite vertex stabilizer at `1`, then `H = ⊤`. -/
theorem eq_top_of_alt_local_nondiscrete (hX : 3 ≤ Fintype.card X)
    {H : Subgroup (AltTreeGroup X)}
    (hclosed : IsClosed (H : Set (AltTreeGroup X)))
    (hconj : ∀ v : FreeGroup X, ∀ g ∈ H, conjLeftTrans v g ∈ H)
    (hloc : ∀ σ : alternatingGroup (X × Bool), ∃ g ∈ H ⊓ ballStab X 0, locPerm g 1 = σ.1)
    (hinf : Infinite ↥(H ⊓ ballStab X 0))
    (htrans : ∀ u : FreeGroup X, freeGroupParity X u = 1 → ∃ g ∈ H, g 1 = u) :
    H = ⊤ := by
  have hphi : ∀ r : ℕ, (hr : 1 ≤ r) → Function.Surjective (spherePhi H hr) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind n ihn =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hgt
      · exact spherePhi_one_surj hX hconj hloc hinf
      · cases n with
        | zero => omega
        | succ m =>
          exact spherePhi_step_surj hX hconj hloc (by omega)
            (fun k hk1 hkle ↦ ihn k (by omega) hk1)
  have hball0 : ballStab X 0 ≤ H := by
    intro g hg
    have happrox : ∀ r : ℕ, ∃ h ∈ H ⊓ ballStab X 0, ∀ u ∈ ball X r, h u = g u := by
      intro r
      induction r with
      | zero =>
        refine ⟨1, ⟨H.one_mem, Subgroup.one_mem _⟩, fun u hu ↦ ?_⟩
        rw [ball_zero, Finset.mem_singleton] at hu
        subst hu
        exact (mem_ballStab_zero_iff.mp hg).symm
      | succ k ihk =>
        obtain ⟨h₀, hh₀, hh₀_eq⟩ := ihk
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨h, hh, hhloc⟩ := hloc ⟨locPerm g 1, g.locPerm_mem 1⟩
          refine ⟨h, hh, eq_on_ball_succ_of_locPerm
            ((mem_ballStab_zero_iff.mp hh.2).trans (mem_ballStab_zero_iff.mp hg).symm)
            fun u hu ↦ ?_⟩
          rw [ball_zero, Finset.mem_singleton] at hu
          subst hu
          exact hhloc
        · have hk1 : 1 ≤ k := by omega
          let d := h₀⁻¹ * g
          have hd_ball : d ∈ ballStab X k := mem_ballStab_iff.mpr fun u hu ↦ by
            change h₀⁻¹ (g u) = u
            rw [← hh₀_eq u hu, h₀.inv_apply_apply]
          let f : ∀ u : sphere X k,
              altPointStab (parentColor u.1 (ne_one_of_mem_sphere hk1 u.2)) :=
            fun u ↦ ⟨⟨locPerm d u.1, d.locPerm_mem u.1⟩, locPerm_mem_altPointStab hk1 hd_ball u.2⟩
          obtain ⟨b, hb⟩ := hphi k hk1 f
          have hbd_ball : b.1⁻¹ * d ∈ ballStab X (k + 1) := by
            rw [mem_ballStab_succ_iff]
            refine ⟨Subgroup.mul_mem _ (inv_mem b.2.2) hd_ball, fun u hu ↦ ?_⟩
            have hdu : d u = u :=
              mem_ballStab_iff.mp hd_ball u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            have hbu : b.1⁻¹ u = u :=
              mem_ballStab_iff.mp (inv_mem b.2.2) u (mem_ball_iff.mpr (mem_sphere_iff.mp hu).le)
            rw [locPerm_mul, hdu, locPerm_inv, hbu]
            have h1 : locPerm b.1 u = locPerm d u := congrArg (fun φ ↦ (φ ⟨u, hu⟩).1.1) hb
            rw [h1, inv_mul_cancel]
          refine ⟨h₀ * b.1, ⟨H.mul_mem hh₀.1 b.2.1,
              Subgroup.mul_mem _ hh₀.2 (ballStab_antitone (Nat.zero_le k) b.2.2)⟩, fun u hu ↦ ?_⟩
          have h1 : (b.1⁻¹ * (h₀⁻¹ * g)) u = u := mem_ballStab_iff.mp hbd_ball u hu
          have h2 : (h₀ * b.1) ((b.1⁻¹ * (h₀⁻¹ * g)) u) = (h₀ * b.1) u := congrArg (h₀ * b.1) h1
          have h3 : (h₀ * b.1) * (b.1⁻¹ * (h₀⁻¹ * g)) = g := by group
          rw [← mul_apply, h3] at h2
          exact h2.symm
    have hcl : g ∈ closure (H : Set (AltTreeGroup X)) := by
      rw [mem_closure_iff_ball]
      intro r
      obtain ⟨h, hh, hheq⟩ := happrox r
      exact ⟨h, hh.1, hheq⟩
    rwa [hclosed.closure_eq] at hcl
  rw [eq_top_iff]
  intro g _
  have hp : freeGroupParity X (g 1) = 1 := by
    have := g.preserves_parity 1
    simpa using this
  obtain ⟨h, hhH, hh1⟩ := htrans (g 1) hp
  have hstab : h⁻¹ * g ∈ ballStab X 0 := mem_ballStab_zero_iff.mpr (by
    change h⁻¹ (g 1) = 1
    rw [← hh1, h.inv_apply_apply])
  have hmul : h * (h⁻¹ * g) ∈ H := H.mul_mem hhH (hball0 hstab)
  simpa using hmul

end LocalToGlobalStep

end AltTreeGroup

end Group.BurgerMozes
