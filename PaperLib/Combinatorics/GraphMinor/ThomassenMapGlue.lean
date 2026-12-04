module

public import PaperLib.Combinatorics.GraphMinor.ThomassenMapCut

/-!
# Planar Map Face and Edge Gluing

This module develops gluing operations on combinatorial sphere maps (`Q4CMap`):
- `Q4CMap.exists_glueAlongFace` (gluing two maps along a common `k`-face);
- `Q4CMap.exists_glueAlongEdge` (gluing two maps along a shared edge of their outer faces).
-/

@[expose] public section

namespace SimpleGraph

open Equiv MulAction TauCeti

namespace Q4CMap

variable {W : Type*}

/-! ### 4. Gluing Two Planar Maps Along a Common `k`-Face (`exists_glueAlongFace`) -/

/-- Glue two planar maps `M₁` and `M₂` along a common `k`-face (`k ≥ 1`) into a single sphere map
`M` on `W`. Non-glued faces of `M₁` are preserved verbatim via `ι₁`, while non-glued faces of `M₂`
are preserved (with reversed orientation) via `ι₂ ∘ M₂.α`, and the two families of faces stay
completely disjoint. -/
theorem exists_glueAlongFace {W₁ W₂ : Type*} {k : ℕ} (hk : 1 ≤ k)
    (M₁ : Q4CMap W₁) (M₂ : Q4CMap W₂)
    {C₁ : Fin k → W₁} (hC₁ : Function.Injective C₁) (fc₁ : M₁.FaceCycle C₁)
    {C₂ : Fin k → W₂} (hC₂ : Function.Injective C₂) (fc₂ : M₂.FaceCycle C₂)
    (f₁ : W₁ ↪ W) (f₂ : W₂ ↪ W)
    (hcov : ∀ w : W, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    (hagree : ∀ u₁ u₂, f₁ u₁ = f₂ u₂ ↔ ∃ i : Fin k, u₁ = C₁ i ∧ u₂ = C₂ i) :
    ∃ (M : Q4CMap W) (ι₁ : Fin M₁.n ↪ Fin M.n) (ι₂ : Fin M₂.n ↪ Fin M.n),
      (∀ d₁ d₂, ι₁ d₁ ≠ ι₂ d₂) ∧
      (∀ d, M.vtx (ι₁ d) = f₁ (M₁.vtx d)) ∧
      (∀ d, M.vtx (ι₂ d) = f₂ (M₂.vtx d)) ∧
      (∀ u v, M₁.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj (f₁ u) (f₁ v)) ∧
      (∀ u v, M₂.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj (f₂ u) (f₂ v)) ∧
      (∀ d, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d →
        M.facePerm (ι₁ d) = ι₁ (M₁.facePerm d) ∧
        M.faceVerts (ι₁ d) = f₁ '' M₁.faceVerts d) ∧
      (∀ d₁ d₂, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d₁ →
        (M.facePerm.SameCycle (ι₁ d₁) (ι₁ d₂) ↔ M₁.facePerm.SameCycle d₁ d₂)) ∧
      (∀ d, ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d →
        M.faceVerts (ι₂ (M₂.α d)) = f₂ '' M₂.faceVerts d) ∧
      (∀ d₁ d₂, ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d₁ →
        (M.facePerm.SameCycle (ι₂ (M₂.α d₁)) (ι₂ (M₂.α d₂)) ↔ M₂.facePerm.SameCycle d₁ d₂)) ∧
      (∀ d₁ d₂, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d₁ →
        ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d₂ →
        ¬ M.facePerm.SameCycle (ι₁ d₁) (ι₂ (M₂.α d₂))) := by
  classical
  let M₂' := M₂.reflect
  let X := Fin M₁.n ⊕ Fin M₂.n
  let u : Fin k → X := fun i ↦ Sum.inl (fc₁.dart i)
  let v : Fin k → X := fun i ↦ Sum.inr (M₂.α (fc₂.dart (finRotate k i)))
  have hu_inj : Function.Injective u := fun i j h ↦ fc₁.hinj (Sum.inl.inj h)
  have hv_inj : Function.Injective v := fun i j h ↦
    (finRotate k).injective (fc₂.hinj (M₂.α.injective (Sum.inr.inj h)))
  have huv_ne : ∀ i j, u i ≠ v j := fun _ _ ↦ Sum.inl_ne_inr
  let ρ₀ : Perm X := Perm.sumCongr M₁.ρ M₂'.ρ
  let α' : Perm X := Perm.sumCongr M₁.α M₂'.α
  let sp : Perm X := swapProd u v k le_rfl
  let ρ' : Perm X := ρ₀ * sp
  let φ₀ : Perm X := α' * ρ₀
  let φ' : Perm X := α' * ρ'
  have hsum_sc : ∀ {A B : Type} (σ₁ : Perm A) (σ₂ : Perm B),
      (∀ a₁ a₂, (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ σ₁.SameCycle a₁ a₂) ∧
      (∀ b₁ b₂, (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ σ₂.SameCycle b₁ b₂) ∧
      (∀ a b, ¬ (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl a) (Sum.inr b)) := by
    intro A B σ₁ σ₂
    have hpow_l : ∀ (t : ℤ) (a : A),
        ((Perm.sumCongr σ₁ σ₂) ^ t) (Sum.inl a) = Sum.inl ((σ₁ ^ t) a) := by
      intro t; induction t using Int.induction_on with
      | zero => intro _; rfl
      | succ t ih =>
        intro a; rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
          ih]; rfl
      | pred t ih =>
        intro a; rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
          Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]; rfl
    have hpow_r : ∀ (t : ℤ) (b : B),
        ((Perm.sumCongr σ₁ σ₂) ^ t) (Sum.inr b) = Sum.inr ((σ₂ ^ t) b) := by
      intro t; induction t using Int.induction_on with
      | zero => intro _; rfl
      | succ t ih =>
        intro b; rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
          ih]; rfl
      | pred t ih =>
        intro b; rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
          Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]; rfl
    refine ⟨fun a₁ a₂ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t, Sum.inl.inj (by rwa [hpow_l] at ht)⟩,
        fun ⟨t, ht⟩ ↦ ⟨t, by rw [hpow_l, ht]⟩⟩,
      fun b₁ b₂ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t, Sum.inr.inj (by rwa [hpow_r] at ht)⟩,
        fun ⟨t, ht⟩ ↦ ⟨t, by rw [hpow_r, ht]⟩⟩,
      fun a b ⟨t, ht⟩ ↦ by rw [hpow_l] at ht; exact Sum.inl_ne_inr ht⟩
  have hrot_inv : ∀ i : Fin k, finRotate k ((finRotate k)⁻¹ i) = i := fun i ↦ by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinv_rot : ∀ i : Fin k, (finRotate k)⁻¹ (finRotate k i) = i := fun i ↦ by
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hv_vtx : ∀ i, M₂'.vtx (M₂.α (fc₂.dart (finRotate k i))) = C₂ i := fun i ↦ by
    change M₂.vtx (M₂.α (fc₂.dart (finRotate k i))) = C₂ i
    rw [fc₂.vtx_alpha_dart, hinv_rot]
  have hu_disj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (u i) (u j) := fun i j hij hsc ↦ by
    have h1 := (hsum_sc M₁.ρ M₂'.ρ).1 (fc₁.dart i) (fc₁.dart j) |>.mp hsc
    have h2 := (M₁.hvtx_sameCycle _ _).mp h1
    rw [fc₁.hvtx, fc₁.hvtx] at h2
    exact hij (hC₁ h2)
  have hv_disj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (v i) (v j) := fun i j hij hsc ↦ by
    have h1 := (hsum_sc M₁.ρ M₂'.ρ).2.1 _ _ |>.mp hsc
    have h2 := (M₂'.hvtx_sameCycle _ _).mp h1
    rw [hv_vtx, hv_vtx] at h2
    exact hij (hC₂ h2)
  have huv_disj : ∀ i j, ¬ ρ₀.SameCycle (u i) (v j) := fun i j ↦
    (hsum_sc M₁.ρ M₂'.ρ).2.2 _ _
  obtain ⟨hV', hρ'_out, hρ'_in, hρ'_char⟩ :=
    orbitCount_mul_swapProd_merge ρ₀ u v hu_disj hv_disj huv_disj k le_rfl
  have hsp_u : ∀ i, sp (u i) = v i := fun i ↦ swapProd_apply_u hu_inj hv_inj huv_ne k le_rfl i i.2
  have hsp_v : ∀ i, sp (v i) = u i := fun i ↦ swapProd_apply_v hu_inj hv_inj huv_ne k le_rfl i i.2
  have hsp_other : ∀ x, (∀ i, x ≠ u i ∧ x ≠ v i) → sp x = x :=
    fun x hx ↦ swapProd_apply_other k le_rfl x (fun i _ ↦ hx i)
  have hφ₀_eq : φ₀ = Perm.sumCongr M₁.facePerm M₂'.facePerm := by
    ext (d | d) <;> rfl
  have hφ'_eq : φ' = φ₀ * sp := by simp [φ', φ₀, ρ', mul_assoc]
  have hφ₀_u : ∀ i, φ₀ (u i) = u (finRotate k i) := fun i ↦ by
    rw [hφ₀_eq]; exact congrArg Sum.inl (fc₁.hstep i)
  have hφ₀_v : ∀ i, φ₀ (v i) = v ((finRotate k)⁻¹ i) := fun i ↦ by
    rw [hφ₀_eq]
    change Sum.inr (M₂'.facePerm (M₂.α (fc₂.dart (finRotate k i)))) =
      Sum.inr (M₂.α (fc₂.dart (finRotate k ((finRotate k)⁻¹ i))))
    rw [reflect_facePerm_alpha, hrot_inv]
    congr 2
    apply M₂.facePerm.injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, fc₂.hstep]
  have hφ'_u : ∀ i, φ' (u i) = v ((finRotate k)⁻¹ i) := fun i ↦ by
    rw [hφ'_eq, Perm.mul_apply, hsp_u, hφ₀_v]
  have hφ'_v : ∀ i, φ' (v i) = u (finRotate k i) := fun i ↦ by
    rw [hφ'_eq, Perm.mul_apply, hsp_v, hφ₀_u]
  let P : X → Prop := fun x ↦ x ∈ Set.range u ∨ x ∈ Set.range v
  have hP_φ₀ : ∀ x, P (φ₀ x) ↔ P x := by
    intro x
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · left; refine ⟨(finRotate k)⁻¹ i, ?_⟩
        apply φ₀.injective; rw [hφ₀_u, hrot_inv, hi]
      · right; refine ⟨finRotate k i, ?_⟩
        apply φ₀.injective; rw [hφ₀_v, hinv_rot, hi]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · left; exact ⟨finRotate k i, (hφ₀_u i).symm⟩
      · right; exact ⟨(finRotate k)⁻¹ i, (hφ₀_v i).symm⟩
  have hP_φ' : ∀ x, P (φ' x) ↔ P x := by
    intro x
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · right; refine ⟨(finRotate k)⁻¹ i, ?_⟩
        apply φ'.injective; rw [hφ'_v, hrot_inv, hi]
      · left; refine ⟨finRotate k i, ?_⟩
        apply φ'.injective; rw [hφ'_u, hinv_rot, hi]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · right; exact ⟨(finRotate k)⁻¹ i, (hφ'_u i).symm⟩
      · left; exact ⟨finRotate k i, (hφ'_v i).symm⟩
  have hφ'_compl : ∀ x, ¬ P x → φ' x = φ₀ x := fun x hx ↦ by
    rw [hφ'_eq, Perm.mul_apply, hsp_other]
    intro i; exact ⟨fun h ↦ hx (Or.inl ⟨i, h.symm⟩), fun h ↦ hx (Or.inr ⟨i, h.symm⟩)⟩
  have hrot_trans : ∀ i j : Fin k, ∃ t : ℕ, (finRotate k ^ t) i = j := by
    intro i j
    have hpow_val : ∀ (t : ℕ) (x : Fin k), ((finRotate k ^ t) x).1 = (x.1 + t) % k := by
      intro t x
      induction t with
      | zero => simp [Nat.mod_eq_of_lt x.2]
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply, finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]
    refine ⟨(j.1 + k - i.1) % k, Fin.ext ?_⟩
    rw [hpow_val, Nat.add_mod_mod]
    have h1 : (i.1 + (j.1 + k - i.1)) % k = (j.1 + k) % k := by congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have horb_φ₀_P : orbitCount (φ₀.subtypePerm hP_φ₀) = 2 := by
    rw [orbitCount_def]
    let f : {x // P x} → Bool := fun x ↦ if x.1 ∈ Set.range u then false else true
    have hφ₀_u_sc : ∀ i j, φ₀.SameCycle (u i) (u j) := fun i j ↦ by
      rw [hφ₀_eq]
      exact ((hsum_sc M₁.facePerm M₂'.facePerm).1 _ _).mpr (fc₁.sameCycle_dart i j)
    have hφ₀_v_sc : ∀ i j, φ₀.SameCycle (v i) (v j) := fun i j ↦ by
      rw [hφ₀_eq]
      exact ((hsum_sc M₁.facePerm M₂'.facePerm).2.1 _ _).mpr
        ((reflect_facePerm_sameCycle_iff M₂ _ _).mpr
          (fc₂.sameCycle_dart (finRotate k i) (finRotate k j)))
    have hsame_f : ∀ x y : {x // P x}, (φ₀.subtypePerm hP_φ₀).SameCycle x y ↔ f x = f y := by
      intro x y
      rw [subtypePerm_sameCycle_iff]
      rcases x with ⟨dx, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> rcases y with ⟨dy, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · have h1 : u i ∈ Set.range u := ⟨i, rfl⟩
        have h2 : u j ∈ Set.range u := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, iff_true]
        exact hφ₀_u_sc i j
      · have h1 : u i ∈ Set.range u := ⟨i, rfl⟩
        have h2 : v j ∉ Set.range u := fun ⟨m, hm⟩ ↦ huv_ne m j hm
        simp only [f, h1, h2, ↓reduceIte, Bool.false_eq_true, iff_false]
        rw [hφ₀_eq]; exact (hsum_sc _ _).2.2 _ _
      · have h1 : v i ∉ Set.range u := fun ⟨m, hm⟩ ↦ huv_ne m i hm
        have h2 : u j ∈ Set.range u := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, Bool.true_eq_false, iff_false]
        intro h; rw [hφ₀_eq] at h; exact (hsum_sc _ _).2.2 _ _ h.symm
      · have h1 : v i ∉ Set.range u := fun ⟨m, hm⟩ ↦ huv_ne m i hm
        have h2 : v j ∉ Set.range u := fun ⟨m, hm⟩ ↦ huv_ne m j hm
        simp only [f, h1, h2, ↓reduceIte, iff_true]
        exact hφ₀_v_sc i j
    let e : Quotient (Perm.SameCycle.setoid (φ₀.subtypePerm hP_φ₀)) ≃ Bool :=
      Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hsame_f x y).mp h)
        ⟨fun q₁ q₂ hq ↦ by
          induction q₁ using Quotient.inductionOn with | h x =>
          induction q₂ using Quotient.inductionOn with | h y =>
          exact Quotient.sound ((hsame_f x y).mpr hq),
         fun b ↦ by
          let z0 : Fin k := ⟨0, by omega⟩
          cases b
          · refine ⟨Quotient.mk _ ⟨u z0, Or.inl ⟨z0, rfl⟩⟩, ?_⟩
            have h1 : u z0 ∈ Set.range u := ⟨z0, rfl⟩
            change (if u z0 ∈ Set.range u then false else true) = false
            simp only [h1, ↓reduceIte]
          · refine ⟨Quotient.mk _ ⟨v z0, Or.inr ⟨z0, rfl⟩⟩, ?_⟩
            have hnot : v z0 ∉ Set.range u := fun ⟨m, hm⟩ ↦ huv_ne m z0 hm
            change (if v z0 ∈ Set.range u then false else true) = true
            simp only [hnot, ↓reduceIte]⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have horb_φ'_P : orbitCount (φ'.subtypePerm hP_φ') = k := by
    rw [orbitCount_def]
    let eP : Fin k ⊕ Fin k ≃ {x // P x} :=
      Equiv.ofBijective
        (fun z ↦ match z with
          | Sum.inl i => ⟨u i, Or.inl ⟨i, rfl⟩⟩
          | Sum.inr i => ⟨v i, Or.inr ⟨i, rfl⟩⟩)
        ⟨by
          rintro (i | i) (j | j) h
          · exact congrArg Sum.inl (hu_inj (congrArg Subtype.val h))
          · exact (huv_ne i j (congrArg Subtype.val h)).elim
          · exact (huv_ne j i (congrArg Subtype.val h).symm).elim
          · exact congrArg Sum.inr (hv_inj (congrArg Subtype.val h)),
         by
          rintro ⟨x, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
          · exact ⟨Sum.inl i, rfl⟩
          · exact ⟨Sum.inr i, rfl⟩⟩
    let f : {x // P x} → Fin k := fun x ↦
      match eP.symm x with
      | Sum.inl i => (finRotate k)⁻¹ i
      | Sum.inr i => i
    have hf_u : ∀ i, f ⟨u i, Or.inl ⟨i, rfl⟩⟩ = (finRotate k)⁻¹ i := fun i ↦ by
      have : eP.symm ⟨u i, Or.inl ⟨i, rfl⟩⟩ = Sum.inl i := eP.symm_apply_apply (Sum.inl i)
      simp [f, this]
    have hf_v : ∀ i, f ⟨v i, Or.inr ⟨i, rfl⟩⟩ = i := fun i ↦ by
      have : eP.symm ⟨v i, Or.inr ⟨i, rfl⟩⟩ = Sum.inr i := eP.symm_apply_apply (Sum.inr i)
      simp [f, this]
    have hpow_v : ∀ (t : ℤ) (i : Fin k),
        (φ' ^ t) (v i) = v i ∨ (φ' ^ t) (v i) = u (finRotate k i) := by
      intro t i
      have hstep : φ' (v i) = u (finRotate k i) ∧ φ' (u (finRotate k i)) = v i :=
        ⟨hφ'_v i, by rw [hφ'_u, hinv_rot]⟩
      induction t using Int.induction_on with
      | zero => left; rfl
      | succ t ih =>
        rw [add_comm (t : ℤ) 1, zpow_one_add, Perm.mul_apply]
        rcases ih with h | h
        · right; rw [h, hstep.1]
        · left; rw [h, hstep.2]
      | pred t ih =>
        rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, Perm.mul_apply, zpow_neg_one]
        rcases ih with h | h
        · right; rw [h]; apply φ'.injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hstep.2]
        · left; rw [h]; apply φ'.injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hstep.1]
    have hto_v : ∀ z : {x // P x}, φ'.SameCycle (v (f z)) z.1 := by
      rintro ⟨x, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
      · rw [hf_u]; exact ⟨1, by rw [zpow_one, hφ'_v, hrot_inv]⟩
      · rw [hf_v]
    have hsame_f : ∀ x y : {x // P x}, (φ'.subtypePerm hP_φ').SameCycle x y ↔ f x = f y := by
      intro x y
      rw [subtypePerm_sameCycle_iff]
      constructor
      · intro hxy
        obtain ⟨t, ht⟩ := (hto_v x).trans (hxy.trans (hto_v y).symm)
        rcases hpow_v t (f x) with h | h
        · exact hv_inj (h.symm.trans ht)
        · exact (huv_ne (finRotate k (f x)) (f y) (h.symm.trans ht)).elim
      · intro hfeq; exact (hto_v x).symm.trans (hfeq ▸ hto_v y)
    let e : Quotient (Perm.SameCycle.setoid (φ'.subtypePerm hP_φ')) ≃ Fin k :=
      Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hsame_f x y).mp h)
        ⟨fun q₁ q₂ hq ↦ by
          induction q₁ using Quotient.inductionOn with | h x =>
          induction q₂ using Quotient.inductionOn with | h y =>
          exact Quotient.sound ((hsame_f x y).mpr hq),
         fun i ↦ ⟨Quotient.mk _ ⟨v i, Or.inr ⟨i, rfl⟩⟩, hf_v i⟩⟩
    rw [Nat.card_congr e, Nat.card_fin]
  have hF' : orbitCount φ' + 2 = orbitCount φ₀ + k := by
    have h1 := orbitCount_eq_of_eq_on_compl P hP_φ' hP_φ₀ hφ'_compl
    rw [horb_φ₀_P, horb_φ'_P] at h1
    exact h1
  have heuler' : dartEulerChar ρ' α' = 2 := by
    have h0 : dartEulerChar ρ₀ α' = 4 := by
      change dartEulerChar (M₁.ρ.sumCongr M₂'.ρ) (M₁.α.sumCongr M₂'.α) = 4
      rw [dartEuler_sumCongr, M₁.heuler, M₂'.heuler]; norm_num
    rw [dartEulerChar_def] at h0 ⊢
    change (orbitCount ρ' : ℤ) - involutionEdgeCount α' + orbitCount φ' = 2
    change (orbitCount ρ₀ : ℤ) - involutionEdgeCount α' + orbitCount φ₀ = 4 at h0
    change orbitCount ρ' + k = orbitCount ρ₀ at hV'
    omega
  let vtx' : X → W := fun x ↦ match x with
    | Sum.inl d => f₁ (M₁.vtx d)
    | Sum.inr d => f₂ (M₂'.vtx d)
  have hsurj' : Function.Surjective vtx' := fun w ↦ by
    rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
    · obtain ⟨d, rfl⟩ := M₁.hvtx_surj w₁; exact ⟨Sum.inl d, rfl⟩
    · obtain ⟨d, rfl⟩ := M₂'.hvtx_surj w₂; exact ⟨Sum.inr d, rfl⟩
  have hsame' : ∀ x y : X, ρ'.SameCycle x y ↔ vtx' x = vtx' y := by
    intro x y
    have hsc_u : ∀ i, ∀ z, ρ₀.SameCycle z (u i) ↔ ∃ d, z = Sum.inl d ∧ M₁.vtx d = C₁ i := by
      rintro i (d | d)
      · exact ((hsum_sc M₁.ρ M₂'.ρ).1 d (fc₁.dart i)).trans
          ((M₁.hvtx_sameCycle d (fc₁.dart i)).trans (by
            rw [fc₁.hvtx]
            exact ⟨fun h ↦ ⟨d, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inl.inj heq ▸ h⟩))
      · constructor
        · intro h; exact ((hsum_sc M₁.ρ M₂'.ρ).2.2 _ _ h.symm).elim
        · rintro ⟨_, heq, _⟩; exact (Sum.inr_ne_inl heq).elim
    have hsc_v : ∀ i, ∀ z, ρ₀.SameCycle z (v i) ↔ ∃ d, z = Sum.inr d ∧ M₂'.vtx d = C₂ i := by
      rintro i (d | d)
      · constructor
        · intro h; exact ((hsum_sc M₁.ρ M₂'.ρ).2.2 _ _ h).elim
        · rintro ⟨_, heq, _⟩; exact (Sum.inl_ne_inr heq).elim
      · exact ((hsum_sc M₁.ρ M₂'.ρ).2.1 d _).trans
          ((M₂'.hvtx_sameCycle d _).trans (by
            rw [hv_vtx]
            exact ⟨fun h ↦ ⟨d, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inr.inj heq ▸ h⟩))
    have hv_uv : ∀ i, vtx' (u i) = vtx' (v i) := fun i ↦ by
      change f₁ (M₁.vtx (fc₁.dart i)) = f₂ (M₂'.vtx (M₂.α (fc₂.dart (finRotate k i))))
      rw [fc₁.hvtx, hv_vtx]
      exact (hagree (C₁ i) (C₂ i)).mpr ⟨i, rfl, rfl⟩
    constructor
    · intro hxy
      rcases hρ'_char x y hxy with h0 | ⟨i, _, hxi, hyi⟩
      · rcases x with d₁ | d₁ <;> rcases y with d₂ | d₂
        · exact congrArg f₁ ((M₁.hvtx_sameCycle d₁ d₂).mp ((hsum_sc M₁.ρ M₂'.ρ).1 d₁ d₂ |>.mp h0))
        · exact ((hsum_sc M₁.ρ M₂'.ρ).2.2 d₁ d₂ h0).elim
        · exact ((hsum_sc M₁.ρ M₂'.ρ).2.2 d₂ d₁ h0.symm).elim
        · exact congrArg f₂ ((M₂'.hvtx_sameCycle d₁ d₂).mp
            ((hsum_sc M₁.ρ M₂'.ρ).2.1 d₁ d₂ |>.mp h0))
      · have hvx : vtx' x = f₁ (C₁ i) := by
          rcases hxi with h | h
          · obtain ⟨d, rfl, hd⟩ := (hsc_u i x).mp h; exact congrArg f₁ hd
          · obtain ⟨d, rfl, hd⟩ := (hsc_v i x).mp h
            exact (congrArg f₂ hd).trans ((hagree (C₁ i) (C₂ i)).mpr ⟨i, rfl, rfl⟩).symm
        have hvy : vtx' y = f₁ (C₁ i) := by
          rcases hyi with h | h
          · obtain ⟨d, rfl, hd⟩ := (hsc_u i y).mp h; exact congrArg f₁ hd
          · obtain ⟨d, rfl, hd⟩ := (hsc_v i y).mp h
            exact (congrArg f₂ hd).trans ((hagree (C₁ i) (C₂ i)).mpr ⟨i, rfl, rfl⟩).symm
        exact hvx.trans hvy.symm
    · intro hv
      rcases x with d₁ | d₁ <;> rcases y with d₂ | d₂
      · have h1 : M₁.vtx d₁ = M₁.vtx d₂ := f₁.injective hv
        have h0 : ρ₀.SameCycle (Sum.inl d₁) (Sum.inl d₂) :=
          (hsum_sc M₁.ρ M₂'.ρ).1 d₁ d₂ |>.mpr ((M₁.hvtx_sameCycle d₁ d₂).mpr h1)
        by_cases hex : ∃ i, M₁.vtx d₁ = C₁ i
        · obtain ⟨i, hi⟩ := hex
          exact (hρ'_in i i.2 (Sum.inl d₁) (Or.inl ((hsc_u i _).mpr ⟨d₁, rfl, hi⟩))).trans
            (hρ'_in i i.2 (Sum.inl d₂) (Or.inl ((hsc_u i _).mpr ⟨d₂, rfl, h1.symm.trans hi⟩))).symm
        · push Not at hex
          have hnot : ∀ i : Fin k, i.1 < k →
              ¬ ρ₀.SameCycle (Sum.inl d₁) (u i) ∧ ¬ ρ₀.SameCycle (Sum.inl d₁) (v i) :=
            fun i _ ↦ ⟨fun h ↦ by
              obtain ⟨_, heq, hd⟩ := (hsc_u i _).mp h
              exact hex i (Sum.inl.inj heq ▸ hd), (hsum_sc _ _).2.2 _ _⟩
          exact (hρ'_out _ _ hnot).mpr h0
      · obtain ⟨i, h1, h2⟩ := (hagree (M₁.vtx d₁) (M₂'.vtx d₂)).mp hv
        exact (hρ'_in i i.2 (Sum.inl d₁) (Or.inl ((hsc_u i _).mpr ⟨d₁, rfl, h1⟩))).trans
          (hρ'_in i i.2 (Sum.inr d₂) (Or.inr ((hsc_v i _).mpr ⟨d₂, rfl, h2⟩))).symm
      · obtain ⟨i, h1, h2⟩ := (hagree (M₁.vtx d₂) (M₂'.vtx d₁)).mp hv.symm
        exact (hρ'_in i i.2 (Sum.inr d₁) (Or.inr ((hsc_v i _).mpr ⟨d₁, rfl, h2⟩))).trans
          (hρ'_in i i.2 (Sum.inl d₂) (Or.inl ((hsc_u i _).mpr ⟨d₂, rfl, h1⟩))).symm
      · have h1 : M₂'.vtx d₁ = M₂'.vtx d₂ := f₂.injective hv
        have h0 : ρ₀.SameCycle (Sum.inr d₁) (Sum.inr d₂) :=
          (hsum_sc M₁.ρ M₂'.ρ).2.1 d₁ d₂ |>.mpr ((M₂'.hvtx_sameCycle d₁ d₂).mpr h1)
        by_cases hex : ∃ i, M₂'.vtx d₁ = C₂ i
        · obtain ⟨i, hi⟩ := hex
          exact (hρ'_in i i.2 (Sum.inr d₁) (Or.inr ((hsc_v i _).mpr ⟨d₁, rfl, hi⟩))).trans
            (hρ'_in i i.2 (Sum.inr d₂) (Or.inr ((hsc_v i _).mpr ⟨d₂, rfl, h1.symm.trans hi⟩))).symm
        · push Not at hex
          have hnot : ∀ i : Fin k, i.1 < k →
              ¬ ρ₀.SameCycle (Sum.inr d₁) (u i) ∧ ¬ ρ₀.SameCycle (Sum.inr d₁) (v i) :=
            fun i _ ↦ ⟨fun h ↦ (hsum_sc _ _).2.2 _ _ h.symm, fun h ↦ by
              obtain ⟨_, heq, hd⟩ := (hsc_v i _).mp h
              exact hex i (Sum.inr.inj heq ▸ hd)⟩
          exact (hρ'_out _ _ hnot).mpr h0
  have hα'_inv : Function.Involutive α' := by
    rintro (d | d)
    · exact congrArg Sum.inl (M₁.hα d)
    · exact congrArg Sum.inr (M₂'.hα d)
  let Hgr : SimpleGraph W :=
    { Adj := fun a b ↦ a ≠ b ∧ ((∃ u₁ v₁, M₁.toSimpleGraph.Adj u₁ v₁ ∧ f₁ u₁ = a ∧ f₁ v₁ = b) ∨
        (∃ u₂ v₂, M₂.toSimpleGraph.Adj u₂ v₂ ∧ f₂ u₂ = a ∧ f₂ v₂ = b))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp
        (fun ⟨u₁, v₁, hadj, h1, h2⟩ ↦ ⟨v₁, u₁, hadj.symm, h2, h1⟩)
        (fun ⟨u₂, v₂, hadj, h1, h2⟩ ↦ ⟨v₂, u₂, hadj.symm, h2, h1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hHgr_conn : Hgr.Connected := by
    have hneW : Nonempty W := ⟨f₁ (C₁ ⟨0, by omega⟩)⟩
    let w₀ : W := f₁ (C₁ ⟨0, by omega⟩)
    have hw₀ : f₂ (C₂ ⟨0, by omega⟩) = w₀ :=
      ((hagree (C₁ ⟨0, by omega⟩) (C₂ ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, rfl, rfl⟩).symm
    have hreach1 : ∀ u₁ : W₁, Hgr.Reachable (f₁ u₁) w₀ := fun u₁ ↦ by
      obtain ⟨p⟩ := M₁.connected_toSimpleGraph u₁ (C₁ ⟨0, by omega⟩)
      exact ⟨p.map (⟨f₁, fun {a b} hab ↦
        ⟨fun h ↦ hab.ne (f₁.injective h), Or.inl ⟨a, b, hab, rfl, rfl⟩⟩⟩ : M₁.toSimpleGraph →g Hgr)⟩
    have hreach2 : ∀ u₂ : W₂, Hgr.Reachable (f₂ u₂) w₀ := fun u₂ ↦ by
      obtain ⟨p⟩ := M₂.connected_toSimpleGraph u₂ (C₂ ⟨0, by omega⟩)
      rw [← hw₀]
      exact ⟨p.map (⟨f₂, fun {a b} hab ↦
        ⟨fun h ↦ hab.ne (f₂.injective h), Or.inr ⟨a, b, hab, rfl, rfl⟩⟩⟩ : M₂.toSimpleGraph →g Hgr)⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : Hgr.Reachable a w₀ := by
      rcases hcov a with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · exact hreach1 u₁
      · exact hreach2 u₂
    have hb : Hgr.Reachable b w₀ := by
      rcases hcov b with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · exact hreach1 u₁
      · exact hreach2 u₂
    exact ha.trans hb.symm
  have hconn' : IsPretransitive (Subgroup.closure ({ρ', α'} : Set (Perm X))) X :=
    isPretransitive_of_connected_covered hsame' hHgr_conn fun a b ⟨_, hab⟩ ↦ by
      rcases hab with ⟨u₁, v₁, ⟨_, d, h1, h2⟩, rfl, rfl⟩ | ⟨u₂, v₂, ⟨_, d, h1, h2⟩, rfl, rfl⟩
      · exact ⟨Sum.inl d, congrArg f₁ h1, congrArg f₁ h2⟩
      · exact ⟨Sum.inr d, congrArg f₂ h1, congrArg f₂ h2⟩
  have _ : Nonempty X := ⟨Sum.inl ⟨0, M₁.hn⟩⟩
  let M : Q4CMap W :=
    Q4CMap.ofPerm ρ' α' vtx' hα'_inv hconn' hsurj' hsame' heuler'
  let e : X ≃ Fin M.n := Fintype.equivFin X
  have hρ_e : ∀ x, M.ρ (e x) = e (ρ' x) := fun x ↦ by
    change e (ρ' (e.symm (e x))) = e (ρ' x); rw [e.symm_apply_apply]
  have hα_e : ∀ x, M.α (e x) = e (α' x) := fun x ↦ by
    change e (α' (e.symm (e x))) = e (α' x); rw [e.symm_apply_apply]
  have hv_e : ∀ x, M.vtx (e x) = vtx' x := fun x ↦ by
    change vtx' (e.symm (e x)) = vtx' x; rw [e.symm_apply_apply]
  let ι₁ : Fin M₁.n ↪ Fin M.n := Function.Embedding.inl.trans e.toEmbedding
  let ι₂ : Fin M₂.n ↪ Fin M.n := Function.Embedding.inr.trans e.toEmbedding
  have hf_e : ∀ x : X, M.facePerm (e x) = e (φ' x) := fun x ↦ by
    rw [facePerm_def, Perm.mul_apply, hρ_e, hα_e]; rfl
  have hf_pow_e : ∀ (t : ℤ) (x : X), (M.facePerm ^ t) (e x) = e ((φ' ^ t) x) := by
    intro t
    have hinv_e : ∀ z : X, M.facePerm⁻¹ (e z) = e (φ'⁻¹ z) := fun z ↦ by
      apply M.facePerm.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hf_e,
        ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    induction t using Int.induction_on with
    | zero => intro _; rfl
    | succ t ih =>
      intro x; rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
        ih, hf_e]
    | pred t ih =>
      intro x; rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
        Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih, hinv_e]
  have hsc_e : ∀ x y : X, M.facePerm.SameCycle (e x) (e y) ↔ φ'.SameCycle x y := fun x y ↦
    ⟨fun ⟨t, ht⟩ ↦ ⟨t, e.injective (by rwa [hf_pow_e] at ht)⟩,
     fun ⟨t, ht⟩ ↦ ⟨t, by rw [hf_pow_e, ht]⟩⟩
  have hnotP_1 : ∀ d, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d → ¬ P (Sum.inl d) := by
    rintro d hd (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hd (by rw [← Sum.inl.inj hi]; exact fc₁.sameCycle_dart ⟨0, by omega⟩ i)
    · exact Sum.inr_ne_inl hi
  have hnotP_2 : ∀ d, ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d →
      ¬ P (Sum.inr (M₂.α d)) := by
    rintro d hd (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Sum.inl_ne_inr hi
    · have h1 : fc₂.dart (finRotate k i) = d := M₂.α.injective (Sum.inr.inj hi)
      exact hd (h1 ▸ fc₂.sameCycle_dart ⟨0, by omega⟩ (finRotate k i))
  have hφ'_sc_compl : ∀ x y : X, ¬ P x → (φ'.SameCycle x y ↔ φ₀.SameCycle x y) := by
    intro x y hx
    have hpow : ∀ t : ℕ, (φ' ^ t) x = (φ₀ ^ t) x ∧ ¬ P ((φ₀ ^ t) x) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, hx⟩
      | succ t ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
        exact ⟨hφ'_compl _ ih.2, fun h ↦ ih.2 ((hP_φ₀ _).mp h)⟩
    constructor
    · intro h; obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
      exact ⟨t, by rw [zpow_natCast, ← (hpow t).1, ht]⟩
    · intro h; obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
      exact ⟨t, by rw [zpow_natCast, (hpow t).1, ht]⟩
  refine ⟨M, ι₁, ι₂,
    fun d₁ d₂ h ↦ Sum.inl_ne_inr (e.injective h),
    fun d ↦ hv_e (Sum.inl d), fun d ↦ hv_e (Sum.inr d),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u₁ v₁ ⟨hne, d, h1, h2⟩
    refine ⟨fun h ↦ hne (f₁.injective h), ι₁ d,
      (by rw [show ι₁ d = e (Sum.inl d) from rfl, hv_e]; exact congrArg f₁ h1), ?_⟩
    change M.vtx (M.α (e (Sum.inl d))) = f₁ v₁
    rw [hα_e, hv_e]; exact congrArg f₁ h2
  · rintro u₂ v₂ ⟨hne, d, h1, h2⟩
    refine ⟨fun h ↦ hne (f₂.injective h), ι₂ d,
      (by rw [show ι₂ d = e (Sum.inr d) from rfl, hv_e]; exact congrArg f₂ h1), ?_⟩
    change M.vtx (M.α (e (Sum.inr d))) = f₂ v₂
    rw [hα_e, hv_e]; exact congrArg f₂ h2
  · intro d hd
    have hnp := hnotP_1 d hd
    constructor
    · change M.facePerm (e (Sum.inl d)) = e (Sum.inl (M₁.facePerm d))
      rw [hf_e, hφ'_compl _ hnp, hφ₀_eq]; rfl
    · ext w
      simp only [mem_faceVerts_iff, Set.mem_image]
      constructor
      · rintro ⟨z, hsc, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective z
        have hsc' : φ₀.SameCycle (Sum.inl d) x :=
          (hφ'_sc_compl _ _ hnp).mp ((hsc_e _ _).mp hsc)
        rw [hφ₀_eq] at hsc'
        rcases x with d' | d'
        · exact ⟨M₁.vtx d', ⟨d', (hsum_sc M₁.facePerm M₂'.facePerm).1 d d' |>.mp hsc', rfl⟩,
            (hv_e (Sum.inl d')).symm⟩
        · exact ((hsum_sc M₁.facePerm M₂'.facePerm).2.2 d d' hsc').elim
      · rintro ⟨w₁, ⟨d', hsc', rfl⟩, rfl⟩
        refine ⟨e (Sum.inl d'), (hsc_e _ _).mpr ((hφ'_sc_compl _ _ hnp).mpr ?_), hv_e (Sum.inl d')⟩
        rw [hφ₀_eq]; exact (hsum_sc M₁.facePerm M₂'.facePerm).1 d d' |>.mpr hsc'
  · intro d₁ d₂ hd₁
    change M.facePerm.SameCycle (e (Sum.inl d₁)) (e (Sum.inl d₂)) ↔ _
    rw [hsc_e, hφ'_sc_compl _ _ (hnotP_1 d₁ hd₁), hφ₀_eq]
    exact (hsum_sc M₁.facePerm M₂'.facePerm).1 d₁ d₂
  · intro d hd
    have hnp := hnotP_2 d hd
    ext w
    simp only [mem_faceVerts_iff, Set.mem_image]
    constructor
    · rintro ⟨z, hsc, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective z
      have hsc' : φ₀.SameCycle (Sum.inr (M₂.α d)) x :=
        (hφ'_sc_compl _ _ hnp).mp ((hsc_e _ _).mp hsc)
      rw [hφ₀_eq] at hsc'
      rcases x with d' | d'
      · exact ((hsum_sc M₁.facePerm M₂'.facePerm).2.2 d' _ hsc'.symm).elim
      · have hsc2 : M₂'.facePerm.SameCycle (M₂.α d) d' :=
          (hsum_sc M₁.facePerm M₂'.facePerm).2.1 _ _ |>.mp hsc'
        have hmem : M₂.vtx d' ∈ M₂'.faceVerts (M₂.α d) := ⟨d', hsc2, rfl⟩
        rw [reflect_faceVerts_alpha] at hmem
        exact ⟨M₂.vtx d', hmem, (hv_e (Sum.inr d')).symm⟩
    · rintro ⟨w₂, hw₂, rfl⟩
      change w₂ ∈ M₂.faceVerts d at hw₂
      rw [← reflect_faceVerts_alpha] at hw₂
      obtain ⟨d', hsc', rfl⟩ := hw₂
      refine ⟨e (Sum.inr d'), (hsc_e _ _).mpr ((hφ'_sc_compl _ _ hnp).mpr ?_), hv_e (Sum.inr d')⟩
      rw [hφ₀_eq]; exact (hsum_sc M₁.facePerm M₂'.facePerm).2.1 _ _ |>.mpr hsc'
  · intro d₁ d₂ hd₁
    change M.facePerm.SameCycle (e (Sum.inr (M₂.α d₁))) (e (Sum.inr (M₂.α d₂))) ↔ _
    rw [hsc_e, hφ'_sc_compl _ _ (hnotP_2 d₁ hd₁), hφ₀_eq]
    exact ((hsum_sc M₁.facePerm M₂'.facePerm).2.1 (M₂.α d₁) (M₂.α d₂)).trans
      (reflect_facePerm_sameCycle_iff (M := M₂) (d₁ := d₁) (d₂ := d₂))
  · intro d₁ d₂ hd₁ _ hsc
    change M.facePerm.SameCycle (e (Sum.inl d₁)) (e (Sum.inr (M₂.α d₂))) at hsc
    have h1 := (hφ'_sc_compl _ _ (hnotP_1 d₁ hd₁)).mp ((hsc_e _ _).mp hsc)
    rw [hφ₀_eq] at h1
    exact (hsum_sc M₁.facePerm M₂'.facePerm).2.2 _ _ h1

/-! ### 5. Gluing Two Planar Maps Along a Shared Boundary Edge (`exists_glueAlongEdge`) -/

/-- Glue two planar maps `M₁` (with outer `m₁`-face `fc₁`, `m₁ ≥ 2`) and `M₂` (with outer
`m₂`-face `fc₂`, `m₂ ≥ 2`) along their shared boundary edge `{C₁ (m₁-1), C₁ 0} = {C₂ 0, C₂ (m₂-1)}`
into a single sphere map `M` on `W` whose outer face is the merged `(m₁ + m₂ - 2)`-cycle and
which preserves all non-outer faces of `M₁` and `M₂` verbatim and disjointly. -/
theorem exists_glueAlongEdge {W₁ W₂ : Type*} {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (M₁ : Q4CMap W₁) (M₂ : Q4CMap W₂)
    {C₁ : Fin m₁ → W₁} (hC₁ : Function.Injective C₁) (fc₁ : M₁.FaceCycle C₁)
    {C₂ : Fin m₂ → W₂} (hC₂ : Function.Injective C₂) (fc₂ : M₂.FaceCycle C₂)
    (f₁ : W₁ ↪ W) (f₂ : W₂ ↪ W)
    (hcov : ∀ w : W, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂)
    (hmatch0 : f₁ (C₁ ⟨m₁ - 1, by omega⟩) = f₂ (C₂ ⟨0, by omega⟩))
    (hmatch1 : f₁ (C₁ ⟨0, by omega⟩) = f₂ (C₂ ⟨m₂ - 1, by omega⟩))
    (hagree : ∀ u₁ u₂, f₁ u₁ = f₂ u₂ →
      (u₁ = C₁ ⟨m₁ - 1, by omega⟩ ∧ u₂ = C₂ ⟨0, by omega⟩) ∨
      (u₁ = C₁ ⟨0, by omega⟩ ∧ u₂ = C₂ ⟨m₂ - 1, by omega⟩)) :
    let C_new : Fin (m₁ + m₂ - 2) → W := fun j ↦
      if h : j.1 < m₂ - 1 then f₂ (C₂ ⟨j.1, by omega⟩)
      else if j.1 = m₂ - 1 then f₂ (C₂ ⟨m₂ - 1, by omega⟩)
      else f₁ (C₁ ⟨j.1 - (m₂ - 1), by omega⟩)
    ∃ (M : Q4CMap W) (fc : M.FaceCycle C_new)
      (ι₁ : Fin M₁.n ↪ Fin M.n) (ι₂ : Fin M₂.n ↪ Fin M.n),
      (∀ d₁ d₂, ι₁ d₁ ≠ ι₂ d₂) ∧
      (∀ d, M.vtx (ι₁ d) = f₁ (M₁.vtx d)) ∧
      (∀ d, M.vtx (ι₂ d) = f₂ (M₂.vtx d)) ∧
      (∀ u v, M₁.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj (f₁ u) (f₁ v)) ∧
      (∀ u v, M₂.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj (f₂ u) (f₂ v)) ∧
      (∀ d, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d →
        ¬ M.facePerm.SameCycle (fc.dart ⟨0, by omega⟩) (ι₁ d) ∧
        M.faceVerts (ι₁ d) = f₁ '' M₁.faceVerts d) ∧
      (∀ d₁ d₂, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d₁ →
        (M.facePerm.SameCycle (ι₁ d₁) (ι₁ d₂) ↔ M₁.facePerm.SameCycle d₁ d₂)) ∧
      (∀ d, ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d →
        ¬ M.facePerm.SameCycle (fc.dart ⟨0, by omega⟩) (ι₂ d) ∧
        M.faceVerts (ι₂ d) = f₂ '' M₂.faceVerts d) ∧
      (∀ d₁ d₂, ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d₁ →
        (M.facePerm.SameCycle (ι₂ d₁) (ι₂ d₂) ↔ M₂.facePerm.SameCycle d₁ d₂)) ∧
      (∀ d₁ d₂, ¬ M₁.facePerm.SameCycle (fc₁.dart ⟨0, by omega⟩) d₁ →
        ¬ M₂.facePerm.SameCycle (fc₂.dart ⟨0, by omega⟩) d₂ →
        ¬ M.facePerm.SameCycle (ι₁ d₁) (ι₂ d₂)) := by
  classical
  intro C_new
  let X := Fin M₁.n ⊕ Fin M₂.n
  let i₁_last : Fin m₁ := ⟨m₁ - 1, by omega⟩
  let i₁_zero : Fin m₁ := ⟨0, by omega⟩
  let i₂_last : Fin m₂ := ⟨m₂ - 1, by omega⟩
  let i₂_zero : Fin m₂ := ⟨0, by omega⟩
  have h1_ne : i₁_last ≠ i₁_zero := fun h ↦ by
    have hval : m₁ - 1 = 0 := congrArg Fin.val h; omega
  have h2_ne : i₂_last ≠ i₂_zero := fun h ↦ by
    have hval : m₂ - 1 = 0 := congrArg Fin.val h; omega
  let b₁ : X := Sum.inl (fc₁.dart i₁_last)
  let b₁' : X := Sum.inl (fc₁.dart i₁_zero)
  let b₂ : X := Sum.inr (fc₂.dart i₂_last)
  let b₂' : X := Sum.inr (fc₂.dart i₂_zero)
  let u : Fin 2 → X := fun j ↦ if j.1 = 0 then b₁ else b₁'
  let v : Fin 2 → X := fun j ↦ if j.1 = 0 then b₂' else b₂
  have hu_inj : Function.Injective u := fun i j h ↦ by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rfl
    · exact (h1_ne (fc₁.hinj (Sum.inl.inj h))).elim
    · exact (h1_ne (fc₁.hinj (Sum.inl.inj h.symm))).elim
    · rfl
  have hv_inj : Function.Injective v := fun i j h ↦ by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · rfl
    · exact (h2_ne (fc₂.hinj (Sum.inr.inj h.symm))).elim
    · exact (h2_ne (fc₂.hinj (Sum.inr.inj h))).elim
    · rfl
  have huv_ne : ∀ i j, u i ≠ v j := fun i j ↦ by
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> exact Sum.inl_ne_inr
  let ρ₀ : Perm X := Perm.sumCongr M₁.ρ M₂.ρ
  let α' : Perm X := Perm.sumCongr M₁.α M₂.α
  let sp : Perm X := swapProd u v 2 le_rfl
  let ρ' : Perm X := ρ₀ * sp
  let φ₀ : Perm X := α' * ρ₀
  let φ' : Perm X := α' * ρ'
  have hsum_sc : ∀ {A B : Type} (σ₁ : Perm A) (σ₂ : Perm B),
      (∀ a₁ a₂, (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ σ₁.SameCycle a₁ a₂) ∧
      (∀ b₁ b₂, (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ σ₂.SameCycle b₁ b₂) ∧
      (∀ a b, ¬ (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl a) (Sum.inr b)) := by
    intro A B σ₁ σ₂
    have hpow_l : ∀ (t : ℤ) (a : A),
        ((Perm.sumCongr σ₁ σ₂) ^ t) (Sum.inl a) = Sum.inl ((σ₁ ^ t) a) := by
      intro t; induction t using Int.induction_on with
      | zero => intro _; rfl
      | succ t ih =>
        intro a; rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
          ih]; rfl
      | pred t ih =>
        intro a; rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
          Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]; rfl
    have hpow_r : ∀ (t : ℤ) (b : B),
        ((Perm.sumCongr σ₁ σ₂) ^ t) (Sum.inr b) = Sum.inr ((σ₂ ^ t) b) := by
      intro t; induction t using Int.induction_on with
      | zero => intro _; rfl
      | succ t ih =>
        intro b; rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
          ih]; rfl
      | pred t ih =>
        intro b; rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
          Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]; rfl
    refine ⟨fun a₁ a₂ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t, Sum.inl.inj (by rwa [hpow_l] at ht)⟩,
        fun ⟨t, ht⟩ ↦ ⟨t, by rw [hpow_l, ht]⟩⟩,
      fun b₁ b₂ ↦ ⟨fun ⟨t, ht⟩ ↦ ⟨t, Sum.inr.inj (by rwa [hpow_r] at ht)⟩,
        fun ⟨t, ht⟩ ↦ ⟨t, by rw [hpow_r, ht]⟩⟩,
      fun a b ⟨t, ht⟩ ↦ by rw [hpow_l] at ht; exact Sum.inl_ne_inr ht⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
  have hu_disj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (u i) (u j) := fun i j hij hsc ↦ by
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact hij rfl
    · have h1 := (M₁.hvtx_sameCycle _ _).mp ((hsum_sc M₁.ρ M₂.ρ).1 _ _ |>.mp hsc)
      rw [fc₁.hvtx, fc₁.hvtx] at h1; exact h1_ne (hC₁ h1)
    · have h1 := (M₁.hvtx_sameCycle _ _).mp ((hsum_sc M₁.ρ M₂.ρ).1 _ _ |>.mp hsc)
      rw [fc₁.hvtx, fc₁.hvtx] at h1; exact h1_ne (hC₁ h1.symm)
    · exact hij rfl
  have hv_disj : ∀ i j, i ≠ j → ¬ ρ₀.SameCycle (v i) (v j) := fun i j hij hsc ↦ by
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact hij rfl
    · have h1 := (M₂.hvtx_sameCycle _ _).mp ((hsum_sc M₁.ρ M₂.ρ).2.1 _ _ |>.mp hsc)
      rw [fc₂.hvtx, fc₂.hvtx] at h1; exact h2_ne (hC₂ h1.symm)
    · have h1 := (M₂.hvtx_sameCycle _ _).mp ((hsum_sc M₁.ρ M₂.ρ).2.1 _ _ |>.mp hsc)
      rw [fc₂.hvtx, fc₂.hvtx] at h1; exact h2_ne (hC₂ h1)
    · exact hij rfl
  have huv_disj : ∀ i j, ¬ ρ₀.SameCycle (u i) (v j) := fun i j ↦ by
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      exact (hsum_sc M₁.ρ M₂.ρ).2.2 _ _
  obtain ⟨hV', hρ'_out, hρ'_in, hρ'_char⟩ :=
    orbitCount_mul_swapProd_merge ρ₀ u v hu_disj hv_disj huv_disj 2 le_rfl
  have hsp_b₁ : sp b₁ = b₂' := swapProd_apply_u hu_inj hv_inj huv_ne 2 le_rfl 0 (by decide)
  have hsp_b₁' : sp b₁' = b₂ := swapProd_apply_u hu_inj hv_inj huv_ne 2 le_rfl 1 (by decide)
  have hsp_b₂' : sp b₂' = b₁ := swapProd_apply_v hu_inj hv_inj huv_ne 2 le_rfl 0 (by decide)
  have hsp_b₂ : sp b₂ = b₁' := swapProd_apply_v hu_inj hv_inj huv_ne 2 le_rfl 1 (by decide)
  have hsp_other : ∀ x, x ≠ b₁ → x ≠ b₁' → x ≠ b₂ → x ≠ b₂' → sp x = x :=
    fun x h1 h2 h3 h4 ↦ swapProd_apply_other 2 le_rfl x fun j _ ↦ by
      rcases hfin2 j with rfl | rfl
      · exact ⟨h1, h4⟩
      · exact ⟨h2, h3⟩
  have hφ₀_eq : φ₀ = Perm.sumCongr M₁.facePerm M₂.facePerm := by ext (d | d) <;> rfl
  have hφ'_eq : φ' = φ₀ * sp := by simp [φ', φ₀, ρ', mul_assoc]
  have hrot_last₁ : finRotate m₁ i₁_last = i₁_zero := Fin.ext (by
    rw [finRotate_val_eq]; simp only [i₁_last, i₁_zero]
    rw [show m₁ - 1 + 1 = m₁ by omega, Nat.mod_self])
  have hrot_last₂ : finRotate m₂ i₂_last = i₂_zero := Fin.ext (by
    rw [finRotate_val_eq]; simp only [i₂_last, i₂_zero]
    rw [show m₂ - 1 + 1 = m₂ by omega, Nat.mod_self])
  have hrot_succ₁ : ∀ j (hj : j < m₁ - 1),
      finRotate m₁ ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := fun j hj ↦ Fin.ext (by
    rw [finRotate_val_eq]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
  have hrot_succ₂ : ∀ j (hj : j < m₂ - 1),
      finRotate m₂ ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := fun j hj ↦ Fin.ext (by
    rw [finRotate_val_eq]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
  let cDart : Fin (m₁ + m₂ - 2) → X := fun j ↦
    if h0 : j.1 = 0 then b₁
    else if hlt : j.1 < m₂ - 1 then Sum.inr (fc₂.dart ⟨j.1, by omega⟩)
    else if heq : j.1 = m₂ - 1 then b₂
    else Sum.inl (fc₁.dart ⟨j.1 - (m₂ - 1), by omega⟩)
  have hcDart_inj : Function.Injective cDart := by
    have hcl : ∀ j : Fin (m₁ + m₂ - 2),
        (∃ k : Fin m₁, cDart j = Sum.inl (fc₁.dart k) ∧
          ((j.1 = 0 ∧ k.1 = m₁ - 1) ∨ (m₂ - 1 < j.1 ∧ k.1 = j.1 - (m₂ - 1)))) ∨
        (∃ k : Fin m₂, cDart j = Sum.inr (fc₂.dart k) ∧ k.1 = j.1) := by
      intro j
      dsimp only [cDart, b₁, b₂]
      by_cases h0 : j.1 = 0
      · left; exact ⟨i₁_last, by simp [h0], Or.inl ⟨h0, rfl⟩⟩
      · by_cases hlt : j.1 < m₂ - 1
        · right; exact ⟨⟨j.1, by omega⟩, by simp [h0, hlt], rfl⟩
        · by_cases he : j.1 = m₂ - 1
          · right
            refine ⟨i₂_last, ?_, by dsimp [i₂_last]; omega⟩
            simp only [h0, ↓reduceDIte]; simp only [hlt, ↓reduceDIte]; simp only [he, ↓reduceDIte]
          · left
            refine ⟨⟨j.1 - (m₂ - 1), by omega⟩, ?_, Or.inr ⟨by omega, rfl⟩⟩
            simp only [h0, ↓reduceDIte]; simp only [hlt, ↓reduceDIte]; simp only [he, ↓reduceDIte]
    intro j₁ j₂ heq
    rcases hcl j₁ with ⟨k₁, hk₁, h1⟩ | ⟨k₁, hk₁, h1⟩ <;>
    rcases hcl j₂ with ⟨k₂, hk₂, h2⟩ | ⟨k₂, hk₂, h2⟩
    · rw [hk₁, hk₂] at heq
      have hkeq := congrArg Fin.val (fc₁.hinj (Sum.inl.inj heq))
      exact Fin.ext (by omega)
    · rw [hk₁, hk₂] at heq; exact (Sum.inl_ne_inr heq).elim
    · rw [hk₁, hk₂] at heq; exact (Sum.inr_ne_inl heq).elim
    · rw [hk₁, hk₂] at heq
      have hkeq := congrArg Fin.val (fc₂.hinj (Sum.inr.inj heq))
      exact Fin.ext (by omega)
  have hφ'_cDart : ∀ j : Fin (m₁ + m₂ - 2), φ' (cDart j) = cDart (finRotate (m₁ + m₂ - 2) j) := by
    intro j
    have hrot_val := finRotate_val_eq j
    dsimp only [cDart]
    by_cases h0 : j.1 = 0
    · simp only [h0, ↓reduceDIte]
      have hrot1 : (finRotate (m₁ + m₂ - 2) j).1 = 1 := by
        rw [hrot_val, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hφ'_eq, Perm.mul_apply, hsp_b₁, hφ₀_eq]
      change Sum.inr (M₂.facePerm (fc₂.dart i₂_zero)) = _
      rw [fc₂.hstep, hrot_succ₂ 0 (by omega)]
      by_cases hm2 : m₂ = 2
      · split_ifs with h1 h2 h3
        · omega
        · omega
        · exact congrArg (fun x ↦ Sum.inr (fc₂.dart x)) (Fin.ext (by dsimp only [i₂_last]; omega))
        · omega
      · have hne0 : (finRotate (m₁ + m₂ - 2) j).1 ≠ 0 := by omega
        have hlt1 : (finRotate (m₁ + m₂ - 2) j).1 < m₂ - 1 := by omega
        simp only [hne0, hlt1, ↓reduceDIte]
        congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
    · simp only [h0, ↓reduceDIte]
      by_cases hlt : j.1 < m₂ - 1
      · simp only [hlt, ↓reduceDIte]
        have hrot_s : (finRotate (m₁ + m₂ - 2) j).1 = j.1 + 1 := by
          rw [hrot_val, Nat.mod_eq_of_lt (by omega)]
        have hne_b₂ : Sum.inr (fc₂.dart ⟨j.1, by omega⟩) ≠ b₂ := fun h ↦ by
          have hv := congrArg Fin.val (fc₂.hinj (Sum.inr.inj h))
          dsimp only [i₂_last] at hv; omega
        have hne_b₂' : Sum.inr (fc₂.dart ⟨j.1, by omega⟩) ≠ b₂' := fun h ↦ by
          have hv := congrArg Fin.val (fc₂.hinj (Sum.inr.inj h))
          dsimp only [i₂_zero] at hv; omega
        rw [hφ'_eq, Perm.mul_apply, hsp_other _ Sum.inr_ne_inl Sum.inr_ne_inl hne_b₂ hne_b₂',
          hφ₀_eq]
        change Sum.inr (M₂.facePerm (fc₂.dart ⟨j.1, by omega⟩)) = _
        rw [fc₂.hstep, hrot_succ₂ j.1 hlt]
        by_cases hnext : j.1 + 1 = m₂ - 1
        · split_ifs with h1 h2 h3
          · omega
          · omega
          · exact congrArg (fun x ↦ Sum.inr (fc₂.dart x)) (Fin.ext (by dsimp only [i₂_last]; omega))
          · omega
        · have hne0 : (finRotate (m₁ + m₂ - 2) j).1 ≠ 0 := by omega
          have hlt1 : (finRotate (m₁ + m₂ - 2) j).1 < m₂ - 1 := by omega
          simp only [hne0, hlt1, ↓reduceDIte]
          congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : j.1 = m₂ - 1
        · simp only [heq, ↓reduceDIte]
          rw [hφ'_eq, Perm.mul_apply, hsp_b₂, hφ₀_eq]
          change Sum.inl (M₁.facePerm (fc₁.dart i₁_zero)) = _
          rw [fc₁.hstep, hrot_succ₁ 0 (by omega)]
          by_cases hm1 : m₁ = 2
          · have hrot0 : (finRotate (m₁ + m₂ - 2) j).1 = 0 := by
              rw [hrot_val, show j.1 + 1 = m₁ + m₂ - 2 by omega, Nat.mod_self]
            simp only [hrot0, ↓reduceDIte]
            congr 1; congr 1; exact Fin.ext (by dsimp only [i₁_last]; omega)
          · have hrot_s : (finRotate (m₁ + m₂ - 2) j).1 = m₂ := by
              rw [hrot_val, heq, show m₂ - 1 + 1 = m₂ by omega, Nat.mod_eq_of_lt (by omega)]
            have hne0 : (finRotate (m₁ + m₂ - 2) j).1 ≠ 0 := by omega
            have hnlt : ¬ (finRotate (m₁ + m₂ - 2) j).1 < m₂ - 1 := by omega
            have hneq : (finRotate (m₁ + m₂ - 2) j).1 ≠ m₂ - 1 := by omega
            simp only [hne0, hnlt, hneq, ↓reduceDIte]
            congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [heq, ↓reduceDIte]
          have hne_b₁ : Sum.inl (fc₁.dart ⟨j.1 - (m₂ - 1), by omega⟩) ≠ b₁ := fun h ↦ by
            have hv := congrArg Fin.val (fc₁.hinj (Sum.inl.inj h))
            dsimp only [i₁_last] at hv; omega
          have hne_b₁' : Sum.inl (fc₁.dart ⟨j.1 - (m₂ - 1), by omega⟩) ≠ b₁' := fun h ↦ by
            have hv := congrArg Fin.val (fc₁.hinj (Sum.inl.inj h))
            dsimp only [i₁_zero] at hv; omega
          rw [hφ'_eq, Perm.mul_apply, hsp_other _ hne_b₁ hne_b₁' Sum.inl_ne_inr Sum.inl_ne_inr,
            hφ₀_eq]
          change Sum.inl (M₁.facePerm (fc₁.dart ⟨j.1 - (m₂ - 1), by omega⟩)) = _
          rw [fc₁.hstep, hrot_succ₁ _ (by omega)]
          by_cases hlast : j.1 + 1 = m₁ + m₂ - 2
          · have hrot0 : (finRotate (m₁ + m₂ - 2) j).1 = 0 := by
              rw [hrot_val, hlast, Nat.mod_self]
            simp only [hrot0, ↓reduceDIte]
            congr 1; congr 1; exact Fin.ext (by dsimp only [i₁_last]; omega)
          · have hrot_s : (finRotate (m₁ + m₂ - 2) j).1 = j.1 + 1 := by
              rw [hrot_val, Nat.mod_eq_of_lt (by omega)]
            have hne0 : (finRotate (m₁ + m₂ - 2) j).1 ≠ 0 := by omega
            have hnlt : ¬ (finRotate (m₁ + m₂ - 2) j).1 < m₂ - 1 := by omega
            have hneq : (finRotate (m₁ + m₂ - 2) j).1 ≠ m₂ - 1 := by omega
            simp only [hne0, hnlt, hneq, ↓reduceDIte]
            congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
  have hφ'_b₁' : φ' b₁' = b₂' := by
    rw [hφ'_eq, Perm.mul_apply, hsp_b₁', hφ₀_eq]
    change Sum.inr (M₂.facePerm (fc₂.dart i₂_last)) = b₂'
    rw [fc₂.hstep, hrot_last₂]
  have hφ'_b₂' : φ' b₂' = b₁' := by
    rw [hφ'_eq, Perm.mul_apply, hsp_b₂', hφ₀_eq]
    change Sum.inl (M₁.facePerm (fc₁.dart i₁_last)) = b₁'
    rw [fc₁.hstep, hrot_last₁]
  let P : X → Prop := fun x ↦
    (∃ i : Fin m₁, x = Sum.inl (fc₁.dart i)) ∨ (∃ i : Fin m₂, x = Sum.inr (fc₂.dart i))
  have hP_φ₀ : ∀ x, P (φ₀ x) ↔ P x := by
    intro x
    rw [hφ₀_eq]
    rcases x with d | d
    · have hval : (M₁.facePerm.sumCongr M₂.facePerm) (Sum.inl d) = Sum.inl (M₁.facePerm d) := rfl
      rw [hval]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · left
          refine ⟨(finRotate m₁)⁻¹ i, congrArg Sum.inl (M₁.facePerm.injective ?_)⟩
          rw [Sum.inl.inj hi, fc₁.hstep, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        · exact (Sum.inl_ne_inr hi).elim
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · left
          exact ⟨finRotate m₁ i, congrArg Sum.inl (by rw [Sum.inl.inj hi, fc₁.hstep])⟩
        · exact (Sum.inl_ne_inr hi).elim
    · have hval : (M₁.facePerm.sumCongr M₂.facePerm) (Sum.inr d) = Sum.inr (M₂.facePerm d) := rfl
      rw [hval]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact (Sum.inr_ne_inl hi).elim
        · right
          refine ⟨(finRotate m₂)⁻¹ i, congrArg Sum.inr (M₂.facePerm.injective ?_)⟩
          rw [Sum.inr.inj hi, fc₂.hstep, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact (Sum.inr_ne_inl hi).elim
        · right
          exact ⟨finRotate m₂ i, congrArg Sum.inr (by rw [Sum.inr.inj hi, fc₂.hstep])⟩
  have hP_iff_c : ∀ x, P x ↔ x ∈ Set.range cDart ∨ x = b₁' ∨ x = b₂' := by
    intro x
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · by_cases hi0 : i.1 = 0
        · right; left; congr 1; congr 1; exact Fin.ext hi0
        · by_cases hil : i.1 = m₁ - 1
          · left; refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only [cDart]
            split_ifs with h1 <;>
              first | exact congrArg (fun x ↦ Sum.inl (fc₁.dart x))
                        (Fin.ext (by dsimp only [i₁_last]; omega))
                    | omega
          · left; refine ⟨⟨i.1 + (m₂ - 1), by omega⟩, ?_⟩
            dsimp only [cDart]
            have h1 : i.1 + (m₂ - 1) ≠ 0 := by omega
            have h2 : ¬ i.1 + (m₂ - 1) < m₂ - 1 := by omega
            have h3 : i.1 + (m₂ - 1) ≠ m₂ - 1 := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases hi0 : i.1 = 0
        · right; right; congr 1; congr 1; exact Fin.ext hi0
        · by_cases hil : i.1 = m₂ - 1
          · left; refine ⟨⟨m₂ - 1, by omega⟩, ?_⟩
            dsimp only [cDart]; split_ifs with h1 h2 h3
            · omega
            · omega
            · exact congrArg (fun x ↦ Sum.inr (fc₂.dart x))
                (Fin.ext (by dsimp only [i₂_last]; omega))
            · exact (h3 rfl).elim
          · left; refine ⟨⟨i.1, by omega⟩, ?_⟩
            dsimp only [cDart]
            have h2 : i.1 < m₂ - 1 := by omega
            simp only [hi0, h2, ↓reduceDIte]
    · rintro (⟨j, rfl⟩ | rfl | rfl)
      · dsimp only [cDart]
        split_ifs
        · exact Or.inl ⟨i₁_last, rfl⟩
        · exact Or.inr ⟨⟨j.1, by omega⟩, rfl⟩
        · exact Or.inr ⟨i₂_last, rfl⟩
        · exact Or.inl ⟨⟨j.1 - (m₂ - 1), by omega⟩, rfl⟩
      · exact Or.inl ⟨i₁_zero, rfl⟩
      · exact Or.inr ⟨i₂_zero, rfl⟩
  have hP_φ' : ∀ x, P (φ' x) ↔ P x := by
    intro x
    rw [hP_iff_c, hP_iff_c]
    constructor
    · rintro (⟨j, hj⟩ | h1 | h2)
      · left; refine ⟨(finRotate (m₁ + m₂ - 2))⁻¹ j, ?_⟩
        apply φ'.injective
        rw [hφ'_cDart, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hj]
      · right; right; exact φ'.injective (h1.trans hφ'_b₂'.symm)
      · right; left; exact φ'.injective (h2.trans hφ'_b₁'.symm)
    · rintro (⟨j, rfl⟩ | rfl | rfl)
      · left; exact ⟨finRotate (m₁ + m₂ - 2) j, (hφ'_cDart j).symm⟩
      · right; right; exact hφ'_b₁'
      · right; left; exact hφ'_b₂'
  have hφ'_compl : ∀ x, ¬ P x → φ' x = φ₀ x := fun x hx ↦ by
    rw [hφ'_eq, Perm.mul_apply, hsp_other]
    · intro h; exact hx (Or.inl ⟨i₁_last, h⟩)
    · intro h; exact hx (Or.inl ⟨i₁_zero, h⟩)
    · intro h; exact hx (Or.inr ⟨i₂_last, h⟩)
    · intro h; exact hx (Or.inr ⟨i₂_zero, h⟩)
  have hcDart_ne_b' : ∀ j, cDart j ≠ b₁' ∧ cDart j ≠ b₂' := fun j ↦ by
    dsimp only [cDart]
    split_ifs with h0 hlt heq
    · exact ⟨fun h ↦ h1_ne (fc₁.hinj (Sum.inl.inj h)), Sum.inl_ne_inr⟩
    · exact ⟨Sum.inr_ne_inl, fun h ↦ by
        have hv := congrArg Fin.val (fc₂.hinj (Sum.inr.inj h))
        dsimp only [i₂_zero] at hv; omega⟩
    · exact ⟨Sum.inr_ne_inl, fun h ↦ h2_ne (fc₂.hinj (Sum.inr.inj h))⟩
    · exact ⟨fun h ↦ by
        have hv := congrArg Fin.val (fc₁.hinj (Sum.inl.inj h))
        dsimp only [i₁_zero] at hv; omega, Sum.inl_ne_inr⟩
  have horb_φ₀_P : orbitCount (φ₀.subtypePerm hP_φ₀) = 2 := by
    rw [orbitCount_def]
    let f : {x // P x} → Bool := fun x ↦ if ∃ i, x.1 = Sum.inl (fc₁.dart i) then false else true
    have hsame_f : ∀ x y : {x // P x}, (φ₀.subtypePerm hP_φ₀).SameCycle x y ↔ f x = f y := by
      intro x y; rw [subtypePerm_sameCycle_iff, hφ₀_eq]
      rcases x with ⟨dx, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> rcases y with ⟨dy, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · have h1 : ∃ m, (Sum.inl (fc₁.dart i) : X) = Sum.inl (fc₁.dart m) := ⟨i, rfl⟩
        have h2 : ∃ m, (Sum.inl (fc₁.dart j) : X) = Sum.inl (fc₁.dart m) := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, iff_true]
        exact (hsum_sc M₁.facePerm M₂.facePerm).1 _ _ |>.mpr (fc₁.sameCycle_dart i j)
      · have h1 : ∃ m, (Sum.inl (fc₁.dart i) : X) = Sum.inl (fc₁.dart m) := ⟨i, rfl⟩
        have h2 : ¬ ∃ m, (Sum.inr (fc₂.dart j) : X) = Sum.inl (fc₁.dart m) :=
          fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h
        simp only [f, h1, h2, ↓reduceIte, Bool.false_eq_true, iff_false]
        exact (hsum_sc M₁.facePerm M₂.facePerm).2.2 _ _
      · have h1 : ¬ ∃ m, (Sum.inr (fc₂.dart i) : X) = Sum.inl (fc₁.dart m) :=
          fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h
        have h2 : ∃ m, (Sum.inl (fc₁.dart j) : X) = Sum.inl (fc₁.dart m) := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, Bool.true_eq_false, iff_false]
        intro h; exact (hsum_sc M₁.facePerm M₂.facePerm).2.2 _ _ h.symm
      · have h1 : ¬ ∃ m, (Sum.inr (fc₂.dart i) : X) = Sum.inl (fc₁.dart m) :=
          fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h
        have h2 : ¬ ∃ m, (Sum.inr (fc₂.dart j) : X) = Sum.inl (fc₁.dart m) :=
          fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h
        simp only [f, h1, h2, ↓reduceIte, iff_true]
        exact (hsum_sc M₁.facePerm M₂.facePerm).2.1 _ _ |>.mpr (fc₂.sameCycle_dart i j)
    let e : Quotient (Perm.SameCycle.setoid (φ₀.subtypePerm hP_φ₀)) ≃ Bool :=
      Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hsame_f x y).mp h)
        ⟨fun q₁ q₂ hq ↦ by
          induction q₁ using Quotient.inductionOn with | h x =>
          induction q₂ using Quotient.inductionOn with | h y =>
          exact Quotient.sound ((hsame_f x y).mpr hq),
         fun b ↦ by
          cases b
          · refine ⟨Quotient.mk _ ⟨b₁', Or.inl ⟨i₁_zero, rfl⟩⟩, ?_⟩
            change (if ∃ i, b₁' = Sum.inl (fc₁.dart i) then false else true) = false
            have hex : ∃ i, b₁' = Sum.inl (fc₁.dart i) := ⟨i₁_zero, rfl⟩
            simp only [hex, ↓reduceIte]
          · refine ⟨Quotient.mk _ ⟨b₂', Or.inr ⟨i₂_zero, rfl⟩⟩, ?_⟩
            change (if ∃ i, b₂' = Sum.inl (fc₁.dart i) then false else true) = true
            have hnot : ¬ ∃ m, b₂' = Sum.inl (fc₁.dart m) := fun ⟨_, h⟩ ↦ Sum.inr_ne_inl h
            simp only [hnot, ↓reduceIte]⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hφ'_c_pow : ∀ (t : ℕ) (j : Fin (m₁ + m₂ - 2)),
      (φ' ^ t) (cDart j) = cDart ((finRotate (m₁ + m₂ - 2) ^ t) j) := by
    intro t j
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Perm.mul_apply, ih, hφ'_cDart, pow_succ', Perm.mul_apply]
  have hφ'_c_sc : ∀ j₁ j₂ : Fin (m₁ + m₂ - 2), φ'.SameCycle (cDart j₁) (cDart j₂) := by
    intro j₁ j₂
    have hpow_val : ∀ (t : ℕ) (x : Fin (m₁ + m₂ - 2)),
        ((finRotate (m₁ + m₂ - 2) ^ t) x).1 = (x.1 + t) % (m₁ + m₂ - 2) := by
      intro t x
      induction t with
      | zero => simp [Nat.mod_eq_of_lt x.2]
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply, finRotate_val_eq, ih, Nat.mod_add_mod, add_assoc]
    let t := (j₂.1 + (m₁ + m₂ - 2) - j₁.1) % (m₁ + m₂ - 2)
    refine ⟨t, ?_⟩
    rw [zpow_natCast, hφ'_c_pow]
    congr 1; apply Fin.ext
    rw [hpow_val, Nat.add_mod_mod]
    have h1 : (j₁.1 + (j₂.1 + (m₁ + m₂ - 2) - j₁.1)) % (m₁ + m₂ - 2) =
        (j₂.1 + (m₁ + m₂ - 2)) % (m₁ + m₂ - 2) := by congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j₂.2]
  have horb_φ'_P : orbitCount (φ'.subtypePerm hP_φ') = 2 := by
    rw [orbitCount_def]
    let f : {x // P x} → Bool := fun x ↦ if x.1 ∈ Set.range cDart then false else true
    have hsc_b' : φ'.SameCycle b₁' b₂' := ⟨1, by rw [zpow_one, hφ'_b₁']⟩
    have hnot_cb' : ∀ j, ¬ φ'.SameCycle (cDart j) b₁' ∧ ¬ φ'.SameCycle (cDart j) b₂' := fun j ↦
      ⟨fun h ↦ by obtain ⟨t, ht⟩ := h.exists_nat_pow_eq; rw [hφ'_c_pow] at ht
                  exact (hcDart_ne_b' _).1 ht,
       fun h ↦ by obtain ⟨t, ht⟩ := h.exists_nat_pow_eq; rw [hφ'_c_pow] at ht
                  exact (hcDart_ne_b' _).2 ht⟩
    have hsame_f : ∀ x y : {x // P x}, (φ'.subtypePerm hP_φ').SameCycle x y ↔ f x = f y := by
      rintro ⟨dx, hx⟩ ⟨dy, hy⟩
      rw [subtypePerm_sameCycle_iff]
      rcases (hP_iff_c dx).mp hx with ⟨i, rfl⟩ | rfl | rfl <;>
        rcases (hP_iff_c dy).mp hy with ⟨j, rfl⟩ | rfl | rfl
      · have h1 : cDart i ∈ Set.range cDart := ⟨i, rfl⟩
        have h2 : cDart j ∈ Set.range cDart := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, iff_true]
        exact hφ'_c_sc i j
      · have h1 : cDart i ∈ Set.range cDart := ⟨i, rfl⟩
        have h2 : b₁' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).1 hm
        simp only [f, h1, h2, ↓reduceIte, Bool.false_eq_true, iff_false]
        exact (hnot_cb' i).1
      · have h1 : cDart i ∈ Set.range cDart := ⟨i, rfl⟩
        have h2 : b₂' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).2 hm
        simp only [f, h1, h2, ↓reduceIte, Bool.false_eq_true, iff_false]
        exact (hnot_cb' i).2
      · have h1 : b₁' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).1 hm
        have h2 : cDart j ∈ Set.range cDart := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, Bool.true_eq_false, iff_false]
        exact fun h ↦ (hnot_cb' j).1 h.symm
      · have hnot : b₁' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).1 hm
        simp only [f, hnot, ↓reduceIte, iff_true]; exact Perm.SameCycle.rfl
      · have hnot1 : b₁' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).1 hm
        have hnot2 : b₂' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).2 hm
        simp only [f, hnot1, hnot2, ↓reduceIte, iff_true]; exact hsc_b'
      · have h1 : b₂' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).2 hm
        have h2 : cDart j ∈ Set.range cDart := ⟨j, rfl⟩
        simp only [f, h1, h2, ↓reduceIte, Bool.true_eq_false, iff_false]
        exact fun h ↦ (hnot_cb' j).2 h.symm
      · have hnot1 : b₁' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).1 hm
        have hnot2 : b₂' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).2 hm
        simp only [f, hnot1, hnot2, ↓reduceIte, iff_true]; exact hsc_b'.symm
      · have hnot : b₂' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).2 hm
        simp only [f, hnot, ↓reduceIte, iff_true]; exact Perm.SameCycle.rfl
    let e : Quotient (Perm.SameCycle.setoid (φ'.subtypePerm hP_φ')) ≃ Bool :=
      Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hsame_f x y).mp h)
        ⟨fun q₁ q₂ hq ↦ by
          induction q₁ using Quotient.inductionOn with | h x =>
          induction q₂ using Quotient.inductionOn with | h y =>
          exact Quotient.sound ((hsame_f x y).mpr hq),
         fun b ↦ by
          cases b
          · refine ⟨Quotient.mk _ ⟨cDart ⟨0, by omega⟩, (hP_iff_c _).mpr (Or.inl ⟨⟨0, by omega⟩,
              rfl⟩)⟩, ?_⟩
            change (if cDart ⟨0, by omega⟩ ∈ Set.range cDart then false else true) = false
            have hmem : cDart ⟨0, by omega⟩ ∈ Set.range cDart := ⟨⟨0, by omega⟩, rfl⟩
            simp only [hmem, ↓reduceIte]
          · refine ⟨Quotient.mk _ ⟨b₁', Or.inl ⟨i₁_zero, rfl⟩⟩, ?_⟩
            change (if b₁' ∈ Set.range cDart then false else true) = true
            have hnot : b₁' ∉ Set.range cDart := fun ⟨m, hm⟩ ↦ (hcDart_ne_b' m).1 hm
            simp only [hnot, ↓reduceIte]⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hF' : orbitCount φ' = orbitCount φ₀ := by
    have h1 := orbitCount_eq_of_eq_on_compl P hP_φ' hP_φ₀ hφ'_compl
    rw [horb_φ₀_P, horb_φ'_P] at h1
    omega
  have heuler' : dartEulerChar ρ' α' = 2 := by
    have h0 : dartEulerChar ρ₀ α' = 4 := by
      change dartEulerChar (M₁.ρ.sumCongr M₂.ρ) (M₁.α.sumCongr M₂.α) = 4
      rw [dartEuler_sumCongr, M₁.heuler, M₂.heuler]; norm_num
    rw [dartEulerChar_def] at h0 ⊢
    change (orbitCount ρ' : ℤ) - involutionEdgeCount α' + orbitCount φ' = 2
    change (orbitCount ρ₀ : ℤ) - involutionEdgeCount α' + orbitCount φ₀ = 4 at h0
    change orbitCount ρ' + 2 = orbitCount ρ₀ at hV'
    omega
  let vtx' : X → W := fun x ↦ match x with
    | Sum.inl d => f₁ (M₁.vtx d)
    | Sum.inr d => f₂ (M₂.vtx d)
  have hsurj' : Function.Surjective vtx' := fun w ↦ by
    rcases hcov w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
    · obtain ⟨d, rfl⟩ := M₁.hvtx_surj w₁; exact ⟨Sum.inl d, rfl⟩
    · obtain ⟨d, rfl⟩ := M₂.hvtx_surj w₂; exact ⟨Sum.inr d, rfl⟩
  have hsame' : ∀ x y : X, ρ'.SameCycle x y ↔ vtx' x = vtx' y := by
    intro x y
    have hsc_u0 : ∀ z, ρ₀.SameCycle z (u 0) ↔ ∃ d, z = Sum.inl d ∧ M₁.vtx d = C₁ i₁_last := by
      rintro (d | d)
      · change (M₁.ρ.sumCongr M₂.ρ).SameCycle (Sum.inl d) (Sum.inl (fc₁.dart i₁_last)) ↔ _
        rw [(hsum_sc M₁.ρ M₂.ρ).1, M₁.hvtx_sameCycle, fc₁.hvtx]
        exact ⟨fun h ↦ ⟨d, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inl.inj heq ▸ h⟩
      · exact ⟨fun h ↦ ((hsum_sc M₁.ρ M₂.ρ).2.2 _ _ h.symm).elim,
          fun ⟨_, heq, _⟩ ↦ (Sum.inr_ne_inl heq).elim⟩
    have hsc_u1 : ∀ z, ρ₀.SameCycle z (u 1) ↔ ∃ d, z = Sum.inl d ∧ M₁.vtx d = C₁ i₁_zero := by
      rintro (d | d)
      · change (M₁.ρ.sumCongr M₂.ρ).SameCycle (Sum.inl d) (Sum.inl (fc₁.dart i₁_zero)) ↔ _
        rw [(hsum_sc M₁.ρ M₂.ρ).1, M₁.hvtx_sameCycle, fc₁.hvtx]
        exact ⟨fun h ↦ ⟨d, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inl.inj heq ▸ h⟩
      · exact ⟨fun h ↦ ((hsum_sc M₁.ρ M₂.ρ).2.2 _ _ h.symm).elim,
          fun ⟨_, heq, _⟩ ↦ (Sum.inr_ne_inl heq).elim⟩
    have hsc_v0 : ∀ z, ρ₀.SameCycle z (v 0) ↔ ∃ d, z = Sum.inr d ∧ M₂.vtx d = C₂ i₂_zero := by
      rintro (d | d)
      · exact ⟨fun h ↦ ((hsum_sc M₁.ρ M₂.ρ).2.2 _ _ h).elim,
          fun ⟨_, heq, _⟩ ↦ (Sum.inl_ne_inr heq).elim⟩
      · change (M₁.ρ.sumCongr M₂.ρ).SameCycle (Sum.inr d) (Sum.inr (fc₂.dart i₂_zero)) ↔ _
        rw [(hsum_sc M₁.ρ M₂.ρ).2.1, M₂.hvtx_sameCycle, fc₂.hvtx]
        exact ⟨fun h ↦ ⟨d, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inr.inj heq ▸ h⟩
    have hsc_v1 : ∀ z, ρ₀.SameCycle z (v 1) ↔ ∃ d, z = Sum.inr d ∧ M₂.vtx d = C₂ i₂_last := by
      rintro (d | d)
      · exact ⟨fun h ↦ ((hsum_sc M₁.ρ M₂.ρ).2.2 _ _ h).elim,
          fun ⟨_, heq, _⟩ ↦ (Sum.inl_ne_inr heq).elim⟩
      · change (M₁.ρ.sumCongr M₂.ρ).SameCycle (Sum.inr d) (Sum.inr (fc₂.dart i₂_last)) ↔ _
        rw [(hsum_sc M₁.ρ M₂.ρ).2.1, M₂.hvtx_sameCycle, fc₂.hvtx]
        exact ⟨fun h ↦ ⟨d, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inr.inj heq ▸ h⟩
    constructor
    · intro hxy
      rcases hρ'_char x y hxy with h0 | ⟨i, _, hxi, hyi⟩
      · rcases x with d₁ | d₁ <;> rcases y with d₂ | d₂
        · exact congrArg f₁ ((M₁.hvtx_sameCycle d₁ d₂).mp ((hsum_sc M₁.ρ M₂.ρ).1 d₁ d₂ |>.mp h0))
        · exact ((hsum_sc M₁.ρ M₂.ρ).2.2 d₁ d₂ h0).elim
        · exact ((hsum_sc M₁.ρ M₂.ρ).2.2 d₂ d₁ h0.symm).elim
        · exact congrArg f₂ ((M₂.hvtx_sameCycle d₁ d₂).mp ((hsum_sc M₁.ρ M₂.ρ).2.1 d₁ d₂ |>.mp h0))
      · rcases hfin2 i with rfl | rfl
        · have hvx : vtx' x = f₁ (C₁ i₁_last) := by
            rcases hxi with h | h
            · obtain ⟨d, rfl, hd⟩ := (hsc_u0 x).mp h; exact congrArg f₁ hd
            · obtain ⟨d, rfl, hd⟩ := (hsc_v0 x).mp h; exact (congrArg f₂ hd).trans hmatch0.symm
          have hvy : vtx' y = f₁ (C₁ i₁_last) := by
            rcases hyi with h | h
            · obtain ⟨d, rfl, hd⟩ := (hsc_u0 y).mp h; exact congrArg f₁ hd
            · obtain ⟨d, rfl, hd⟩ := (hsc_v0 y).mp h; exact (congrArg f₂ hd).trans hmatch0.symm
          exact hvx.trans hvy.symm
        · have hvx : vtx' x = f₁ (C₁ i₁_zero) := by
            rcases hxi with h | h
            · obtain ⟨d, rfl, hd⟩ := (hsc_u1 x).mp h; exact congrArg f₁ hd
            · obtain ⟨d, rfl, hd⟩ := (hsc_v1 x).mp h; exact (congrArg f₂ hd).trans hmatch1.symm
          have hvy : vtx' y = f₁ (C₁ i₁_zero) := by
            rcases hyi with h | h
            · obtain ⟨d, rfl, hd⟩ := (hsc_u1 y).mp h; exact congrArg f₁ hd
            · obtain ⟨d, rfl, hd⟩ := (hsc_v1 y).mp h; exact (congrArg f₂ hd).trans hmatch1.symm
          exact hvx.trans hvy.symm
    · intro hv
      rcases x with d₁ | d₁ <;> rcases y with d₂ | d₂
      · have h1 : M₁.vtx d₁ = M₁.vtx d₂ := f₁.injective hv
        by_cases ha : M₁.vtx d₁ = C₁ i₁_last
        · exact (hρ'_in 0 (by decide) (Sum.inl d₁) (Or.inl ((hsc_u0 _).mpr ⟨d₁, rfl, ha⟩))).trans
            (hρ'_in 0 (by decide) (Sum.inl d₂)
              (Or.inl ((hsc_u0 _).mpr ⟨d₂, rfl, h1.symm.trans ha⟩))).symm
        · by_cases hb : M₁.vtx d₁ = C₁ i₁_zero
          · exact (hρ'_in 1 (by decide) (Sum.inl d₁) (Or.inl ((hsc_u1 _).mpr ⟨d₁, rfl, hb⟩))).trans
              (hρ'_in 1 (by decide) (Sum.inl d₂)
                (Or.inl ((hsc_u1 _).mpr ⟨d₂, rfl, h1.symm.trans hb⟩))).symm
          · have hnot : ∀ i : Fin 2, i.1 < 2 →
                ¬ ρ₀.SameCycle (Sum.inl d₁) (u i) ∧ ¬ ρ₀.SameCycle (Sum.inl d₁) (v i) :=
              fun i _ ↦ by
                rcases hfin2 i with rfl | rfl
                · exact ⟨fun h ↦ by obtain ⟨_, heq, hd⟩ := (hsc_u0 _).mp h
                                    exact ha (Sum.inl.inj heq ▸ hd), (hsum_sc _ _).2.2 _ _⟩
                · exact ⟨fun h ↦ by obtain ⟨_, heq, hd⟩ := (hsc_u1 _).mp h
                                    exact hb (Sum.inl.inj heq ▸ hd), (hsum_sc _ _).2.2 _ _⟩
            exact (hρ'_out _ _ hnot).mpr
              ((hsum_sc M₁.ρ M₂.ρ).1 d₁ d₂ |>.mpr ((M₁.hvtx_sameCycle d₁ d₂).mpr h1))
      · rcases hagree (M₁.vtx d₁) (M₂.vtx d₂) hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hρ'_in 0 (by decide) (Sum.inl d₁) (Or.inl ((hsc_u0 _).mpr ⟨d₁, rfl, h1⟩))).trans
            (hρ'_in 0 (by decide) (Sum.inr d₂) (Or.inr ((hsc_v0 _).mpr ⟨d₂, rfl, h2⟩))).symm
        · exact (hρ'_in 1 (by decide) (Sum.inl d₁) (Or.inl ((hsc_u1 _).mpr ⟨d₁, rfl, h1⟩))).trans
            (hρ'_in 1 (by decide) (Sum.inr d₂) (Or.inr ((hsc_v1 _).mpr ⟨d₂, rfl, h2⟩))).symm
      · rcases hagree (M₁.vtx d₂) (M₂.vtx d₁) hv.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hρ'_in 0 (by decide) (Sum.inr d₁) (Or.inr ((hsc_v0 _).mpr ⟨d₁, rfl, h2⟩))).trans
            (hρ'_in 0 (by decide) (Sum.inl d₂) (Or.inl ((hsc_u0 _).mpr ⟨d₂, rfl, h1⟩))).symm
        · exact (hρ'_in 1 (by decide) (Sum.inr d₁) (Or.inr ((hsc_v1 _).mpr ⟨d₁, rfl, h2⟩))).trans
            (hρ'_in 1 (by decide) (Sum.inl d₂) (Or.inl ((hsc_u1 _).mpr ⟨d₂, rfl, h1⟩))).symm
      · have h1 : M₂.vtx d₁ = M₂.vtx d₂ := f₂.injective hv
        by_cases ha : M₂.vtx d₁ = C₂ i₂_zero
        · exact (hρ'_in 0 (by decide) (Sum.inr d₁) (Or.inr ((hsc_v0 _).mpr ⟨d₁, rfl, ha⟩))).trans
            (hρ'_in 0 (by decide) (Sum.inr d₂)
              (Or.inr ((hsc_v0 _).mpr ⟨d₂, rfl, h1.symm.trans ha⟩))).symm
        · by_cases hb : M₂.vtx d₁ = C₂ i₂_last
          · exact (hρ'_in 1 (by decide) (Sum.inr d₁) (Or.inr ((hsc_v1 _).mpr ⟨d₁, rfl, hb⟩))).trans
              (hρ'_in 1 (by decide) (Sum.inr d₂)
                (Or.inr ((hsc_v1 _).mpr ⟨d₂, rfl, h1.symm.trans hb⟩))).symm
          · have hnot : ∀ i : Fin 2, i.1 < 2 →
                ¬ ρ₀.SameCycle (Sum.inr d₁) (u i) ∧ ¬ ρ₀.SameCycle (Sum.inr d₁) (v i) :=
              fun i _ ↦ by
                rcases hfin2 i with rfl | rfl
                · exact ⟨fun h ↦ (hsum_sc _ _).2.2 _ _ h.symm, fun h ↦ by
                    obtain ⟨_, heq, hd⟩ := (hsc_v0 _).mp h; exact ha (Sum.inr.inj heq ▸ hd)⟩
                · exact ⟨fun h ↦ (hsum_sc _ _).2.2 _ _ h.symm, fun h ↦ by
                    obtain ⟨_, heq, hd⟩ := (hsc_v1 _).mp h; exact hb (Sum.inr.inj heq ▸ hd)⟩
            exact (hρ'_out _ _ hnot).mpr
              ((hsum_sc M₁.ρ M₂.ρ).2.1 d₁ d₂ |>.mpr ((M₂.hvtx_sameCycle d₁ d₂).mpr h1))
  have hα'_inv : Function.Involutive α' := by
    rintro (d | d)
    · exact congrArg Sum.inl (M₁.hα d)
    · exact congrArg Sum.inr (M₂.hα d)
  let Hgr : SimpleGraph W :=
    { Adj := fun a b ↦ a ≠ b ∧ ((∃ u₁ v₁, M₁.toSimpleGraph.Adj u₁ v₁ ∧ f₁ u₁ = a ∧ f₁ v₁ = b) ∨
        (∃ u₂ v₂, M₂.toSimpleGraph.Adj u₂ v₂ ∧ f₂ u₂ = a ∧ f₂ v₂ = b))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp
        (fun ⟨u₁, v₁, hadj, h1, h2⟩ ↦ ⟨v₁, u₁, hadj.symm, h2, h1⟩)
        (fun ⟨u₂, v₂, hadj, h1, h2⟩ ↦ ⟨v₂, u₂, hadj.symm, h2, h1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hHgr_conn : Hgr.Connected := by
    have hneW : Nonempty W := ⟨f₁ (C₁ i₁_last)⟩
    let w₀ : W := f₁ (C₁ i₁_last)
    have hreach1 : ∀ u₁ : W₁, Hgr.Reachable (f₁ u₁) w₀ := fun u₁ ↦ by
      obtain ⟨p⟩ := M₁.connected_toSimpleGraph u₁ (C₁ i₁_last)
      exact ⟨p.map (⟨f₁, fun {a b} hab ↦
        ⟨fun h ↦ hab.ne (f₁.injective h), Or.inl ⟨a, b, hab, rfl, rfl⟩⟩⟩ : M₁.toSimpleGraph →g Hgr)⟩
    have hreach2 : ∀ u₂ : W₂, Hgr.Reachable (f₂ u₂) w₀ := fun u₂ ↦ by
      obtain ⟨p⟩ := M₂.connected_toSimpleGraph u₂ (C₂ i₂_zero)
      rw [show w₀ = f₂ (C₂ i₂_zero) from hmatch0]
      exact ⟨p.map (⟨f₂, fun {a b} hab ↦
        ⟨fun h ↦ hab.ne (f₂.injective h), Or.inr ⟨a, b, hab, rfl, rfl⟩⟩⟩ : M₂.toSimpleGraph →g Hgr)⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : Hgr.Reachable a w₀ := by
      rcases hcov a with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · exact hreach1 u₁
      · exact hreach2 u₂
    have hb : Hgr.Reachable b w₀ := by
      rcases hcov b with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · exact hreach1 u₁
      · exact hreach2 u₂
    exact ha.trans hb.symm
  have hconn' : IsPretransitive (Subgroup.closure ({ρ', α'} : Set (Perm X))) X :=
    isPretransitive_of_connected_covered hsame' hHgr_conn fun a b ⟨_, hab⟩ ↦ by
      rcases hab with ⟨u₁, v₁, ⟨_, d, h1, h2⟩, rfl, rfl⟩ | ⟨u₂, v₂, ⟨_, d, h1, h2⟩, rfl, rfl⟩
      · exact ⟨Sum.inl d, congrArg f₁ h1, congrArg f₁ h2⟩
      · exact ⟨Sum.inr d, congrArg f₂ h1, congrArg f₂ h2⟩
  have _ : Nonempty X := ⟨Sum.inl ⟨0, M₁.hn⟩⟩
  let M : Q4CMap W :=
    Q4CMap.ofPerm ρ' α' vtx' hα'_inv hconn' hsurj' hsame' heuler'
  let e : X ≃ Fin M.n := Fintype.equivFin X
  have hρ_e : ∀ x, M.ρ (e x) = e (ρ' x) := fun x ↦ by
    change e (ρ' (e.symm (e x))) = e (ρ' x); rw [e.symm_apply_apply]
  have hα_e : ∀ x, M.α (e x) = e (α' x) := fun x ↦ by
    change e (α' (e.symm (e x))) = e (α' x); rw [e.symm_apply_apply]
  have hv_e : ∀ x, M.vtx (e x) = vtx' x := fun x ↦ by
    change vtx' (e.symm (e x)) = vtx' x; rw [e.symm_apply_apply]
  let ι₁ : Fin M₁.n ↪ Fin M.n := Function.Embedding.inl.trans e.toEmbedding
  let ι₂ : Fin M₂.n ↪ Fin M.n := Function.Embedding.inr.trans e.toEmbedding
  have hf_e : ∀ x : X, M.facePerm (e x) = e (φ' x) := fun x ↦ by
    rw [facePerm_def, Perm.mul_apply, hρ_e, hα_e]; rfl
  have hf_pow_e : ∀ (t : ℤ) (x : X), (M.facePerm ^ t) (e x) = e ((φ' ^ t) x) := by
    intro t
    have hinv_e : ∀ z : X, M.facePerm⁻¹ (e z) = e (φ'⁻¹ z) := fun z ↦ by
      apply M.facePerm.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hf_e,
        ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    induction t using Int.induction_on with
    | zero => intro _; rfl
    | succ t ih =>
      intro x; rw [add_comm (t : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
        ih, hf_e]
    | pred t ih =>
      intro x; rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, zpow_add, Perm.mul_apply,
        Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih, hinv_e]
  have hsc_e : ∀ x y : X, M.facePerm.SameCycle (e x) (e y) ↔ φ'.SameCycle x y := fun x y ↦
    ⟨fun ⟨t, ht⟩ ↦ ⟨t, e.injective (by rwa [hf_pow_e] at ht)⟩,
     fun ⟨t, ht⟩ ↦ ⟨t, by rw [hf_pow_e, ht]⟩⟩
  let fc : M.FaceCycle C_new :=
    { dart := fun j ↦ e (cDart j)
      hstep := fun j ↦ by rw [hf_e, hφ'_cDart]
      hvtx := fun j ↦ by
        rw [hv_e]
        dsimp only [cDart, C_new]
        by_cases h0 : j.1 = 0
        · have hlt0 : 0 < m₂ - 1 := by omega
          simp only [h0, hlt0, ↓reduceDIte]
          change f₁ (M₁.vtx (fc₁.dart i₁_last)) = f₂ (C₂ i₂_zero)
          rw [fc₁.hvtx, hmatch0]
        · simp only [h0, ↓reduceDIte]
          by_cases hlt : j.1 < m₂ - 1
          · simp only [hlt, ↓reduceDIte]
            exact congrArg f₂ (fc₂.hvtx ⟨j.1, by omega⟩)
          · simp only [hlt, ↓reduceDIte]
            by_cases heq : j.1 = m₂ - 1
            · simp only [heq, ↓reduceDIte, ↓reduceIte]
              exact congrArg f₂ (fc₂.hvtx i₂_last)
            · simp only [heq, ↓reduceDIte, ↓reduceIte]
              exact congrArg f₁ (fc₁.hvtx ⟨j.1 - (m₂ - 1), by omega⟩)
      hinj := fun j₁ j₂ h ↦ hcDart_inj (e.injective h) }
  have hnotP_1 : ∀ d, ¬ M₁.facePerm.SameCycle (fc₁.dart i₁_zero) d → ¬ P (Sum.inl d) := by
    rintro d hd (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hd (by rw [Sum.inl.inj hi]; exact fc₁.sameCycle_dart i₁_zero i)
    · exact Sum.inl_ne_inr hi
  have hnotP_2 : ∀ d, ¬ M₂.facePerm.SameCycle (fc₂.dart i₂_zero) d → ¬ P (Sum.inr d) := by
    rintro d hd (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Sum.inr_ne_inl hi
    · exact hd (by rw [Sum.inr.inj hi]; exact fc₂.sameCycle_dart i₂_zero i)
  have hφ'_sc_compl : ∀ x y : X, ¬ P x → (φ'.SameCycle x y ↔ φ₀.SameCycle x y) := by
    intro x y hx
    have hpow : ∀ t : ℕ, (φ' ^ t) x = (φ₀ ^ t) x ∧ ¬ P ((φ₀ ^ t) x) := by
      intro t
      induction t with
      | zero => exact ⟨rfl, hx⟩
      | succ t ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
        exact ⟨hφ'_compl _ ih.2, fun h ↦ ih.2 ((hP_φ₀ _).mp h)⟩
    constructor
    · intro h; obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
      exact ⟨t, by rw [zpow_natCast, ← (hpow t).1, ht]⟩
    · intro h; obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
      exact ⟨t, by rw [zpow_natCast, (hpow t).1, ht]⟩
  refine ⟨M, fc, ι₁, ι₂,
    fun d₁ d₂ h ↦ Sum.inl_ne_inr (e.injective h),
    fun d ↦ hv_e (Sum.inl d), fun d ↦ hv_e (Sum.inr d),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u₁ v₁ ⟨hne, d, h1, h2⟩
    refine ⟨fun h ↦ hne (f₁.injective h), ι₁ d,
      (by rw [show ι₁ d = e (Sum.inl d) from rfl, hv_e]; exact congrArg f₁ h1), ?_⟩
    change M.vtx (M.α (e (Sum.inl d))) = f₁ v₁
    rw [hα_e, hv_e]; exact congrArg f₁ h2
  · rintro u₂ v₂ ⟨hne, d, h1, h2⟩
    refine ⟨fun h ↦ hne (f₂.injective h), ι₂ d,
      (by rw [show ι₂ d = e (Sum.inr d) from rfl, hv_e]; exact congrArg f₂ h1), ?_⟩
    change M.vtx (M.α (e (Sum.inr d))) = f₂ v₂
    rw [hα_e, hv_e]; exact congrArg f₂ h2
  · intro d hd
    have hnp := hnotP_1 d hd
    constructor
    · intro hsc
      rw [fc.sameCycle_iff] at hsc
      obtain ⟨j, hj⟩ := hsc
      have h1 : cDart j = Sum.inl d := e.injective hj
      exact hnp ((hP_iff_c _).mpr (Or.inl ⟨j, h1⟩))
    · ext w
      simp only [mem_faceVerts_iff, Set.mem_image]
      constructor
      · rintro ⟨z, hsc, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective z
        have hsc' : φ₀.SameCycle (Sum.inl d) x :=
          (hφ'_sc_compl _ _ hnp).mp ((hsc_e _ _).mp hsc)
        rw [hφ₀_eq] at hsc'
        rcases x with d' | d'
        · exact ⟨M₁.vtx d', ⟨d', (hsum_sc M₁.facePerm M₂.facePerm).1 d d' |>.mp hsc', rfl⟩,
            (hv_e (Sum.inl d')).symm⟩
        · exact ((hsum_sc M₁.facePerm M₂.facePerm).2.2 d d' hsc').elim
      · rintro ⟨w₁, ⟨d', hsc', rfl⟩, rfl⟩
        refine ⟨e (Sum.inl d'), (hsc_e _ _).mpr ((hφ'_sc_compl _ _ hnp).mpr ?_), hv_e (Sum.inl d')⟩
        rw [hφ₀_eq]; exact (hsum_sc M₁.facePerm M₂.facePerm).1 d d' |>.mpr hsc'
  · intro d₁ d₂ hd₁
    change M.facePerm.SameCycle (e (Sum.inl d₁)) (e (Sum.inl d₂)) ↔ _
    rw [hsc_e, hφ'_sc_compl _ _ (hnotP_1 d₁ hd₁), hφ₀_eq, (hsum_sc M₁.facePerm M₂.facePerm).1]
  · intro d hd
    have hnp := hnotP_2 d hd
    constructor
    · intro hsc
      rw [fc.sameCycle_iff] at hsc
      obtain ⟨j, hj⟩ := hsc
      have h1 : cDart j = Sum.inr d := e.injective hj
      exact hnp ((hP_iff_c _).mpr (Or.inl ⟨j, h1⟩))
    · ext w
      simp only [mem_faceVerts_iff, Set.mem_image]
      constructor
      · rintro ⟨z, hsc, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective z
        have hsc' : φ₀.SameCycle (Sum.inr d) x :=
          (hφ'_sc_compl _ _ hnp).mp ((hsc_e _ _).mp hsc)
        rw [hφ₀_eq] at hsc'
        rcases x with d' | d'
        · exact ((hsum_sc M₁.facePerm M₂.facePerm).2.2 d' d hsc'.symm).elim
        · exact ⟨M₂.vtx d', ⟨d', (hsum_sc M₁.facePerm M₂.facePerm).2.1 d d' |>.mp hsc', rfl⟩,
            (hv_e (Sum.inr d')).symm⟩
      · rintro ⟨w₂, ⟨d', hsc', rfl⟩, rfl⟩
        refine ⟨e (Sum.inr d'), (hsc_e _ _).mpr ((hφ'_sc_compl _ _ hnp).mpr ?_), hv_e (Sum.inr d')⟩
        rw [hφ₀_eq]; exact (hsum_sc M₁.facePerm M₂.facePerm).2.1 d d' |>.mpr hsc'
  · intro d₁ d₂ hd₁
    change M.facePerm.SameCycle (e (Sum.inr d₁)) (e (Sum.inr d₂)) ↔ _
    rw [hsc_e, hφ'_sc_compl _ _ (hnotP_2 d₁ hd₁), hφ₀_eq, (hsum_sc M₁.facePerm M₂.facePerm).2.1]
  · intro d₁ d₂ hd₁ _ hsc
    change M.facePerm.SameCycle (e (Sum.inl d₁)) (e (Sum.inr d₂)) at hsc
    have h1 := (hφ'_sc_compl _ _ (hnotP_1 d₁ hd₁)).mp ((hsc_e _ _).mp hsc)
    rw [hφ₀_eq] at h1
    exact (hsum_sc M₁.facePerm M₂.facePerm).2.2 _ _ h1

end Q4CMap

end SimpleGraph
