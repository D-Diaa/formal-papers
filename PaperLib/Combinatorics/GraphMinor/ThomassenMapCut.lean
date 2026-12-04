module

public import PaperLib.Combinatorics.GraphMinor.ThomassenMapSwap
public import PaperLib.Combinatorics.GraphMinor.ThomassenPlanarMinor

/-!
# Planar Map Cycle Cutting and Empty Triangles

This module develops Jordan-curve cutting along a simple cycle in a combinatorial sphere map:
- `Q4CMap.exists_cutCycle` (splitting a sphere map along a simple `k`-cycle into two sphere maps
  meeting along the cycle);
- `Q4CMap.isEmptyTriangleFace_of_no_interior_vertices` (an empty triangle in a simple sphere map
  is literally a 3-face with consecutive darts around every corner).
-/

@[expose] public section

namespace SimpleGraph

open Equiv MulAction TauCeti

namespace Q4CMap

variable {W : Type*}

/-- Jordan-curve cycle cutting: given a simple `k`-cycle (`k ≥ 2`) in a `Q4CMap`, cuts the map
along the cycle into two sphere maps `M_L` (on `V_L`) and `M_R` (on `V_R`) meeting exactly along
`Set.range C`, with new faces tracing `C` and `C ∘ Fin.rev`, partitioning the edges and preserving
every original face intact on its side. If `M.IsSimple` and `k = 3`, having no interior vertices
on one side forces the cycle to be an empty triangle face of `M`. -/
theorem exists_cutCycle (M : Q4CMap W) {k : ℕ} (hk : 2 ≤ k)
    {C : Fin k → W} (hC : Function.Injective C)
    (a b : Fin k → Fin M.n)
    (hα : ∀ i, M.α (a i) = b (finRotate k i))
    (hvtx_a : ∀ i, M.vtx (a i) = C i)
    (hvtx_b : ∀ i, M.vtx (b i) = C i) :
    ∃ (V_L V_R : Set W)
      (hCL : ∀ i, C i ∈ V_L) (hCR : ∀ i, C i ∈ V_R)
      (M_L : Q4CMap V_L) (M_R : Q4CMap V_R)
      (fc_L : M_L.FaceCycle (fun i ↦ ⟨C i, hCL i⟩))
      (fc_R : M_R.FaceCycle (fun i ↦ ⟨C (Fin.rev i), hCR (Fin.rev i)⟩))
      (toLR : Fin M.n → Fin M_L.n ⊕ Fin M_R.n),
      V_L ∪ V_R = Set.univ ∧ V_L ∩ V_R = Set.range C ∧
      (∀ u v : V_L, M_L.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj u.1 v.1) ∧
      (∀ u v : V_R, M_R.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj u.1 v.1) ∧
      (∀ u v : W, M.toSimpleGraph.Adj u v →
        (∃ hu hv, M_L.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ hu hv, M_R.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩)) ∧
      Function.Injective toLR ∧
      (∀ d dL, toLR d = Sum.inl dL →
        (M_L.vtx dL).1 = M.vtx d ∧
        ¬ M_L.facePerm.SameCycle (fc_L.dart ⟨0, by omega⟩) dL ∧
        toLR (M.facePerm d) = Sum.inl (M_L.facePerm dL)) ∧
      (∀ d dR, toLR d = Sum.inr dR →
        (M_R.vtx dR).1 = M.vtx d ∧
        ¬ M_R.facePerm.SameCycle (fc_R.dart ⟨0, by omega⟩) dR ∧
        toLR (M.facePerm d) = Sum.inr (M_R.facePerm dR)) ∧
      (M.IsSimple → k = 3 → V_R = Set.range C → ∀ i, M.ρ (b i) = a i) ∧
      (M.IsSimple → k = 3 → V_L = Set.range C → ∀ i, M.ρ (a i) = b i) ∧
      ((∀ i, a i ≠ b i) →
        (∀ i, toLR (a i) = Sum.inl (M_L.α (fc_L.dart (finRotate k i)))) ∧
        (∀ d dL, toLR d = Sum.inl dL → (∀ i, d ≠ a i) →
          toLR (M.α d) = Sum.inl (M_L.α dL)) ∧
        (∀ d dR, toLR d = Sum.inr dR → (∀ i, d ≠ b i) →
          toLR (M.α d) = Sum.inr (M_R.α dR))) ∧
      (∀ i, toLR (b i) = Sum.inr (M_R.α (fc_R.dart (Fin.rev ((finRotate k)⁻¹ i))))) := by
  classical
  obtain ⟨M_k, ι, tr, p_raw, q_raw, hpq_out, hp_inj, hq_inj, hpq_ne, hcov_k,
    hv_k, hvpq_k, hα_k, hαpq_k, hρpq_k, hρq_k, hρd_k, hfdig_k,
    hvtr_k, hftr_k, htr_av_k, htr_b_k, htr_ne_k, hgr_k⟩ :=
    M.exists_doubleCycle hk hC a b hα hvtx_a hvtx_b k le_rfl
  let p : Fin k → Fin M_k.n := fun i ↦ p_raw i i.2
  let q' : Fin k → Fin M_k.n := fun i ↦ q_raw ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2
  let u : Fin k → Fin M_k.n := fun i ↦ ι (b i)
  have hu_inj : Function.Injective u := fun i j h ↦
    hC (by rw [← hvtx_b i, ← hvtx_b j, ι.injective h])
  have hp_inj' : Function.Injective p := fun i j h ↦ hp_inj i i.2 j j.2 h
  have hup_ne : ∀ i j, u i ≠ p j := fun i j h ↦ (hpq_out j j.2).1 ⟨b i, h⟩
  have huv_ne : ∀ i, u i ≠ p i := fun i ↦ hup_ne i i
  have hvu : ∀ i, M_k.vtx (u i) = C i := fun i ↦ by rw [hv_k, hvtx_b]
  have hvp : ∀ i, M_k.vtx (p i) = C i := fun i ↦ (hvpq_k i i.2).1
  have hvq' : ∀ i, M_k.vtx (q' i) = C i := fun i ↦ by
    have h1 := (hvpq_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).2
    have h2 : finRotate k ((finRotate k)⁻¹ i) = i := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rwa [h2] at h1
  have hup_sc : ∀ i, M_k.ρ.SameCycle (u i) (p i) := fun i ↦
    (M_k.hvtx_sameCycle (u i) (p i)).mpr ((hvu i).trans (hvp i).symm)
  have hu_disj : ∀ i j, i ≠ j → ¬ M_k.ρ.SameCycle (u i) (u j) := fun i j hij hsc ↦
    hij (hC (by rw [← hvu i, ← hvu j]; exact (M_k.hvtx_sameCycle _ _).mp hsc))
  let sp : Perm (Fin M_k.n) := swapProd u p k le_rfl
  let ρ' : Perm (Fin M_k.n) := M_k.ρ * sp
  let α' : Perm (Fin M_k.n) := M_k.α
  let φ' : Perm (Fin M_k.n) := α' * ρ'
  obtain ⟨hV', hρ'_out, hρ'_le, hρ'_not, hρ'_cov⟩ :=
    orbitCount_mul_swapProd_split M_k.ρ u p huv_ne hup_sc hu_disj k le_rfl
  have hsp_u : ∀ i, sp (u i) = p i := fun i ↦ swapProd_apply_u hu_inj hp_inj' hup_ne k le_rfl i i.2
  have hsp_p : ∀ i, sp (p i) = u i := fun i ↦ swapProd_apply_v hu_inj hp_inj' hup_ne k le_rfl i i.2
  have hsp_other : ∀ d, (∀ i, d ≠ u i ∧ d ≠ p i) → sp d = d :=
    fun d hd ↦ swapProd_apply_other k le_rfl d (fun i _ ↦ hd i)
  have hφ'_eq : φ' = M_k.facePerm * sp := by simp [φ', α', ρ', facePerm_def, mul_assoc]
  have hfp_p : ∀ i, M_k.facePerm (p i) = u (finRotate k i) := fun i ↦ (hfdig_k i i.2).1
  have hfp_u : ∀ i, M_k.facePerm (u i) = p ((finRotate k)⁻¹ i) := fun i ↦ by
    have h1 := (hfdig_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).2
    have h2 : finRotate k ((finRotate k)⁻¹ i) = i := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    rwa [h2] at h1
  have hφ'_u : ∀ i, φ' (u i) = u (finRotate k i) := fun i ↦ by
    rw [hφ'_eq, Perm.mul_apply, hsp_u, hfp_p]
  have hφ'_p : ∀ i, φ' (p i) = p ((finRotate k)⁻¹ i) := fun i ↦ by
    rw [hφ'_eq, Perm.mul_apply, hsp_p, hfp_u]
  let P : Fin M_k.n → Prop := fun d ↦ d ∈ Set.range u ∨ d ∈ Set.range p
  have hrot_inv : ∀ i : Fin k, finRotate k ((finRotate k)⁻¹ i) = i := fun i ↦ by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinv_rot : ∀ i : Fin k, (finRotate k)⁻¹ (finRotate k i) = i := fun i ↦ by
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hP_mk : ∀ d, P (M_k.facePerm d) ↔ P d := by
    intro d
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · right; refine ⟨(finRotate k)⁻¹ i, ?_⟩
        apply M_k.facePerm.injective
        rw [hfp_p, hrot_inv, hi]
      · left; refine ⟨finRotate k i, ?_⟩
        apply M_k.facePerm.injective
        rw [hfp_u, hinv_rot, hi]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · right; exact ⟨(finRotate k)⁻¹ i, (hfp_u i).symm⟩
      · left; exact ⟨finRotate k i, (hfp_p i).symm⟩
  have hP_φ' : ∀ d, P (φ' d) ↔ P d := by
    intro d
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · left; refine ⟨(finRotate k)⁻¹ i, ?_⟩
        apply φ'.injective
        rw [hφ'_u, hrot_inv, hi]
      · right; refine ⟨finRotate k i, ?_⟩
        apply φ'.injective
        rw [hφ'_p, hinv_rot, hi]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · left; exact ⟨finRotate k i, (hφ'_u i).symm⟩
      · right; exact ⟨(finRotate k)⁻¹ i, (hφ'_p i).symm⟩
  have hφ'_compl : ∀ d, ¬ P d → φ' d = M_k.facePerm d := by
    intro d hd
    rw [hφ'_eq, Perm.mul_apply, hsp_other]
    intro i
    exact ⟨fun h ↦ hd (Or.inl ⟨i, h.symm⟩), fun h ↦ hd (Or.inr ⟨i, h.symm⟩)⟩
  have horb_mk_P : orbitCount (M_k.facePerm.subtypePerm hP_mk) = k := by
    let eP : Fin k ⊕ Fin k ≃ {d // P d} :=
      Equiv.ofBijective
        (fun x ↦ match x with
          | Sum.inl i => ⟨u i, Or.inl ⟨i, rfl⟩⟩
          | Sum.inr i => ⟨p i, Or.inr ⟨i, rfl⟩⟩)
        ⟨by
          rintro (i | i) (j | j) h
          · exact congrArg Sum.inl (hu_inj (congrArg Subtype.val h))
          · exact (hup_ne i j (congrArg Subtype.val h)).elim
          · exact (hup_ne j i (congrArg Subtype.val h).symm).elim
          · exact congrArg Sum.inr (hp_inj' (congrArg Subtype.val h)),
         by
          rintro ⟨d, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
          · exact ⟨Sum.inl i, rfl⟩
          · exact ⟨Sum.inr i, rfl⟩⟩
    rw [orbitCount_def]
    have hbij : Nonempty (Quotient (Perm.SameCycle.setoid (M_k.facePerm.subtypePerm hP_mk)) ≃
        Fin k) := by
      let f : {d // P d} → Fin k := fun x ↦
        match eP.symm x with
        | Sum.inl i => (finRotate k)⁻¹ i
        | Sum.inr i => i
      have hf_eq_u : ∀ i, f ⟨u i, Or.inl ⟨i, rfl⟩⟩ = (finRotate k)⁻¹ i := fun i ↦ by
        have : eP.symm ⟨u i, Or.inl ⟨i, rfl⟩⟩ = Sum.inl i := eP.symm_apply_apply (Sum.inl i)
        simp [f, this]
      have hf_eq_p : ∀ i, f ⟨p i, Or.inr ⟨i, rfl⟩⟩ = i := fun i ↦ by
        have : eP.symm ⟨p i, Or.inr ⟨i, rfl⟩⟩ = Sum.inr i := eP.symm_apply_apply (Sum.inr i)
        simp [f, this]
      have hsame_f : ∀ x y : {d // P d},
          (M_k.facePerm.subtypePerm hP_mk).SameCycle x y ↔ f x = f y := by
        intro x y
        rw [subtypePerm_sameCycle_iff]
        have hstep_p : ∀ i, M_k.facePerm (p i) = u (finRotate k i) ∧
            M_k.facePerm (u (finRotate k i)) = p i := fun i ↦
          ⟨hfp_p i, by rw [hfp_u, hinv_rot]⟩
        have hpow_p : ∀ (t : ℤ) (i : Fin k),
            (M_k.facePerm ^ t) (p i) = p i ∨ (M_k.facePerm ^ t) (p i) = u (finRotate k i) := by
          intro t i
          induction t using Int.induction_on with
          | zero => left; rfl
          | succ t ih =>
            rw [add_comm (t : ℤ) 1, zpow_one_add, Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, (hstep_p i).1]
            · left; rw [h, (hstep_p i).2]
          | pred t ih =>
            rw [show (-↑t - 1 : ℤ) = -1 + (-↑t) by ring, zpow_add, Perm.mul_apply, zpow_neg_one]
            rcases ih with h | h
            · right; rw [h]; apply M_k.facePerm.injective
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, (hstep_p i).2]
            · left; rw [h]; apply M_k.facePerm.injective
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, (hstep_p i).1]
        have hto_p : ∀ z : {d // P d}, M_k.facePerm.SameCycle (p (f z)) z.1 := by
          rintro ⟨d, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
          · rw [hf_eq_u]; exact ⟨1, by rw [zpow_one, hfp_p, hrot_inv]⟩
          · rw [hf_eq_p]
        constructor
        · intro hxy
          have hpp : M_k.facePerm.SameCycle (p (f x)) (p (f y)) :=
            (hto_p x).trans (hxy.trans (hto_p y).symm)
          obtain ⟨t, ht⟩ := hpp
          rcases hpow_p t (f x) with h | h
          · exact hp_inj' (h.symm.trans ht)
          · exact (hup_ne (finRotate k (f x)) (f y) (h.symm.trans ht)).elim
        · intro hfeq
          exact (hto_p x).symm.trans (hfeq ▸ hto_p y)
      refine ⟨Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hsame_f x y).mp h) ⟨?_, ?_⟩⟩
      · intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with | h x =>
        induction q₂ using Quotient.inductionOn with | h y =>
        exact Quotient.sound ((hsame_f x y).mpr hq)
      · intro i
        exact ⟨Quotient.mk _ ⟨p i, Or.inr ⟨i, rfl⟩⟩, hf_eq_p i⟩
    obtain ⟨e⟩ := hbij
    rw [Nat.card_congr e, Nat.card_fin]
  have hφ'_u_pow : ∀ (t : ℕ) (i : Fin k), (φ' ^ t) (u i) = u ((finRotate k ^ t) i) := by
    intro t i
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, ih, hφ'_u, pow_succ', Perm.mul_apply]
  have hφ'_p_pow : ∀ (t : ℕ) (i : Fin k), (φ' ^ t) (p i) = p (((finRotate k)⁻¹ ^ t) i) := by
    intro t i
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, ih, hφ'_p, pow_succ', Perm.mul_apply]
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
    have hk0 : 0 < k := by omega
    have h1 : (i.1 + (j.1 + k - i.1)) % k = (j.1 + k) % k := by
      congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hφ'_u_sc : ∀ i j : Fin k, φ'.SameCycle (u i) (u j) := fun i j ↦ by
    obtain ⟨t, ht⟩ := hrot_trans i j
    exact ⟨t, by rw [zpow_natCast, hφ'_u_pow, ht]⟩
  have hφ'_p_sc : ∀ i j : Fin k, φ'.SameCycle (p i) (p j) := fun i j ↦ by
    obtain ⟨t, ht⟩ := hrot_trans j i
    have h1 : (φ' ^ t) (p i) = p j := by
      rw [hφ'_p_pow, ← ht]
      congr 1
      have : ((finRotate k)⁻¹ ^ t) * (finRotate k ^ t) = 1 := by
        rw [inv_pow, inv_mul_cancel]
      rw [← Perm.mul_apply, this, Perm.one_apply]
    exact ⟨t, by rw [zpow_natCast, h1]⟩
  have hφ'_not_up : ∀ i j : Fin k, ¬ φ'.SameCycle (u i) (p j) := by
    intro i j hsc
    obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
    rw [hφ'_u_pow] at ht
    exact hup_ne _ j ht
  have horb_φ'_P : orbitCount (φ'.subtypePerm hP_φ') = 2 := by
    rw [orbitCount_def]
    let f : {d // P d} → Bool := fun x ↦ if x.1 ∈ Set.range u then false else true
    have hfu : ∀ i, f ⟨u i, Or.inl ⟨i, rfl⟩⟩ = false := fun i ↦ by
      simp [f]
    have hfp : ∀ i, f ⟨p i, Or.inr ⟨i, rfl⟩⟩ = true := fun i ↦ by
      have hnot : p i ∉ Set.range u := fun ⟨m, hm⟩ ↦ hup_ne m i hm
      simp only [f, hnot, ↓reduceIte]
    have hsame_f : ∀ x y : {d // P d},
        (φ'.subtypePerm hP_φ').SameCycle x y ↔ f x = f y := by
      intro x y
      rw [subtypePerm_sameCycle_iff]
      rcases x with ⟨dx, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> rcases y with ⟨dy, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · rw [hfu i, hfu j]; exact ⟨fun _ ↦ rfl, fun _ ↦ hφ'_u_sc i j⟩
      · rw [hfu i, hfp j]
        exact ⟨fun h ↦ (hφ'_not_up i j h).elim, fun h ↦ Bool.noConfusion h⟩
      · rw [hfp i, hfu j]
        exact ⟨fun h ↦ (hφ'_not_up j i h.symm).elim, fun h ↦ Bool.noConfusion h⟩
      · rw [hfp i, hfp j]; exact ⟨fun _ ↦ rfl, fun _ ↦ hφ'_p_sc i j⟩
    let i0 : Fin k := ⟨0, by omega⟩
    let e : Quotient (Perm.SameCycle.setoid (φ'.subtypePerm hP_φ')) ≃ Bool :=
      Equiv.ofBijective (Quotient.lift f fun x y h ↦ (hsame_f x y).mp h)
        ⟨fun q₁ q₂ hq ↦ by
          induction q₁ using Quotient.inductionOn with | h x =>
          induction q₂ using Quotient.inductionOn with | h y =>
          exact Quotient.sound ((hsame_f x y).mpr hq),
         fun b ↦ by
          cases b
          · exact ⟨Quotient.mk _ ⟨u i0, Or.inl ⟨i0, rfl⟩⟩, hfu i0⟩
          · exact ⟨Quotient.mk _ ⟨p i0, Or.inr ⟨i0, rfl⟩⟩, hfp i0⟩⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hF' : orbitCount φ' + k = orbitCount M_k.facePerm + 2 := by
    have h1 := orbitCount_eq_of_eq_on_compl P hP_φ' hP_mk hφ'_compl
    rw [horb_mk_P, horb_φ'_P] at h1
    exact h1
  have heuler' : dartEulerChar ρ' α' = 4 := by
    have h0 := M_k.heuler
    rw [dartEulerChar_def] at h0 ⊢
    change (orbitCount ρ' : ℤ) - involutionEdgeCount M_k.α + orbitCount φ' = 4
    change (orbitCount M_k.ρ : ℤ) - involutionEdgeCount M_k.α + orbitCount M_k.facePerm = 2 at h0
    change orbitCount ρ' = orbitCount M_k.ρ + k at hV'
    omega
  let H := Subgroup.closure ({ρ', α'} : Set (Perm (Fin M_k.n)))
  have hρ'H : ρ' ∈ H := Subgroup.subset_closure (by simp)
  have hα'H : α' ∈ H := Subgroup.subset_closure (by simp)
  have hφ'H : φ' ∈ H := mul_mem hα'H hρ'H
  let i₀ : Fin k := ⟨0, by omega⟩
  let D_L : Fin M_k.n → Prop := fun d ↦ ∃ g : H, g • u i₀ = d
  let D_R : Fin M_k.n → Prop := fun d ↦ ∃ g : H, g • p i₀ = d
  have hu_DL : ∀ i, D_L (u i) := fun i ↦ by
    obtain ⟨t, ht⟩ := hφ'_u_sc i₀ i
    exact ⟨⟨φ' ^ t, zpow_mem hφ'H t⟩, ht⟩
  have hp_DR : ∀ i, D_R (p i) := fun i ↦ by
    obtain ⟨t, ht⟩ := hφ'_p_sc i₀ i
    exact ⟨⟨φ' ^ t, zpow_mem hφ'H t⟩, ht⟩
  have hDL_inv_ρ' : ∀ d, D_L (ρ' d) ↔ D_L d := by
    intro d; constructor
    · rintro ⟨g, hg⟩
      refine ⟨⟨ρ', hρ'H⟩⁻¹ * g, ?_⟩
      rw [mul_smul, hg]; change (ρ'⁻¹ * ρ') d = d; rw [inv_mul_cancel, Perm.one_apply]
    · rintro ⟨g, hg⟩
      exact ⟨⟨ρ', hρ'H⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hDL_inv_α' : ∀ d, D_L (α' d) ↔ D_L d := by
    intro d; constructor
    · rintro ⟨g, hg⟩
      refine ⟨⟨α', hα'H⟩⁻¹ * g, ?_⟩
      rw [mul_smul, hg]; change (α'⁻¹ * α') d = d; rw [inv_mul_cancel, Perm.one_apply]
    · rintro ⟨g, hg⟩
      exact ⟨⟨α', hα'H⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hDR_inv_ρ' : ∀ d, D_R (ρ' d) ↔ D_R d := by
    intro d; constructor
    · rintro ⟨g, hg⟩
      refine ⟨⟨ρ', hρ'H⟩⁻¹ * g, ?_⟩
      rw [mul_smul, hg]; change (ρ'⁻¹ * ρ') d = d; rw [inv_mul_cancel, Perm.one_apply]
    · rintro ⟨g, hg⟩
      exact ⟨⟨ρ', hρ'H⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hDR_inv_α' : ∀ d, D_R (α' d) ↔ D_R d := by
    intro d; constructor
    · rintro ⟨g, hg⟩
      refine ⟨⟨α', hα'H⟩⁻¹ * g, ?_⟩
      rw [mul_smul, hg]; change (α'⁻¹ * α') d = d; rw [inv_mul_cancel, Perm.one_apply]
    · rintro ⟨g, hg⟩
      exact ⟨⟨α', hα'H⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hDL_sc : ∀ d₁ d₂, ρ'.SameCycle d₁ d₂ → D_L d₁ → D_L d₂ := by
    rintro d₁ d₂ ⟨t, rfl⟩ ⟨g, hg⟩
    exact ⟨⟨ρ' ^ t, zpow_mem hρ'H t⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hDR_sc : ∀ d₁ d₂, ρ'.SameCycle d₁ d₂ → D_R d₁ → D_R d₂ := by
    rintro d₁ d₂ ⟨t, rfl⟩ ⟨g, hg⟩
    exact ⟨⟨ρ' ^ t, zpow_mem hρ'H t⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hD_cover : ∀ d : Fin M_k.n, D_L d ∨ D_R d := by
    have hinv_ρk : ∀ d, (D_L d ∨ D_R d) → (D_L (M_k.ρ d) ∨ D_R (M_k.ρ d)) := by
      intro d hd
      by_cases hex : ∃ i : Fin k, M_k.ρ.SameCycle d (u i)
      · obtain ⟨i, hi⟩ := hex
        have hi' : M_k.ρ.SameCycle (M_k.ρ d) (u i) :=
          (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩).trans hi
        rcases hρ'_cov i i.2 (M_k.ρ d) hi' with h1 | h1
        · left; exact hDL_sc (u i) (M_k.ρ d) h1.symm (hu_DL i)
        · right; exact hDR_sc (p i) (M_k.ρ d) h1.symm (hp_DR i)
      · push Not at hex
        have hsc : ρ'.SameCycle d (M_k.ρ d) :=
          (hρ'_out d (M_k.ρ d) (fun i _ ↦ hex i)).mpr ⟨1, by rw [zpow_one]⟩
        rcases hd with hL | hR
        · left; exact hDL_sc d (M_k.ρ d) hsc hL
        · right; exact hDR_sc d (M_k.ρ d) hsc hR
    have hinv_ρk_inv : ∀ d, (D_L d ∨ D_R d) → (D_L (M_k.ρ⁻¹ d) ∨ D_R (M_k.ρ⁻¹ d)) := by
      intro d hd
      by_cases hex : ∃ i : Fin k, M_k.ρ.SameCycle d (u i)
      · obtain ⟨i, hi⟩ := hex
        have hi' : M_k.ρ.SameCycle (M_k.ρ⁻¹ d) (u i) :=
          (Perm.SameCycle.symm ⟨-1, by rw [zpow_neg_one]⟩).trans hi
        rcases hρ'_cov i i.2 (M_k.ρ⁻¹ d) hi' with h1 | h1
        · left; exact hDL_sc (u i) (M_k.ρ⁻¹ d) h1.symm (hu_DL i)
        · right; exact hDR_sc (p i) (M_k.ρ⁻¹ d) h1.symm (hp_DR i)
      · push Not at hex
        have hsc : ρ'.SameCycle d (M_k.ρ⁻¹ d) :=
          (hρ'_out d (M_k.ρ⁻¹ d) (fun i _ ↦ hex i)).mpr ⟨-1, by rw [zpow_neg_one]⟩
        rcases hd with hL | hR
        · left; exact hDL_sc d (M_k.ρ⁻¹ d) hsc hL
        · right; exact hDR_sc d (M_k.ρ⁻¹ d) hsc hR
    have hinv_αk : ∀ d, (D_L d ∨ D_R d) → (D_L (M_k.α d) ∨ D_R (M_k.α d)) := fun d hd ↦
      hd.imp (hDL_inv_α' d).mpr (hDR_inv_α' d).mpr
    intro d
    obtain ⟨g, hg⟩ := M_k.hconn.exists_smul_eq (u i₀) d
    rw [← hg]
    have hmem : ∀ s ∈ Subgroup.closure ({M_k.ρ, M_k.α} : Set (Perm (Fin M_k.n))),
        ∀ z, (D_L z ∨ D_R z) → (D_L (s z) ∨ D_R (s z)) := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact hinv_ρk
        · exact hinv_αk
      | one => intro z hz; exact hz
      | mul x y _ _ ihx ihy => intro z hz; exact ihx (y z) (ihy z hz)
      | inv x hx ihx =>
        -- prove by showing inverse of each generator preserves D_L ∨ D_R, or simpler: use Subgroup!
        intro z hz
        have hfin := isOfFinOrder_of_finite x
        have hord_pos : 0 < orderOf x := orderOf_pos_iff.mpr hfin
        have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one]
        rw [hinv_eq]
        have hpow : ∀ n : ℕ, ∀ w, (D_L w ∨ D_R w) → (D_L ((x ^ n) w) ∨ D_R ((x ^ n) w)) := by
          intro n
          induction n with
          | zero => intro w hw; exact hw
          | succ n ihn => intro w hw; rw [pow_succ', Perm.mul_apply]; exact ihx _ (ihn w hw)
        exact hpow (orderOf x - 1) z hz
    exact hmem g.1 g.2 (u i₀) (Or.inl (hu_DL i₀))
  have hD_disj : ∀ d, ¬ (D_L d ∧ D_R d) := by
    rintro d ⟨⟨gL, hgL⟩, ⟨gR, hgR⟩⟩
    have hpre : IsPretransitive H (Fin M_k.n) := ⟨fun d₁ d₂ ↦ by
      have h1 : ∀ z, ∃ g : H, g • u i₀ = z := fun z ↦ by
        rcases hD_cover z with ⟨g, hg⟩ | ⟨g, hg⟩
        · exact ⟨g, hg⟩
        · refine ⟨g * gR⁻¹ * gL, ?_⟩
          rw [mul_smul, mul_smul, hgL, ← hgR, inv_smul_smul, hg]
      obtain ⟨g₁, hg₁⟩ := h1 d₁
      obtain ⟨g₂, hg₂⟩ := h1 d₂
      exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, ← hg₁, inv_smul_smul, hg₂]⟩⟩
    have : Nonempty (Fin M_k.n) := ⟨u i₀⟩
    have hle := dartEulerChar_le_two_of_isPretransitive (ρ := ρ') (α := α') hpre
    omega
  have hDR_iff_not_DL : ∀ d, D_R d ↔ ¬ D_L d := fun d ↦
    ⟨fun hR hL ↦ hD_disj d ⟨hL, hR⟩, fun hnL ↦ (hD_cover d).resolve_left hnL⟩
  let ρL : Perm {d // D_L d} := ρ'.subtypePerm hDL_inv_ρ'
  let αL : Perm {d // D_L d} := α'.subtypePerm hDL_inv_α'
  let ρR : Perm {d // D_R d} := ρ'.subtypePerm hDR_inv_ρ'
  let αR : Perm {d // D_R d} := α'.subtypePerm hDR_inv_α'
  have hconn_sub : ∀ (Q : Fin M_k.n → Prop) (z₀ : {d // Q d})
      (hQρ : ∀ d, Q (ρ' d) ↔ Q d) (hQα : ∀ d, Q (α' d) ↔ Q d)
      (hQorb : ∀ d, Q d → ∃ g : H, g • z₀.1 = d),
      IsPretransitive (Subgroup.closure ({ρ'.subtypePerm hQρ, α'.subtypePerm hQα} :
        Set (Perm {d // Q d}))) {d // Q d} := by
    intro Q z₀ hQρ hQα hQorb
    let Gsub := Subgroup.closure ({ρ'.subtypePerm hQρ, α'.subtypePerm hQα} : Set (Perm {d // Q d}))
    have hlift : ∀ g ∈ H, ∃ h : Gsub, ∀ z : {d // Q d}, (h • z).1 = g z.1 := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨⟨ρ'.subtypePerm hQρ, Subgroup.subset_closure (by simp)⟩, fun _ ↦ rfl⟩
        · exact ⟨⟨α'.subtypePerm hQα, Subgroup.subset_closure (by simp)⟩, fun _ ↦ rfl⟩
      | one => exact ⟨1, fun _ ↦ rfl⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨hx, hxf⟩ := ihx; obtain ⟨hy, hyf⟩ := ihy
        exact ⟨hx * hy, fun z ↦ by rw [mul_smul, hxf, hyf]; rfl⟩
      | inv x _ ihx =>
        obtain ⟨hx, hxf⟩ := ihx
        refine ⟨hx⁻¹, fun z ↦ ?_⟩
        apply x.injective
        rw [← hxf (hx⁻¹ • z), smul_inv_smul]
        exact (x.apply_symm_apply z.1).symm
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨gx, hgx⟩ := hQorb x.1 x.2
    obtain ⟨gy, hgy⟩ := hQorb y.1 y.2
    obtain ⟨hx, hxf⟩ := hlift gx.1 gx.2
    obtain ⟨hy, hyf⟩ := hlift gy.1 gy.2
    refine ⟨hy * hx⁻¹, Subtype.ext ?_⟩
    have h1 : (hx⁻¹ • x).1 = z₀.1 := by
      apply gx.1.injective
      rw [← hxf (hx⁻¹ • x), smul_inv_smul]; exact hgx.symm
    have h2 : hx⁻¹ • x = z₀ := Subtype.ext h1
    rw [mul_smul, h2, hyf]; exact hgy
  have hconnL : IsPretransitive (Subgroup.closure ({ρL, αL} : Set (Perm {d // D_L d})))
      {d // D_L d} :=
    hconn_sub D_L ⟨u i₀, hu_DL i₀⟩ hDL_inv_ρ' hDL_inv_α' (fun d hd ↦ hd)
  have hconnR : IsPretransitive (Subgroup.closure ({ρR, αR} : Set (Perm {d // D_R d})))
      {d // D_R d} :=
    hconn_sub D_R ⟨p i₀, hp_DR i₀⟩ hDR_inv_ρ' hDR_inv_α' (fun d hd ↦ hd)
  have heuler_sum : dartEulerChar ρL αL + dartEulerChar ρR αR = 4 := by
    let eR : {d // D_R d} ≃ {d // ¬ D_L d} := Equiv.subtypeEquivRight hDR_iff_not_DL
    have hρR_eq : eR.permCongr ρR = ρ'.subtypePerm (p := fun d ↦ ¬ D_L d)
        (fun d ↦ not_congr (hDL_inv_ρ' d)) := by ext ⟨d, hd⟩; rfl
    have hαR_eq : eR.permCongr αR = α'.subtypePerm (p := fun d ↦ ¬ D_L d)
        (fun d ↦ not_congr (hDL_inv_α' d)) := by ext ⟨d, hd⟩; rfl
    have hχR : dartEulerChar ρR αR =
        dartEulerChar (ρ'.subtypePerm (p := fun d ↦ ¬ D_L d) (fun d ↦ not_congr (hDL_inv_ρ' d)))
          (α'.subtypePerm (p := fun d ↦ ¬ D_L d) (fun d ↦ not_congr (hDL_inv_α' d))) := by
      rw [← hρR_eq, ← hαR_eq, dartEulerChar_permCongr]
    dsimp only [ρL, αL]
    rw [hχR, dartEulerChar_subtype_add D_L hDL_inv_ρ' hDL_inv_α', heuler']
  have hneL : Nonempty {d // D_L d} := ⟨⟨u i₀, hu_DL i₀⟩⟩
  have hneR : Nonempty {d // D_R d} := ⟨⟨p i₀, hp_DR i₀⟩⟩
  have heulerL : dartEulerChar ρL αL = 2 := by
    have h1 := dartEulerChar_le_two_of_isPretransitive (ρ := ρL) (α := αL) hconnL
    have h2 := dartEulerChar_le_two_of_isPretransitive (ρ := ρR) (α := αR) hconnR
    omega
  have heulerR : dartEulerChar ρR αR = 2 := by omega
  let V_L : Set W := {w | ∃ d : {d // D_L d}, M_k.vtx d.1 = w}
  let V_R : Set W := {w | ∃ d : {d // D_R d}, M_k.vtx d.1 = w}
  have hCL : ∀ i, C i ∈ V_L := fun i ↦ ⟨⟨u i, hu_DL i⟩, hvu i⟩
  have hCR : ∀ i, C i ∈ V_R := fun i ↦ ⟨⟨p i, hp_DR i⟩, hvp i⟩
  have hV_union : V_L ∪ V_R = Set.univ := by
    ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨d, rfl⟩ := M_k.hvtx_surj w
    rcases hD_cover d with hL | hR
    · exact Or.inl ⟨⟨d, hL⟩, rfl⟩
    · exact Or.inr ⟨⟨d, hR⟩, rfl⟩
  have hV_inter : V_L ∩ V_R = Set.range C := by
    ext w
    constructor
    · rintro ⟨⟨⟨dL, hL⟩, rfl⟩, ⟨⟨dR, hR⟩, hveq⟩⟩
      by_contra hnotC
      have hnot_ui : ∀ i : Fin k, i.1 < k → ¬ M_k.ρ.SameCycle dL (u i) := by
        intro i _ hsc
        apply hnotC
        refine ⟨i, ?_⟩
        rw [← hvu i]
        exact ((M_k.hvtx_sameCycle dL (u i)).mp hsc).symm
      have hsc_mk : M_k.ρ.SameCycle dL dR := (M_k.hvtx_sameCycle dL dR).mpr hveq.symm
      have hsc_ρ' : ρ'.SameCycle dL dR := (hρ'_out dL dR hnot_ui).mpr hsc_mk
      exact hD_disj dR ⟨hDL_sc dL dR hsc_ρ' hL, hR⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hCL i, hCR i⟩
  have hsameL : ∀ d₁ d₂ : {d // D_L d}, ρL.SameCycle d₁ d₂ ↔ M_k.vtx d₁.1 = M_k.vtx d₂.1 := by
    intro d₁ d₂
    rw [subtypePerm_sameCycle_iff]
    constructor
    · intro h; exact (M_k.hvtx_sameCycle d₁.1 d₂.1).mp (hρ'_le d₁.1 d₂.1 h)
    · intro hv
      by_cases hCmem : ∃ i, M_k.vtx d₁.1 = C i
      · obtain ⟨i, hi⟩ := hCmem
        have h1 : M_k.ρ.SameCycle d₁.1 (u i) :=
          (M_k.hvtx_sameCycle _ _).mpr (hi.trans (hvu i).symm)
        have h2 : M_k.ρ.SameCycle d₂.1 (u i) :=
          (M_k.hvtx_sameCycle _ _).mpr ((hv.symm.trans hi).trans (hvu i).symm)
        have hd1 : ρ'.SameCycle d₁.1 (u i) := (hρ'_cov i i.2 d₁.1 h1).resolve_right
          fun h ↦ hD_disj d₁.1 ⟨d₁.2, hDR_sc (p i) d₁.1 h.symm (hp_DR i)⟩
        have hd2 : ρ'.SameCycle d₂.1 (u i) := (hρ'_cov i i.2 d₂.1 h2).resolve_right
          fun h ↦ hD_disj d₂.1 ⟨d₂.2, hDR_sc (p i) d₂.1 h.symm (hp_DR i)⟩
        exact hd1.trans hd2.symm
      · push Not at hCmem
        have hnot : ∀ i : Fin k, i.1 < k → ¬ M_k.ρ.SameCycle d₁.1 (u i) := fun i _ h ↦
          hCmem i (((M_k.hvtx_sameCycle _ _).mp h).trans (hvu i))
        exact (hρ'_out d₁.1 d₂.1 hnot).mpr ((M_k.hvtx_sameCycle _ _).mpr hv)
  have hsameR : ∀ d₁ d₂ : {d // D_R d}, ρR.SameCycle d₁ d₂ ↔ M_k.vtx d₁.1 = M_k.vtx d₂.1 := by
    intro d₁ d₂
    rw [subtypePerm_sameCycle_iff]
    constructor
    · intro h; exact (M_k.hvtx_sameCycle d₁.1 d₂.1).mp (hρ'_le d₁.1 d₂.1 h)
    · intro hv
      by_cases hCmem : ∃ i, M_k.vtx d₁.1 = C i
      · obtain ⟨i, hi⟩ := hCmem
        have h1 : M_k.ρ.SameCycle d₁.1 (u i) :=
          (M_k.hvtx_sameCycle _ _).mpr (hi.trans (hvu i).symm)
        have h2 : M_k.ρ.SameCycle d₂.1 (u i) :=
          (M_k.hvtx_sameCycle _ _).mpr ((hv.symm.trans hi).trans (hvu i).symm)
        have hd1 : ρ'.SameCycle d₁.1 (p i) := (hρ'_cov i i.2 d₁.1 h1).resolve_left
          fun h ↦ hD_disj d₁.1 ⟨hDL_sc (u i) d₁.1 h.symm (hu_DL i), d₁.2⟩
        have hd2 : ρ'.SameCycle d₂.1 (p i) := (hρ'_cov i i.2 d₂.1 h2).resolve_left
          fun h ↦ hD_disj d₂.1 ⟨hDL_sc (u i) d₂.1 h.symm (hu_DL i), d₂.2⟩
        exact hd1.trans hd2.symm
      · push Not at hCmem
        have hnot : ∀ i : Fin k, i.1 < k → ¬ M_k.ρ.SameCycle d₁.1 (u i) := fun i _ h ↦
          hCmem i (((M_k.hvtx_sameCycle _ _).mp h).trans (hvu i))
        exact (hρ'_out d₁.1 d₂.1 hnot).mpr ((M_k.hvtx_sameCycle _ _).mpr hv)
  have hαL_inv : Function.Involutive αL := fun d ↦ Subtype.ext (M_k.hα d.1)
  have hαR_inv : Function.Involutive αR := fun d ↦ Subtype.ext (M_k.hα d.1)
  let vtxL : {d // D_L d} → V_L := fun d ↦ ⟨M_k.vtx d.1, ⟨d, rfl⟩⟩
  let vtxR : {d // D_R d} → V_R := fun d ↦ ⟨M_k.vtx d.1, ⟨d, rfl⟩⟩
  let M_L : Q4CMap V_L :=
    Q4CMap.ofPerm ρL αL vtxL hαL_inv hconnL
      (fun ⟨_, ⟨d, rfl⟩⟩ ↦ ⟨d, rfl⟩)
      (fun d₁ d₂ ↦ (hsameL d₁ d₂).trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)
      heulerL
  let eL : {d // D_L d} ≃ Fin M_L.n := Fintype.equivFin _
  have hρL_e : ∀ d, M_L.ρ (eL d) = eL (ρL d) := fun d ↦ by
    change eL (ρL (eL.symm (eL d))) = eL (ρL d); rw [eL.symm_apply_apply]
  have hαL_e : ∀ d, M_L.α (eL d) = eL (αL d) := fun d ↦ by
    change eL (αL (eL.symm (eL d))) = eL (αL d); rw [eL.symm_apply_apply]
  have hvL_e : ∀ d, M_L.vtx (eL d) = vtxL d := fun d ↦ by
    change vtxL (eL.symm (eL d)) = vtxL d; rw [eL.symm_apply_apply]
  let M_R : Q4CMap V_R :=
    Q4CMap.ofPerm ρR αR vtxR hαR_inv hconnR
      (fun ⟨_, ⟨d, rfl⟩⟩ ↦ ⟨d, rfl⟩)
      (fun d₁ d₂ ↦ (hsameR d₁ d₂).trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)
      heulerR
  let eR : {d // D_R d} ≃ Fin M_R.n := Fintype.equivFin _
  have hρR_e : ∀ d, M_R.ρ (eR d) = eR (ρR d) := fun d ↦ by
    change eR (ρR (eR.symm (eR d))) = eR (ρR d); rw [eR.symm_apply_apply]
  have hαR_e : ∀ d, M_R.α (eR d) = eR (αR d) := fun d ↦ by
    change eR (αR (eR.symm (eR d))) = eR (αR d); rw [eR.symm_apply_apply]
  have hvR_e : ∀ d, M_R.vtx (eR d) = vtxR d := fun d ↦ by
    change vtxR (eR.symm (eR d)) = vtxR d; rw [eR.symm_apply_apply]
  have hfL_e : ∀ d : {d // D_L d}, M_L.facePerm (eL d) = eL ⟨φ' d.1, by
      exact (hDL_inv_α' _).mpr ((hDL_inv_ρ' _).mpr d.2)⟩ := fun d ↦ by
    rw [facePerm_def, Perm.mul_apply, hρL_e, hαL_e]; rfl
  have hfR_e : ∀ d : {d // D_R d}, M_R.facePerm (eR d) = eR ⟨φ' d.1, by
      exact (hDR_inv_α' _).mpr ((hDR_inv_ρ' _).mpr d.2)⟩ := fun d ↦ by
    rw [facePerm_def, Perm.mul_apply, hρR_e, hαR_e]; rfl
  have hrev_rot : ∀ i : Fin k, (finRotate k)⁻¹ (Fin.rev i) = Fin.rev (finRotate k i) := fun i ↦ by
    apply (finRotate k).injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    ext
    rcases k with _ | k'
    · exact i.elim0
    · rw [Fin.val_rev, finRotate_val_eq, Fin.val_rev, finRotate_val_eq]
      by_cases h : i.1 = k'
      · have hm0 : (k' + 1) % (k' + 1) = 0 := Nat.mod_self _
        rw [h, hm0]
        simp only [Nat.add_sub_cancel, Nat.mod_self, Nat.sub_self]
      · have hlt : i.1 < k' := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) h
        rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < k' + 1)]
        have hsub : k' + 1 - (i.1 + 1 + 1) + 1 = k' + 1 - (i.1 + 1) := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
  let fc_L : M_L.FaceCycle (fun i ↦ ⟨C i, hCL i⟩) :=
    { dart := fun i ↦ eL ⟨u i, hu_DL i⟩
      hstep := fun i ↦ by rw [hfL_e]; congr 1; exact Subtype.ext (hφ'_u i)
      hvtx := fun i ↦ by rw [hvL_e]; exact Subtype.ext (hvu i)
      hinj := fun i j h ↦ hu_inj (congrArg Subtype.val (eL.injective h)) }
  let fc_R : M_R.FaceCycle (fun i ↦ ⟨C (Fin.rev i), hCR (Fin.rev i)⟩) :=
    { dart := fun i ↦ eR ⟨p (Fin.rev i), hp_DR (Fin.rev i)⟩
      hstep := fun i ↦ by
        rw [hfR_e]; congr 1; exact Subtype.ext ((hφ'_p (Fin.rev i)).trans (by rw [hrev_rot]))
      hvtx := fun i ↦ by rw [hvR_e]; exact Subtype.ext (hvp (Fin.rev i))
      hinj := fun i j h ↦ Fin.rev_injective (hp_inj' (congrArg Subtype.val (eR.injective h))) }
  let toLR : Fin M.n → Fin M_L.n ⊕ Fin M_R.n := fun d ↦
    if h : D_L (tr d) then Sum.inl (eL ⟨tr d, h⟩)
    else Sum.inr (eR ⟨tr d, (hDR_iff_not_DL _).mpr h⟩)
  have htr_not_P : ∀ d, ¬ P (tr d) := by
    intro d hP
    rcases hP with ⟨i, hi⟩ | ⟨i, hi⟩
    · have h1 := (htr_av_k d ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).2
      have h2 : ι (b (finRotate k ((finRotate k)⁻¹ i))) = u i := by rw [hrot_inv]
      exact h1 (hi.symm.trans h2.symm)
    · exact (htr_av_k d i i.2).1 hi.symm
  have hφ'_tr : ∀ d, φ' (tr d) = tr (M.facePerm d) := fun d ↦
    (hφ'_compl (tr d) (htr_not_P d)).trans (hftr_k d)
  refine ⟨V_L, V_R, hCL, hCR, M_L, M_R, fc_L, fc_R, toLR, hV_union, hV_inter,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro uL vL ⟨hne, dL, h1, h2⟩
    rw [← hgr_k]
    refine ⟨fun h ↦ hne (Subtype.ext h), (eL.symm dL).1, ?_, ?_⟩
    · have hv1 := hvL_e (eL.symm dL)
      rw [eL.apply_symm_apply, h1] at hv1
      exact congrArg Subtype.val hv1.symm
    · have hα1 := hαL_e (eL.symm dL)
      rw [eL.apply_symm_apply] at hα1
      have hv2 := hvL_e (αL (eL.symm dL))
      rw [← hα1, h2] at hv2
      exact congrArg Subtype.val hv2.symm
  · rintro uR vR ⟨hne, dR, h1, h2⟩
    rw [← hgr_k]
    refine ⟨fun h ↦ hne (Subtype.ext h), (eR.symm dR).1, ?_, ?_⟩
    · have hv1 := hvR_e (eR.symm dR)
      rw [eR.apply_symm_apply, h1] at hv1
      exact congrArg Subtype.val hv1.symm
    · have hα1 := hαR_e (eR.symm dR)
      rw [eR.apply_symm_apply] at hα1
      have hv2 := hvR_e (αR (eR.symm dR))
      rw [← hα1, h2] at hv2
      exact congrArg Subtype.val hv2.symm
  · intro x y hxy
    rw [← hgr_k] at hxy
    obtain ⟨hne, d, h1, h2⟩ := hxy
    rcases hD_cover d with hL | hR
    · have hL' : D_L (M_k.α d) := (hDL_inv_α' d).mpr hL
      left
      refine ⟨⟨⟨d, hL⟩, h1⟩, ⟨⟨M_k.α d, hL'⟩, h2⟩,
        fun h ↦ hne (congrArg Subtype.val h), eL ⟨d, hL⟩, ?_, ?_⟩
      · rw [hvL_e]; exact Subtype.ext h1
      · rw [hαL_e, hvL_e]; exact Subtype.ext h2
    · have hR' : D_R (M_k.α d) := (hDR_inv_α' d).mpr hR
      right
      refine ⟨⟨⟨d, hR⟩, h1⟩, ⟨⟨M_k.α d, hR'⟩, h2⟩,
        fun h ↦ hne (congrArg Subtype.val h), eR ⟨d, hR⟩, ?_, ?_⟩
      · rw [hvR_e]; exact Subtype.ext h1
      · rw [hαR_e, hvR_e]; exact Subtype.ext h2
  · intro d₁ d₂ h
    dsimp only [toLR] at h
    by_cases h1 : D_L (tr d₁) <;> by_cases h2 : D_L (tr d₂)
    · simp only [h1, h2, ↓reduceDIte] at h
      exact tr.injective (congrArg Subtype.val (eL.injective (Sum.inl.inj h)))
    · simp only [h1, h2, ↓reduceDIte] at h; exact (Sum.inl_ne_inr h).elim
    · simp only [h1, h2, ↓reduceDIte] at h; exact (Sum.inr_ne_inl h).elim
    · simp only [h1, h2, ↓reduceDIte] at h
      exact tr.injective (congrArg Subtype.val (eR.injective (Sum.inr.inj h)))
  · intro d dL hdL
    dsimp only [toLR] at hdL
    by_cases hL : D_L (tr d)
    · simp only [hL, ↓reduceDIte] at hdL
      have hdl_eq : eL ⟨tr d, hL⟩ = dL := Sum.inl.inj hdL
      subst hdl_eq
      refine ⟨by rw [hvL_e]; exact hvtr_k d, ?_, ?_⟩
      · intro hsc
        rw [fc_L.sameCycle_iff] at hsc
        obtain ⟨i, hi⟩ := hsc
        have h1 : u i = tr d := congrArg Subtype.val (eL.injective hi)
        exact htr_not_P d (Or.inl ⟨i, h1⟩)
      · have hL' : D_L (tr (M.facePerm d)) := by
          rw [← hφ'_tr d]
          exact (hDL_inv_α' _).mpr ((hDL_inv_ρ' _).mpr hL)
        dsimp only [toLR]
        simp only [hL', ↓reduceDIte, hfL_e]
        congr 1; congr 1
        exact Subtype.ext (hφ'_tr d).symm
    · simp only [hL, ↓reduceDIte] at hdL; exact (Sum.inr_ne_inl hdL).elim
  · intro d dR hdR
    dsimp only [toLR] at hdR
    by_cases hL : D_L (tr d)
    · simp only [hL, ↓reduceDIte] at hdR; exact (Sum.inl_ne_inr hdR).elim
    · simp only [hL, ↓reduceDIte] at hdR
      have hdr_eq : eR ⟨tr d, (hDR_iff_not_DL _).mpr hL⟩ = dR := Sum.inr.inj hdR
      subst hdr_eq
      refine ⟨by rw [hvR_e]; exact hvtr_k d, ?_, ?_⟩
      · intro hsc
        rw [fc_R.sameCycle_iff] at hsc
        obtain ⟨i, hi⟩ := hsc
        have h1 : p (Fin.rev i) = tr d := congrArg Subtype.val (eR.injective hi)
        exact htr_not_P d (Or.inr ⟨Fin.rev i, h1⟩)
      · have hnL' : ¬ D_L (tr (M.facePerm d)) := by
          rw [← hφ'_tr d]
          intro h
          exact hL ((hDL_inv_ρ' _).mp ((hDL_inv_α' _).mp h))
        dsimp only [toLR]
        simp only [hnL', ↓reduceDIte, hfR_e]
        congr 1; congr 1
        exact Subtype.ext (hφ'_tr d).symm
  · -- Empty triangle: V_R = Set.range C → ∀ i, M.ρ (b i) = a i
    intro hsim hk3 hVR i
    subst hk3
    have hq'_DR : ∀ j : Fin 3, D_R (q' j) := fun j ↦ by
      have h1 : M_k.α (p ((finRotate 3)⁻¹ j)) = q' j :=
        (hαpq_k ((finRotate 3)⁻¹ j) ((finRotate 3)⁻¹ j).2).1
      rw [← h1]
      exact (hDR_inv_α' _).mpr (hp_DR ((finRotate 3)⁻¹ j))
    have hDR_eq : ∀ d : Fin M_k.n, D_R d → d ∈ Set.range p ∨ d ∈ Set.range q' := by
      intro d hd
      rcases hcov_k d with ⟨d₀, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · exfalso
        have hv1 : M.vtx d₀ ∈ Set.range C := by
          rw [← hVR]; exact ⟨⟨ι d₀, hd⟩, hv_k d₀⟩
        have hv2 : M.vtx (M.α d₀) ∈ Set.range C := by
          rw [← hVR]
          refine ⟨⟨M_k.α (ι d₀), (hDR_inv_α' _).mpr hd⟩, ?_⟩
          change M_k.vtx (M_k.α (ι d₀)) = M.vtx (M.α d₀)
          rw [hα_k, hv_k]
        obtain ⟨j₁, hj₁⟩ := hv1
        obtain ⟨j₂, hj₂⟩ := hv2
        have hj12 : j₁ ≠ j₂ := by
          intro heq; subst heq
          exact hsim.2.1 d₀ (hj₁.symm.trans hj₂)
        have hfin3 : ∀ x y : Fin 3, x ≠ y → y = finRotate 3 x ∨ y = (finRotate 3)⁻¹ x := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
        rcases hfin3 j₁ j₂ hj12 with rfl | rfl
        · have hd₀ : d₀ = a j₁ := hsim.2.2 d₀ (a j₁) (hj₁.symm.trans (hvtx_a j₁).symm)
            (hj₂.symm.trans (by rw [hα, hvtx_b]))
          subst hd₀
          have hαd : M_k.α (ι (a j₁)) = u (finRotate 3 j₁) := by rw [hα_k, hα]
          exact hD_disj (u (finRotate 3 j₁)) ⟨hu_DL _, hαd ▸ (hDR_inv_α' _).mpr hd⟩
        · have hα_b : M.α (b j₁) = a ((finRotate 3)⁻¹ j₁) := by
            have h1 := hα ((finRotate 3)⁻¹ j₁)
            rw [hrot_inv] at h1
            rw [← h1, M.hα]
          have hd₀ : d₀ = b j₁ := hsim.2.2 d₀ (b j₁) (hj₁.symm.trans (hvtx_b j₁).symm)
            (hj₂.symm.trans (by rw [hα_b, hvtx_a]))
          subst hd₀
          exact hD_disj (u j₁) ⟨hu_DL j₁, hd⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨finRotate 3 j, by dsimp only [q']; rw [hinv_rot]⟩
    have hρ'_q' : ρ' (q' i) = p i := by
      have hsc_qp : ρ'.SameCycle (q' i) (p i) :=
        (subtypePerm_sameCycle_iff hDR_inv_ρ' ⟨q' i, hq'_DR i⟩ ⟨p i, hp_DR i⟩).mp
          ((hsameR ⟨q' i, hq'_DR i⟩ ⟨p i, hp_DR i⟩).mpr ((hvq' i).trans (hvp i).symm))
      have hmem : D_R (ρ' (q' i)) := (hDR_inv_ρ' _).mpr (hq'_DR i)
      have hv_eq : M_k.vtx (ρ' (q' i)) = C i := by
        have hsc1 : ρ'.SameCycle (ρ' (q' i)) (q' i) :=
          Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩
        have h1 := (hsameR ⟨ρ' (q' i), hmem⟩ ⟨q' i, hq'_DR i⟩).mp
          ((subtypePerm_sameCycle_iff hDR_inv_ρ' _ _).mpr hsc1)
        exact h1.trans (hvq' i)
      rcases hDR_eq (ρ' (q' i)) hmem with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hij : j = i := hC (by rw [← hvp j, hj, hv_eq])
        subst j; exact hj.symm
      · have hij : j = i := hC (by rw [← hvq' j, hj, hv_eq])
        subst j
        have hfix : ρ' (q' i) = q' i := hj.symm
        obtain ⟨t, ht⟩ := hsc_qp.exists_nat_pow_eq
        have hpow_fix : ∀ n : ℕ, (ρ' ^ n) (q' i) = q' i := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [pow_succ', Perm.mul_apply, ihn, hfix]
        rw [hpow_fix] at ht
        exact (hpq_ne i i.2 ((finRotate 3)⁻¹ i) ((finRotate 3)⁻¹ i).2 ht.symm).elim
    have hq'_not_P : ∀ j, q' i ≠ u j ∧ q' i ≠ p j := fun j ↦
      ⟨fun h ↦ (hpq_out _ ((finRotate 3)⁻¹ i).2).2 ⟨b j, h.symm⟩,
       fun h ↦ hpq_ne j j.2 ((finRotate 3)⁻¹ i) ((finRotate 3)⁻¹ i).2 h.symm⟩
    have hmk_q' : M_k.ρ (q' i) = p i := by
      have h1 : ρ' (q' i) = M_k.ρ (q' i) := by
        change M_k.ρ (sp (q' i)) = M_k.ρ (q' i)
        rw [hsp_other (q' i) hq'_not_P]
      exact h1.symm.trans hρ'_q'
    have hq_formula := hρq_k ((finRotate 3)⁻¹ i) ((finRotate 3)⁻¹ i).2
    simp only [hrot_inv] at hq_formula
    change M_k.ρ (q' i) = _ at hq_formula
    rw [hmk_q'] at hq_formula
    split_ifs at hq_formula with hcond
    · exact hcond.1
    · exact ((hpq_out i i.2).1 ⟨M.ρ (b i), hq_formula.symm⟩).elim
  · -- Empty triangle: V_L = Set.range C → ∀ i, M.ρ (a i) = b i
    intro hsim hk3 hVL i
    subst hk3
    have ha_DL : ∀ j : Fin 3, D_L (ι (a j)) := fun j ↦ by
      have h1 : M_k.α (ι (a j)) = u (finRotate 3 j) := by rw [hα_k, hα]
      exact (hDL_inv_α' _).mp (h1 ▸ hu_DL (finRotate 3 j))
    have hDL_eq : ∀ d : Fin M_k.n, D_L d → d ∈ Set.range u ∨ d ∈ Set.range (ι ∘ a) := by
      intro d hd
      rcases hcov_k d with ⟨d₀, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
      · have hv1 : M.vtx d₀ ∈ Set.range C := by
          rw [← hVL]; exact ⟨⟨ι d₀, hd⟩, hv_k d₀⟩
        have hv2 : M.vtx (M.α d₀) ∈ Set.range C := by
          rw [← hVL]
          refine ⟨⟨M_k.α (ι d₀), (hDL_inv_α' _).mpr hd⟩, ?_⟩
          change M_k.vtx (M_k.α (ι d₀)) = M.vtx (M.α d₀)
          rw [hα_k, hv_k]
        obtain ⟨j₁, hj₁⟩ := hv1
        obtain ⟨j₂, hj₂⟩ := hv2
        have hj12 : j₁ ≠ j₂ := by
          intro heq; subst heq
          exact hsim.2.1 d₀ (hj₁.symm.trans hj₂)
        have hfin3 : ∀ x y : Fin 3, x ≠ y → y = finRotate 3 x ∨ y = (finRotate 3)⁻¹ x := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
        rcases hfin3 j₁ j₂ hj12 with rfl | rfl
        · have hd₀ : d₀ = a j₁ := hsim.2.2 d₀ (a j₁) (hj₁.symm.trans (hvtx_a j₁).symm)
            (hj₂.symm.trans (by rw [hα, hvtx_b]))
          subst hd₀; exact Or.inr ⟨j₁, rfl⟩
        · have hα_b : M.α (b j₁) = a ((finRotate 3)⁻¹ j₁) := by
            have h1 := hα ((finRotate 3)⁻¹ j₁)
            rw [hrot_inv] at h1
            rw [← h1, M.hα]
          have hd₀ : d₀ = b j₁ := hsim.2.2 d₀ (b j₁) (hj₁.symm.trans (hvtx_b j₁).symm)
            (hj₂.symm.trans (by rw [hα_b, hvtx_a]))
          subst hd₀; exact Or.inl ⟨j₁, rfl⟩
      · exact (hD_disj (p j) ⟨hd, hp_DR j⟩).elim
      · have hqR : D_R (q_raw j j.2) := by
          have h1 : M_k.α (p j) = q_raw j j.2 := (hαpq_k j j.2).1
          rw [← h1]; exact (hDR_inv_α' _).mpr (hp_DR j)
        exact (hD_disj (q_raw j j.2) ⟨hd, hqR⟩).elim
    have ha_ne_b : ∀ j : Fin 3, a i ≠ b j := fun j heq ↦ by
      have h1 : C i = C j := by rw [← hvtx_a i, ← hvtx_b j, heq]
      have hij : i = j := hC h1
      subst hij
      have h2 := congrArg (fun d ↦ M.vtx (M.α d)) heq
      have hα_b : M.α (b i) = a ((finRotate 3)⁻¹ i) := by
        have h3 := hα ((finRotate 3)⁻¹ i)
        rw [hrot_inv] at h3
        rw [← h3, M.hα]
      rw [hα, hvtx_b, hα_b, hvtx_a] at h2
      have h3 := hC h2
      fin_cases i <;> exact absurd h3 (by decide)
    have hρ'_a : ρ' (ι (a i)) = u i := by
      have hsc_au : ρ'.SameCycle (ι (a i)) (u i) :=
        (subtypePerm_sameCycle_iff hDL_inv_ρ' ⟨ι (a i), ha_DL i⟩ ⟨u i, hu_DL i⟩).mp
          ((hsameL ⟨ι (a i), ha_DL i⟩ ⟨u i, hu_DL i⟩).mpr (by rw [hv_k, hvtx_a, hvu]))
      have hmem : D_L (ρ' (ι (a i))) := (hDL_inv_ρ' _).mpr (ha_DL i)
      have hv_eq : M_k.vtx (ρ' (ι (a i))) = C i := by
        have hsc1 : ρ'.SameCycle (ρ' (ι (a i))) (ι (a i)) :=
          Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩
        have h1 := (hsameL ⟨ρ' (ι (a i)), hmem⟩ ⟨ι (a i), ha_DL i⟩).mp
          ((subtypePerm_sameCycle_iff hDL_inv_ρ' _ _).mpr hsc1)
        exact h1.trans (by rw [hv_k, hvtx_a])
      rcases hDL_eq (ρ' (ι (a i))) hmem with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hij : j = i := hC (by rw [← hvu j, hj, hv_eq])
        subst j; exact hj.symm
      · dsimp only [Function.comp_apply] at hj
        have hij : j = i := hC (by rw [← hvtx_a j, ← hv_k, hj, hv_eq])
        subst j
        have hfix : ρ' (ι (a i)) = ι (a i) := hj.symm
        obtain ⟨t, ht⟩ := hsc_au.exists_nat_pow_eq
        have hpow_fix : ∀ n : ℕ, (ρ' ^ n) (ι (a i)) = ι (a i) := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [pow_succ', Perm.mul_apply, ihn, hfix]
        rw [hpow_fix] at ht
        exact (ha_ne_b i (ι.injective ht)).elim
    have ha_not_P : ∀ j, ι (a i) ≠ u j ∧ ι (a i) ≠ p j := fun j ↦
      ⟨fun h ↦ ha_ne_b j (ι.injective h), fun h ↦ (hpq_out j j.2).1 ⟨a i, h⟩⟩
    have hmk_a : M_k.ρ (ι (a i)) = u i := by
      have h1 : ρ' (ι (a i)) = M_k.ρ (ι (a i)) := by
        change M_k.ρ (sp (ι (a i))) = M_k.ρ (ι (a i))
        rw [hsp_other (ι (a i)) ha_not_P]
      exact h1.symm.trans hρ'_a
    have hd_formula := hρd_k (a i) (fun j _ ↦ ha_ne_b (finRotate 3 j))
    rw [hmk_a] at hd_formula
    split_ifs at hd_formula with hex
    · exact ((hpq_out _ (Classical.choose_spec hex).1).1 ⟨b i, hd_formula⟩).elim
    · exact (ι.injective hd_formula).symm
  · intro hab_ne
    have hab_all : ∀ i j : Fin k, a i ≠ b j := fun i j h ↦ by
      have hij : i = j := hC (by rw [← hvtx_a i, ← hvtx_b j, h])
      subst hij; exact hab_ne i h
    have htr_a : ∀ i, tr (a i) = ι (a i) := fun i ↦
      htr_ne_k (a i) (fun j _ ↦ hab_all i (finRotate k j))
    have hDL_a : ∀ i, D_L (tr (a i)) := fun i ↦ by
      rw [htr_a i]
      have hαu : M_k.α (ι (a i)) = u (finRotate k i) := by
        change M_k.α (ι (a i)) = ι (b (finRotate k i)); rw [hα_k, hα]
      exact (hDL_inv_α' _).mp (hαu ▸ hu_DL (finRotate k i))
    have hto_a : ∀ i, toLR (a i) = Sum.inl (M_L.α (fc_L.dart (finRotate k i))) := fun i ↦ by
      dsimp only [toLR]
      simp only [hDL_a i, ↓reduceDIte]
      congr 1
      change eL ⟨tr (a i), hDL_a i⟩ = M_L.α (eL ⟨u (finRotate k i), hu_DL (finRotate k i)⟩)
      rw [hαL_e]
      congr 1
      apply Subtype.ext
      change tr (a i) = M_k.α (ι (b (finRotate k i)))
      rw [htr_a i, hα_k, ← hα i, M.hα]
    have hto_b : ∀ i, toLR (b i) = Sum.inr (M_R.α (fc_R.dart (Fin.rev ((finRotate k)⁻¹ i)))) := by
      intro i
      have htr_bi : tr (b i) = q' i := by
        have h1 := htr_b_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2
        rwa [hrot_inv i] at h1
      have hαq : M_k.α (q' i) = p ((finRotate k)⁻¹ i) :=
        (hαpq_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).2
      have hDR_bi : D_R (tr (b i)) := by
        rw [htr_bi]
        exact (hDR_inv_α' _).mp (hαq ▸ hp_DR ((finRotate k)⁻¹ i))
      have hnDL : ¬ D_L (tr (b i)) := fun h ↦ hD_disj _ ⟨h, hDR_bi⟩
      dsimp only [toLR]
      simp only [hnDL, ↓reduceDIte]
      congr 1
      change eR ⟨tr (b i), _⟩ = M_R.α (eR ⟨p (Fin.rev (Fin.rev ((finRotate k)⁻¹ i))), _⟩)
      rw [hαR_e]
      congr 1
      apply Subtype.ext
      change tr (b i) = M_k.α (p (Fin.rev (Fin.rev ((finRotate k)⁻¹ i))))
      rw [Fin.rev_rev, htr_bi, (hαpq_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).1]
    refine ⟨hto_a, ?_, ?_⟩
    · intro d dL hdL hne_a
      have hne_b : ∀ j : Fin k, d ≠ b (finRotate k j) := fun j h ↦ by
        rw [h, hto_b] at hdL; exact Sum.inr_ne_inl hdL
      have hα_ne_b : ∀ j : Fin k, M.α d ≠ b (finRotate k j) := fun j h ↦
        hne_a j (by rw [← M.hα d, h, ← hα j, M.hα])
      have htr_d : tr d = ι d := htr_ne_k d (fun j _ ↦ hne_b j)
      have htr_αd : tr (M.α d) = M_k.α (tr d) := by
        rw [htr_ne_k (M.α d) (fun j _ ↦ hα_ne_b j), htr_d, hα_k]
      dsimp only [toLR] at hdL ⊢
      by_cases hL : D_L (tr d)
      · simp only [hL, ↓reduceDIte] at hdL
        have hdL_eq : eL ⟨tr d, hL⟩ = dL := Sum.inl.inj hdL
        subst hdL_eq
        have hL' : D_L (tr (M.α d)) := htr_αd ▸ (hDL_inv_α' _).mpr hL
        simp only [hL', ↓reduceDIte, hαL_e]
        congr 1; congr 1; exact Subtype.ext htr_αd
      · simp only [hL, ↓reduceDIte] at hdL; exact (Sum.inr_ne_inl hdL).elim
    · intro d dR hdR hne_b
      have hα_ne_b : ∀ j : Fin k, M.α d ≠ b (finRotate k j) := fun j h ↦ by
        have hda : d = a j := by rw [← M.hα d, h, ← hα j, M.hα]
        rw [hda, hto_a] at hdR; exact Sum.inl_ne_inr hdR
      have htr_d : tr d = ι d := htr_ne_k d (fun j _ ↦ hne_b (finRotate k j))
      have htr_αd : tr (M.α d) = M_k.α (tr d) := by
        rw [htr_ne_k (M.α d) (fun j _ ↦ hα_ne_b j), htr_d, hα_k]
      dsimp only [toLR] at hdR ⊢
      by_cases hL : D_L (tr d)
      · simp only [hL, ↓reduceDIte] at hdR; exact (Sum.inl_ne_inr hdR).elim
      · simp only [hL, ↓reduceDIte] at hdR
        have hdR_eq : eR ⟨tr d, (hDR_iff_not_DL _).mpr hL⟩ = dR := Sum.inr.inj hdR
        subst hdR_eq
        have hnL' : ¬ D_L (tr (M.α d)) := fun h ↦ hL ((hDL_inv_α' _).mp (htr_αd ▸ h))
        simp only [hnL', ↓reduceDIte, hαR_e]
        congr 1; congr 1; exact Subtype.ext htr_αd
  · intro i
    have htr_bi : tr (b i) = q' i := by
      have h1 := htr_b_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2
      rwa [hrot_inv i] at h1
    have hαq : M_k.α (q' i) = p ((finRotate k)⁻¹ i) :=
      (hαpq_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).2
    have hDR_bi : D_R (tr (b i)) := by
      rw [htr_bi]
      exact (hDR_inv_α' _).mp (hαq ▸ hp_DR ((finRotate k)⁻¹ i))
    have hnDL : ¬ D_L (tr (b i)) := fun h ↦ hD_disj _ ⟨h, hDR_bi⟩
    dsimp only [toLR]
    simp only [hnDL, ↓reduceDIte]
    congr 1
    change eR ⟨tr (b i), _⟩ = M_R.α (eR ⟨p (Fin.rev (Fin.rev ((finRotate k)⁻¹ i))), _⟩)
    rw [hαR_e]
    congr 1
    apply Subtype.ext
    change tr (b i) = M_k.α (p (Fin.rev (Fin.rev ((finRotate k)⁻¹ i))))
    rw [Fin.rev_rev, htr_bi, (hαpq_k ((finRotate k)⁻¹ i) ((finRotate k)⁻¹ i).2).1]

/-- Empty triangle lemma: in a simple `Q4CMap`, if a triangle `T : Fin 3 → W` does not separate
any vertex of `W \ Set.range T` from a `≥ 4`-cycle `fc_out`, then `T` is literally an empty
triangle face of `M` (disjoint from `fc_out`) whose darts around every corner of `T` are
consecutive in `M.ρ`. -/
theorem isEmptyTriangleFace_of_no_interior_vertices (M : Q4CMap W) (hsim : M.IsSimple)
    {m : ℕ} (hm : 4 ≤ m) {C : Fin m → W} (hC : Function.Injective C) (fc_out : M.FaceCycle C)
    {T : Fin 3 → W} (hT : Function.Injective T)
    (hT_adj : ∀ i : Fin 3, M.toSimpleGraph.Adj (T i) (T (finRotate 3 i)))
    (hno_sep : ∀ v (hv : v ∉ Set.range T), ∃ w, ∃ (hw : w ∈ Set.range C \ Set.range T),
      (M.toSimpleGraph.induce (Set.range T)ᶜ).Reachable ⟨v, hv⟩ ⟨w, hw.2⟩) :
    ∃ (a b : Fin 3 → Fin M.n),
      (∀ i, M.α (a i) = b (finRotate 3 i)) ∧
      (∀ i, M.vtx (a i) = T i) ∧ (∀ i, M.vtx (b i) = T i) ∧
      ((∃ fc_T : M.FaceCycle T,
          (∀ i, fc_T.dart i = b i) ∧ (∀ i, M.ρ (b i) = a i) ∧
          ¬ M.facePerm.SameCycle (fc_out.dart ⟨0, by omega⟩) (b 0)) ∨
       (∃ fc_T : M.FaceCycle (T ∘ Fin.rev),
          (∀ i, fc_T.dart i = a (Fin.rev i)) ∧ (∀ i, M.ρ (a i) = b i) ∧
          ¬ M.facePerm.SameCycle (fc_out.dart ⟨0, by omega⟩) (a 0))) := by
  classical
  have hex_a : ∀ i : Fin 3, ∃ d : Fin M.n,
      M.vtx d = T i ∧ M.vtx (M.α d) = T (finRotate 3 i) := fun i ↦ by
    obtain ⟨_, d, h1, h2⟩ := hT_adj i
    exact ⟨d, h1, h2⟩
  let a : Fin 3 → Fin M.n := fun i ↦ Classical.choose (hex_a i)
  let b : Fin 3 → Fin M.n := fun i ↦ M.α (a ((finRotate 3)⁻¹ i))
  have hvtx_a : ∀ i, M.vtx (a i) = T i := fun i ↦ (Classical.choose_spec (hex_a i)).1
  have hα_ab : ∀ i, M.α (a i) = b (finRotate 3 i) := fun i ↦ by
    dsimp only [b]
    have h : (finRotate 3)⁻¹ (finRotate 3 i) = i := by
      rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    rw [h]
  have hvtx_b : ∀ i, M.vtx (b i) = T i := fun i ↦ by
    have h1 := (Classical.choose_spec (hex_a ((finRotate 3)⁻¹ i))).2
    have h2 : finRotate 3 ((finRotate 3)⁻¹ i) = i := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    exact h1.trans (congrArg T h2)
  obtain ⟨V_L, V_R, hCL, hCR, M_L, M_R, fc_L, fc_R, toLR, hV_un, hV_int,
    hadjL, hadjR, hadj_cov, hto_inj, htoL, htoR, hempR, hempL, _, _⟩ :=
    M.exists_cutCycle (by omega : 2 ≤ 3) hT a b hα_ab hvtx_a hvtx_b
  have hC_out_ne : ∃ w ∈ Set.range C \ Set.range T, True := by
    by_contra hsub
    push Not at hsub
    have hsub' : Set.range C ⊆ Set.range T := fun w hw ↦ by
      by_contra hnt; exact hsub w ⟨hw, hnt⟩
    have hle : m ≤ 3 := by
      have hcard1 : (Set.range C).ncard = m := by
        rw [Set.ncard_range_of_injective hC, Nat.card_fin]
      have hcard2 : (Set.range T).ncard = 3 := by
        rw [Set.ncard_range_of_injective hT, Nat.card_fin]
      rw [← hcard1, ← hcard2]
      exact Set.ncard_le_ncard hsub' (Set.toFinite _)
    omega
  have hno_cross : ∀ u v, M.toSimpleGraph.Adj u v →
      u ∈ V_L \ Set.range T → v ∉ V_R \ Set.range T := by
    intro u v huv ⟨huL, huT⟩ ⟨hvR, hvT⟩
    rcases hadj_cov u v huv with ⟨_, hvL, _⟩ | ⟨huR, _, _⟩
    · exact hvT (hV_int ▸ ⟨hvL, hvR⟩)
    · exact huT (hV_int ▸ ⟨huL, huR⟩)
  let Tc : Set W := (Set.range T)ᶜ
  have hreach_L : ∀ {x y : Tc},
      (M.toSimpleGraph.induce Tc).Reachable x y →
      x.1 ∈ V_L → y.1 ∈ V_L := by
    intro x y h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact id
    | @cons u v w huv p' ih =>
      intro huL
      apply ih
      have hv_notR : v.1 ∉ V_R \ Set.range T := hno_cross u.1 v.1 huv ⟨huL, u.2⟩
      have hv_mem : v.1 ∈ V_L ∪ V_R := hV_un ▸ Set.mem_univ v.1
      rcases hv_mem with hvL | hvR
      · exact hvL
      · exact (hv_notR ⟨hvR, v.2⟩).elim
  have hreach_R : ∀ {x y : Tc},
      (M.toSimpleGraph.induce Tc).Reachable x y →
      x.1 ∈ V_R → y.1 ∈ V_R := by
    intro x y h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact id
    | @cons u v w huv p' ih =>
      intro huR
      apply ih
      have hv_mem : v.1 ∈ V_L ∪ V_R := hV_un ▸ Set.mem_univ v.1
      rcases hv_mem with hvL | hvR
      · exfalso
        exact hno_cross v.1 u.1 huv.symm ⟨hvL, v.2⟩ ⟨huR, u.2⟩
      · exact hvR
  have hC_side : Set.range C ⊆ V_L ∨ Set.range C ⊆ V_R := by
    cases h0 : toLR (fc_out.dart ⟨0, by omega⟩) with
    | inl dL0 =>
      left
      have hall : ∀ t : ℕ,
          ∃ dL, toLR ((M.facePerm ^ t) (fc_out.dart ⟨0, by omega⟩)) = Sum.inl dL := by
        intro t
        induction t with
        | zero => exact ⟨dL0, h0⟩
        | succ t ih =>
          obtain ⟨dL, hdL⟩ := ih
          rw [pow_succ', Perm.mul_apply]
          exact ⟨M_L.facePerm dL, (htoL _ _ hdL).2.2⟩
      rintro w ⟨i, rfl⟩
      obtain ⟨t, ht⟩ := (fc_out.sameCycle_dart ⟨0, by omega⟩ i).exists_nat_pow_eq
      obtain ⟨dL, hdL⟩ := hall t
      rw [ht] at hdL
      have hv := (htoL _ _ hdL).1
      rw [fc_out.hvtx] at hv
      rw [← hv]
      exact (M_L.vtx dL).2
    | inr dR0 =>
      right
      have hall : ∀ t : ℕ,
          ∃ dR, toLR ((M.facePerm ^ t) (fc_out.dart ⟨0, by omega⟩)) = Sum.inr dR := by
        intro t
        induction t with
        | zero => exact ⟨dR0, h0⟩
        | succ t ih =>
          obtain ⟨dR, hdR⟩ := ih
          rw [pow_succ', Perm.mul_apply]
          exact ⟨M_R.facePerm dR, (htoR _ _ hdR).2.2⟩
      rintro w ⟨i, rfl⟩
      obtain ⟨t, ht⟩ := (fc_out.sameCycle_dart ⟨0, by omega⟩ i).exists_nat_pow_eq
      obtain ⟨dR, hdR⟩ := hall t
      rw [ht] at hdR
      have hv := (htoR _ _ hdR).1
      rw [fc_out.hvtx] at hv
      rw [← hv]
      exact (M_R.vtx dR).2
  have hnot_out_of_fc : ∀ (fc_T : M.FaceCycle T),
      ¬ M.facePerm.SameCycle (fc_out.dart ⟨0, by omega⟩) (fc_T.dart 0) := by
    intro fc_T hsc
    obtain ⟨w, ⟨hwC, hwT⟩, _⟩ := hC_out_ne
    have h1 : w ∈ M.faceVerts (fc_out.dart ⟨0, by omega⟩) := by
      rw [fc_out.faceVerts_eq_range]; exact hwC
    have h2 : M.faceVerts (fc_out.dart ⟨0, by omega⟩) =
        M.faceVerts (fc_T.dart ⟨0, by omega⟩) := by
      ext z; simp only [mem_faceVerts_iff]
      exact ⟨fun ⟨d, hd, hdz⟩ ↦ ⟨d, hsc.symm.trans hd, hdz⟩,
             fun ⟨d, hd, hdz⟩ ↦ ⟨d, hsc.trans hd, hdz⟩⟩
    rw [h2, fc_T.faceVerts_eq_range] at h1
    exact hwT h1
  refine ⟨a, b, hα_ab, hvtx_a, hvtx_b, ?_⟩
  rcases hC_side with hCL_sub | hCR_sub
  · left
    have hVR_eq : V_R = Set.range T := by
      ext v
      constructor
      · intro hvR
        by_contra hvT
        obtain ⟨w, ⟨hwC, hwT⟩, hreach⟩ := hno_sep v hvT
        have hwR : w ∈ V_R := hreach_R hreach hvR
        exact hwT (hV_int ▸ ⟨hCL_sub hwC, hwR⟩)
      · rintro ⟨i, rfl⟩; exact hCR i
    have hρb := hempR hsim rfl hVR_eq
    let fc_T : M.FaceCycle T :=
      { dart := b
        hstep := fun i ↦ by rw [facePerm_def, Perm.mul_apply, hρb, hα_ab]
        hvtx := hvtx_b
        hinj := fun i j h ↦ hT (by rw [← hvtx_b i, ← hvtx_b j, h]) }
    exact ⟨fc_T, fun _ ↦ rfl, hρb, hnot_out_of_fc fc_T⟩
  · right
    have hVL_eq : V_L = Set.range T := by
      ext v
      constructor
      · intro hvL
        by_contra hvT
        obtain ⟨w, ⟨hwC, hwT⟩, hreach⟩ := hno_sep v hvT
        have hwL : w ∈ V_L := hreach_L hreach hvL
        exact hwT (hV_int ▸ ⟨hwL, hCR_sub hwC⟩)
      · rintro ⟨i, rfl⟩; exact hCL i
    have hρa := hempL hsim rfl hVL_eq
    have hrev_rot : ∀ i : Fin 3, (finRotate 3)⁻¹ (Fin.rev i) = Fin.rev (finRotate 3 i) := by
      intro i; fin_cases i <;> rfl
    have hα_b : ∀ i : Fin 3, M.α (b i) = a ((finRotate 3)⁻¹ i) := fun i ↦ by
      dsimp only [b]; exact M.hα _
    let fc_T : M.FaceCycle (T ∘ Fin.rev) :=
      { dart := fun i ↦ a (Fin.rev i)
        hstep := fun i ↦ by
          rw [facePerm_def, Perm.mul_apply, hρa, hα_b, hrev_rot]
        hvtx := fun i ↦ hvtx_a (Fin.rev i)
        hinj := fun i j h ↦ Fin.rev_injective (hT (by
          have h' : a (Fin.rev i) = a (Fin.rev j) := h
          rw [← hvtx_a (Fin.rev i), ← hvtx_a (Fin.rev j), h'])) }
    have hnot_out : ¬ M.facePerm.SameCycle (fc_out.dart ⟨0, by omega⟩) (a 0) := by
      intro hsc
      have hsc' : M.facePerm.SameCycle (fc_out.dart ⟨0, by omega⟩) (fc_T.dart ⟨0, by omega⟩) :=
        hsc.trans (fc_T.sameCycle_dart 2 ⟨0, by omega⟩)
      obtain ⟨w, ⟨hwC, hwT⟩, _⟩ := hC_out_ne
      have h1 : w ∈ M.faceVerts (fc_out.dart ⟨0, by omega⟩) := by
        rw [fc_out.faceVerts_eq_range]; exact hwC
      have h2 : M.faceVerts (fc_out.dart ⟨0, by omega⟩) =
          M.faceVerts (fc_T.dart ⟨0, by omega⟩) := by
        ext z; simp only [mem_faceVerts_iff]
        exact ⟨fun ⟨d, hd, hdz⟩ ↦ ⟨d, hsc'.symm.trans hd, hdz⟩,
               fun ⟨d, hd, hdz⟩ ↦ ⟨d, hsc'.trans hd, hdz⟩⟩
      rw [h2, fc_T.faceVerts_eq_range] at h1
      obtain ⟨i, rfl⟩ := h1
      exact hwT ⟨Fin.rev i, rfl⟩
    exact ⟨fc_T, fun _ ↦ rfl, hρa, hnot_out⟩


end Q4CMap

end SimpleGraph
