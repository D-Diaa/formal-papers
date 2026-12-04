module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBase

/-!
# Flatness Theorem Reductions: Degree-3 Contraction and 2-Separations

This module implements the two structural reduction steps for the Robertson–Seymour Flatness
Theorem (`exists_cross_or_flatDecomp`):

1. **Case 3.0 (Boundary degree-3 contraction)**: contracting an interior neighbor `y ∉ range C`
   into a boundary vertex `x = C i₀` whose only neighbors in `F` are its two cycle neighbors and
   `y`, lifting both crosses (`hasCross_lift_of_contract_deg3`) and flat decompositions
   (`flatDecomp_lift_of_contract_deg3`, unconditionally via two edge doublings and one vertex
   split).
2. **Case 2 (2-separations splitting `C` and chords of `C`)**: lifting crosses from either
   side (`hasCross_lift_of_two_sep`), gluing flat decompositions from both sides along the added
   boundary edge (`flatDecomp_glue_of_two_sep`), and reducing chords of `C` to either an
   immediate cross or a 2-separation (`hasCross_or_twoSep_of_chord`).
-/

@[expose] public section

namespace SimpleGraph

open Equiv MulAction

variable {W : Type*}

/-! ### 1. Case 3.0: Contracting an Interior Neighbor into a Degree-3 Boundary Vertex -/

/-- The graph obtained from `F` by contracting the vertex `y` into `x` on `{w // w ≠ y}`. -/
def contractVertexGraph (F : SimpleGraph W) (x y : W) : SimpleGraph {w : W // w ≠ y} where
  Adj u v := u ≠ v ∧ (F.Adj u.1 v.1 ∨ (u.1 = x ∧ F.Adj y v.1) ∨ (v.1 = x ∧ F.Adj y u.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Lift a walk in `contractVertexGraph F x y` whose internal vertices avoid `x` to a walk in `F`
using at most the additional vertex `y`. -/
private lemma liftWalk_contract_of_avoid {F : SimpleGraph W} {x y : W} (hxy : F.Adj x y)
    {u v : {w : W // w ≠ y}} (p : (contractVertexGraph F x y).Walk u v)
    (hp : p.IsPath)
    (havoid : ∀ w ∈ p.support, w.1 = x → w = u ∨ w = v) :
    ∃ q : F.Walk u.1 v.1, ∀ z ∈ q.support, (∃ w ∈ p.support, z = w.1) ∨ z = y := by
  have hlift_no_x : ∀ {a b : {w : W // w ≠ y}} (r : (contractVertexGraph F x y).Walk a b),
      (∀ w ∈ r.support, w.1 ≠ x) →
      ∃ q : F.Walk a.1 b.1, ∀ z ∈ q.support, ∃ w ∈ r.support, z = w.1 := by
    intro a b r
    induction r with
    | nil =>
      intro _
      exact ⟨Walk.nil, fun z hz ↦ ⟨_, Walk.start_mem_support _, by simpa using hz⟩⟩
    | @cons a c b hadj rest ih =>
      intro hno
      have ha_ne : a.1 ≠ x := hno a (Walk.start_mem_support _)
      have hc_ne : c.1 ≠ x := hno c (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hFadj : F.Adj a.1 c.1 := by
        rcases hadj.2 with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · exact (ha_ne h1).elim
        · exact (hc_ne h1).elim
      obtain ⟨q', hq'⟩ := ih (fun w hw ↦ hno w (List.mem_cons_of_mem _ hw))
      refine ⟨Walk.cons hFadj q', fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨a, Walk.start_mem_support _, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hq' z hz'
        exact ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
  have hlift_start_x : ∀ {a b : {w : W // w ≠ y}} (r : (contractVertexGraph F x y).Walk a b),
      r.IsPath → a.1 = x → (∀ w ∈ r.support, w.1 = x → w = a) →
      ∃ q : F.Walk a.1 b.1, ∀ z ∈ q.support, (∃ w ∈ r.support, z = w.1) ∨ z = y := by
    intro a b r hr ha honly
    cases r with
    | nil =>
      exact ⟨Walk.nil, fun z hz ↦ Or.inl ⟨a, Walk.start_mem_support _, by simpa using hz⟩⟩
    | @cons _ c _ hadj rest =>
      have hno_rest : ∀ w ∈ rest.support, w.1 ≠ x := by
        intro w hw hwx
        have hwa : w = a := honly w (List.mem_cons_of_mem _ hw) hwx
        have hnd := hr.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hwa ▸ hw)
      obtain ⟨q', hq'⟩ := hlift_no_x rest hno_rest
      have hc_ne : c.1 ≠ x := hno_rest c (Walk.start_mem_support _)
      rcases hadj.2 with hF | ⟨_, hyc⟩ | ⟨hcx, _⟩
      · refine ⟨Walk.cons hF q', fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl ⟨a, Walk.start_mem_support _, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := hq' z hz'
          exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · refine ⟨Walk.cons (ha.symm ▸ hxy) (Walk.cons hyc q'), fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact Or.inl ⟨a, Walk.start_mem_support _, rfl⟩
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact Or.inr rfl
          · obtain ⟨w, hw, rfl⟩ := hq' z hz2
            exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · exact (hc_ne hcx).elim
  by_cases hu : u.1 = x
  · by_cases hv : v.1 = x
    · have huv : u = v := Subtype.ext (hu.trans hv.symm)
      subst huv
      exact ⟨Walk.nil, fun z hz ↦ Or.inl ⟨u, Walk.start_mem_support _, by simpa using hz⟩⟩
    · exact hlift_start_x p hp hu (fun w hw hwx ↦
        (havoid w hw hwx).resolve_right (fun h ↦ hv (h ▸ hwx)))
  · by_cases hv : v.1 = x
    · have hp_rev : p.reverse.IsPath := hp.reverse
      obtain ⟨q, hq⟩ := hlift_start_x p.reverse hp_rev hv (fun w hw hwx ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact (havoid w hw hwx).resolve_left (fun h ↦ hu (h ▸ hwx)))
      refine ⟨q.reverse, fun z hz ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz
      rcases hq z hz with ⟨w, hw, rfl⟩ | rfl
      · rw [Walk.support_reverse, List.mem_reverse] at hw
        exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr rfl
    · obtain ⟨q, hq⟩ := hlift_no_x p (fun w hw hwx ↦ by
        rcases havoid w hw hwx with rfl | rfl
        · exact hu hwx
        · exact hv hwx)
      exact ⟨q, fun z hz ↦ Or.inl (hq z hz)⟩

/-- **Case 3.0 (Cross Lifting)**: Any cross in `contractVertexGraph F (C i₀) y` lifts to a cross
in `F`. -/
theorem hasCross_lift_of_contract_deg3 {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    (hC : Function.Injective C) (i₀ : Fin m) {y : W} (hy : y ∉ Set.range C)
    (hxy : F.Adj (C i₀) y)
    (hcross : HasCross (contractVertexGraph F (C i₀) y)
      (fun i ↦ ⟨C i, fun h ↦ hy ⟨i, h⟩⟩)) :
    HasCross F C := by
  let C' : Fin m → {w : W // w ≠ y} := fun i ↦ ⟨C i, fun h ↦ hy ⟨i, h⟩⟩
  have hC' : Function.Injective C' := fun i j h ↦ hC (congrArg Subtype.val h)
  obtain ⟨a, b, c, d, hord, p₁, p₂, hp₁, hp₂, hdisj, hstrict₁, hstrict₂⟩ :=
    hcross.toStrict hC'
  have havoid₁ : ∀ w ∈ p₁.support, w.1 = C i₀ → w = C' a ∨ w = C' c :=
    fun w hw hwx ↦ hstrict₁ w hw ⟨i₀, Subtype.ext hwx.symm⟩
  have havoid₂ : ∀ w ∈ p₂.support, w.1 = C i₀ → w = C' b ∨ w = C' d :=
    fun w hw hwx ↦ hstrict₂ w hw ⟨i₀, Subtype.ext hwx.symm⟩
  have hlift_plain :
      ∀ {u v : {w : W // w ≠ y}} (r : (contractVertexGraph F (C i₀) y).Walk u v),
      (∀ w ∈ r.support, w.1 ≠ C i₀) →
      ∃ q : F.Walk u.1 v.1, ∀ z ∈ q.support, ∃ w ∈ r.support, z = w.1 := by
    intro u v r
    induction r with
    | nil =>
      intro _
      exact ⟨Walk.nil, fun z hz ↦ ⟨_, Walk.start_mem_support _, by simpa using hz⟩⟩
    | @cons u t v hadj rest ih =>
      intro hno
      have hu_ne : u.1 ≠ C i₀ := hno u (Walk.start_mem_support _)
      have ht_ne : t.1 ≠ C i₀ := hno t (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hFadj : F.Adj u.1 t.1 := by
        rcases hadj.2 with h | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · exact (hu_ne h1).elim
        · exact (ht_ne h1).elim
      obtain ⟨q', hq'⟩ := ih (fun w hw ↦ hno w (List.mem_cons_of_mem _ hw))
      refine ⟨Walk.cons hFadj q', fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨u, Walk.start_mem_support _, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := hq' z hz'
        exact ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
  by_cases h1x : ∃ w ∈ p₁.support, w.1 = C i₀
  · obtain ⟨w₁, hw₁, hw₁x⟩ := h1x
    have h2_no_x : ∀ w ∈ p₂.support, w.1 ≠ C i₀ := fun w hw hwx ↦
      hdisj hw₁ ((Subtype.ext (hw₁x.trans hwx.symm)) ▸ hw)
    obtain ⟨q₁, hq₁⟩ := liftWalk_contract_of_avoid hxy p₁ hp₁ havoid₁
    obtain ⟨q₂, hq₂⟩ := hlift_plain p₂ h2_no_x
    refine ⟨a, b, c, d, hord, q₁, q₂, fun z hz₁ hz₂ ↦ ?_⟩
    obtain ⟨w₂, hw₂, rfl⟩ := hq₂ z hz₂
    rcases hq₁ w₂.1 hz₁ with ⟨u₁, hu₁, heq⟩ | hy_eq
    · exact hdisj hu₁ ((Subtype.ext heq.symm) ▸ hw₂)
    · exact w₂.2 hy_eq
  · push Not at h1x
    obtain ⟨q₁, hq₁⟩ := hlift_plain p₁ h1x
    obtain ⟨q₂, hq₂⟩ := liftWalk_contract_of_avoid hxy p₂ hp₂ havoid₂
    refine ⟨a, b, c, d, hord, q₁, q₂, fun z hz₁ hz₂ ↦ ?_⟩
    obtain ⟨w₁, hw₁, rfl⟩ := hq₁ z hz₁
    rcases hq₂ w₁.1 hz₂ with ⟨u₂, hu₂, heq⟩ | hy_eq
    · exact hdisj hw₁ ((Subtype.ext heq) ▸ hu₂)
    · exact w₁.2 hy_eq

/-- **Case 3.0 (Flat Decomposition Lifting)**: If `x = C i₀` has no neighbors in `F` other than
its two cycle neighbors and `y ∉ range C`, then any flat decomposition of
`contractVertexGraph F x y` lifts unconditionally to a flat decomposition of `F`. -/
theorem flatDecomp_lift_of_contract_deg3 {F : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    (i₀ : Fin m) {y : W} (hy : y ∉ Set.range C) (_hxy : F.Adj (C i₀) y)
    (hx_nbr : ∀ w, F.Adj (C i₀) w →
      w = C ((finRotate m)⁻¹ i₀) ∨ w = C (finRotate m i₀) ∨ w = y)
    (fd' : FlatDecomp (contractVertexGraph F (C i₀) y)
      (fun i ↦ ⟨C i, fun h ↦ hy ⟨i, h⟩⟩)) :
    Nonempty (FlatDecomp F C) := by
  classical
  set x := C i₀
  let C' : Fin m → {w : W // w ≠ y} := fun i ↦ ⟨C i, fun h ↦ hy ⟨i, h⟩⟩
  let i_prev : Fin m := (finRotate m)⁻¹ i₀
  let i_next : Fin m := finRotate m i₀
  have hrot_inv : ∀ i : Fin m, finRotate m ((finRotate m)⁻¹ i) = i := fun i ↦ by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinv_rot : ∀ i : Fin m, (finRotate m)⁻¹ (finRotate m i) = i := fun i ↦ by
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hne_prev : i_prev ≠ i₀ := fun h ↦ by
    have h1 := q4cDist_pow_finRotate i_prev 1 (by omega)
    rw [pow_one, hrot_inv, h, q4cDist_self] at h1
    omega
  have hne_next : i_next ≠ i₀ := fun h ↦ by
    have h1 := q4cDist_pow_finRotate i₀ 1 (by omega)
    rw [pow_one] at h1
    change q4cDist i₀ i_next = 1 at h1
    rw [h, q4cDist_self] at h1
    omega
  have hne_pn : i_prev ≠ i_next := fun h ↦ by
    have h1 : (finRotate m ^ 2) i_prev = i_next := by
      rw [pow_two, Perm.mul_apply, hrot_inv]
    have h2 := q4cDist_pow_finRotate i_prev 2 (by omega)
    rw [h1, ← h, q4cDist_self] at h2
    omega
  let M' := fd'.M
  let fc' := fd'.fc
  let xU : fd'.U := ⟨C' i₀, fd'.hCU i₀⟩
  let prevU : fd'.U := ⟨C' i_prev, fd'.hCU i_prev⟩
  let nextU : fd'.U := ⟨C' i_next, fd'.hCU i_next⟩
  have hxU_ne_prev : xU ≠ prevU := fun h ↦
    hne_prev (hC (congrArg (fun u : fd'.U ↦ u.1.1) h)).symm
  have hxU_ne_next : xU ≠ nextU := fun h ↦
    hne_next (hC (congrArg (fun u : fd'.U ↦ u.1.1) h)).symm
  have hprev_ne_next : prevU ≠ nextU := fun h ↦
    hne_pn (hC (congrArg (fun u : fd'.U ↦ u.1.1) h))
  let d₀ : Fin M'.n := fc'.dart i₀
  let d₁ : Fin M'.n := M'.ρ d₀
  have hvd₀ : M'.vtx d₀ = xU := fc'.hvtx i₀
  have hvd₁ : M'.vtx d₁ = xU := by
    rw [← hvd₀]
    exact (M'.hvtx_sameCycle d₁ d₀).mp ⟨-1, by
      rw [zpow_neg_one]; exact M'.ρ.symm_apply_apply d₀⟩
  have hαd₀_vtx : M'.vtx (M'.α d₀) = prevU := by
    have h1 : M'.facePerm (fc'.dart i_prev) = d₀ := by
      rw [fc'.hstep i_prev, hrot_inv]
    have h2 : M'.α d₀ = M'.ρ (fc'.dart i_prev) := by
      rw [← h1, Q4CMap.facePerm_def, Perm.mul_apply, M'.hα]
    rw [h2]
    have h3 : M'.vtx (M'.ρ (fc'.dart i_prev)) = M'.vtx (fc'.dart i_prev) :=
      (M'.hvtx_sameCycle _ _).mp ⟨-1, by rw [zpow_neg_one]; exact M'.ρ.symm_apply_apply _⟩
    rw [h3, fc'.hvtx i_prev]
  have hαd₁_eq : M'.α d₁ = fc'.dart i_next := by
    change M'.α (M'.ρ d₀) = fc'.dart i_next
    rw [← Perm.mul_apply, ← Q4CMap.facePerm_def]
    exact fc'.hstep i₀
  have hαd₁_vtx : M'.vtx (M'.α d₁) = nextU := by
    rw [hαd₁_eq]; exact fc'.hvtx i_next
  have hd₀_ne_α : M'.α d₀ ≠ d₀ := fun h ↦
    hxU_ne_prev (by rw [← hvd₀, ← hαd₀_vtx, h])
  have hd₀_ne_d₁ : d₀ ≠ d₁ := fun h ↦
    hprev_ne_next (by rw [← hαd₀_vtx, ← hαd₁_vtx, h])
  -- Step 1: Double edge `d₀` (from `xU` to `prevU`)
  obtain ⟨M₁, ι₁, p₁, q₁, tr₁, hp₁_out, hq₁_out, hp₁q₁, hcov₁,
    hv₁, hvp₁, hvq₁, hαp₁, hαq₁, hα₁, hρp₁, hρq₁, hρ₁_ne,
    hfp₁, hfαd₀, htr₁_def, hvtr₁, hftr₁, htr₁_av, hgr₁⟩ :=
    M'.exists_doubleEdge d₀ hd₀_ne_α
  -- Step 2: Double edge `a₂ := M₁.α (ι₁ d₁)` (from `nextU` to `xU`)
  let a₂ : Fin M₁.n := M₁.α (ι₁ d₁)
  have hαa₂ : M₁.α a₂ = ι₁ d₁ := M₁.hα (ι₁ d₁)
  have hva₂ : M₁.vtx a₂ = nextU := by dsimp [a₂]; rw [hα₁, hv₁, hαd₁_vtx]
  have ha₂_ne_α : M₁.α a₂ ≠ a₂ := fun h ↦
    hxU_ne_next (by rw [← hvd₁, ← hv₁ d₁, ← hαa₂, h, hva₂])
  obtain ⟨M₂, ι₂, p₂, q₂, tr₂, hp₂_out, hq₂_out, hp₂q₂, hcov₂,
    hv₂, hvp₂, hvq₂, hαp₂, hαq₂, hα₂, hρp₂, hρq₂, hρ₂_ne,
    hfp₂, hfd₁, htr₂_def, hvtr₂, hftr₂, htr₂_av, hgr₂⟩ :=
    M₁.exists_doubleEdge a₂ ha₂_ne_α
  -- Step 3: Split vertex `xU` along `p := ι₂ p₁` and `q := ι₂ (ι₁ d₁)`
  let p : Fin M₂.n := ι₂ p₁
  let q : Fin M₂.n := ι₂ (ι₁ d₁)
  have hp_ne_q : p ≠ q := fun h ↦ hp₁_out ⟨d₁, (ι₂.injective h).symm⟩
  have hvp : M₂.vtx p = xU := by rw [hv₂, hvp₁, hvd₀]
  have hvq : M₂.vtx q = xU := by rw [hv₂, hv₁, hvd₁]
  obtain ⟨M₃, ι₃, e₁, e₂, he₁_out, he₂_out, he₁₂, hcov₃,
    hve₁, hve₂, hαe₁, hαe₂, hα₃, hv_p, hv_q, hv_other, hv_cases,
    hρe₁, hρq, hρe₂, hρp, hρ₃_ne,
    hf_p, hf_e₁, hf_q, hf_e₂, hf₃_ne⟩ :=
    M₂.exists_splitVertex p q hp_ne_q (hvp.trans hvq.symm)
  -- Check `M₂.ρ p = ι₂ (ι₁ d₀)` and `M₂.ρ (ι₂ (ι₁ d₀)) = q`, pinning down `M₃.vtx` on `M₂`.
  have hρ₁_d₀ : M₁.ρ (ι₁ d₀) = ι₁ d₁ := by
    have h1 : d₀ ≠ M'.ρ⁻¹ d₀ := fun h ↦ hd₀_ne_d₁ (by
      change d₀ = M'.ρ d₀
      conv_rhs => rw [h]
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])
    have h2 : d₀ ≠ M'.α d₀ := hd₀_ne_α.symm
    exact hρ₁_ne d₀ h1 h2
  have hp₁_ne_ρa₂ : p₁ ≠ M₁.ρ⁻¹ a₂ := fun h ↦ by
    have hv : M₁.vtx p₁ = M₁.vtx a₂ := by
      rw [h]; exact (M₁.hvtx_sameCycle _ _).mp ⟨1, by
        rw [zpow_one, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩
    rw [hvp₁, hvd₀, hva₂] at hv
    exact hxU_ne_next hv
  have hp₁_ne_αa₂ : p₁ ≠ M₁.α a₂ := fun h ↦
    hp₁_out ⟨d₁, by rw [← hαa₂, h]⟩
  have hd₀_ne_ρa₂ : ι₁ d₀ ≠ M₁.ρ⁻¹ a₂ := fun h ↦ by
    have hv : M₁.vtx (ι₁ d₀) = M₁.vtx a₂ := by
      rw [h]; exact (M₁.hvtx_sameCycle _ _).mp ⟨1, by
        rw [zpow_one, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩
    rw [hv₁, hvd₀, hva₂] at hv
    exact hxU_ne_next hv
  have hd₀_ne_αa₂ : ι₁ d₀ ≠ M₁.α a₂ := fun h ↦
    hd₀_ne_d₁ (ι₁.injective (by rw [← hαa₂]; exact h))
  have hρ₂_p : M₂.ρ p = ι₂ (ι₁ d₀) := by
    rw [hρ₂_ne p₁ hp₁_ne_ρa₂ hp₁_ne_αa₂, hρp₁]
  have hρ₂_d₀ : M₂.ρ (ι₂ (ι₁ d₀)) = q := by
    rw [hρ₂_ne (ι₁ d₀) hd₀_ne_ρa₂ hd₀_ne_αa₂, hρ₁_d₀]
  have hv₃_d₀ : M₃.vtx (ι₃ (ι₂ (ι₁ d₀))) = some xU := by
    have hsc : M₃.ρ.SameCycle (ι₃ (ι₂ (ι₁ d₀))) e₁ :=
      ⟨-1, by
        rw [zpow_neg_one]; exact M₃.ρ.symm_apply_eq.mpr (by rw [hρe₁, hρ₂_p])⟩
    rw [(M₃.hvtx_sameCycle _ _).mp hsc, hve₁, hvp]
  have hv₃_d₁ : M₃.vtx (ι₃ q) = some xU := by rw [hv_q, hvp]
  have hv₃_other_x : ∀ d₂ : Fin M₂.n,
      M₂.vtx d₂ = xU → d₂ ≠ ι₂ (ι₁ d₀) → d₂ ≠ q → M₃.vtx (ι₃ d₂) = none := by
    intro d₂ hvd₂ hne₀ hneq
    rcases hv_cases d₂ with hsome | ⟨_, hnone⟩
    · exfalso
      have hsc : M₃.ρ.SameCycle (ι₃ d₂) e₁ :=
        (M₃.hvtx_sameCycle _ _).mpr (by rw [hsome, hvd₂, hve₁, hvp])
      -- The `M₃.ρ`-orbit of `e₁` is `{e₁, ι₃ (ι₂ (ι₁ d₀)), ι₃ q}` of size 3!
      have h1 : M₃.ρ e₁ = ι₃ (ι₂ (ι₁ d₀)) := by rw [hρe₁, hρ₂_p]
      have h2 : M₃.ρ (ι₃ (ι₂ (ι₁ d₀))) = ι₃ q := by
        have hne_p : ι₂ (ι₁ d₀) ≠ p := fun h ↦ hp₁_out ⟨d₀, ι₂.injective h⟩
        have hne_q' : ι₂ (ι₁ d₀) ≠ q := fun h ↦
          hd₀_ne_d₁ (ι₁.injective (ι₂.injective h))
        rw [hρ₃_ne _ hne_p hne_q', hρ₂_d₀]
      have h3 : M₃.ρ (ι₃ q) = e₁ := hρq
      have horb : ∀ k : ℕ, (M₃.ρ ^ k) e₁ = e₁ ∨
          (M₃.ρ ^ k) e₁ = ι₃ (ι₂ (ι₁ d₀)) ∨ (M₃.ρ ^ k) e₁ = ι₃ q := by
        intro k
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h | h | h
          · rw [h, h1]; exact Or.inr (Or.inl rfl)
          · rw [h, h2]; exact Or.inr (Or.inr rfl)
          · rw [h, h3]; exact Or.inl rfl
      obtain ⟨k, hk⟩ := hsc.symm.exists_nat_pow_eq
      rcases horb k with h | h | h
      · exact he₁_out ⟨d₂, hk.symm.trans h⟩
      · exact hne₀ (ι₃.injective (hk.symm.trans h))
      · exact hneq (ι₃.injective (hk.symm.trans h))
    · exact hnone
  -- Semiconjugation of ALL original faces via `tr := ι₃ ∘ tr₂ ∘ tr₁`!
  let tr : Fin M'.n ↪ Fin M₃.n := (tr₁.trans tr₂).trans ι₃
  have htr_not_pq : ∀ d : Fin M'.n, tr₂ (tr₁ d) ≠ p ∧ tr₂ (tr₁ d) ≠ q := by
    intro d
    constructor
    · intro h
      by_cases hd : tr₁ d = M₁.α a₂
      · have hval : tr₂ (tr₁ d) = q₂ := by rw [htr₂_def (tr₁ d)]; simp only [hd, ↓reduceIte]
        exact hq₂_out ⟨p₁, (hval.symm.trans h).symm⟩
      · have hval : tr₂ (tr₁ d) = ι₂ (tr₁ d) := by
          rw [htr₂_def (tr₁ d)]; simp only [hd, ↓reduceIte]
        exact (htr₁_av d).1 (ι₂.injective (hval.symm.trans h))
    · intro h
      exact (htr₂_av (tr₁ d)).2 (h.trans (congrArg ι₂ hαa₂.symm))
  have hf_tr : ∀ d : Fin M'.n, M₃.facePerm (tr d) = tr (M'.facePerm d) := by
    intro d
    change M₃.facePerm (ι₃ (tr₂ (tr₁ d))) = ι₃ (tr₂ (tr₁ (M'.facePerm d)))
    rw [hf₃_ne _ (htr_not_pq d).1 (htr_not_pq d).2, hftr₂, hftr₁]
  have hv_tr_ne_x : ∀ d : Fin M'.n, M'.vtx d ≠ xU → M₃.vtx (tr d) = some (M'.vtx d) := by
    intro d hne
    have hvd₂ : M₂.vtx (tr₂ (tr₁ d)) = M'.vtx d := by rw [hvtr₂, hvtr₁]
    have h1 := hv_other (tr₂ (tr₁ d)) (by rw [hvd₂, hvp]; exact hne)
    rwa [hvd₂] at h1
  have hv_tr_d₀ : tr d₀ = ι₃ (ι₂ (ι₁ d₀)) := by
    change ι₃ (tr₂ (tr₁ d₀)) = ι₃ (ι₂ (ι₁ d₀))
    rw [htr₁_def d₀]
    simp only [hd₀_ne_α.symm, ↓reduceIte]
    rw [htr₂_def (ι₁ d₀)]
    simp only [hd₀_ne_αa₂, ↓reduceIte]
  have hv_tr_x_non_d₀ : ∀ d : Fin M'.n,
      M'.vtx d = xU → d ≠ d₀ → M₃.vtx (tr d) = none := by
    intro d hvd hne
    have hvd₂ : M₂.vtx (tr₂ (tr₁ d)) = xU := by rw [hvtr₂, hvtr₁, hvd]
    have hne_d₀ : tr₂ (tr₁ d) ≠ ι₂ (ι₁ d₀) := by
      intro h
      exact hne (tr.injective (by change ι₃ (tr₂ (tr₁ d)) = tr d₀; rw [hv_tr_d₀, h]))
    exact hv₃_other_x _ hvd₂ hne_d₀ (htr_not_pq d).2
  -- Relabel `Option fd'.U ≃ U_new` where `U_new := (Subtype.val '' fd'.U) ∪ {y}`.
  let U_new : Set W := (Subtype.val '' fd'.U) ∪ {y}
  have hy_not_valU : y ∉ Subtype.val '' fd'.U := by
    rintro ⟨u, _, hu⟩; exact u.2 hu
  let eU : Option fd'.U ≃ U_new :=
    { toFun := fun o ↦ match o with
        | none => ⟨y, Or.inr rfl⟩
        | some u => ⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩
      invFun := fun w ↦
        if h : w.1 = y then none
        else some ⟨⟨w.1, h⟩, by
          rcases w.2 with ⟨u, hu, huw⟩ | hyw
          · have : (⟨w.1, h⟩ : {z : W // z ≠ y}) = u := Subtype.ext huw.symm
            exact this ▸ hu
          · exact (h hyw).elim⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some u =>
          have hne : u.1.1 ≠ y := u.1.2
          simp [hne]
      right_inv := fun w ↦ by
        by_cases h : w.1 = y
        · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte] }
  let M_new : Q4CMap U_new := M₃.relabel eU
  have hCU_new : ∀ i, C i ∈ U_new := fun i ↦ Or.inl ⟨C' i, fd'.hCU i, rfl⟩
  let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
    { dart := fun i ↦ tr (fc'.dart i)
      hinj := fun i j h ↦ fc'.hinj (tr.injective h)
      hvtx := fun i ↦ by
        apply Subtype.ext
        change (eU (M₃.vtx (tr (fc'.dart i)))).1 = C i
        by_cases hi : i = i₀
        · rw [hi]
          change (eU (M₃.vtx (tr d₀))).1 = C i₀
          rw [hv_tr_d₀, hv₃_d₀]; rfl
        · have hne : M'.vtx (fc'.dart i) ≠ xU := by
            rw [fc'.hvtx i]; intro h
            exact hi (hC (congrArg (fun u : fd'.U ↦ u.1.1) h))
          rw [hv_tr_ne_x _ hne, fc'.hvtx i]; rfl
      hstep := fun i ↦ by
        change M₃.facePerm (tr (fc'.dart i)) = tr (fc'.dart (finRotate m i))
        rw [hf_tr, fc'.hstep i] }
  -- Helper: adjacency in `M₃` lifts to adjacency in `M_new`
  have hadj_eU : ∀ a b : Option fd'.U, M₃.toSimpleGraph.Adj a b →
      M_new.toSimpleGraph.Adj (eU a) (eU b) := fun a b ⟨hne, d, h1, h2⟩ ↦
    ⟨fun h ↦ hne (eU.injective h), d, congrArg eU h1, congrArg eU h2⟩
  -- Key edges in `M₃`:
  have hadj_x_y : M₃.toSimpleGraph.Adj (some xU) none :=
    ⟨Option.some_ne_none _, e₁, by rw [hve₁, hvp], by rw [hαe₁, hve₂]⟩
  have hadj_x_prev : M₃.toSimpleGraph.Adj (some xU) (some prevU) := by
    refine ⟨by simp [hxU_ne_prev], ι₃ (ι₂ (ι₁ d₀)), hv₃_d₀, ?_⟩
    rw [hα₃, hα₂, hα₁]
    have hne : M₂.vtx (ι₂ (ι₁ (M'.α d₀))) ≠ M₂.vtx p := by
      rw [hv₂, hv₁, hαd₀_vtx, hvp]; exact hxU_ne_prev.symm
    rw [hv_other _ hne, hv₂, hv₁, hαd₀_vtx]
  have hadj_x_next : M₃.toSimpleGraph.Adj (some xU) (some nextU) := by
    refine ⟨by simp [hxU_ne_next], ι₃ q, hv₃_d₁, ?_⟩
    rw [hα₃, hα₂, ← hαa₂, M₁.hα]
    have hne : M₂.vtx (ι₂ a₂) ≠ M₂.vtx p := by
      rw [hv₂, hva₂, hvp]; exact hxU_ne_next.symm
    rw [hv_other _ hne, hv₂, hva₂]
  have hadj_y_prev : M₃.toSimpleGraph.Adj none (some prevU) := by
    refine ⟨(Option.some_ne_none _).symm, ι₃ p, hv_p, ?_⟩
    rw [hα₃, hα₂, hαp₁]
    have hne : M₂.vtx (ι₂ q₁) ≠ M₂.vtx p := by
      rw [hv₂, hvq₁, hαd₀_vtx, hvp]; exact hxU_ne_prev.symm
    rw [hv_other _ hne, hv₂, hvq₁, hαd₀_vtx]
  have hadj_y_next : M₃.toSimpleGraph.Adj none (some nextU) := by
    refine ⟨(Option.some_ne_none _).symm, ι₃ q₂, ?_, ?_⟩
    · exact hv₃_other_x q₂ (by rw [hvq₂, hαa₂, hv₁, hvd₁])
        (fun h ↦ hq₂_out ⟨ι₁ d₀, h.symm⟩)
        (fun h ↦ hq₂_out ⟨ι₁ d₁, h.symm⟩)
    · rw [hα₃, hαq₂]
      have hne : M₂.vtx p₂ ≠ M₂.vtx p := by
        rw [hvp₂, hva₂, hvp]; exact hxU_ne_next.symm
      rw [hv_other _ hne, hvp₂, hva₂]
  have hadj_y_of_M' : ∀ w : fd'.U, w ≠ xU → M'.toSimpleGraph.Adj xU w →
      M₃.toSimpleGraph.Adj none (some w) := by
    intro w hwx hadj
    by_cases hwp : w = prevU
    · subst hwp; exact hadj_y_prev
    · by_cases hwn : w = nextU
      · subst hwn; exact hadj_y_next
      · obtain ⟨_, d, hd1, hd2⟩ := hadj
        have hd_ne_d₀ : d ≠ d₀ := fun h ↦ hwp (by rw [← hd2, h, hαd₀_vtx])
        have hd_ne_d₁ : d ≠ d₁ := fun h ↦ hwn (by rw [← hd2, h, hαd₁_vtx])
        refine ⟨(Option.some_ne_none _).symm, ι₃ (ι₂ (ι₁ d)), ?_, ?_⟩
        · exact hv₃_other_x (ι₂ (ι₁ d)) (by rw [hv₂, hv₁, hd1])
            (fun h ↦ hd_ne_d₀ (ι₁.injective (ι₂.injective h)))
            (fun h ↦ hd_ne_d₁ (ι₁.injective (ι₂.injective h)))
        · rw [hα₃, hα₂, hα₁]
          have hne : M₂.vtx (ι₂ (ι₁ (M'.α d))) ≠ M₂.vtx p := by
            rw [hv₂, hv₁, hd2, hvp]; exact hwx
          rw [hv_other _ hne, hv₂, hv₁, hd2]
  have hadj_other_of_M' : ∀ u v : fd'.U, u ≠ xU → v ≠ xU → M'.toSimpleGraph.Adj u v →
      M₃.toSimpleGraph.Adj (some u) (some v) := by
    intro u v hux hvx ⟨huv, d, hd1, hd2⟩
    refine ⟨by simp [huv], ι₃ (ι₂ (ι₁ d)), ?_, ?_⟩
    · have hne : M₂.vtx (ι₂ (ι₁ d)) ≠ M₂.vtx p := by
        rw [hv₂, hv₁, hd1, hvp]; exact hux
      rw [hv_other _ hne, hv₂, hv₁, hd1]
    · rw [hα₃, hα₂, hα₁]
      have hne : M₂.vtx (ι₂ (ι₁ (M'.α d))) ≠ M₂.vtx p := by
        rw [hv₂, hv₁, hd2, hvp]; exact hvx
      rw [hv_other _ hne, hv₂, hv₁, hd2]
  -- Shared `facePerm` power transport across `tr`
  have hpow_tr : ∀ (d : Fin M'.n) (k : ℤ),
      (M₃.facePerm ^ k) (tr d) = tr ((M'.facePerm ^ k) d) := by
    intro d k
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]
      exact hf_tr _
    | pred k ih =>
      rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by ring, zpow_add, zpow_add, Perm.mul_apply,
        Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]
      apply M₃.facePerm.injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hf_tr,
        ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  -- Construct the lifted `FlatDecomp F C`
  let flap_new : Fin fd'.r → Set W := fun j ↦ Subtype.val '' fd'.flap j
  let Ω_new : Fin fd'.r → Set U_new := fun j ↦
    (fun u : fd'.U ↦ if u = xU then eU none else eU (some u)) '' fd'.Ω j
  refine ⟨{
    U := U_new
    hCU := hCU_new
    M := M_new
    fc := fc_new
    hle := fun u v huv ↦ by
      have hne_uv : u.1 ≠ v.1 := F.ne_of_adj huv
      by_cases huy : u.1 = y
      · have hvy : v.1 ≠ y := fun h ↦ hne_uv (huy.trans h.symm)
        have hvu' : ⟨v.1, hvy⟩ ∈ fd'.U := by
          rcases v.2 with ⟨w, hw, hwv⟩ | hwv
          · have : (⟨v.1, hvy⟩ : {z : W // z ≠ y}) = w := Subtype.ext hwv.symm
            exact this ▸ hw
          · exact (hvy hwv).elim
        let vU : fd'.U := ⟨⟨v.1, hvy⟩, hvu'⟩
        have hu_eq : u = eU none := Subtype.ext huy
        have hv_eq : v = eU (some vU) := Subtype.ext rfl
        rw [hu_eq, hv_eq]
        by_cases hvx : vU = xU
        · rw [hvx]; exact (hadj_eU _ _ hadj_x_y).symm
        · have hyv : F.Adj y v.1 := by rw [← huy]; exact huv
          have hF'adj : (contractVertexGraph F x y).Adj xU.1 vU.1 :=
            ⟨fun h ↦ hvx (Subtype.ext h.symm), Or.inr (Or.inl ⟨rfl, hyv⟩)⟩
          exact hadj_eU _ _ (hadj_y_of_M' vU hvx (fd'.hle xU vU hF'adj))
      · by_cases hvy : v.1 = y
        · have huu' : ⟨u.1, huy⟩ ∈ fd'.U := by
            rcases u.2 with ⟨w, hw, hwu⟩ | hwu
            · have : (⟨u.1, huy⟩ : {z : W // z ≠ y}) = w := Subtype.ext hwu.symm
              exact this ▸ hw
            · exact (huy hwu).elim
          let uU : fd'.U := ⟨⟨u.1, huy⟩, huu'⟩
          have hu_eq : u = eU (some uU) := Subtype.ext rfl
          have hv_eq : v = eU none := Subtype.ext hvy
          rw [hu_eq, hv_eq]
          by_cases hux : uU = xU
          · rw [hux]; exact hadj_eU _ _ hadj_x_y
          · have hyu : F.Adj y u.1 := by rw [← hvy]; exact huv.symm
            have hF'adj : (contractVertexGraph F x y).Adj xU.1 uU.1 :=
              ⟨fun h ↦ hux (Subtype.ext h.symm), Or.inr (Or.inl ⟨rfl, hyu⟩)⟩
            exact (hadj_eU _ _ (hadj_y_of_M' uU hux (fd'.hle xU uU hF'adj))).symm
        · have huu' : ⟨u.1, huy⟩ ∈ fd'.U := by
            rcases u.2 with ⟨w, hw, hwu⟩ | hwu
            · have : (⟨u.1, huy⟩ : {z : W // z ≠ y}) = w := Subtype.ext hwu.symm
              exact this ▸ hw
            · exact (huy hwu).elim
          have hvu' : ⟨v.1, hvy⟩ ∈ fd'.U := by
            rcases v.2 with ⟨w, hw, hwv⟩ | hwv
            · have : (⟨v.1, hvy⟩ : {z : W // z ≠ y}) = w := Subtype.ext hwv.symm
              exact this ▸ hw
            · exact (hvy hwv).elim
          let uU : fd'.U := ⟨⟨u.1, huy⟩, huu'⟩
          let vU : fd'.U := ⟨⟨v.1, hvy⟩, hvu'⟩
          have hu_eq : u = eU (some uU) := Subtype.ext rfl
          have hv_eq : v = eU (some vU) := Subtype.ext rfl
          rw [hu_eq, hv_eq]
          by_cases hux : uU = xU
          · rw [hux]
            have hux_val : u.1 = x := congrArg (fun z : fd'.U ↦ z.1.1) hux
            rcases hx_nbr v.1 (hux_val ▸ huv) with hvp' | hvn' | hvy'
            · have hv_is : vU = prevU := Subtype.ext (Subtype.ext hvp')
              rw [hv_is]; exact hadj_eU _ _ hadj_x_prev
            · have hv_is : vU = nextU := Subtype.ext (Subtype.ext hvn')
              rw [hv_is]; exact hadj_eU _ _ hadj_x_next
            · exact (hvy hvy').elim
          · by_cases hvx : vU = xU
            · rw [hvx]
              have hvx_val : v.1 = x := congrArg (fun z : fd'.U ↦ z.1.1) hvx
              rcases hx_nbr u.1 (hvx_val ▸ huv.symm) with hup' | hun' | huy'
              · have hu_is : uU = prevU := Subtype.ext (Subtype.ext hup')
                rw [hu_is]; exact (hadj_eU _ _ hadj_x_prev).symm
              · have hu_is : uU = nextU := Subtype.ext (Subtype.ext hun')
                rw [hu_is]; exact (hadj_eU _ _ hadj_x_next).symm
              · exact (huy huy').elim
            · have hF'adj : (contractVertexGraph F x y).Adj uU.1 vU.1 :=
                ⟨fun h ↦ hne_uv (congrArg (fun z : {w : W // w ≠ y} ↦ z.1) h), Or.inl huv⟩
              exact hadj_eU _ _ (hadj_other_of_M' uU vU hux hvx (fd'.hle uU vU hF'adj))
    r := fd'.r
    flap := flap_new
    fdart := fun j ↦ tr (fd'.fdart j)
    Ω := Ω_new
    hflap_sub := fun j w ⟨u, hu, huw⟩ ↦ by
      subst huw
      rintro (⟨v, hv, hvu⟩ | hyu)
      · exact fd'.hflap_sub j hu ((Subtype.ext hvu) ▸ hv)
      · exact u.2 hyu
    hflap_disj := fun j₁ j₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
      exact Set.disjoint_left.mp (fd'.hflap_disj hne) hu₁ ((Subtype.ext h2) ▸ hu₂)
    hcov := fun w ↦ by
      by_cases hwy : w = y
      · exact Or.inl (Or.inr hwy)
      · rcases fd'.hcov ⟨w, hwy⟩ with hw | ⟨j, hj⟩
        · exact Or.inl (Or.inl ⟨⟨w, hwy⟩, hw, rfl⟩)
        · exact Or.inr ⟨j, ⟨⟨w, hwy⟩, hj, rfl⟩⟩
    hfdart_not_out := fun j hm0 ⟨t, ht⟩ ↦ by
      change (M₃.facePerm ^ t) (tr (fc'.dart ⟨0, hm0⟩)) = tr (fd'.fdart j) at ht
      rw [hpow_tr] at ht
      exact fd'.hfdart_not_out j hm0 ⟨t, tr.injective ht⟩
    hfdart_disj := fun j₁ j₂ hne ⟨t, ht⟩ ↦ by
      change (M₃.facePerm ^ t) (tr (fd'.fdart j₁)) = tr (fd'.fdart j₂) at ht
      rw [hpow_tr] at ht
      exact fd'.hfdart_disj hne ⟨t, tr.injective ht⟩
    hΩ_card := fun j ↦ (Set.encard_image_le _ _).trans (fd'.hΩ_card j)
    hΩ_sub := fun j w ⟨u, hu, hwu⟩ ↦ by
      subst hwu
      obtain ⟨d, ⟨t, ht⟩, hvd⟩ := fd'.hΩ_sub j hu
      have hsc_tr : M_new.facePerm.SameCycle (tr (fd'.fdart j)) (tr d) :=
        ⟨t, by change (M₃.facePerm ^ t) (tr (fd'.fdart j)) = tr d; rw [hpow_tr, ht]⟩
      refine ⟨tr d, hsc_tr, ?_⟩
      change eU (M₃.vtx (tr d)) = _
      by_cases hux : u = xU
      · subst hux
        simp only [↓reduceIte]
        have hd_ne_d₀ : d ≠ d₀ := by
          rintro rfl
          have hsc0 : M'.facePerm.SameCycle (fc'.dart ⟨0, by omega⟩) d₀ :=
            fc'.sameCycle_dart ⟨0, by omega⟩ i₀
          exact fd'.hfdart_not_out j (by omega) (hsc0.trans (Perm.SameCycle.symm ⟨t, ht⟩))
        rw [hv_tr_x_non_d₀ d hvd hd_ne_d₀]
      · simp only [hux, ↓reduceIte]
        rw [hv_tr_ne_x d (hvd.symm ▸ hux), hvd]
    hflap_adj := fun j v w ⟨u, hu, huv⟩ hvw ↦ by
      subst huv
      by_cases hwy : w = y
      · have hF'adj : (contractVertexGraph F x y).Adj u xU.1 :=
          ⟨fun h ↦ fd'.hflap_sub j hu (h ▸ xU.2),
            Or.inr (Or.inr ⟨rfl, (hwy ▸ hvw).symm⟩)⟩
        rcases fd'.hflap_adj j u xU.1 hu hF'adj with hxfl | ⟨z, hzΩ, hzx⟩
        · exact (fd'.hflap_sub j hxfl xU.2).elim
        · have hzxU : z = xU := Subtype.ext hzx.symm
          subst hzxU
          exact Or.inr ⟨eU none, ⟨xU, hzΩ, by simp⟩, hwy⟩
      · have hF'adj : (contractVertexGraph F x y).Adj u ⟨w, hwy⟩ :=
          ⟨fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h), Or.inl hvw⟩
        rcases fd'.hflap_adj j u ⟨w, hwy⟩ hu hF'adj with hwfl | ⟨z, hzΩ, hzw⟩
        · exact Or.inl ⟨⟨w, hwy⟩, hwfl, rfl⟩
        · have hzx : z ≠ xU := by
            intro hzx
            subst hzx
            have hwx : w = x := congrArg Subtype.val hzw
            subst hwx
            rcases hx_nbr u.1 hvw.symm with h1 | h2 | h3
            · have : u = C' i_prev := Subtype.ext h1
              exact fd'.hflap_sub j hu (this ▸ fd'.hCU i_prev)
            · have : u = C' i_next := Subtype.ext h2
              exact fd'.hflap_sub j hu (this ▸ fd'.hCU i_next)
            · exact u.2 h3
          refine Or.inr ⟨eU (some z), ⟨z, hzΩ, by simp [hzx]⟩, ?_⟩
          exact congrArg Subtype.val hzw
  }⟩

/-! ### 2. Case 2: 2-Separations Splitting `C` and Chords of `C` -/

/-- `CyclicOrder4` is preserved under `Fin.castLE`. -/
lemma CyclicOrder4.castLE {n m : ℕ} (hn : n ≤ m) {a b c d : Fin n} (h : CyclicOrder4 a b c d) :
    CyclicOrder4 (Fin.castLE hn a) (Fin.castLE hn b) (Fin.castLE hn c) (Fin.castLE hn d) := by
  have hdist : ∀ x : Fin n, q4cDist (Fin.castLE hn a) (Fin.castLE hn x) =
      if q4cDist a x < n - a.1 then q4cDist a x else q4cDist a x + (m - n) := by
    intro x
    by_cases hle : a.1 ≤ x.1
    · rw [q4cDist_of_le hle,
        q4cDist_of_le (show (Fin.castLE hn a).1 ≤ (Fin.castLE hn x).1 from hle)]
      split_ifs
      · rfl
      · omega
    · have hlt : x.1 < a.1 := by omega
      rw [q4cDist_of_lt hlt,
        q4cDist_of_lt (show (Fin.castLE hn x).1 < (Fin.castLE hn a).1 from hlt)]
      split_ifs
      · omega
      · dsimp [Fin.castLE]; omega
  have hmono : ∀ t₁ t₂ : ℕ, t₁ < t₂ →
      (if t₁ < n - a.1 then t₁ else t₁ + (m - n)) <
      (if t₂ < n - a.1 then t₂ else t₂ + (m - n)) := fun t₁ t₂ hlt ↦ by
    split_ifs <;> omega
  rw [cyclicOrder4_iff] at h ⊢
  rw [hdist b, hdist c, hdist d]
  refine ⟨?_, hmono _ _ h.2.1, hmono _ _ h.2.2⟩
  have hb := h.1
  split_ifs <;> omega

/-- `CyclicOrder4` is invariant under iterating `finRotate m`. -/
lemma CyclicOrder4.finRotate_pow {m : ℕ} (k : ℕ) {a b c d : Fin m} (h : CyclicOrder4 a b c d) :
    CyclicOrder4 ((_root_.finRotate m ^ k) a) ((_root_.finRotate m ^ k) b)
      ((_root_.finRotate m ^ k) c) ((_root_.finRotate m ^ k) d) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [pow_succ', Perm.mul_apply]
    exact ih.finRotate

/-- Induced graph on `S` with the boundary edge `{x, y}` added. -/
def twoSepGraph (F : SimpleGraph W) (S : Set W) (x y : W) : SimpleGraph S where
  Adj u v := u ≠ v ∧ (F.Adj u.1 v.1 ∨ (u.1 = x ∧ v.1 = y) ∨ (u.1 = y ∧ v.1 = x))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- **Case 2 (Cross Lifting)**: Any cross on a sub-cycle `C'` of length `k` (`3 ≤ k ≤ m`) formed
by a contiguous arc of `C` closed by the added chord `{C' 0, C' (k-1)}` lifts to a cross of `F`
on `C` (neither path of a strict cross can use the added boundary edge `{C' 0, C' (k-1)}`). -/
theorem hasCross_lift_of_two_sep {F : SimpleGraph W} {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    {C : Fin m → W} (hC : Function.Injective C) (i₀ : Fin m)
    {S : Set W} (hS : ∀ t : Fin k, C ((finRotate m ^ t.1) i₀) ∈ S)
    (hcross : HasCross
      (twoSepGraph F S (C i₀) (C ((finRotate m ^ (k - 1)) i₀)))
      (fun t : Fin k ↦ ⟨C ((finRotate m ^ t.1) i₀), hS t⟩)) :
    HasCross F C := by
  let x := C i₀
  let y := C ((finRotate m ^ (k - 1)) i₀)
  let C' : Fin k → S := fun t ↦ ⟨C ((finRotate m ^ t.1) i₀), hS t⟩
  have hC' : Function.Injective C' := by
    intro t₁ t₂ h
    have h1 : (finRotate m ^ t₁.1) i₀ = (finRotate m ^ t₂.1) i₀ :=
      hC (congrArg Subtype.val h)
    have h2 := q4cDist_pow_finRotate i₀ t₁.1 (by omega)
    have h3 := q4cDist_pow_finRotate i₀ t₂.1 (by omega)
    rw [h1] at h2
    exact Fin.ext (h2.symm.trans h3)
  obtain ⟨a, b, c, d, hord, p₁, p₂, _, _, hdisj, hstrict₁, hstrict₂⟩ :=
    hcross.toStrict hC'
  have hnot_pair : ∀ (u v : Fin k), 1 < q4cDist u v → q4cDist u v < k - 1 →
      ∀ (p : (twoSepGraph F S x y).Walk (C' u) (C' v)),
        (∀ w ∈ p.support, w ∈ Set.range C' → w = C' u ∨ w = C' v) →
        ∃ q : F.Walk (C' u).1 (C' v).1, ∀ z ∈ q.support, ∃ w ∈ p.support, z = w.1 := by
    intro u v hgt1 hltm p hstrict
    have hnot_xy : ∀ {r s : S}, r ∈ p.support → s ∈ p.support →
        (twoSepGraph F S x y).Adj r s → F.Adj r.1 s.1 := by
      intro r s hr hs hadj
      rcases hadj.2 with hF | ⟨hrx, hsy⟩ | ⟨hry, hsx⟩
      · exact hF
      · exfalso
        have hr0 : r = C' ⟨0, by omega⟩ := Subtype.ext (by simp [C', hrx, x])
        have hsk : s = C' ⟨k - 1, by omega⟩ := Subtype.ext (by simp [C', hsy, y])
        have h0_in : (⟨0, by omega⟩ : Fin k) = u ∨ (⟨0, by omega⟩ : Fin k) = v := by
          rcases hstrict r hr ⟨⟨0, by omega⟩, hr0.symm⟩ with h | h
          · exact Or.inl (hC' (hr0.symm.trans h))
          · exact Or.inr (hC' (hr0.symm.trans h))
        have hk_in :
            (⟨k - 1, by omega⟩ : Fin k) = u ∨ (⟨k - 1, by omega⟩ : Fin k) = v := by
          rcases hstrict s hs ⟨⟨k - 1, by omega⟩, hsk.symm⟩ with h | h
          · exact Or.inl (hC' (hsk.symm.trans h))
          · exact Or.inr (hC' (hsk.symm.trans h))
        rcases h0_in with h0 | h0 <;> rcases hk_in with hk' | hk'
        · exact hadj.1 (by rw [hr0, hsk, h0, hk'])
        · rw [← h0, ← hk', q4cDist_of_le (by simp)] at hltm; simp at hltm
        · rw [← h0, ← hk', q4cDist_of_lt (by simp; omega)] at hgt1; simp at hgt1; omega
        · exact hadj.1 (by rw [hr0, hsk, h0, hk'])
      · exfalso
        have hrk : r = C' ⟨k - 1, by omega⟩ := Subtype.ext (by simp [C', hry, y])
        have hs0 : s = C' ⟨0, by omega⟩ := Subtype.ext (by simp [C', hsx, x])
        have h0_in : (⟨0, by omega⟩ : Fin k) = u ∨ (⟨0, by omega⟩ : Fin k) = v := by
          rcases hstrict s hs ⟨⟨0, by omega⟩, hs0.symm⟩ with h | h
          · exact Or.inl (hC' (hs0.symm.trans h))
          · exact Or.inr (hC' (hs0.symm.trans h))
        have hk_in :
            (⟨k - 1, by omega⟩ : Fin k) = u ∨ (⟨k - 1, by omega⟩ : Fin k) = v := by
          rcases hstrict r hr ⟨⟨k - 1, by omega⟩, hrk.symm⟩ with h | h
          · exact Or.inl (hC' (hrk.symm.trans h))
          · exact Or.inr (hC' (hrk.symm.trans h))
        rcases h0_in with h0 | h0 <;> rcases hk_in with hk' | hk'
        · exact hadj.1 (by rw [hrk, hs0, h0, hk'])
        · rw [← h0, ← hk', q4cDist_of_le (by simp)] at hltm; simp at hltm
        · rw [← h0, ← hk', q4cDist_of_lt (by simp; omega)] at hgt1; simp at hgt1; omega
        · exact hadj.1 (by rw [hrk, hs0, h0, hk'])
    suffices ∀ {r s : S} (w : (twoSepGraph F S x y).Walk r s),
        (∀ z ∈ w.support, z ∈ p.support) →
        ∃ q : F.Walk r.1 s.1, ∀ z ∈ q.support, ∃ t ∈ w.support, z = t.1 from
      this p (fun _ h ↦ h)
    intro r s w
    induction w with
    | nil =>
      intro _
      exact ⟨Walk.nil, fun z hz ↦ ⟨_, Walk.start_mem_support _, by simpa using hz⟩⟩
    | @cons r t s hadj rest ih =>
      intro hsub
      have hFadj : F.Adj r.1 t.1 :=
        hnot_xy (hsub r (Walk.start_mem_support _))
          (hsub t (List.mem_cons_of_mem _ (Walk.start_mem_support _))) hadj
      obtain ⟨q', hq'⟩ := ih (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz))
      refine ⟨Walk.cons hFadj q', fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨r, Walk.start_mem_support _, rfl⟩
      · obtain ⟨u', hu', rfl⟩ := hq' z hz'
        exact ⟨u', List.mem_cons_of_mem _ hu', rfl⟩
  have h1_bounds : 1 < q4cDist a c ∧ q4cDist a c < k - 1 := by
    have hlt := q4cDist_lt a d; rcases hord with ⟨h1, h2, h3⟩; omega
  have h2_bounds : 1 < q4cDist b d ∧ q4cDist b d < k - 1 := by
    have hord' := hord.rotate
    have hlt := q4cDist_lt b a; rcases hord' with ⟨h1, h2, h3⟩; omega
  obtain ⟨q₁, hq₁⟩ := hnot_pair a c h1_bounds.1 h1_bounds.2 p₁ hstrict₁
  obtain ⟨q₂, hq₂⟩ := hnot_pair b d h2_bounds.1 h2_bounds.2 p₂ hstrict₂
  have hshift_eq : ∀ t : Fin k,
      (finRotate m ^ i₀.1) (Fin.castLE hkm t) = (finRotate m ^ t.1) i₀ := by
    intro t
    apply Fin.ext
    rw [finRotate_pow_val, finRotate_pow_val]
    dsimp [Fin.castLE]; rw [add_comm]
  have hord_m : CyclicOrder4 ((finRotate m ^ a.1) i₀) ((finRotate m ^ b.1) i₀)
      ((finRotate m ^ c.1) i₀) ((finRotate m ^ d.1) i₀) := by
    have h1 := CyclicOrder4.finRotate_pow i₀.1 (CyclicOrder4.castLE hkm hord)
    rwa [hshift_eq a, hshift_eq b, hshift_eq c, hshift_eq d] at h1
  refine ⟨(finRotate m ^ a.1) i₀, (finRotate m ^ b.1) i₀,
    (finRotate m ^ c.1) i₀, (finRotate m ^ d.1) i₀, hord_m, q₁, q₂, ?_⟩
  intro z hz₁ hz₂
  obtain ⟨w₁, hw₁, rfl⟩ := hq₁ z hz₁
  obtain ⟨w₂, hw₂, heq⟩ := hq₂ w₁.1 hz₂
  exact hdisj hw₁ ((Subtype.ext heq.symm) ▸ hw₂)

/-- **Case 2 (Flat Decomposition Gluing)**: Given a 2-separation `(A, B)` of `F` with
`A ∩ B = {C i₀, C j₀}` splitting `C` into two arcs `C₁` and `C₂`, flat decompositions of
`(twoSepGraph F A (C i₀) (C j₀), C₁)` and `(twoSepGraph F B (C i₀) (C j₀), C₂)` glue via
`exists_glueAlongEdge` into a flat decomposition of `(F, C)`. -/
theorem flatDecomp_glue_of_two_sep {F : SimpleGraph W} {m : ℕ}
    {C : Fin m → W} (hC : Function.Injective C)
    (i₀ j₀ : Fin m) (hd_lo : 2 ≤ q4cDist i₀ j₀) (hd_hi : q4cDist i₀ j₀ ≤ m - 2)
    {A B : Set W} (hcov : A ∪ B = Set.univ) (hinter : A ∩ B = {C i₀, C j₀})
    (hno_edge : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ F.Adj a b)
    (hArcA : ∀ t : Fin (q4cDist i₀ j₀ + 1), C ((finRotate m ^ t.1) i₀) ∈ A)
    (hArcB : ∀ t : Fin (m - q4cDist i₀ j₀ + 1),
      C ((finRotate m ^ (q4cDist i₀ j₀ + t.1)) i₀) ∈ B)
    (fd₁ : FlatDecomp (twoSepGraph F A (C i₀) (C j₀))
      (fun t : Fin (q4cDist i₀ j₀ + 1) ↦ ⟨C ((finRotate m ^ t.1) i₀), hArcA t⟩))
    (fd₂ : FlatDecomp (twoSepGraph F B (C i₀) (C j₀))
      (fun t : Fin (m - q4cDist i₀ j₀ + 1) ↦
        ⟨C ((finRotate m ^ (q4cDist i₀ j₀ + t.1)) i₀), hArcB t⟩)) :
    Nonempty (FlatDecomp F C) := by
  classical
  set d := q4cDist i₀ j₀
  have hm : 4 ≤ m := by omega
  set m₁ := d + 1
  set m₂ := m - d + 1
  let C₁ : Fin m₁ → A := fun t ↦ ⟨C ((finRotate m ^ t.1) i₀), hArcA t⟩
  let C₂ : Fin m₂ → B := fun t ↦ ⟨C ((finRotate m ^ (d + t.1)) i₀), hArcB t⟩
  have hj₀_eq : (finRotate m ^ d) i₀ = j₀ := pow_finRotate_q4cDist i₀ j₀
  have hm_eq : (finRotate m ^ m) i₀ = i₀ := by
    apply Fin.ext; rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
  have hC₁_inj :
      Function.Injective (fun t : Fin m₁ ↦ (⟨C₁ t, fd₁.hCU t⟩ : fd₁.U)) := by
    intro t₁ t₂ h
    have h1 : (finRotate m ^ t₁.1) i₀ = (finRotate m ^ t₂.1) i₀ :=
      hC (congrArg (fun u : fd₁.U ↦ u.1.1) h)
    have h2 := q4cDist_pow_finRotate i₀ t₁.1 (by omega)
    have h3 := q4cDist_pow_finRotate i₀ t₂.1 (by omega)
    rw [h1] at h2; exact Fin.ext (h2.symm.trans h3)
  have hC₂_inj :
      Function.Injective (fun t : Fin m₂ ↦ (⟨C₂ t, fd₂.hCU t⟩ : fd₂.U)) := by
    intro t₁ t₂ h
    have h1 : (finRotate m ^ (d + t₁.1)) i₀ = (finRotate m ^ (d + t₂.1)) i₀ :=
      hC (congrArg (fun u : fd₂.U ↦ u.1.1) h)
    have h2 : (finRotate m ^ t₁.1) j₀ = (finRotate m ^ t₂.1) j₀ := by
      rw [← hj₀_eq, ← Perm.mul_apply, ← pow_add, ← Perm.mul_apply, ← pow_add,
        add_comm t₁.1 d, add_comm t₂.1 d]
      exact h1
    have h3 := q4cDist_pow_finRotate j₀ t₁.1 (by omega)
    have h4 := q4cDist_pow_finRotate j₀ t₂.1 (by omega)
    rw [h2] at h3; exact Fin.ext (h3.symm.trans h4)
  let U_new : Set W := (Subtype.val '' fd₁.U) ∪ (Subtype.val '' fd₂.U)
  let f₁ : fd₁.U ↪ U_new :=
    ⟨fun u ↦ ⟨u.1.1, Or.inl ⟨u.1, u.2, rfl⟩⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : U_new ↦ x.1) h))⟩
  let f₂ : fd₂.U ↪ U_new :=
    ⟨fun u ↦ ⟨u.1.1, Or.inr ⟨u.1, u.2, rfl⟩⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : U_new ↦ x.1) h))⟩
  have hcovU : ∀ w : U_new, w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := fun w ↦ by
    rcases w.2 with ⟨a, ha, haw⟩ | ⟨b, hb, hbw⟩
    · exact Or.inl ⟨⟨a, ha⟩, Subtype.ext haw⟩
    · exact Or.inr ⟨⟨b, hb⟩, Subtype.ext hbw⟩
  have hmatch0 :
      f₁ ⟨C₁ ⟨m₁ - 1, by omega⟩, fd₁.hCU _⟩ = f₂ ⟨C₂ ⟨0, by omega⟩, fd₂.hCU _⟩ := by
    apply Subtype.ext
    change C ((finRotate m ^ (m₁ - 1)) i₀) = C ((finRotate m ^ (d + 0)) i₀)
    have hidx : m₁ - 1 = d + 0 := by omega
    rw [hidx]
  have hmatch1 :
      f₁ ⟨C₁ ⟨0, by omega⟩, fd₁.hCU _⟩ = f₂ ⟨C₂ ⟨m₂ - 1, by omega⟩, fd₂.hCU _⟩ := by
    apply Subtype.ext
    change C ((finRotate m ^ 0) i₀) = C ((finRotate m ^ (d + (m₂ - 1))) i₀)
    rw [show d + (m₂ - 1) = m by omega, pow_zero, Perm.one_apply, hm_eq]
  have hagree : ∀ (u₁ : fd₁.U) (u₂ : fd₂.U), f₁ u₁ = f₂ u₂ →
      (u₁ = ⟨C₁ ⟨m₁ - 1, by omega⟩, fd₁.hCU _⟩ ∧
        u₂ = ⟨C₂ ⟨0, by omega⟩, fd₂.hCU _⟩) ∨
      (u₁ = ⟨C₁ ⟨0, by omega⟩, fd₁.hCU _⟩ ∧
        u₂ = ⟨C₂ ⟨m₂ - 1, by omega⟩, fd₂.hCU _⟩) := by
    intro u₁ u₂ heq
    have hval : u₁.1.1 = u₂.1.1 := congrArg Subtype.val heq
    have hmem : u₁.1.1 ∈ A ∩ B := ⟨u₁.1.2, hval ▸ u₂.1.2⟩
    rw [hinter] at hmem
    rcases hmem with h0 | hj
    · refine Or.inr ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
      · change u₁.1.1 = C ((finRotate m ^ 0) i₀); simpa using h0
      · change u₂.1.1 = C ((finRotate m ^ (d + (m₂ - 1))) i₀)
        rw [show d + (m₂ - 1) = m by omega, hm_eq, ← hval]; exact h0
    · refine Or.inl ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩
      · change u₁.1.1 = C ((finRotate m ^ (m₁ - 1)) i₀)
        rw [show m₁ - 1 = d by omega, hj₀_eq]; exact hj
      · change u₂.1.1 = C ((finRotate m ^ (d + 0)) i₀)
        rw [add_zero, hj₀_eq, ← hval]; exact hj
  obtain ⟨M_g, fc_g, ι₁, ι₂, hι_disj, hv₁, hv₂, hadj₁, hadj₂,
    hf₁_out, hf₁_sc, hf₂_out, hf₂_sc, hf₁₂_disj⟩ :=
    Q4CMap.exists_glueAlongEdge (by omega : 2 ≤ m₁) (by omega : 2 ≤ m₂)
      fd₁.M fd₂.M hC₁_inj fd₁.fc hC₂_inj fd₂.fc f₁ f₂ hcovU hmatch0 hmatch1 hagree
  -- Relate `C_new` (of length `m₁ + m₂ - 2 = m`) to a cyclic shift of `C`!
  have hlen : m₁ + m₂ - 2 = m := by omega
  have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦ by
    set t := q4cDist i₀ i
    have ht_lt : t < m := q4cDist_lt i₀ i
    have hi_eq : (finRotate m ^ t) i₀ = i := pow_finRotate_q4cDist i₀ i
    by_cases htd : t ≤ d
    · refine Or.inl ⟨C₁ ⟨t, by omega⟩, fd₁.hCU ⟨t, by omega⟩, ?_⟩
      change C ((finRotate m ^ t) i₀) = C i; rw [hi_eq]
    · refine Or.inr ⟨C₂ ⟨t - d, by omega⟩, fd₂.hCU ⟨t - d, by omega⟩, ?_⟩
      change C ((finRotate m ^ (d + (t - d))) i₀) = C i
      rw [show d + (t - d) = t by omega, hi_eq]
  -- Shift `i : Fin m` to `idx i : Fin (m₁ + m₂ - 2)` so `C_new (idx i) = ⟨C i, hCU_new i⟩`.
  let idx : Fin m → Fin (m₁ + m₂ - 2) :=
    fun i ↦ ⟨q4cDist j₀ i, by have := q4cDist_lt j₀ i; omega⟩
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ by
    have hv : q4cDist j₀ i₁ = q4cDist j₀ i₂ := congrArg Fin.val h
    rw [← pow_finRotate_q4cDist j₀ i₁, ← pow_finRotate_q4cDist j₀ i₂, hv]
  have hidx_rot : ∀ i : Fin m, idx (finRotate m i) = finRotate (m₁ + m₂ - 2) (idx i) := by
    intro i
    apply Fin.ext
    rw [Q4CMap.finRotate_val_eq]
    change q4cDist j₀ (finRotate m i) = (q4cDist j₀ i + 1) % (m₁ + m₂ - 2)
    rw [hlen]
    have hstep : (finRotate m ^ (q4cDist j₀ i + 1)) j₀ = finRotate m i := by
      rw [pow_succ', Perm.mul_apply, pow_finRotate_q4cDist]
    by_cases hlast : q4cDist j₀ i + 1 < m
    · rw [Nat.mod_eq_of_lt hlast, ← hstep, q4cDist_pow_finRotate j₀ _ hlast]
    · have hmax : q4cDist j₀ i + 1 = m := by have := q4cDist_lt j₀ i; omega
      rw [hmax, Nat.mod_self]
      have hji : finRotate m i = j₀ := by
        rw [← hstep, hmax]; apply Fin.ext
        rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
      rw [hji, q4cDist_self]
  let fc_new : M_g.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
    { dart := fun i ↦ fc_g.dart (idx i)
      hinj := fun i₁ i₂ h ↦ hidx_inj (fc_g.hinj h)
      hvtx := fun i ↦ by
        rw [fc_g.hvtx (idx i)]
        apply Subtype.ext
        dsimp only [idx]
        have hlt : q4cDist j₀ i < m := q4cDist_lt j₀ i
        by_cases h1 : q4cDist j₀ i < m₂ - 1
        · simp only [h1, ↓reduceDIte]
          change C ((finRotate m ^ (d + q4cDist j₀ i)) i₀) = C i
          rw [add_comm d, pow_add, Perm.mul_apply, hj₀_eq, pow_finRotate_q4cDist]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : q4cDist j₀ i = m₂ - 1
          · simp only [h2, ↓reduceIte]
            change C ((finRotate m ^ (d + (m₂ - 1))) i₀) = C i
            have hstep :
                (finRotate m ^ (d + (m₂ - 1))) i₀ = (finRotate m ^ (q4cDist j₀ i)) j₀ := by
              rw [h2, add_comm d (m₂ - 1), pow_add, Perm.mul_apply, hj₀_eq]
            rw [hstep, pow_finRotate_q4cDist]
          · simp only [h2, ↓reduceIte]
            change C ((finRotate m ^ (q4cDist j₀ i - (m₂ - 1))) i₀) = C i
            have hstep : (finRotate m ^ (q4cDist j₀ i - (m₂ - 1))) i₀ =
                (finRotate m ^ q4cDist j₀ i) j₀ := by
              have hrhs : (finRotate m ^ q4cDist j₀ i) j₀ =
                  (finRotate m ^ (q4cDist j₀ i + d)) i₀ := by
                rw [pow_add, Perm.mul_apply, hj₀_eq]
              rw [hrhs]
              apply Fin.ext
              rw [finRotate_pow_val, finRotate_pow_val]
              have hsum : q4cDist j₀ i + d = (q4cDist j₀ i - (m₂ - 1)) + m := by omega
              rw [hsum, ← add_assoc, Nat.add_mod_right]
            rw [hstep, pow_finRotate_q4cDist]
      hstep := fun i ↦ by rw [fc_g.hstep (idx i), ← hidx_rot i] }
  -- Helper: membership of `u ∈ U_new` in `fd₁.U` / `fd₂.U`
  have hmem₁ : ∀ (u : U_new) (huA : u.1 ∈ A), ⟨u.1, huA⟩ ∈ fd₁.U := by
    intro u huA
    rcases u.2 with ⟨a, ha, hau⟩ | ⟨b, hb, hbu⟩
    · have : (⟨u.1, huA⟩ : A) = a := Subtype.ext hau.symm
      exact this ▸ ha
    · have hAB : u.1 ∈ A ∩ B := ⟨huA, hbu ▸ b.2⟩
      rw [hinter] at hAB
      rcases hAB with h0 | hj
      · have heq : (⟨u.1, huA⟩ : A) = C₁ ⟨0, by omega⟩ := by
          apply Subtype.ext; change u.1 = C ((finRotate m ^ 0) i₀); simpa using h0
        rw [heq]; exact fd₁.hCU ⟨0, by omega⟩
      · have heq : (⟨u.1, huA⟩ : A) = C₁ ⟨m₁ - 1, by omega⟩ := by
          apply Subtype.ext; change u.1 = C ((finRotate m ^ (m₁ - 1)) i₀)
          rw [show m₁ - 1 = d by omega, hj₀_eq]; exact hj
        rw [heq]; exact fd₁.hCU ⟨m₁ - 1, by omega⟩
  have hmem₂ : ∀ (u : U_new) (huB : u.1 ∈ B), ⟨u.1, huB⟩ ∈ fd₂.U := by
    intro u huB
    rcases u.2 with ⟨a, ha, hau⟩ | ⟨b, hb, hbu⟩
    · have hAB : u.1 ∈ A ∩ B := ⟨hau ▸ a.2, huB⟩
      rw [hinter] at hAB
      rcases hAB with h0 | hj
      · have heq : (⟨u.1, huB⟩ : B) = C₂ ⟨m₂ - 1, by omega⟩ := by
          apply Subtype.ext; change u.1 = C ((finRotate m ^ (d + (m₂ - 1))) i₀)
          rw [show d + (m₂ - 1) = m by omega, hm_eq]; exact h0
        rw [heq]; exact fd₂.hCU ⟨m₂ - 1, by omega⟩
      · have heq : (⟨u.1, huB⟩ : B) = C₂ ⟨0, by omega⟩ := by
          apply Subtype.ext; change u.1 = C ((finRotate m ^ (d + 0)) i₀)
          rw [add_zero, hj₀_eq]; exact hj
        rw [heq]; exact fd₂.hCU ⟨0, by omega⟩
    · have : (⟨u.1, huB⟩ : B) = b := Subtype.ext hbu.symm
      exact this ▸ hb
  -- Flaps of `fd₁` lie in `A \ B`, flaps of `fd₂` lie in `B \ A`
  have hflap₁_AB : ∀ j (w : W), w ∈ Subtype.val '' fd₁.flap j → w ∈ A \ B := by
    rintro j w ⟨a, ha, rfl⟩
    refine ⟨a.2, fun haB ↦ ?_⟩
    have hAB : a.1 ∈ A ∩ B := ⟨a.2, haB⟩
    rw [hinter] at hAB
    rcases hAB with h0 | hj
    · exact fd₁.hflap_sub j ha (by
        have heq : a = C₁ ⟨0, by omega⟩ := Subtype.ext (by simpa [C₁] using h0)
        rw [heq]; exact fd₁.hCU ⟨0, by omega⟩)
    · exact fd₁.hflap_sub j ha (by
        have heq : a = C₁ ⟨m₁ - 1, by omega⟩ := Subtype.ext (by
          change a.1 = C ((finRotate m ^ (m₁ - 1)) i₀)
          rw [show m₁ - 1 = d by omega, hj₀_eq]; exact hj)
        rw [heq]; exact fd₁.hCU ⟨m₁ - 1, by omega⟩)
  have hflap₂_BA : ∀ j (w : W), w ∈ Subtype.val '' fd₂.flap j → w ∈ B \ A := by
    rintro j w ⟨b, hb, rfl⟩
    refine ⟨b.2, fun hbA ↦ ?_⟩
    have hAB : b.1 ∈ A ∩ B := ⟨hbA, b.2⟩
    rw [hinter] at hAB
    rcases hAB with h0 | hj
    · exact fd₂.hflap_sub j hb (by
        have heq : b = C₂ ⟨m₂ - 1, by omega⟩ := Subtype.ext (by
          change b.1 = C ((finRotate m ^ (d + (m₂ - 1))) i₀)
          rw [show d + (m₂ - 1) = m by omega, hm_eq]; exact h0)
        rw [heq]; exact fd₂.hCU ⟨m₂ - 1, by omega⟩)
    · exact fd₂.hflap_sub j hb (by
        have heq : b = C₂ ⟨0, by omega⟩ := Subtype.ext (by
          change b.1 = C ((finRotate m ^ (d + 0)) i₀)
          rw [add_zero, hj₀_eq]; exact hj)
        rw [heq]; exact fd₂.hCU ⟨0, by omega⟩)
  -- Assemble the `fd₁.r + fd₂.r` flaps
  let flap_new : Fin (fd₁.r + fd₂.r) → Set W := fun j ↦
    if h : j.1 < fd₁.r then Subtype.val '' fd₁.flap ⟨j.1, h⟩
    else Subtype.val '' fd₂.flap ⟨j.1 - fd₁.r, by omega⟩
  let fdart_new : Fin (fd₁.r + fd₂.r) → Fin M_g.n := fun j ↦
    if h : j.1 < fd₁.r then ι₁ (fd₁.fdart ⟨j.1, h⟩)
    else ι₂ (fd₂.fdart ⟨j.1 - fd₁.r, by omega⟩)
  let Ω_new : Fin (fd₁.r + fd₂.r) → Set U_new := fun j ↦
    if h : j.1 < fd₁.r then f₁ '' fd₁.Ω ⟨j.1, h⟩
    else f₂ '' fd₂.Ω ⟨j.1 - fd₁.r, by omega⟩
  have hsc_fc_zero :
      M_g.facePerm.SameCycle (fc_g.dart ⟨0, by omega⟩) (fc_new.dart ⟨0, by omega⟩) :=
    fc_g.sameCycle_dart ⟨0, by omega⟩ (idx ⟨0, by omega⟩)
  have hmem_AB : ∀ w : W, w ∈ A ∨ w ∈ B := fun w ↦ by
    have : w ∈ A ∪ B := by rw [hcov]; trivial
    exact this
  refine ⟨{
    U := U_new
    hCU := hCU_new
    M := M_g
    fc := fc_new
    hle := fun u v huv ↦ by
      have huAB := hmem_AB u.1
      have hvAB := hmem_AB v.1
      by_cases huA : u.1 ∈ A
      · by_cases hvA : v.1 ∈ A
        · let u₁ : fd₁.U := ⟨⟨u.1, huA⟩, hmem₁ u huA⟩
          let v₁ : fd₁.U := ⟨⟨v.1, hvA⟩, hmem₁ v hvA⟩
          have h1 : (twoSepGraph F A (C i₀) (C j₀)).Adj u₁.1 v₁.1 :=
            ⟨fun h ↦ F.ne_of_adj huv (congrArg (fun z : A ↦ z.1) h), Or.inl huv⟩
          exact hadj₁ u₁ v₁ (fd₁.hle u₁ v₁ h1)
        · have hvB : v.1 ∈ B := hvAB.resolve_left hvA
          have huB : u.1 ∈ B := by
            by_contra huB
            exact hno_edge u.1 ⟨huA, huB⟩ v.1 ⟨hvB, hvA⟩ huv
          let u₂ : fd₂.U := ⟨⟨u.1, huB⟩, hmem₂ u huB⟩
          let v₂ : fd₂.U := ⟨⟨v.1, hvB⟩, hmem₂ v hvB⟩
          have h1 : (twoSepGraph F B (C i₀) (C j₀)).Adj u₂.1 v₂.1 :=
            ⟨fun h ↦ F.ne_of_adj huv (congrArg (fun z : B ↦ z.1) h), Or.inl huv⟩
          exact hadj₂ u₂ v₂ (fd₂.hle u₂ v₂ h1)
      · have huB : u.1 ∈ B := huAB.resolve_left huA
        have hvB : v.1 ∈ B := by
          by_contra hvB
          have hvA : v.1 ∈ A := hvAB.resolve_right hvB
          exact hno_edge v.1 ⟨hvA, hvB⟩ u.1 ⟨huB, huA⟩ huv.symm
        let u₂ : fd₂.U := ⟨⟨u.1, huB⟩, hmem₂ u huB⟩
        let v₂ : fd₂.U := ⟨⟨v.1, hvB⟩, hmem₂ v hvB⟩
        have h1 : (twoSepGraph F B (C i₀) (C j₀)).Adj u₂.1 v₂.1 :=
          ⟨fun h ↦ F.ne_of_adj huv (congrArg (fun z : B ↦ z.1) h), Or.inl huv⟩
        exact hadj₂ u₂ v₂ (fd₂.hle u₂ v₂ h1)
    r := fd₁.r + fd₂.r
    flap := flap_new
    fdart := fdart_new
    Ω := Ω_new
    hflap_sub := fun j w hw ↦ by
      dsimp only [flap_new] at hw
      split_ifs at hw with h
      · have hAB := hflap₁_AB ⟨j.1, h⟩ w hw
        rintro (⟨a, ha, haw⟩ | ⟨b, _, hbw⟩)
        · obtain ⟨a', ha', ha'w⟩ := hw
          exact fd₁.hflap_sub ⟨j.1, h⟩ ha' ((Subtype.ext (ha'w.trans haw.symm)) ▸ ha)
        · exact hAB.2 (hbw ▸ b.2)
      · have hBA := hflap₂_BA ⟨j.1 - fd₁.r, by omega⟩ w hw
        rintro (⟨a, _, haw⟩ | ⟨b, hb, hbw⟩)
        · exact hBA.2 (haw ▸ a.2)
        · obtain ⟨b', hb', hb'w⟩ := hw
          exact fd₂.hflap_sub ⟨j.1 - fd₁.r, by omega⟩ hb'
            ((Subtype.ext (hb'w.trans hbw.symm)) ▸ hb)
    hflap_disj := fun j₁ j₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      dsimp only [flap_new] at hw₁ hw₂
      by_cases h1 : j₁.1 < fd₁.r <;> by_cases h2 : j₂.1 < fd₁.r
      · simp only [h1, ↓reduceDIte] at hw₁
        simp only [h2, ↓reduceDIte] at hw₂
        obtain ⟨a₁, ha₁, rfl⟩ := hw₁
        obtain ⟨a₂, ha₂, hEq⟩ := hw₂
        have hne' : (⟨j₁.1, h1⟩ : Fin fd₁.r) ≠ ⟨j₂.1, h2⟩ := fun h ↦
          hne (Fin.ext (congrArg (fun x : Fin fd₁.r ↦ x.1) h))
        exact Set.disjoint_left.mp (fd₁.hflap_disj hne') ha₁ ((Subtype.ext hEq) ▸ ha₂)
      · simp only [h1, ↓reduceDIte] at hw₁
        simp only [h2, ↓reduceDIte] at hw₂
        exact (hflap₁_AB ⟨j₁.1, h1⟩ w hw₁).2
          (hflap₂_BA ⟨j₂.1 - fd₁.r, by omega⟩ w hw₂).1
      · simp only [h1, ↓reduceDIte] at hw₁
        simp only [h2, ↓reduceDIte] at hw₂
        exact (hflap₂_BA ⟨j₁.1 - fd₁.r, by omega⟩ w hw₁).2
          (hflap₁_AB ⟨j₂.1, h2⟩ w hw₂).1
      · simp only [h1, ↓reduceDIte] at hw₁
        simp only [h2, ↓reduceDIte] at hw₂
        obtain ⟨b₁, hb₁, rfl⟩ := hw₁
        obtain ⟨b₂, hb₂, hEq⟩ := hw₂
        have hne' : (⟨j₁.1 - fd₁.r, by omega⟩ : Fin fd₂.r) ≠ ⟨j₂.1 - fd₁.r, by omega⟩ :=
          fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact Set.disjoint_left.mp (fd₂.hflap_disj hne') hb₁ ((Subtype.ext hEq) ▸ hb₂)
    hcov := fun w ↦ by
      rcases hmem_AB w with hwA | hwB
      · rcases fd₁.hcov ⟨w, hwA⟩ with hwU | ⟨j, hj⟩
        · exact Or.inl (Or.inl ⟨⟨w, hwA⟩, hwU, rfl⟩)
        · refine Or.inr ⟨⟨j.1, by omega⟩, ?_⟩
          dsimp only [flap_new]; simp only [j.2, ↓reduceDIte]
          exact ⟨⟨w, hwA⟩, hj, rfl⟩
      · rcases fd₂.hcov ⟨w, hwB⟩ with hwU | ⟨j, hj⟩
        · exact Or.inl (Or.inr ⟨⟨w, hwB⟩, hwU, rfl⟩)
        · refine Or.inr ⟨⟨fd₁.r + j.1, by omega⟩, ?_⟩
          dsimp only [flap_new]
          have hnot : ¬ (fd₁.r + j.1 < fd₁.r) := by omega
          simp only [hnot, ↓reduceDIte]
          refine ⟨⟨w, hwB⟩, ?_, rfl⟩
          have hjeq : (⟨fd₁.r + j.1 - fd₁.r, by omega⟩ : Fin fd₂.r) = j := Fin.ext (by simp)
          rwa [hjeq]
    hfdart_not_out := fun j _ hsc ↦ by
      have hsc' : M_g.facePerm.SameCycle (fc_g.dart ⟨0, by omega⟩) (fdart_new j) :=
        hsc_fc_zero.trans hsc
      dsimp only [fdart_new] at hsc'
      split_ifs at hsc' with h
      · exact (hf₁_out _ (fd₁.hfdart_not_out ⟨j.1, h⟩ (by omega))).1 hsc'
      · exact (hf₂_out _ (fd₂.hfdart_not_out ⟨j.1 - fd₁.r, by omega⟩ (by omega))).1 hsc'
    hfdart_disj := fun j₁ j₂ hne hsc ↦ by
      dsimp only [fdart_new] at hsc
      by_cases h1 : j₁.1 < fd₁.r <;> by_cases h2 : j₂.1 < fd₁.r
      · simp only [h1, h2, ↓reduceDIte] at hsc
        rw [hf₁_sc _ _ (fd₁.hfdart_not_out ⟨j₁.1, h1⟩ (by omega))] at hsc
        have hne' : (⟨j₁.1, h1⟩ : Fin fd₁.r) ≠ ⟨j₂.1, h2⟩ := fun h ↦
          hne (Fin.ext (congrArg (fun x : Fin fd₁.r ↦ x.1) h))
        exact fd₁.hfdart_disj hne' hsc
      · simp only [h1, h2, ↓reduceDIte] at hsc
        exact hf₁₂_disj _ _ (fd₁.hfdart_not_out ⟨j₁.1, h1⟩ (by omega))
          (fd₂.hfdart_not_out ⟨j₂.1 - fd₁.r, by omega⟩ (by omega)) hsc
      · simp only [h1, h2, ↓reduceDIte] at hsc
        exact hf₁₂_disj _ _ (fd₁.hfdart_not_out ⟨j₂.1, h2⟩ (by omega))
          (fd₂.hfdart_not_out ⟨j₁.1 - fd₁.r, by omega⟩ (by omega)) hsc.symm
      · simp only [h1, h2, ↓reduceDIte] at hsc
        rw [hf₂_sc _ _ (fd₂.hfdart_not_out ⟨j₁.1 - fd₁.r, by omega⟩ (by omega))] at hsc
        have hne' : (⟨j₁.1 - fd₁.r, by omega⟩ : Fin fd₂.r) ≠ ⟨j₂.1 - fd₁.r, by omega⟩ :=
          fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact fd₂.hfdart_disj hne' hsc
    hΩ_card := fun j ↦ by
      dsimp only [Ω_new]
      split_ifs with h
      · exact (Set.encard_image_le _ _).trans (fd₁.hΩ_card ⟨j.1, h⟩)
      · exact (Set.encard_image_le _ _).trans (fd₂.hΩ_card ⟨j.1 - fd₁.r, by omega⟩)
    hΩ_sub := fun j ↦ by
      dsimp only [Ω_new, fdart_new]
      split_ifs with h
      · rw [(hf₁_out _ (fd₁.hfdart_not_out ⟨j.1, h⟩ (by omega))).2]
        exact Set.image_mono (fd₁.hΩ_sub ⟨j.1, h⟩)
      · rw [(hf₂_out _ (fd₂.hfdart_not_out ⟨j.1 - fd₁.r, by omega⟩ (by omega))).2]
        exact Set.image_mono (fd₂.hΩ_sub ⟨j.1 - fd₁.r, by omega⟩)
    hflap_adj := fun j v w hv hvw ↦ by
      dsimp only [flap_new, Ω_new] at hv ⊢
      split_ifs at hv ⊢ with h
      · have hvAB := hflap₁_AB ⟨j.1, h⟩ v hv
        have hwA : w ∈ A := by
          by_contra hwA
          have hwB : w ∈ B := (hmem_AB w).resolve_left hwA
          exact hno_edge v hvAB w ⟨hwB, hwA⟩ hvw
        obtain ⟨a, ha, rfl⟩ := hv
        have h1 : (twoSepGraph F A (C i₀) (C j₀)).Adj a ⟨w, hwA⟩ :=
          ⟨fun h' ↦ F.ne_of_adj hvw (congrArg Subtype.val h'), Or.inl hvw⟩
        rcases fd₁.hflap_adj ⟨j.1, h⟩ a ⟨w, hwA⟩ ha h1 with hwfl | ⟨u, huΩ, hwu⟩
        · exact Or.inl ⟨⟨w, hwA⟩, hwfl, rfl⟩
        · exact Or.inr ⟨f₁ u, ⟨u, huΩ, rfl⟩, congrArg Subtype.val hwu⟩
      · have hvBA := hflap₂_BA ⟨j.1 - fd₁.r, by omega⟩ v hv
        have hwB : w ∈ B := by
          by_contra hwB
          have hwA : w ∈ A := (hmem_AB w).resolve_right hwB
          exact hno_edge w ⟨hwA, hwB⟩ v hvBA hvw.symm
        obtain ⟨b, hb, rfl⟩ := hv
        have h1 : (twoSepGraph F B (C i₀) (C j₀)).Adj b ⟨w, hwB⟩ :=
          ⟨fun h' ↦ F.ne_of_adj hvw (congrArg Subtype.val h'), Or.inl hvw⟩
        rcases fd₂.hflap_adj ⟨j.1 - fd₁.r, by omega⟩ b ⟨w, hwB⟩ hb h1 with
          hwfl | ⟨u, huΩ, hwu⟩
        · exact Or.inl ⟨⟨w, hwB⟩, hwfl, rfl⟩
        · exact Or.inr ⟨f₂ u, ⟨u, huΩ, rfl⟩, congrArg Subtype.val hwu⟩
  }⟩

/-- Any chord `F.Adj (C i₀) (C j₀)` between non-adjacent vertices of `C` yields either an
immediate cross `HasCross F C` or a 2-separation `(A, B)` splitting `C` at `{C i₀, C j₀}`. -/
theorem hasCross_or_twoSep_of_chord {F : SimpleGraph W} {m : ℕ}
    {C : Fin m → W} (hC : Function.Injective C)
    (hC_adj : ∀ i : Fin m, F.Adj (C i) (C (finRotate m i)))
    (i₀ j₀ : Fin m) (hd_lo : 2 ≤ q4cDist i₀ j₀) (hd_hi : q4cDist i₀ j₀ ≤ m - 2)
    (hchord : F.Adj (C i₀) (C j₀)) :
    HasCross F C ∨
      ∃ (A B : Set W), A ∪ B = Set.univ ∧ A ∩ B = {C i₀, C j₀} ∧
        (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ F.Adj a b) ∧
        (∀ t : Fin (q4cDist i₀ j₀ + 1), C ((finRotate m ^ t.1) i₀) ∈ A) ∧
        (∀ t : Fin (m - q4cDist i₀ j₀ + 1),
          C ((finRotate m ^ (q4cDist i₀ j₀ + t.1)) i₀) ∈ B) := by
  classical
  set d := q4cDist i₀ j₀
  have hm : 4 ≤ m := by omega
  let S : Set W := {C i₀, C j₀}
  let G_del : SimpleGraph (Sᶜ : Set W) := F.induce Sᶜ
  have h1_in : C ((finRotate m ^ 1) i₀) ∉ S := by
    rintro (h | h)
    · have h0 := q4cDist_pow_finRotate i₀ 1 (by omega)
      rw [hC h, q4cDist_self] at h0; omega
    · have h0 := q4cDist_pow_finRotate i₀ 1 (by omega)
      rw [hC h] at h0; omega
  have h2_in : C ((finRotate m ^ (d + 1)) i₀) ∉ S := by
    rintro (h | h)
    · have h0 := q4cDist_pow_finRotate i₀ (d + 1) (by omega)
      rw [hC h, q4cDist_self] at h0; omega
    · have h0 := q4cDist_pow_finRotate i₀ (d + 1) (by omega)
      rw [hC h] at h0; omega
  let a₁ : (Sᶜ : Set W) := ⟨C ((finRotate m ^ 1) i₀), h1_in⟩
  let b₁ : (Sᶜ : Set W) := ⟨C ((finRotate m ^ (d + 1)) i₀), h2_in⟩
  by_cases hreach : G_del.Reachable a₁ b₁
  · left
    obtain ⟨p⟩ := hreach
    have hord : CyclicOrder4 i₀ ((finRotate m ^ 1) i₀) j₀ ((finRotate m ^ (d + 1)) i₀) := by
      rw [cyclicOrder4_iff]
      rw [q4cDist_pow_finRotate i₀ 1 (by omega), q4cDist_pow_finRotate i₀ (d + 1) (by omega)]
      omega
    let q : F.Walk (C ((finRotate m ^ 1) i₀)) (C ((finRotate m ^ (d + 1)) i₀)) :=
      p.map (Embedding.induce Sᶜ).toHom
    refine ⟨i₀, (finRotate m ^ 1) i₀, j₀, (finRotate m ^ (d + 1)) i₀, hord,
      Walk.cons hchord Walk.nil, q, ?_⟩
    intro z hz1 hz2
    have hz2' : z ∈ (p.map (Embedding.induce Sᶜ).toHom).support := hz2
    rw [Walk.support_map, List.mem_map] at hz2'
    obtain ⟨w, _, rfl⟩ := hz2'
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz1
    rcases hz1 with h | h
    · exact w.2 (Or.inl h)
    · exact w.2 (Or.inr h)
  · right
    let A_in : Set W := {w | ∃ hw : w ∉ S, G_del.Reachable a₁ ⟨w, hw⟩}
    let A : Set W := A_in ∪ S
    let B : Set W := A_inᶜ
    have hdisj_AS : Disjoint A_in S := Set.disjoint_left.mpr (fun _ ⟨hw, _⟩ hS ↦ hw hS)
    have hS_sub_B : S ⊆ B := fun w hw hA ↦ hA.1 hw
    -- Every open-arc vertex `t ∈ [1, d-1]` is reachable from `a₁` in `G_del`
    have harcA_in : ∀ k : ℕ, 1 ≤ k → k < d → C ((finRotate m ^ k) i₀) ∈ A_in := by
      intro k hk1 hkd
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨h1_in, Reachable.refl _⟩
        · obtain ⟨hprev_nS, hprev_r⟩ := ih (by omega) (by omega)
          have hcur_nS : C ((finRotate m ^ (k + 1)) i₀) ∉ S := by
            rintro (h | h)
            · have h0 := q4cDist_pow_finRotate i₀ (k + 1) (by omega)
              rw [hC h, q4cDist_self] at h0; omega
            · have h0 := q4cDist_pow_finRotate i₀ (k + 1) (by omega)
              rw [hC h] at h0; omega
          have hadj : G_del.Adj ⟨C ((finRotate m ^ k) i₀), hprev_nS⟩
              ⟨C ((finRotate m ^ (k + 1)) i₀), hcur_nS⟩ := by
            change F.Adj (C ((finRotate m ^ k) i₀)) (C ((finRotate m ^ (k + 1)) i₀))
            rw [pow_succ', Perm.mul_apply]; exact hC_adj _
          exact ⟨hcur_nS, hprev_r.trans hadj.reachable⟩
    -- Every open-arc vertex `d + 1 ≤ k ≤ m - 1` is reachable from `b₁` in `G_del`, so `∉ A_in`.
    have harcB_out :
        ∀ t : ℕ, 1 ≤ t → d + t < m → C ((finRotate m ^ (d + t)) i₀) ∉ A_in := by
      intro t ht1 hlt
      suffices ∃ hw : C ((finRotate m ^ (d + t)) i₀) ∉ S,
          G_del.Reachable b₁ ⟨C ((finRotate m ^ (d + t)) i₀), hw⟩ by
        obtain ⟨hw, hr⟩ := this
        rintro ⟨hw', hr'⟩
        exact hreach (hr'.trans hr.symm)
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0; exact ⟨h2_in, Reachable.refl _⟩
        · obtain ⟨hprev_nS, hprev_r⟩ := ih (by omega) (by omega)
          have hcur_nS : C ((finRotate m ^ (d + (t + 1))) i₀) ∉ S := by
            rintro (h | h)
            · have h0 := q4cDist_pow_finRotate i₀ (d + (t + 1)) (by omega)
              rw [hC h, q4cDist_self] at h0; omega
            · have h0 := q4cDist_pow_finRotate i₀ (d + (t + 1)) (by omega)
              rw [hC h] at h0; omega
          have hadj : G_del.Adj ⟨C ((finRotate m ^ (d + t)) i₀), hprev_nS⟩
              ⟨C ((finRotate m ^ (d + (t + 1))) i₀), hcur_nS⟩ := by
            change F.Adj (C ((finRotate m ^ (d + t)) i₀)) (C ((finRotate m ^ (d + (t + 1))) i₀))
            rw [show d + (t + 1) = (d + t) + 1 by omega, pow_succ', Perm.mul_apply]
            exact hC_adj _
          exact ⟨hcur_nS, hprev_r.trans hadj.reachable⟩
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · ext w; simp only [A, B, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      tauto
    · ext w; simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨hA | hS, hnot⟩
        · exact (hnot hA).elim
        · exact hS
      · intro hS; exact ⟨Or.inr hS, hS_sub_B hS⟩
    · intro a ha b hb hab
      have ha_in : a ∈ A_in := by
        rcases ha.1 with h | h
        · exact h
        · exact (ha.2 (hS_sub_B h)).elim
      have hb_nS : b ∉ S := fun hS ↦ hb.2 (Or.inr hS)
      have hb_not_in : b ∉ A_in := hb.1
      obtain ⟨ha_nS, ha_r⟩ := ha_in
      have hadj : G_del.Adj ⟨a, ha_nS⟩ ⟨b, hb_nS⟩ := hab
      exact hb_not_in ⟨hb_nS, ha_r.trans hadj.reachable⟩
    · intro t
      by_cases ht0 : t.1 = 0
      · rw [ht0, pow_zero, Perm.one_apply]; exact Or.inr (Or.inl rfl)
      · by_cases htd : t.1 = d
        · rw [htd, pow_finRotate_q4cDist]; exact Or.inr (Or.inr rfl)
        · exact Or.inl (harcA_in t.1 (by omega) (by omega))
    · intro t
      by_cases ht0 : t.1 = 0
      · rw [ht0, add_zero, pow_finRotate_q4cDist]; exact hS_sub_B (Or.inr rfl)
      · by_cases htm : d + t.1 = m
        · rw [htm]; have hm_eq : (finRotate m ^ m) i₀ = i₀ := by
            apply Fin.ext; rw [finRotate_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
          rw [hm_eq]; exact hS_sub_B (Or.inl rfl)
        · exact harcB_out t.1 (by omega) (by omega)

end SimpleGraph
