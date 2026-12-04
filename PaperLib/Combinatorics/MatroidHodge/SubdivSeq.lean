module

public import PaperLib.Combinatorics.MatroidHodge.FanBlowup
public import PaperLib.Combinatorics.MatroidHodge.FanMixedHR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated 2-Cone Subdivision Sequences and Subfan Cap-Product Invariance

Develops the inductive simplicial-fan subdivision sequences `SimplicialFan.SubdivSeq` and
codimension-`1` induced subfan cap-product invariance:

1. Product and equality `FanIso` combinators (`FanIso.starEq`, `FanIso.prod`,
   `FanIso.prodZeroLeft`, `FanIso.prodZeroRight`).
2. `SubdivSeq S₀ S`: iterated fan isomorphisms and 2-cone subdivisions starting from `S₀`,
   preserving balancing, `FullKahler`, `IsNef`, and `balancedDeg`, while tracking ray-weight
   coefficients `rayCoeff`, original rays `origRay`, and induced star subdivisions `starOrigRay`.
3. `SubfanEmbedding` and `SubfanEmbedding.subdivCap`: codimension-`1` induced subfan cap-product
   invariance under arbitrary `SubdivSeq`.

## Main declarations
- `SimplicialFan.FanIso.starEq`, `SimplicialFan.FanIso.prod`,
  `SimplicialFan.FanIso.prodZeroLeft`, `SimplicialFan.FanIso.prodZeroRight`.
- `SimplicialFan.SubdivSeq`, `SimplicialFan.SubdivSeq.pull`, `SimplicialFan.SubdivSeq.rayCoeff`,
  `SimplicialFan.SubdivSeq.origRay`, `SimplicialFan.SubdivSeq.starOrigRay`.
- `SimplicialFan.SubfanEmbedding`, `SimplicialFan.SubfanEmbedding.subdivCap`.
-/

@[expose] public section

open Finset

namespace SimplicialFan

/-! ### 1. Product and Equality `FanIso` Combinators -/

section FanIsoExtra

/-- Fan isomorphism between stars at equal vertices. -/
def FanIso.starEq {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V)
    {u v : V} (h : u = v) : FanIso (S.star u) (S.star v) :=
  h ▸ FanIso.refl (S.star u)

lemma FanIso.starEq_toEquiv_val {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V)
    {u v : V} (h : u = v) (x : S.StarVert u) :
    ((FanIso.starEq S h).toEquiv x).1 = x.1 := by
  subst h; rfl

lemma FanIso.starEq_symm_toEquiv_val {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V)
    {u v : V} (h : u = v) (x : S.StarVert v) :
    ((FanIso.starEq S h).toEquiv.symm x).1 = x.1 := by
  subst h; rfl

/-- Product of two fan isomorphisms `S₁ ≃ T₁` and `S₂ ≃ T₂`. -/
def FanIso.prod {V₁ V₂ W₁ W₂ : Type}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {S₁ : SimplicialFan V₁} {T₁ : SimplicialFan W₁}
    {S₂ : SimplicialFan V₂} {T₂ : SimplicialFan W₂}
    (e₁ : FanIso S₁ T₁) (e₂ : FanIso S₂ T₂) : FanIso (S₁.prod S₂) (T₁.prod T₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  dim_eq := by simp only [prod_dim, e₁.dim_eq, e₂.dim_eq]
  cones_iff σ := by
    rw [mem_prod_cones_iff, mem_prod_cones_iff, e₁.cones_iff, e₂.cones_iff]
    have hL : leftPart (σ.map (Equiv.sumCongr e₁.toEquiv e₂.toEquiv).toEmbedding) =
        (leftPart σ).map e₁.toEquiv.toEmbedding := by
      ext w
      simp only [mem_leftPart, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x | y, hx, hEq⟩
        · exact ⟨x, hx, Sum.inl.inj hEq⟩
        · cases hEq
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Sum.inl x, hx, rfl⟩
    have hR : rightPart (σ.map (Equiv.sumCongr e₁.toEquiv e₂.toEquiv).toEmbedding) =
        (rightPart σ).map e₂.toEquiv.toEmbedding := by
      ext w
      simp only [mem_rightPart, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x | y, hx, hEq⟩
        · cases hEq
        · exact ⟨y, hx, Sum.inr.inj hEq⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Sum.inr y, hy, rfl⟩
    rw [hL, hR]
  linForms_iff f := by
    rw [mem_prod_linForms_iff, mem_prod_linForms_iff, e₁.linForms_iff, e₂.linForms_iff]
    rfl

/-- A zero-dimensional simplicial fan has no rays. -/
lemma isEmpty_of_dim_zero {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} (h0 : S.dim = 0) : IsEmpty V :=
  ⟨fun v ↦ by
    have h1 := S.card_le_dim (S.singleton_mem v)
    simp only [Finset.card_singleton, h0] at h1
    omega⟩

/-- Product with a zero-dimensional left factor is isomorphic to the right factor. -/
def FanIso.prodZeroLeft {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) (h0 : S₁.dim = 0) :
    FanIso (S₁.prod S₂) S₂ := by
  have he : IsEmpty V₁ := isEmpty_of_dim_zero h0
  let eqv : V₁ ⊕ V₂ ≃ V₂ :=
    { toFun := Sum.elim he.elim id
      invFun := Sum.inr
      left_inv := fun x ↦ by
        rcases x with v | v
        · exact he.elim v
        · rfl
      right_inv := fun _ ↦ rfl }
  exact
    { toEquiv := eqv
      dim_eq := by simp [h0]
      cones_iff := fun σ ↦ by
        rw [mem_prod_cones_iff]
        have hL : leftPart σ = ∅ := by
          ext v; exact he.elim v
        have hR : rightPart σ = σ.map eqv.toEmbedding := by
          ext v
          simp only [mem_rightPart, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro hv; exact ⟨Sum.inr v, hv, rfl⟩
          · rintro ⟨x | y, hx, hEq⟩
            · exact he.elim x
            · exact (show y = v from hEq) ▸ hx
        rw [hL, hR]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨S₁.empty_mem, h⟩⟩
      linForms_iff := fun f ↦ by
        rw [mem_prod_linForms_iff]
        have hf1 : (f ∘ eqv) ∘ Sum.inl ∈ S₁.linForms := by
          have : (f ∘ eqv) ∘ Sum.inl = 0 := funext fun v ↦ he.elim v
          rw [this]; exact S₁.linForms.zero_mem
        have hf2 : (f ∘ eqv) ∘ Sum.inr = f := rfl
        rw [hf2]
        exact ⟨fun h ↦ ⟨hf1, h⟩, fun h ↦ h.2⟩ }

/-- Product with a zero-dimensional right factor is isomorphic to the left factor. -/
def FanIso.prodZeroRight {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) (h0 : S₂.dim = 0) :
    FanIso (S₁.prod S₂) S₁ :=
  (prodSwapIso S₁ S₂).trans (FanIso.prodZeroLeft S₂ S₁ h0)

end FanIsoExtra

/-! ### 2. Iterated 2-Cone Subdivision Sequences (`SubdivSeq`) -/

/-- An iterated sequence of fan isomorphisms and 2-cone subdivisions from `S₀` to `S`. -/
inductive SubdivSeq {V₀ : Type} [Fintype V₀] [DecidableEq V₀] (S₀ : SimplicialFan V₀) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], SimplicialFan V → Type 1
  | refl : SubdivSeq S₀ S₀
  | iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
      {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
      (seq : SubdivSeq S₀ S₁) (e : FanIso S₁ S₂) :
      SubdivSeq S₀ S₂
  | step {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
      (seq : SubdivSeq S₀ S) (u v : V) (huv_ne : u ≠ v)
      (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
      SubdivSeq S₀ (S.subdiv u v huv_ne huv_cone)

namespace SubdivSeq

/-- Concatenation of two subdivision sequences. -/
def trans {V₀ V₁ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {S₀ : SimplicialFan V₀} {S₁ : SimplicialFan V₁} (seq₁ : SubdivSeq S₀ S₁) :
    ∀ {V₂ : Type} [Fintype V₂] [DecidableEq V₂] {S₂ : SimplicialFan V₂},
      SubdivSeq S₁ S₂ → SubdivSeq S₀ S₂
  | _, _, _, _, .refl => seq₁
  | _, _, _, _, @SubdivSeq.iso _ _ _ _ _ _ _ _ _ _ _ _ s e => (seq₁.trans s).iso e
  | _, _, _, _, @SubdivSeq.step _ _ _ _ _ _ _ _ s u v hne hcone =>
      (seq₁.trans s).step u v hne hcone

/-- Precomposition of a subdivision sequence on the left with a fan isomorphism. -/
def compIsoLeft {V₀' V₀ V : Type}
    [Fintype V₀'] [DecidableEq V₀'] [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀' : SimplicialFan V₀'} {S₀ : SimplicialFan V₀} {S : SimplicialFan V}
    (e : FanIso S₀' S₀) (seq : SubdivSeq S₀ S) : SubdivSeq S₀' S :=
  (SubdivSeq.refl.iso e).trans seq

lemma dim_eq {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S) :
    S.dim = S₀.dim := by
  induction seq with
  | refl => rfl
  | iso _ e ih => exact e.dim_eq.symm.trans ih
  | step _ _ _ _ _ ih => exact ih

lemma isBalanced {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    (h₀ : S₀.IsBalanced) : S.IsBalanced := by
  induction seq with
  | refl => exact h₀
  | iso _ e ih => exact ih.fanIso e
  | step _ u v hne hcone ih => exact ih.subdiv u v hne hcone

lemma fullKahler {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {h₀ : S₀.IsBalanced} (hk₀ : S₀.FullKahler h₀) :
    S.FullKahler (seq.isBalanced h₀) := by
  induction seq with
  | refl => exact hk₀
  | iso _ e ih => exact ih.fanIso e
  | step _ u v hne hcone ih => exact ih.subdiv u v hne hcone

/-- Induced Chow-ring pullback `S₀.ChowRing →ₐ[ℝ] S.ChowRing`. -/
noncomputable def pull {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {S₀ : SimplicialFan V₀} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V},
      SubdivSeq S₀ S → S₀.ChowRing →ₐ[ℝ] S.ChowRing
  | _, _, _, _, .refl => AlgHom.id ℝ _
  | _, _, _, _, @SubdivSeq.iso _ _ _ _ _ _ _ _ _ _ _ _ s e => e.chowEquiv.toAlgHom.comp s.pull
  | _, _, _, _, @SubdivSeq.step _ _ _ _ _ _ _ _ s u v hne hcone =>
      (SimplicialFan.subdivPull _ u v hne hcone).comp s.pull

lemma pull_mem_piece {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {k : ℕ} {x : S₀.ChowRing} (hx : x ∈ S₀.piece k) :
    seq.pull x ∈ S.piece k := by
  induction seq with
  | refl => exact hx
  | iso _ e ih => exact e.chowEquiv_mem_piece ih
  | step _ u v hne hcone ih => exact subdivPull_mem_piece _ u v hne hcone ih

/-- Degree-`1` pullback of a divisor class along a subdivision sequence. -/
noncomputable def pullOne {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    (h : S₀.piece 1) : S.piece 1 :=
  ⟨seq.pull h.1, seq.pull_mem_piece h.2⟩

lemma isNef_pullOne {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {h : S₀.piece 1} (hh : S₀.IsNef h) : S.IsNef (seq.pullOne h) := by
  induction seq with
  | refl => exact hh
  | iso s e ih =>
    have hEq : (s.iso e).pullOne h = e.pieceEquiv 1 (s.pullOne h) := Subtype.ext rfl
    rw [hEq]
    exact ih.fanIso e
  | step s u v hne hcone ih =>
    have hEq : (s.step u v hne hcone).pullOne h = subdivPullPiece _ u v hne hcone 1 (s.pullOne h) :=
      Subtype.ext rfl
    rw [hEq]
    exact ih.subdivPull u v hne hcone

lemma balancedDeg_pull {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    (h₀ : S₀.IsBalanced) (x : S₀.piece S₀.dim) :
    S.balancedDeg (seq.isBalanced h₀)
      ⟨seq.pull x.1, seq.dim_eq.symm ▸ seq.pull_mem_piece x.2⟩ =
      S₀.balancedDeg h₀ x := by
  induction seq with
  | refl => rfl
  | @iso V₁ V₂ _ _ _ _ S₁ S₂ s e ih =>
    have h1 := balancedDeg_fanIso e (s.isBalanced h₀) ((s.iso e).isBalanced h₀)
      ⟨s.pull x.1, s.dim_eq.symm ▸ s.pull_mem_piece x.2⟩
    have harg : (⟨(s.iso e).pull x.1, (s.iso e).dim_eq.symm ▸ (s.iso e).pull_mem_piece x.2⟩ :
        S₂.piece S₂.dim) =
        ⟨e.chowEquiv (s.pull x.1), e.dim_eq ▸ e.chowEquiv_mem_piece
          (s.dim_eq.symm ▸ s.pull_mem_piece x.2)⟩ := Subtype.ext rfl
    rw [harg, h1, ih]
  | @step V₁ _ _ S₁ s u v hne hcone ih =>
    have h1 := balancedDeg_subdivPull (s.isBalanced h₀) u v hne hcone
      ⟨s.pull x.1, s.dim_eq.symm ▸ s.pull_mem_piece x.2⟩
    have harg : (⟨(s.step u v hne hcone).pull x.1,
        (s.step u v hne hcone).dim_eq.symm ▸ (s.step u v hne hcone).pull_mem_piece x.2⟩ :
        (S₁.subdiv u v hne hcone).piece (S₁.subdiv u v hne hcone).dim) =
        S₁.subdivPullPiece u v hne hcone S₁.dim
          ⟨s.pull x.1, s.dim_eq.symm ▸ s.pull_mem_piece x.2⟩ := Subtype.ext rfl
    rw [harg, h1, ih]

/-- Nonnegative integer ray-weight matrix expressing each ray `w : V` of `S` as a nonnegative
integer linear combination of rays of `S₀`. -/
def rayCoeff {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {S₀ : SimplicialFan V₀} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V},
      SubdivSeq S₀ S → V → V₀ → ℕ
  | _, _, _, _, .refl => fun w v₀ ↦ if w = v₀ then 1 else 0
  | _, _, _, _, @SubdivSeq.iso _ _ _ _ _ _ _ _ _ _ _ _ s e => fun w v₀ ↦
      s.rayCoeff (e.toEquiv.symm w) v₀
  | _, _, _, _, @SubdivSeq.step _ _ _ _ _ _ _ _ s u v _ _ => fun w v₀ ↦
      match w with
      | none => s.rayCoeff u v₀ + s.rayCoeff v v₀
      | some z => s.rayCoeff z v₀

@[simp] lemma rayCoeff_refl {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
    (w v₀ : V) : (SubdivSeq.refl (S₀ := S)).rayCoeff w v₀ = if w = v₀ then 1 else 0 := rfl

@[simp] lemma rayCoeff_iso {V₀ V₁ V₂ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {S₀ : SimplicialFan V₀} {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (seq : SubdivSeq S₀ S₁) (e : FanIso S₁ S₂) (w : V₂) (v₀ : V₀) :
    (seq.iso e).rayCoeff w v₀ = seq.rayCoeff (e.toEquiv.symm w) v₀ := rfl

@[simp] lemma rayCoeff_step_none {V₀ V : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V}
    (seq : SubdivSeq S₀ S) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (v₀ : V₀) :
    (seq.step u v hne hcone).rayCoeff none v₀ = seq.rayCoeff u v₀ + seq.rayCoeff v v₀ := rfl

@[simp] lemma rayCoeff_step_some {V₀ V : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V}
    (seq : SubdivSeq S₀ S) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (z : V) (v₀ : V₀) :
    (seq.step u v hne hcone).rayCoeff (some z) v₀ = seq.rayCoeff z v₀ := rfl

lemma rayCoeff_trans {V₀ V₁ V₂ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {S₀ : SimplicialFan V₀} {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (seq₁ : SubdivSeq S₀ S₁) (seq₂ : SubdivSeq S₁ S₂) (w : V₂) (v₀ : V₀) :
    (seq₁.trans seq₂).rayCoeff w v₀ =
      ∑ v₁ : V₁, seq₂.rayCoeff w v₁ * seq₁.rayCoeff v₁ v₀ := by
  induction seq₂ with
  | refl =>
    simp [trans]
  | iso _ e ih =>
    exact ih (e.toEquiv.symm w)
  | step _ u v _ _ ih =>
    rcases w with _ | z
    · simp only [trans, rayCoeff_step_none, ih u, ih v, add_mul, Finset.sum_add_distrib]
    · exact ih z

lemma rayCoeff_compIsoLeft {V₀' V₀ V : Type}
    [Fintype V₀'] [DecidableEq V₀'] [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀' : SimplicialFan V₀'} {S₀ : SimplicialFan V₀} {S : SimplicialFan V}
    (e : FanIso S₀' S₀) (seq : SubdivSeq S₀ S) (w : V) (v₀' : V₀') :
    (seq.compIsoLeft e).rayCoeff w v₀' = seq.rayCoeff w (e.toEquiv v₀') := by
  rw [compIsoLeft, rayCoeff_trans]
  simp only [rayCoeff_iso, rayCoeff_refl]
  rw [Finset.sum_eq_single (e.toEquiv v₀')]
  · simp
  · intro b _ hb
    have : e.toEquiv.symm b ≠ v₀' := fun h ↦ hb (e.toEquiv.symm_apply_eq.mp h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every ray of `S` has nonempty support in `S₀`. -/
lemma exists_rayCoeff_pos {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S) (w : V) :
    ∃ v₀ : V₀, 0 < seq.rayCoeff w v₀ := by
  induction seq with
  | refl => exact ⟨w, by simp⟩
  | iso _ e ih => exact ih (e.toEquiv.symm w)
  | step _ u _ _ _ ih =>
    rcases w with _ | z
    · obtain ⟨v₀, hv₀⟩ := ih u
      exact ⟨v₀, by simp; omega⟩
    · exact ih z

/-- Every cone `τ ∈ S.cones` has all ray supports contained in a single cone `σ₀ ∈ S₀.cones`. -/
lemma exists_cone_support {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {τ : Finset V} (hτ : τ ∈ S.cones) :
    ∃ σ₀ ∈ S₀.cones, ∀ w ∈ τ, ∀ v₀ : V₀, seq.rayCoeff w v₀ ≠ 0 → v₀ ∈ σ₀ := by
  induction seq with
  | refl =>
    refine ⟨τ, hτ, fun w hw v₀ hne ↦ ?_⟩
    simp only [rayCoeff_refl, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at hne
    exact hne ▸ hw
  | @iso V₁ _ _ _ _ _ S₁ _ _ e ih =>
    have hτ' : τ.map e.toEquiv.symm.toEmbedding ∈ S₁.cones := (e.symm.cones_iff τ).mp hτ
    obtain ⟨σ₀, hσ₀, hsupp⟩ := ih hτ'
    refine ⟨σ₀, hσ₀, fun w hw v₀ hne ↦ hsupp (e.toEquiv.symm w) ?_ v₀ hne⟩
    exact Finset.mem_map.mpr ⟨w, hw, rfl⟩
  | step s u v hne hcone ih =>
    by_cases hn : none ∈ τ
    · have hτ' := ((mem_subdiv_cones_of_mem_none _ u v hne hcone hn).mp hτ).2
      obtain ⟨σ₀, hσ₀, hsupp⟩ := ih hτ'
      refine ⟨σ₀, hσ₀, fun w hw v₀ hne' ↦ ?_⟩
      rcases w with _ | z
      · simp only [rayCoeff_step_none] at hne'
        by_cases hu0 : s.rayCoeff u v₀ = 0
        · exact hsupp v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)) v₀ (by omega)
        · exact hsupp u (Finset.mem_insert_self u _) v₀ hu0
      · have hz : z ∈ oldPart τ := mem_oldPart.mpr hw
        exact hsupp z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) v₀ hne'
    · have hτ' := ((mem_subdiv_cones_of_notMem_none _ u v hne hcone hn).mp hτ).2
      obtain ⟨σ₀, hσ₀, hsupp⟩ := ih hτ'
      refine ⟨σ₀, hσ₀, fun w hw v₀ hne' ↦ ?_⟩
      rcases w with _ | z
      · exact absurd hw hn
      · exact hsupp z (mem_oldPart.mpr hw) v₀ hne'

/-- Pushforward of a linear form from `S₀` to `S` via `rayCoeff`. -/
lemma linForms_push {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {f : V₀ → ℝ} (hf : f ∈ S₀.linForms) :
    (fun w : V ↦ ∑ v₀ : V₀, (seq.rayCoeff w v₀ : ℝ) * f v₀) ∈ S.linForms := by
  induction seq with
  | refl =>
    have hEq : (fun w ↦ ∑ v₀, ((if w = v₀ then (1 : ℕ) else 0 : ℕ) : ℝ) * f v₀) = f := by
      ext w; simp
    simpa [rayCoeff, hEq] using hf
  | iso s e ih =>
    rw [e.linForms_iff]
    have hEq : (fun w ↦ ∑ v₀, ((s.iso e).rayCoeff w v₀ : ℝ) * f v₀) ∘ e.toEquiv =
        (fun w ↦ ∑ v₀, (s.rayCoeff w v₀ : ℝ) * f v₀) := by
      ext w; simp
    rwa [hEq]
  | step _ _ _ _ _ ih =>
    rw [mem_subdiv_linForms_iff]
    refine ⟨?_, ih⟩
    simp only [rayCoeff_step_none, rayCoeff_step_some, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]

/-- Pullback of `S₀.rayClass v₀` along `seq` equals `∑ w, rayCoeff w v₀ • S.rayClass w`. -/
lemma pull_rayClass {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S) (v₀ : V₀) :
    seq.pull (S₀.rayClass v₀) = ∑ w : V, (seq.rayCoeff w v₀ : ℝ) • S.rayClass w := by
  induction seq with
  | refl =>
    simp [pull]
  | iso s e ih =>
    change e.chowEquiv (s.pull (S₀.rayClass v₀)) = _
    rw [ih, map_sum]
    refine (Equiv.sum_comp e.toEquiv.symm _).symm.trans ?_
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, e.chowEquiv_rayClass, e.toEquiv.apply_symm_apply, rayCoeff_iso]
  | @step V₁ _ _ S₁ s u v hne hcone ih =>
    change S₁.subdivPull u v hne hcone (s.pull (S₀.rayClass v₀)) = _
    rw [ih, map_sum, Fintype.sum_option]
    have hterm : ∀ x : V₁, S₁.subdivPull u v hne hcone ((s.rayCoeff x v₀ : ℝ) • S₁.rayClass x) =
        (s.rayCoeff x v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass (some x) +
        (if x = u ∨ x = v then (s.rayCoeff x v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass none
          else 0) := fun x ↦ by
      rw [map_smul]
      by_cases hxu : x = u
      · subst hxu; rw [S₁.subdivPull_rayClass_u, smul_add]; simp
      · by_cases hxv : x = v
        · subst hxv; rw [S₁.subdivPull_rayClass_v, smul_add]; simp
        · rw [S₁.subdivPull_rayClass_of_ne u v hne hcone hxu hxv]; simp [hxu, hxv]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    have hpair : ∑ x : V₁, (if x = u ∨ x = v then
          (s.rayCoeff x v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass none else 0) =
        (s.rayCoeff u v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass none +
        (s.rayCoeff v v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass none := by
      have hsub : (∑ x : V₁, if x = u ∨ x = v then
            (s.rayCoeff x v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass none else 0) =
          ∑ x ∈ ({u, v} : Finset V₁), if x = u ∨ x = v then
            (s.rayCoeff x v₀ : ℝ) • (S₁.subdiv u v hne hcone).rayClass none else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2]
      rw [hsub, Finset.sum_pair hne]; simp
    rw [hpair, ← add_smul, rayCoeff_step_none, Nat.cast_add]

/-- Image of an original ray `v₀ : V₀` inside `S`. -/
def origRay {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {S₀ : SimplicialFan V₀} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V},
      SubdivSeq S₀ S → V₀ → V
  | _, _, _, _, .refl, v₀ => v₀
  | _, _, _, _, @SubdivSeq.iso _ _ _ _ _ _ _ _ _ _ _ _ s e, v₀ => e.toEquiv (s.origRay v₀)
  | _, _, _, _, @SubdivSeq.step _ _ _ _ _ _ _ _ s _ _ _ _, v₀ => some (s.origRay v₀)

lemma origRay_injective {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S) :
    Function.Injective seq.origRay := by
  induction seq with
  | refl => exact Function.injective_id
  | iso _ e ih => exact e.toEquiv.injective.comp ih
  | step _ _ _ _ _ ih => exact (Option.some_injective _).comp ih

lemma rayCoeff_origRay {V₀ V : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S) (v₀ w₀ : V₀) :
    seq.rayCoeff (seq.origRay v₀) w₀ = if v₀ = w₀ then 1 else 0 := by
  induction seq with
  | refl => rfl
  | iso _ e ih => simp only [origRay, rayCoeff_iso, Equiv.symm_apply_apply]; exact ih
  | step _ _ _ _ _ ih => exact ih

/-- Any ray `w : V` supported exclusively on a single original ray `v₀` must equal
`seq.origRay v₀`. -/
lemma eq_origRay_of_unique_support {V₀ V : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S)
    {w : V} {v₀ : V₀} (hsupp : ∀ u₀ : V₀, seq.rayCoeff w u₀ ≠ 0 → u₀ = v₀) :
    w = seq.origRay v₀ := by
  induction seq with
  | refl =>
    exact hsupp w (by simp)
  | iso _ e ih =>
    have h1 := ih (w := e.toEquiv.symm w) (fun u₀ hu ↦ hsupp u₀ hu)
    exact e.toEquiv.symm_apply_eq.mp h1
  | step s u v hne _ ih =>
    rcases w with _ | z
    · have hu : u = s.origRay v₀ := ih (w := u) fun u₀ hu0 ↦ hsupp u₀ (by simp; omega)
      have hv : v = s.origRay v₀ := ih (w := v) fun u₀ hv0 ↦ hsupp u₀ (by simp; omega)
      exact absurd (hu.trans hv.symm) hne
    · exact congrArg some (ih (w := z) fun u₀ hu ↦ hsupp u₀ hu)

private lemma subdivStarSomeUIso_val {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (x : (S.subdiv u v hne hcone).StarVert (some u)) :
    ((S.subdivStarSomeUIso u v hne hcone).toEquiv x).1 =
      match x.1 with | none => v | some z => z := by
  rcases x with ⟨_ | z, hx⟩ <;> rfl

private lemma subdivStarSomeVIso_val {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (x : (S.subdiv u v hne hcone).StarVert (some v)) :
    ((S.subdivStarSomeVIso u v hne hcone).toEquiv x).1 =
      match x.1 with | none => u | some z => z := by
  rcases x with ⟨_ | z, hx⟩ <;> rfl

private lemma subdivStarSomeSubdivIso_none {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (huvw : ({u, v, w} : Finset V) ∈ S.cones)
    (x : (S.subdiv u v hne hcone).StarVert (some w)) (hxn : x.1 = none) :
    (S.subdivStarSomeSubdivIso u v hne hcone w hwu hwv huvw).toEquiv x = none := by
  rcases x with ⟨_ | z, hx⟩
  · rfl
  · cases hxn

private lemma subdivStarSomeSubdivIso_some {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (huvw : ({u, v, w} : Finset V) ∈ S.cones)
    (x : (S.subdiv u v hne hcone).StarVert (some w)) (z : V) (hxz : x.1 = some z) :
    ∃ y : S.StarVert w, y.1 = z ∧
      (S.subdivStarSomeSubdivIso u v hne hcone w hwu hwv huvw).toEquiv x = some y := by
  rcases x with ⟨_ | z', hx⟩
  · cases hxz
  · cases hxz
    exact ⟨_, rfl, rfl⟩

private lemma subdivStarSomeOtherIso_val {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (huvw : ({u, v, w} : Finset V) ∉ S.cones)
    (x : (S.subdiv u v hne hcone).StarVert (some w)) (z : V) (hxz : x.1 = some z) :
    ((S.subdivStarSomeOtherIso u v hne hcone w hwu hwv huvw).toEquiv x).1 = z := by
  rcases x with ⟨_ | z', hx⟩
  · cases hxz
  · cases hxz; rfl

private lemma subdivStarSomeOther_ne_none {V : Type} [Fintype V] [DecidableEq V]
    (S : SimplicialFan V) (u v : V) (hne : u ≠ v) (hcone : ({u, v} : Finset V) ∈ S.cones)
    (w : V) (huvw : ({u, v, w} : Finset V) ∉ S.cones)
    (x : (S.subdiv u v hne hcone).StarVert (some w)) : x.1 ≠ none := by
  intro hxn
  have h2 := x.2.2
  rw [hxn, mem_subdiv_cones_of_mem_none _ _ _ _ _ (by simp)] at h2
  have h1 : oldPart ({some w, none} : Finset (Option V)) = {w} := by ext z; simp
  rw [h1] at h2
  exact huvw h2.2

/-- Induced subdivision sequence on the star of an original ray `seq.origRay v₀`. -/
def starOrigRay {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {S₀ : SimplicialFan V₀} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
      (seq : SubdivSeq S₀ S) (v₀ : V₀),
      SubdivSeq (S₀.star v₀) (S.star (seq.origRay v₀))
  | _, _, _, _, .refl, _ => SubdivSeq.refl
  | _, _, _, _, @SubdivSeq.iso _ _ _ _ _ _ _ _ _ _ _ _ s e, v₀ =>
      (s.starOrigRay v₀).iso (e.star (s.origRay v₀))
  | _, _, _, _, @SubdivSeq.step _ _ _ _ _ _ _ S₁ s u v hne hcone, v₀ =>
    let w := s.origRay v₀
    if h1 : w = u then
      ((s.starOrigRay v₀).iso (FanIso.starEq S₁ h1)).iso
        ((S₁.subdivStarSomeUIso u v hne hcone).symm.trans
          (FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h1.symm)))
    else if h2 : w = v then
      ((s.starOrigRay v₀).iso (FanIso.starEq S₁ h2)).iso
        ((S₁.subdivStarSomeVIso u v hne hcone).symm.trans
          (FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h2.symm)))
    else if h3 : ({u, v, w} : Finset _) ∈ S₁.cones then
      ((s.starOrigRay v₀).step
        ⟨u, Ne.symm h1, S₁.down_closed h3 (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
        ⟨v, Ne.symm h2, S₁.down_closed h3 (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
        (fun h ↦ hne (congrArg Subtype.val h))
        (by
          rw [mem_star_cones_iff, S₁.insert_starLift_pair w]
          dsimp only
          rw [Finset.pair_comm w v]
          exact h3)).iso
        (S₁.subdivStarSomeSubdivIso u v hne hcone w h1 h2 h3).symm
    else
      (s.starOrigRay v₀).iso (S₁.subdivStarSomeOtherIso u v hne hcone w h1 h2 h3).symm

private lemma starOrigRay_step_rayCoeff {V₀ V₁ : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {S₀ : SimplicialFan V₀} {S₁ : SimplicialFan V₁}
    (s : SubdivSeq S₀ S₁) (u v : V₁) (hne : u ≠ v) (hcone : ({u, v} : Finset V₁) ∈ S₁.cones)
    (v₀ : V₀) (x : (S₁.subdiv u v hne hcone).StarVert (some (s.origRay v₀)))
    (w₀ : S₀.StarVert v₀)
    (ih : ∀ y : S₁.StarVert (s.origRay v₀),
      (s.starOrigRay v₀).rayCoeff y w₀ = s.rayCoeff y.1 w₀.1) :
    ((s.step u v hne hcone).starOrigRay v₀).rayCoeff x w₀ =
      (s.step u v hne hcone).rayCoeff x.1 w₀.1 := by
  let seq' : SubdivSeq (S₀.star v₀) ((S₁.subdiv u v hne hcone).star (some (s.origRay v₀))) :=
    (s.step u v hne hcone).starOrigRay v₀
  change seq'.rayCoeff x w₀ = (s.step u v hne hcone).rayCoeff x.1 w₀.1
  by_cases h1 : s.origRay v₀ = u
  · have hseq : seq' =
        ((s.starOrigRay v₀).iso (FanIso.starEq S₁ h1)).iso
          ((S₁.subdivStarSomeUIso u v hne hcone).symm.trans
            (FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h1.symm))) := by
      dsimp only [seq', starOrigRay]; exact dite_eq_left h1
    rw [hseq]
    simp only [rayCoeff_iso, FanIso.trans_toEquiv, Equiv.symm_trans_apply,
      FanIso.symm_toEquiv, Equiv.symm_symm]
    rw [ih]
    have hval1 := FanIso.starEq_symm_toEquiv_val S₁ h1
      ((S₁.subdivStarSomeUIso u v hne hcone).toEquiv
        ((FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h1.symm)).toEquiv.symm x))
    have hval2 := subdivStarSomeUIso_val S₁ u v hne hcone
      ((FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h1.symm)).toEquiv.symm x)
    have hval3 := FanIso.starEq_symm_toEquiv_val (S₁.subdiv u v hne hcone)
      (congrArg some h1.symm) x
    rw [hval1, hval2, hval3]
    rcases x with ⟨_ | z, hx⟩
    · simp only [rayCoeff_step_none]
      have hu0 : s.rayCoeff u w₀.1 = 0 := by
        rw [← h1, s.rayCoeff_origRay, ite_eq_right_iff]
        intro h; exact absurd h.symm w₀.2.1
      omega
    · rfl
  · by_cases h2 : s.origRay v₀ = v
    · have hseq : seq' =
          ((s.starOrigRay v₀).iso (FanIso.starEq S₁ h2)).iso
            ((S₁.subdivStarSomeVIso u v hne hcone).symm.trans
              (FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h2.symm))) := by
        dsimp only [seq', starOrigRay]; rw [dite_eq_right h1, dite_eq_left h2]
        rfl
      rw [hseq]
      simp only [rayCoeff_iso, FanIso.trans_toEquiv, Equiv.symm_trans_apply,
        FanIso.symm_toEquiv, Equiv.symm_symm]
      rw [ih]
      have hval1 := FanIso.starEq_symm_toEquiv_val S₁ h2
        ((S₁.subdivStarSomeVIso u v hne hcone).toEquiv
          ((FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h2.symm)).toEquiv.symm x))
      have hval2 := subdivStarSomeVIso_val S₁ u v hne hcone
        ((FanIso.starEq (S₁.subdiv u v hne hcone) (congrArg some h2.symm)).toEquiv.symm x)
      have hval3 := FanIso.starEq_symm_toEquiv_val (S₁.subdiv u v hne hcone)
        (congrArg some h2.symm) x
      rw [hval1, hval2, hval3]
      rcases x with ⟨_ | z, hx⟩
      · simp only [rayCoeff_step_none]
        have hv0 : s.rayCoeff v w₀.1 = 0 := by
          rw [← h2, s.rayCoeff_origRay, ite_eq_right_iff]
          intro h; exact absurd h.symm w₀.2.1
        omega
      · rfl
    · by_cases h3 : ({u, v, s.origRay v₀} : Finset _) ∈ S₁.cones
      · let u' : S₁.StarVert (s.origRay v₀) :=
          ⟨u, Ne.symm h1, S₁.down_closed h3 (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
        let v' : S₁.StarVert (s.origRay v₀) :=
          ⟨v, Ne.symm h2, S₁.down_closed h3 (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
        have hne' : u' ≠ v' := fun h ↦ hne (congrArg Subtype.val h)
        have hcone' : ({u', v'} : Finset _) ∈ (S₁.star (s.origRay v₀)).cones := by
          rw [mem_star_cones_iff, S₁.insert_starLift_pair (s.origRay v₀)]
          dsimp only [u', v']
          rw [Finset.pair_comm (s.origRay v₀) v]
          exact h3
        have hseq : seq' =
            ((s.starOrigRay v₀).step u' v' hne' hcone').iso
              (S₁.subdivStarSomeSubdivIso u v hne hcone (s.origRay v₀) h1 h2 h3).symm := by
          dsimp only [seq', starOrigRay]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
          rfl
        rw [hseq]
        simp only [rayCoeff_iso, FanIso.symm_toEquiv, Equiv.symm_symm]
        rcases hx : x.1 with _ | z
        · rw [subdivStarSomeSubdivIso_none S₁ u v hne hcone (s.origRay v₀) h1 h2 h3 x hx]
          simp only [rayCoeff_step_none]
          rw [ih, ih]
        · obtain ⟨y, hyz, hyEq⟩ :=
            subdivStarSomeSubdivIso_some S₁ u v hne hcone (s.origRay v₀) h1 h2 h3 x z hx
          rw [hyEq, rayCoeff_step_some, ih, hyz]
          rfl
      · have hseq : seq' =
            (s.starOrigRay v₀).iso
              (S₁.subdivStarSomeOtherIso u v hne hcone (s.origRay v₀) h1 h2 h3).symm := by
          dsimp only [seq', starOrigRay]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
          rfl
        rw [hseq]
        simp only [rayCoeff_iso, FanIso.symm_toEquiv, Equiv.symm_symm]
        rcases hx : x.1 with _ | z
        · exact absurd hx (subdivStarSomeOther_ne_none S₁ u v hne hcone (s.origRay v₀) h3 x)
        · rw [ih, subdivStarSomeOtherIso_val S₁ u v hne hcone (s.origRay v₀) h1 h2 h3 x z hx]
          rfl

/-- Ray-weight compatibility between `seq.starOrigRay v₀` and `seq`. -/
lemma starOrigRay_rayCoeff {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {S₀ : SimplicialFan V₀} :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {S : SimplicialFan V}
      (seq : SubdivSeq S₀ S) (v₀ : V₀)
      (x : S.StarVert (seq.origRay v₀)) (w₀ : S₀.StarVert v₀),
      (seq.starOrigRay v₀).rayCoeff x w₀ = seq.rayCoeff x.1 w₀.1
  | _, _, _, _, .refl, v₀, x, w₀ => by
    let x' : S₀.StarVert v₀ := x
    change (SubdivSeq.refl (S₀ := S₀.star v₀)).rayCoeff x' w₀ =
      (SubdivSeq.refl (S₀ := S₀)).rayCoeff x'.1 w₀.1
    simp only [rayCoeff_refl]
    by_cases h : x' = w₀
    · subst h; simp
    · have h1 : x'.1 ≠ w₀.1 := fun h1 ↦ h (Subtype.ext h1)
      simp [h, h1]
  | _, _, _, _, @SubdivSeq.iso _ _ _ _ _ _ _ _ _ _ _ S₂ s e, v₀, x, w₀ => by
    let x' : S₂.StarVert (e.toEquiv (s.origRay v₀)) := x
    change ((s.starOrigRay v₀).iso (e.star (s.origRay v₀))).rayCoeff x' w₀ =
      (s.iso e).rayCoeff x'.1 w₀.1
    simp only [rayCoeff_iso]
    have hv : ((e.star (s.origRay v₀)).toEquiv.symm x').1 = e.toEquiv.symm x'.1 := rfl
    rw [starOrigRay_rayCoeff s v₀ _ w₀, hv]
  | _, _, _, _, @SubdivSeq.step _ _ _ _ _ _ _ S₁ s u v hne hcone, v₀, x, w₀ =>
    starOrigRay_step_rayCoeff s u v hne hcone v₀ x w₀ (fun y ↦ starOrigRay_rayCoeff s v₀ y w₀)

/-- Rays in `S.star (seq.origRay v₀)` have zero `rayCoeff` on every base ray `u₀` not adjacent to
`v₀` in `S₀`. -/
lemma rayCoeff_starOrigRay_eq_zero_of_not_adj {V₀ V : Type}
    [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    {S₀ : SimplicialFan V₀} {S : SimplicialFan V} (seq : SubdivSeq S₀ S) (v₀ : V₀)
    (x : S.StarVert (seq.origRay v₀)) {u₀ : V₀} (hn : ({v₀, u₀} : Finset V₀) ∉ S₀.cones) :
    seq.rayCoeff x.1 u₀ = 0 := by
  by_contra hne
  obtain ⟨σ₀, hσ₀, hsupp⟩ := seq.exists_cone_support x.2.2
  have hv₀_mem : v₀ ∈ σ₀ :=
    hsupp (seq.origRay v₀) (Finset.mem_insert_self _ _) v₀ (by rw [seq.rayCoeff_origRay]; simp)
  have hu₀_mem : u₀ ∈ σ₀ :=
    hsupp x.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) u₀ hne
  refine hn (S₀.down_closed hσ₀ fun z hz ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

end SubdivSeq

/-! ### 3. Induced Codimension-`1` Subfan Cap-Product Invariance -/

/-- An induced codimension-`1` subfan embedding `T ↪ S`. -/
structure SubfanEmbedding {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    (T : SimplicialFan V_T) (S : SimplicialFan V_S) where
  /-- Injection of rays `V_T ↪ V_S`. -/
  emb : V_T ↪ V_S
  /-- Codimension-`1` relation `T.dim + 1 = S.dim`. -/
  dim_add_one : T.dim + 1 = S.dim
  /-- Induced subcomplex condition on cones. -/
  cones_iff : ∀ τ : Finset V_T, τ ∈ T.cones ↔ τ.map emb ∈ S.cones
  /-- Restriction of linear forms from `S` to `T`. -/
  linForms_comp : ∀ f : V_S → ℝ, f ∈ S.linForms → (f ∘ emb) ∈ T.linForms

namespace SubfanEmbedding

/-- Canonical restriction homomorphism `S.ChowRing →ₐ[ℝ] T.ChowRing` sending rays in `range emb`
to the corresponding rays of `T` and all other rays to `0`. -/
noncomputable def restr {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    (sub : SubfanEmbedding T S) : S.ChowRing →ₐ[ℝ] T.ChowRing := by
  let g : V_S → T.ChowRing := fun w ↦
    if h : ∃ u : V_T, sub.emb u = w then T.rayClass h.choose else 0
  have hg_emb : ∀ u : V_T, g (sub.emb u) = T.rayClass u := fun u ↦ by
    have h : ∃ u' : V_T, sub.emb u' = sub.emb u := ⟨u, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact congrArg T.rayClass (sub.emb.injective h.choose_spec)
  have hg_not : ∀ w : V_S, (∀ u : V_T, sub.emb u ≠ w) → g w = 0 := fun w hw ↦ by
    have h : ¬∃ u : V_T, sub.emb u = w := fun ⟨u, hu⟩ ↦ hw u hu
    simp only [g, h, ↓reduceDIte]
  refine S.liftChowHom g ?_ ?_
  · intro σ hσ
    by_cases hall : ∀ w ∈ σ, ∃ u : V_T, sub.emb u = w
    · let τ : Finset V_T := Finset.univ.filter fun u ↦ sub.emb u ∈ σ
      have hmap : τ.map sub.emb = σ := by
        ext w
        simp only [Finset.mem_map, τ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hw; obtain ⟨u, hu⟩ := hall w hw; exact ⟨u, hu.symm ▸ hw, hu⟩
      have hτ : τ ∉ T.cones := fun h ↦ hσ (hmap ▸ (sub.cones_iff τ).mp h)
      have hprod : ∏ w ∈ σ, g w = T.coneMonomial τ := by
        rw [← hmap, Finset.prod_map, coneMonomial_def]
        exact Finset.prod_congr rfl fun u _ ↦ hg_emb u
      rw [hprod]
      exact T.coneMonomial_eq_zero_of_notMem hτ
    · push Not at hall
      obtain ⟨w, hwσ, hw_not⟩ := hall
      exact Finset.prod_eq_zero hwσ (hg_not w hw_not)
  · intro f hf
    have hsum : (∑ w : V_S, f w • g w) = ∑ u : V_T, (f ∘ sub.emb) u • T.rayClass u := by
      have hsub : (∑ w : V_S, f w • g w) =
          ∑ w ∈ Finset.univ.map sub.emb, f w • g w := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
        have hw_not : ∀ u : V_T, sub.emb u ≠ w := fun u hu ↦
          hw (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, hu⟩)
        rw [hg_not w hw_not, smul_zero]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hg_emb u]; rfl
    rw [hsum]
    exact T.sum_smul_rayClass_eq_zero (sub.linForms_comp f hf)

lemma restr_rayClass_emb {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    (sub : SubfanEmbedding T S) (u : V_T) :
    sub.restr (S.rayClass (sub.emb u)) = T.rayClass u := by
  unfold restr
  rw [liftChowHom_rayClass]
  have h : ∃ u' : V_T, sub.emb u' = sub.emb u := ⟨u, rfl⟩
  simp only [h, ↓reduceDIte]
  exact congrArg T.rayClass (sub.emb.injective h.choose_spec)

lemma restr_rayClass_of_not_mem {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    (sub : SubfanEmbedding T S) {w : V_S} (hw : ∀ u : V_T, sub.emb u ≠ w) :
    sub.restr (S.rayClass w) = 0 := by
  unfold restr
  rw [liftChowHom_rayClass]
  have h : ¬∃ u : V_T, sub.emb u = w := fun ⟨u, hu⟩ ↦ hw u hu
  simp only [h, ↓reduceDIte]

lemma restr_mem_piece {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    (sub : SubfanEmbedding T S) {k : ℕ} {x : S.ChowRing} (hx : x ∈ S.piece k) :
    sub.restr x ∈ T.piece k := by
  have hspan := S.piece_eq_span_coneMonomial k
  rw [hspan] at hx
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact (T.piece k).add_mem ih₁ ih₂)
    (fun r _ _ ih ↦ by rw [map_smul]; exact (T.piece k).smul_mem r ih) hx
  obtain ⟨σ, _, hcard, rfl⟩ := hz
  rw [coneMonomial_def, map_prod]
  by_cases hall : ∀ w ∈ σ, ∃ u : V_T, sub.emb u = w
  · let τ : Finset V_T := Finset.univ.filter fun u ↦ sub.emb u ∈ σ
    have hmap : τ.map sub.emb = σ := by
      ext w
      simp only [Finset.mem_map, τ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hw; obtain ⟨u, hu⟩ := hall w hw; exact ⟨u, hu.symm ▸ hw, hu⟩
    have hprod : ∏ w ∈ σ, sub.restr (S.rayClass w) = T.coneMonomial τ := by
      rw [← hmap, Finset.prod_map, coneMonomial_def]
      exact Finset.prod_congr rfl fun u _ ↦ sub.restr_rayClass_emb u
    rw [hprod]
    have hτ_card : τ.card = k := by rw [← Finset.card_map sub.emb, hmap, hcard]
    exact hτ_card ▸ T.coneMonomial_mem_piece τ
  · push Not at hall
    obtain ⟨w, hwσ, hw_not⟩ := hall
    rw [Finset.prod_eq_zero hwσ (sub.restr_rayClass_of_not_mem hw_not)]
    exact (T.piece k).zero_mem

/-- Transport a `SubfanEmbedding T S` along a `FanIso S S₂`. -/
def compIso {V_T V_S V_S₂ : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S] [Fintype V_S₂] [DecidableEq V_S₂]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S} {S₂ : SimplicialFan V_S₂}
    (sub : SubfanEmbedding T S) (e : FanIso S S₂) : SubfanEmbedding T S₂ where
  emb := sub.emb.trans e.toEquiv.toEmbedding
  dim_add_one := sub.dim_add_one.trans e.dim_eq
  cones_iff τ := by
    rw [sub.cones_iff, e.cones_iff, Finset.map_map]
  linForms_comp f hf := by
    have h1 := (e.linForms_iff f).mp hf
    exact sub.linForms_comp (f ∘ e.toEquiv) h1

lemma compIso_restr {V_T V_S V_S₂ : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S] [Fintype V_S₂] [DecidableEq V_S₂]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S} {S₂ : SimplicialFan V_S₂}
    (sub : SubfanEmbedding T S) (e : FanIso S S₂) (x : S.ChowRing) :
    (sub.compIso e).restr (e.chowEquiv x) = sub.restr x := by
  have hhom : (sub.compIso e).restr.comp e.chowEquiv.toAlgHom = sub.restr := by
    refine S.chowRing_algHom_ext fun w ↦ ?_
    change (sub.compIso e).restr (e.chowEquiv (S.rayClass w)) = sub.restr (S.rayClass w)
    rw [e.chowEquiv_rayClass]
    by_cases h : ∃ u : V_T, sub.emb u = w
    · obtain ⟨u, rfl⟩ := h
      rw [sub.restr_rayClass_emb]
      exact (sub.compIso e).restr_rayClass_emb u
    · have hw : ∀ u : V_T, sub.emb u ≠ w := fun u hu ↦ h ⟨u, hu⟩
      rw [sub.restr_rayClass_of_not_mem hw]
      exact (sub.compIso e).restr_rayClass_of_not_mem fun u hu ↦
        hw u (e.toEquiv.injective hu)
  exact AlgHom.congr_fun hhom x

/-- Induced `SubfanEmbedding` when subdividing a 2-cone `{emb a, emb b}` inside `T`. -/
def subdivBoth {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    (sub : SubfanEmbedding T S) (a b : V_T) (hab_ne : a ≠ b)
    (hab_cone : ({a, b} : Finset V_T) ∈ T.cones) :
    SubfanEmbedding (T.subdiv a b hab_ne hab_cone)
      (S.subdiv (sub.emb a) (sub.emb b) (fun h ↦ hab_ne (sub.emb.injective h))
        (by
          simpa [Finset.map_insert, Finset.map_singleton] using
            (sub.cones_iff {a, b}).mp hab_cone)) where
  emb := ⟨Option.map sub.emb, Option.map_injective sub.emb.injective⟩
  dim_add_one := sub.dim_add_one
  cones_iff τ := by
    have hmap_old : oldPart (τ.map ⟨Option.map sub.emb, Option.map_injective sub.emb.injective⟩) =
        (oldPart τ).map sub.emb := by
      ext w
      simp only [mem_oldPart, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_ | u, hu, hEq⟩
        · cases hEq
        · exact ⟨u, hu, Option.some.inj hEq⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨some u, hu, rfl⟩
    have hn_iff : none ∈ τ.map ⟨Option.map sub.emb, Option.map_injective sub.emb.injective⟩ ↔
        none ∈ τ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_ | u, hu, hEq⟩
        · exact hu
        · cases hEq
      · intro h; exact ⟨none, h, rfl⟩
    rw [mem_subdiv_cones_iff, mem_subdiv_cones_iff, hmap_old]
    have hmem_a : sub.emb a ∈ (oldPart τ).map sub.emb ↔ a ∈ oldPart τ := Finset.mem_map' sub.emb
    have hmem_b : sub.emb b ∈ (oldPart τ).map sub.emb ↔ b ∈ oldPart τ := Finset.mem_map' sub.emb
    rw [hmem_a, hmem_b]
    refine and_congr Iff.rfl ?_
    by_cases hn : none ∈ τ
    · have hn' : none ∈ τ.map ⟨Option.map sub.emb, Option.map_injective sub.emb.injective⟩ :=
        hn_iff.mpr hn
      simp only [hn, hn', ↓reduceIte]
      rw [sub.cones_iff, Finset.map_insert, Finset.map_insert]
    · have hn' : none ∉ τ.map ⟨Option.map sub.emb, Option.map_injective sub.emb.injective⟩ :=
        fun h ↦ hn (hn_iff.mp h)
      simp only [hn, hn', ↓reduceIte]
      exact sub.cones_iff (oldPart τ)
  linForms_comp f hf := by
    rw [mem_subdiv_linForms_iff] at hf ⊢
    exact ⟨hf.1, sub.linForms_comp (f ∘ some) hf.2⟩

/-- Induced `SubfanEmbedding` when subdividing a 2-cone `{u, v}` not contained in `range emb`. -/
def subdivOther {V_T V_S : Type} [Fintype V_T] [DecidableEq V_T]
    [Fintype V_S] [DecidableEq V_S]
    {T : SimplicialFan V_T} {S : SimplicialFan V_S}
    (sub : SubfanEmbedding T S) (u v : V_S) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V_S) ∈ S.cones)
    (hnot : ¬((∃ a : V_T, sub.emb a = u) ∧ (∃ b : V_T, sub.emb b = v))) :
    SubfanEmbedding T (S.subdiv u v huv_ne huv_cone) where
  emb := sub.emb.trans someEmb
  dim_add_one := sub.dim_add_one
  cones_iff τ := by
    have hn : none ∉ τ.map (sub.emb.trans someEmb) := by
      simp only [Finset.mem_map, Function.Embedding.trans_apply, someEmb_apply,
        not_exists, not_and]
      intro _ _ h; cases h
    rw [mem_subdiv_cones_of_notMem_none _ u v huv_ne huv_cone hn]
    have hold : oldPart (τ.map (sub.emb.trans someEmb)) = τ.map sub.emb := by
      ext w
      simp only [mem_oldPart, Finset.mem_map, Function.Embedding.trans_apply, someEmb_apply,
        Option.some.injEq]
    rw [hold, ← sub.cones_iff]
    refine ⟨fun h ↦ ⟨fun ⟨hu, hv⟩ ↦ hnot ⟨?_, ?_⟩, h⟩, fun h ↦ h.2⟩
    · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hu; exact ⟨a, ha⟩
    · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hv; exact ⟨b, hb⟩
  linForms_comp f hf := by
    rw [mem_subdiv_linForms_iff] at hf
    exact sub.linForms_comp (f ∘ some) hf.2

/-- **Subfan Cap-Product Invariance**: if `deg_S(D * x) = deg_T(restr x)` holds for a
codimension-`1` induced subfan `T ↪ S`, then the same cap-product identity persists after any
`SubdivSeq S S'`, with ray-weight compatibility. -/
theorem subdivCap {V_T V_S V' : Type}
    [Fintype V_T] [DecidableEq V_T] [Fintype V_S] [DecidableEq V_S]
    [Fintype V'] [DecidableEq V']
    {T : SimplicialFan V_T} {S : SimplicialFan V_S} {S' : SimplicialFan V'}
    (hT : T.IsBalanced) (hS : S.IsBalanced)
    (sub : SubfanEmbedding T S) (D : S.piece 1)
    (hcap : ∀ x : S.piece (S.dim - 1),
      S.balancedDeg hS ⟨D.1 * x.1, by
        have h1 := SetLike.GradedMul.mul_mem D.2 x.2
        have hpos : 1 ≤ S.dim := by have := sub.dim_add_one; omega
        rwa [Nat.add_sub_of_le hpos] at h1⟩ =
      T.balancedDeg hT ⟨sub.restr x.1,
        Eq.mp (congrArg (fun n ↦ sub.restr x.1 ∈ T.piece n)
          (by have := sub.dim_add_one; omega)) (sub.restr_mem_piece x.2)⟩)
    (seq : SubdivSeq S S') :
    ∃ (V_T' : Type) (_ : Fintype V_T') (_ : DecidableEq V_T')
      (T' : SimplicialFan V_T') (seqT : SubdivSeq T T') (sub' : SubfanEmbedding T' S'),
      (∀ (u : V_T') (v₀ : V_T), seqT.rayCoeff u v₀ = seq.rayCoeff (sub'.emb u) (sub.emb v₀)) ∧
      (∀ (u : V_T') (w₀ : V_S), (∀ v₀ : V_T, sub.emb v₀ ≠ w₀) →
        seq.rayCoeff (sub'.emb u) w₀ = 0) ∧
      (∀ x : S'.piece (S'.dim - 1),
        S'.balancedDeg (seq.isBalanced hS) ⟨(seq.pullOne D).1 * x.1, by
          have h1 := SetLike.GradedMul.mul_mem (seq.pullOne D).2 x.2
          have hpos : 1 ≤ S'.dim := by
            have := sub.dim_add_one; rw [seq.dim_eq]; omega
          rwa [Nat.add_sub_of_le hpos] at h1⟩ =
        T'.balancedDeg (seqT.isBalanced hT) ⟨sub'.restr x.1,
          Eq.mp (congrArg (fun n ↦ sub'.restr x.1 ∈ T'.piece n)
            (by have := sub'.dim_add_one; omega)) (sub'.restr_mem_piece x.2)⟩) := by
  induction seq with
  | refl =>
    refine ⟨V_T, ‹_›, ‹_›, T, SubdivSeq.refl, sub, ?_, ?_, ?_⟩
    · intro u v₀
      simp only [SubdivSeq.rayCoeff_refl, sub.emb.injective.eq_iff]
    · intro u w₀ hw
      simp only [SubdivSeq.rayCoeff_refl, ite_eq_right_iff]
      intro h; exact absurd h (hw u)
    · intro x
      exact (congrArg (S.balancedDeg hS) (Subtype.ext rfl)).trans (hcap x)
  | @iso V₁ V₂ _ _ _ _ S₁ S₂ s e ih =>
    obtain ⟨V_T', _, _, T', seqT, sub', hrc1, hrc2, hcap'⟩ := ih
    refine ⟨V_T', ‹_›, ‹_›, T', seqT, sub'.compIso e, ?_, ?_, ?_⟩
    · intro u v₀
      simp only [SubdivSeq.rayCoeff_iso, compIso, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact hrc1 u v₀
    · intro u w₀ hw
      simp only [SubdivSeq.rayCoeff_iso, compIso, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact hrc2 u w₀ hw
    · intro x
      let y : S₁.piece (S₁.dim - 1) :=
        ⟨e.chowEquiv.symm x.1,
          Eq.mp (congrArg (fun n ↦ e.chowEquiv.symm x.1 ∈ S₁.piece n)
            (by rw [e.dim_eq])) (e.symm.chowEquiv_mem_piece x.2)⟩
      have hx_eq : x.1 = e.chowEquiv y.1 := (e.chowEquiv.apply_symm_apply x.1).symm
      have hLHS := balancedDeg_fanIso e (s.isBalanced hS) ((s.iso e).isBalanced hS)
        ⟨(s.pullOne D).1 * y.1, by
          have h1 := SetLike.GradedMul.mul_mem (s.pullOne D).2 y.2
          have hpos : 1 ≤ S₁.dim := by have := sub'.dim_add_one; omega
          rwa [Nat.add_sub_of_le hpos] at h1⟩
      have hsub1 : (⟨((s.iso e).pullOne D).1 * x.1, by
          have h1 := SetLike.GradedMul.mul_mem ((s.iso e).pullOne D).2 x.2
          have hpos : 1 ≤ S₂.dim := by
            have := sub.dim_add_one; rw [(s.iso e).dim_eq]; omega
          rwa [Nat.add_sub_of_le hpos] at h1⟩ : S₂.piece S₂.dim) =
          ⟨e.chowEquiv ((s.pullOne D).1 * y.1),
            Eq.mp (congrArg (fun n ↦ e.chowEquiv ((s.pullOne D).1 * y.1) ∈ S₂.piece n) e.dim_eq)
              (e.chowEquiv_mem_piece (by
                have h1 := SetLike.GradedMul.mul_mem (s.pullOne D).2 y.2
                have hpos : 1 ≤ S₁.dim := by have := sub'.dim_add_one; omega
                rwa [Nat.add_sub_of_le hpos] at h1))⟩ := by
        apply Subtype.ext
        change ((s.iso e).pullOne D).1 * x.1 = e.chowEquiv ((s.pullOne D).1 * y.1)
        rw [map_mul, hx_eq]; rfl
      rw [hsub1, hLHS, hcap' y]
      congr 1; apply Subtype.ext
      change sub'.restr y.1 = (sub'.compIso e).restr x.1
      rw [hx_eq, compIso_restr]
  | @step V₁ _ _ S₁ s u v huv_ne huv_cone ih =>
    obtain ⟨V_T₁, _, _, T₁, seqT₁, sub₁, hrc1, hrc2, hcap₁⟩ := ih
    let S₂ := S₁.subdiv u v huv_ne huv_cone
    have hS₂dim : S₂.dim = S₁.dim := subdiv_dim S₁ u v huv_ne huv_cone
    have hS₁_pos : 2 ≤ S₁.dim := S₁.subdiv_two_le_dim u v huv_ne huv_cone
    by_cases hboth : (∃ a : V_T₁, sub₁.emb a = u) ∧ (∃ b : V_T₁, sub₁.emb b = v)
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hboth
      have hab_ne : a ≠ b := fun h ↦ huv_ne (congrArg sub₁.emb h)
      have hab_cone : ({a, b} : Finset V_T₁) ∈ T₁.cones := by
        rw [sub₁.cones_iff]
        simpa [Finset.map_insert, Finset.map_singleton] using huv_cone
      let T₂ := T₁.subdiv a b hab_ne hab_cone
      have hT₂dim : T₂.dim = T₁.dim := subdiv_dim T₁ a b hab_ne hab_cone
      let sub₂ : SubfanEmbedding T₂ S₂ := sub₁.subdivBoth a b hab_ne hab_cone
      have hcomm : ∀ y : S₁.ChowRing,
          sub₂.restr (S₁.subdivPull (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone y) =
            T₁.subdivPull a b hab_ne hab_cone (sub₁.restr y) := by
        have hhom : sub₂.restr.comp (S₁.subdivPull (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone) =
            (T₁.subdivPull a b hab_ne hab_cone).comp sub₁.restr := by
          refine S₁.chowRing_algHom_ext fun w ↦ ?_
          simp only [AlgHom.comp_apply]
          by_cases hwa : w = sub₁.emb a
          · subst hwa
            rw [S₁.subdivPull_rayClass_u, map_add, sub₁.restr_rayClass_emb,
              T₁.subdivPull_rayClass_u]
            exact congrArg₂ (· + ·) (sub₂.restr_rayClass_emb (some a))
              (sub₂.restr_rayClass_emb none)
          · by_cases hwb : w = sub₁.emb b
            · subst hwb
              rw [S₁.subdivPull_rayClass_v, map_add, sub₁.restr_rayClass_emb,
                T₁.subdivPull_rayClass_v]
              exact congrArg₂ (· + ·) (sub₂.restr_rayClass_emb (some b))
                (sub₂.restr_rayClass_emb none)
            · rw [S₁.subdivPull_rayClass_of_ne _ _ huv_ne huv_cone hwa hwb]
              by_cases hw_mem : ∃ z : V_T₁, sub₁.emb z = w
              · obtain ⟨z, rfl⟩ := hw_mem
                have hza : z ≠ a := fun h ↦ hwa (congrArg sub₁.emb h)
                have hzb : z ≠ b := fun h ↦ hwb (congrArg sub₁.emb h)
                rw [sub₁.restr_rayClass_emb,
                  T₁.subdivPull_rayClass_of_ne _ _ hab_ne hab_cone hza hzb]
                exact sub₂.restr_rayClass_emb (some z)
              · have hwn : ∀ z : V_T₁, sub₁.emb z ≠ w := fun z hz ↦ hw_mem ⟨z, hz⟩
                rw [sub₁.restr_rayClass_of_not_mem hwn, map_zero]
                exact sub₂.restr_rayClass_of_not_mem fun o ho ↦ by
                  rcases o with _ | z
                  · cases ho
                  · exact hwn z (Option.some.inj ho)
        exact AlgHom.congr_fun hhom
      refine ⟨Option V_T₁, inferInstance, inferInstance, T₂, seqT₁.step a b hab_ne hab_cone,
        sub₂, ?_, ?_, ?_⟩
      · intro o v₀
        rcases o with _ | z
        · simp only [SubdivSeq.rayCoeff_step_none, sub₂, subdivBoth, Function.Embedding.coeFn_mk,
            Option.map_none]
          exact congrArg₂ (· + ·) (hrc1 a v₀) (hrc1 b v₀)
        · simp only [SubdivSeq.rayCoeff_step_some, sub₂, subdivBoth, Function.Embedding.coeFn_mk,
            Option.map_some]
          exact hrc1 z v₀
      · intro o w₀ hw
        rcases o with _ | z
        · simp only [sub₂, subdivBoth, Function.Embedding.coeFn_mk, Option.map_none,
            SubdivSeq.rayCoeff_step_none, hrc2 a w₀ hw, hrc2 b w₀ hw, add_zero]
        · simp only [sub₂, subdivBoth, Function.Embedding.coeFn_mk, Option.map_some,
            SubdivSeq.rayCoeff_step_some, hrc2 z w₀ hw]
      · intro x
        have hx_deg : S₂.dim - 1 = (S₁.dim - 2) + 1 := by omega
        obtain ⟨y₀, hy₀, b₀, hb₀, hdecomp⟩ :=
          S₁.subdiv_piece_decomp (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone
            (Eq.mp (congrArg (fun n ↦ x.1 ∈ S₂.piece n) hx_deg) x.2)
        have hy₀' : y₀ ∈ S₁.piece (S₁.dim - 1) := by
          rwa [show S₁.dim - 2 + 1 = S₁.dim - 1 by omega] at hy₀
        have hzero_L : S₁.subdivPull (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone (s.pullOne D).1 *
            S₁.subdivPush (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone b₀ = 0 :=
          S₁.subdivPull_mul_subdivPush_eq_zero (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone
            (s.pullOne D).2 hb₀ (by omega)
        have hzero_R : sub₂.restr (S₁.subdivPush (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone b₀) =
            0 := by
          have hBspan :=
            (S₁.subdivBase (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone).piece_eq_span_coneMonomial
              (S₁.dim - 2)
          rw [hBspan] at hb₀
          refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
            (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂, add_zero])
            (fun r _ _ ih ↦ by rw [map_smul, map_smul, ih, smul_zero]) hb₀
          obtain ⟨σ, _, hcard, rfl⟩ := hz
          rw [S₁.subdivPush_coneMonomial, coneMonomial_def, map_prod]
          let Sσ := insert none
            (σ.map ((S₁.subdivBaseVertEmb _ _ huv_ne huv_cone).trans someEmb))
          by_cases hall : ∀ w ∈ Sσ, ∃ o : Option V_T₁, sub₂.emb o = w
          · let τ : Finset (Option V_T₁) := Finset.univ.filter fun o ↦ sub₂.emb o ∈ Sσ
            have hmap : τ.map sub₂.emb = Sσ := by
              ext w
              simp only [Finset.mem_map, τ, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨o, ho, rfl⟩; exact ho
              · intro hw; obtain ⟨o, ho⟩ := hall w hw; exact ⟨o, ho.symm ▸ hw, ho⟩
            have hnone_not : none ∉
                σ.map ((S₁.subdivBaseVertEmb _ _ huv_ne huv_cone).trans someEmb) := by
              simp [someEmb_apply]
            have hτ_card : τ.card = S₁.dim - 1 := by
              rw [← Finset.card_map sub₂.emb, hmap]
              change Finset.card (insert none _) = S₁.dim - 1
              rw [Finset.card_insert_of_notMem hnone_not, Finset.card_map, hcard]
              omega
            have hτ_not : τ ∉ T₂.cones := by
              intro hτ
              have hn_in : none ∈ τ := by
                have hmem : none ∈ Sσ := Finset.mem_insert_self none _
                rw [← hmap, Finset.mem_map] at hmem
                obtain ⟨o, ho, hEq⟩ := hmem
                rcases o with _ | z
                · exact ho
                · cases hEq
              have h3 := ((mem_subdiv_cones_of_mem_none T₁ a b hab_ne hab_cone hn_in).mp hτ).2
              have hcard_old := card_eq_card_oldPart_add_one_of_mem hn_in
              have ha_not : a ∉ oldPart τ := by
                intro ha
                have hdup : sub₁.emb a ∈ oldPart Sσ := by
                  rw [← hmap]; exact mem_oldPart.mpr (Finset.mem_map.mpr ⟨some a,
                    mem_oldPart.mp ha, rfl⟩)
                simp only [Sσ, oldPart_insert_none, mem_oldPart, Finset.mem_map,
                  Function.Embedding.trans_apply, someEmb_apply, Option.some.injEq] at hdup
                obtain ⟨z, _, hz⟩ := hdup
                exact z.2.1 (Subtype.ext hz)
              have hb_not : b ∉ oldPart τ := by
                intro hb
                have hdup : sub₁.emb b ∈ oldPart Sσ := by
                  rw [← hmap]; exact mem_oldPart.mpr (Finset.mem_map.mpr ⟨some b,
                    mem_oldPart.mp hb, rfl⟩)
                simp only [Sσ, oldPart_insert_none, mem_oldPart, Finset.mem_map,
                  Function.Embedding.trans_apply, someEmb_apply, Option.some.injEq] at hdup
                obtain ⟨z, _, hz⟩ := hdup
                exact z.1.2.1 hz
              have hcard_ins : (insert a (insert b (oldPart τ))).card = T₁.dim + 1 := by
                rw [Finset.card_insert_of_notMem (by simp [hab_ne, ha_not]),
                  Finset.card_insert_of_notMem hb_not]
                have := sub₁.dim_add_one; omega
              have hleT := T₁.card_le_dim h3
              omega
            have hprod : ∏ w ∈ Sσ, sub₂.restr (S₂.rayClass w) = T₂.coneMonomial τ := by
              rw [← hmap, Finset.prod_map, coneMonomial_def]
              exact Finset.prod_congr rfl fun o _ ↦ sub₂.restr_rayClass_emb o
            rw [hprod]
            exact T₂.coneMonomial_eq_zero_of_notMem hτ_not
          · push Not at hall
            obtain ⟨w, hwσ, hwnot⟩ := hall
            exact Finset.prod_eq_zero hwσ (sub₂.restr_rayClass_of_not_mem hwnot)
        have hpy₀ : (s.pullOne D).1 * y₀ ∈ S₁.piece S₁.dim := by
          have h1 := SetLike.GradedMul.mul_mem (s.pullOne D).2 hy₀'
          rwa [Nat.add_sub_of_le (by omega)] at h1
        have hLHS_eq : (⟨((s.step (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone).pullOne D).1 * x.1,
            by
              have h1 := SetLike.GradedMul.mul_mem
                ((s.step (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone).pullOne D).2 x.2
              have hpos : 1 ≤ S₂.dim := by omega
              rwa [Nat.add_sub_of_le hpos] at h1⟩ :
              (S₁.subdiv (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone).piece S₁.dim) =
            S₁.subdivPullPiece (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone S₁.dim
              ⟨(s.pullOne D).1 * y₀, hpy₀⟩ := by
          apply Subtype.ext
          change S₁.subdivPull _ _ huv_ne huv_cone (s.pullOne D).1 * x.1 =
            S₁.subdivPull _ _ huv_ne huv_cone ((s.pullOne D).1 * y₀)
          rw [hdecomp, mul_add, hzero_L, add_zero, map_mul]
        have hry₀ : sub₁.restr y₀ ∈ T₁.piece T₁.dim :=
          Eq.mp (congrArg (fun n ↦ sub₁.restr y₀ ∈ T₁.piece n)
            (by have := sub₁.dim_add_one; omega)) (sub₁.restr_mem_piece hy₀')
        have hRHS_eq : (⟨sub₂.restr x.1,
            Eq.mp (congrArg (fun n ↦ sub₂.restr x.1 ∈ T₂.piece n)
              (by
                have h1 := sub₂.dim_add_one
                have h2 := subdiv_dim S₁ (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone
                have h3 := subdiv_dim T₁ a b hab_ne hab_cone
                omega)) (sub₂.restr_mem_piece x.2)⟩ :
              (T₁.subdiv a b hab_ne hab_cone).piece T₁.dim) =
            T₁.subdivPullPiece a b hab_ne hab_cone T₁.dim ⟨sub₁.restr y₀, hry₀⟩ := by
          apply Subtype.ext
          change sub₂.restr x.1 = T₁.subdivPull a b hab_ne hab_cone (sub₁.restr y₀)
          rw [hdecomp, map_add, hzero_R, add_zero, hcomm y₀]
        have hL1 := congrArg ((S₁.subdiv (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone).balancedDeg
          ((s.step (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone).isBalanced hS)) hLHS_eq
        have hR1 := congrArg ((T₁.subdiv a b hab_ne hab_cone).balancedDeg
          ((seqT₁.step a b hab_ne hab_cone).isBalanced hT)) hRHS_eq
        rw [balancedDeg_subdivPull (s.isBalanced hS) (sub₁.emb a) (sub₁.emb b) huv_ne huv_cone]
          at hL1
        rw [balancedDeg_subdivPull (seqT₁.isBalanced hT) a b hab_ne hab_cone] at hR1
        exact (hL1.trans (hcap₁ ⟨y₀, hy₀'⟩)).trans hR1.symm
    · let sub₂ : SubfanEmbedding T₁ S₂ := sub₁.subdivOther u v huv_ne huv_cone hboth
      have hcomm : ∀ y : S₁.ChowRing,
          sub₂.restr (S₁.subdivPull u v huv_ne huv_cone y) = sub₁.restr y := by
        have hhom : sub₂.restr.comp (S₁.subdivPull u v huv_ne huv_cone) = sub₁.restr := by
          refine S₁.chowRing_algHom_ext fun w ↦ ?_
          simp only [AlgHom.comp_apply]
          have hnone0 : sub₂.restr (S₂.rayClass none) = 0 :=
            sub₂.restr_rayClass_of_not_mem fun z hz ↦ by cases hz
          have hsome : sub₂.restr (S₂.rayClass (some w)) = sub₁.restr (S₁.rayClass w) := by
            by_cases hmem : ∃ z : V_T₁, sub₁.emb z = w
            · obtain ⟨z, rfl⟩ := hmem
              rw [sub₁.restr_rayClass_emb]; exact sub₂.restr_rayClass_emb z
            · have hwn : ∀ z : V_T₁, sub₁.emb z ≠ w := fun z hz ↦ hmem ⟨z, hz⟩
              rw [sub₁.restr_rayClass_of_not_mem hwn]
              exact sub₂.restr_rayClass_of_not_mem fun z hz ↦ hwn z (Option.some.inj hz)
          by_cases hwu : w = u
          · subst hwu; rw [S₁.subdivPull_rayClass_u, map_add, hnone0, add_zero, hsome]
          · by_cases hwv : w = v
            · subst hwv; rw [S₁.subdivPull_rayClass_v, map_add, hnone0, add_zero, hsome]
            · rw [S₁.subdivPull_rayClass_of_ne _ _ huv_ne huv_cone hwu hwv, hsome]
        exact AlgHom.congr_fun hhom
      refine ⟨V_T₁, ‹_›, ‹_›, T₁, seqT₁, sub₂, ?_, ?_, ?_⟩
      · intro z v₀; exact hrc1 z v₀
      · intro z w₀ hw; exact hrc2 z w₀ hw
      · intro x
        have hx_deg : S₂.dim - 1 = (S₁.dim - 2) + 1 := by omega
        obtain ⟨y₀, hy₀, b₀, hb₀, hdecomp⟩ :=
          S₁.subdiv_piece_decomp u v huv_ne huv_cone
            (Eq.mp (congrArg (fun n ↦ x.1 ∈ S₂.piece n) hx_deg) x.2)
        have hy₀' : y₀ ∈ S₁.piece (S₁.dim - 1) := by
          rwa [show S₁.dim - 2 + 1 = S₁.dim - 1 by omega] at hy₀
        have hzero_L : S₁.subdivPull u v huv_ne huv_cone (s.pullOne D).1 *
            S₁.subdivPush u v huv_ne huv_cone b₀ = 0 :=
          S₁.subdivPull_mul_subdivPush_eq_zero u v huv_ne huv_cone (s.pullOne D).2 hb₀ (by omega)
        have hzero_R : sub₂.restr (S₁.subdivPush u v huv_ne huv_cone b₀) = 0 := by
          have hBspan := (S₁.subdivBase u v huv_ne huv_cone).piece_eq_span_coneMonomial (S₁.dim - 2)
          rw [hBspan] at hb₀
          refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
            (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂, add_zero])
            (fun r _ _ ih ↦ by rw [map_smul, map_smul, ih, smul_zero]) hb₀
          obtain ⟨σ, _, _, rfl⟩ := hz
          rw [S₁.subdivPush_coneMonomial, coneMonomial_def, map_prod]
          refine Finset.prod_eq_zero (Finset.mem_insert_self none _) ?_
          exact sub₂.restr_rayClass_of_not_mem fun z hz ↦ by cases hz
        have hpy₀ : (s.pullOne D).1 * y₀ ∈ S₁.piece S₁.dim := by
          have h1 := SetLike.GradedMul.mul_mem (s.pullOne D).2 hy₀'
          rwa [Nat.add_sub_of_le (by omega)] at h1
        have hLHS_eq : (⟨((s.step u v huv_ne huv_cone).pullOne D).1 * x.1, by
            have h1 := SetLike.GradedMul.mul_mem
              ((s.step u v huv_ne huv_cone).pullOne D).2 x.2
            have hpos : 1 ≤ S₂.dim := by omega
            rwa [Nat.add_sub_of_le hpos] at h1⟩ : (S₁.subdiv u v huv_ne huv_cone).piece S₁.dim) =
            S₁.subdivPullPiece u v huv_ne huv_cone S₁.dim ⟨(s.pullOne D).1 * y₀, hpy₀⟩ := by
          apply Subtype.ext
          change S₁.subdivPull u v huv_ne huv_cone (s.pullOne D).1 * x.1 =
            S₁.subdivPull u v huv_ne huv_cone ((s.pullOne D).1 * y₀)
          rw [hdecomp, mul_add, hzero_L, add_zero, map_mul]
        have hRHS_eq : (⟨sub₂.restr x.1,
            Eq.mp (congrArg (fun n ↦ sub₂.restr x.1 ∈ T₁.piece n)
              (by
                have h1 := sub₂.dim_add_one
                have h2 := subdiv_dim S₁ u v huv_ne huv_cone
                omega)) (sub₂.restr_mem_piece x.2)⟩ :
              T₁.piece T₁.dim) =
            ⟨sub₁.restr y₀,
              Eq.mp (congrArg (fun n ↦ sub₁.restr y₀ ∈ T₁.piece n)
                (by have := sub₁.dim_add_one; omega)) (sub₁.restr_mem_piece hy₀')⟩ := by
          apply Subtype.ext
          change sub₂.restr x.1 = sub₁.restr y₀
          rw [hdecomp, map_add, hzero_R, add_zero, hcomm y₀]
        have hL1 := congrArg ((S₁.subdiv u v huv_ne huv_cone).balancedDeg
          ((s.step u v huv_ne huv_cone).isBalanced hS)) hLHS_eq
        have hR1 := congrArg (T₁.balancedDeg (seqT₁.isBalanced hT)) hRHS_eq
        rw [balancedDeg_subdivPull (s.isBalanced hS) u v huv_ne huv_cone] at hL1
        exact (hL1.trans (hcap₁ ⟨y₀, hy₀'⟩)).trans hR1.symm

end SubfanEmbedding

end SimplicialFan
