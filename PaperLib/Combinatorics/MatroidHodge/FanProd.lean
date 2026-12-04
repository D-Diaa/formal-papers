module

public import PaperLib.Combinatorics.MatroidHodge.FanBalancing
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Cartesian Products of Simplicial Fans

Develops Cartesian products `SimplicialFan.prod` of simplicial fans, establishing balancing
preservation, Künneth tensor-product Chow ring isomorphisms, top-degree multiplicativity under
`balancedDeg`, star classifications, and ample/nef inheritance.

## Main declarations

- `SimplicialFan.leftPart`, `SimplicialFan.rightPart`, `SimplicialFan.inlEmb`,
  `SimplicialFan.inrEmb`, `SimplicialFan.prod`, `SimplicialFan.IsBalanced.prod`.
- `SimplicialFan.prodInlHom`, `SimplicialFan.prodInrHom`, `SimplicialFan.prodTensorEquiv`,
  `SimplicialFan.balancedDeg_prod_mul`.
- `SimplicialFan.prodStarInlIso`, `SimplicialFan.prodSwapIso`, `SimplicialFan.prodStarInrIso`,
  `SimplicialFan.prodClass`, `SimplicialFan.IsNef.prod`, `SimplicialFan.IsAmple.prod`.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace SimplicialFan

section SumEmb
variable {V₁ V₂ : Type}

/-- Embedding `Sum.inl` as a `Function.Embedding`. -/
def inlEmb : V₁ ↪ V₁ ⊕ V₂ := ⟨Sum.inl, Sum.inl_injective⟩

/-- Embedding `Sum.inr` as a `Function.Embedding`. -/
def inrEmb : V₂ ↪ V₁ ⊕ V₂ := ⟨Sum.inr, Sum.inr_injective⟩

@[simp] lemma inlEmb_apply (v₁ : V₁) :
    (inlEmb (V₂ := V₂) v₁ : V₁ ⊕ V₂) = Sum.inl v₁ := rfl

@[simp] lemma inrEmb_apply (v₂ : V₂) :
    (inrEmb (V₁ := V₁) v₂ : V₁ ⊕ V₂) = Sum.inr v₂ := rfl

lemma disjoint_map_inl_inr (σ₁ : Finset V₁) (σ₂ : Finset V₂) :
    Disjoint (σ₁.map inlEmb) (σ₂.map inrEmb) := by
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp h₁
  obtain ⟨v₂, _, hEq⟩ := Finset.mem_map.mp h₂
  exact Sum.inl_ne_inr hEq.symm

end SumEmb

section LeftPart
variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [DecidableEq V₂]

/-- Left projection of a finset of rays in `V₁ ⊕ V₂`. -/
def leftPart (σ : Finset (V₁ ⊕ V₂)) : Finset V₁ :=
  Finset.univ.filter fun v₁ ↦ Sum.inl v₁ ∈ σ

@[simp] lemma mem_leftPart {σ : Finset (V₁ ⊕ V₂)} {v₁ : V₁} :
    v₁ ∈ leftPart σ ↔ Sum.inl v₁ ∈ σ := by
  simp [leftPart]

@[simp] lemma leftPart_empty : leftPart (∅ : Finset (V₁ ⊕ V₂)) = ∅ := by
  ext; simp

@[simp] lemma leftPart_insert_inl (v₁ : V₁) (σ : Finset (V₁ ⊕ V₂)) :
    leftPart (insert (Sum.inl v₁) σ) = insert v₁ (leftPart σ) := by
  ext x; simp

@[simp] lemma leftPart_insert_inr (v₂ : V₂) (σ : Finset (V₁ ⊕ V₂)) :
    leftPart (insert (Sum.inr v₂) σ) = leftPart σ := by
  ext x; simp

lemma leftPart_mono {τ σ : Finset (V₁ ⊕ V₂)} (h : τ ⊆ σ) :
    leftPart τ ⊆ leftPart σ :=
  fun _ hv ↦ mem_leftPart.mpr (h (mem_leftPart.mp hv))

@[simp] lemma leftPart_map_inl (σ₁ : Finset V₁) :
    leftPart (σ₁.map (inlEmb (V₂ := V₂))) = σ₁ := by
  ext x; simp

@[simp] lemma leftPart_map_inr (σ₂ : Finset V₂) :
    leftPart (σ₂.map (inrEmb (V₁ := V₁))) = ∅ := by
  ext x; simp

@[simp] lemma leftPart_union_map (σ₁ : Finset V₁) (σ₂ : Finset V₂) :
    leftPart (σ₁.map inlEmb ∪ σ₂.map inrEmb) = σ₁ := by
  ext x; simp

end LeftPart

section RightPart
variable {V₁ V₂ : Type} [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- Right projection of a finset of rays in `V₁ ⊕ V₂`. -/
def rightPart (σ : Finset (V₁ ⊕ V₂)) : Finset V₂ :=
  Finset.univ.filter fun v₂ ↦ Sum.inr v₂ ∈ σ

@[simp] lemma mem_rightPart {σ : Finset (V₁ ⊕ V₂)} {v₂ : V₂} :
    v₂ ∈ rightPart σ ↔ Sum.inr v₂ ∈ σ := by
  simp [rightPart]

@[simp] lemma rightPart_empty : rightPart (∅ : Finset (V₁ ⊕ V₂)) = ∅ := by
  ext; simp

@[simp] lemma rightPart_insert_inl (v₁ : V₁) (σ : Finset (V₁ ⊕ V₂)) :
    rightPart (insert (Sum.inl v₁) σ) = rightPart σ := by
  ext x; simp

@[simp] lemma rightPart_insert_inr (v₂ : V₂) (σ : Finset (V₁ ⊕ V₂)) :
    rightPart (insert (Sum.inr v₂) σ) = insert v₂ (rightPart σ) := by
  ext x; simp

lemma rightPart_mono {τ σ : Finset (V₁ ⊕ V₂)} (h : τ ⊆ σ) :
    rightPart τ ⊆ rightPart σ :=
  fun _ hv ↦ mem_rightPart.mpr (h (mem_rightPart.mp hv))

@[simp] lemma rightPart_map_inl (σ₁ : Finset V₁) :
    rightPart (σ₁.map (inlEmb (V₂ := V₂))) = ∅ := by
  ext x; simp

@[simp] lemma rightPart_map_inr (σ₂ : Finset V₂) :
    rightPart (σ₂.map (inrEmb (V₁ := V₁))) = σ₂ := by
  ext x; simp

@[simp] lemma rightPart_union_map (σ₁ : Finset V₁) (σ₂ : Finset V₂) :
    rightPart (σ₁.map inlEmb ∪ σ₂.map inrEmb) = σ₂ := by
  ext x; simp

end RightPart

section ProductFan
variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

lemma union_map_leftPart_rightPart (σ : Finset (V₁ ⊕ V₂)) :
    (leftPart σ).map inlEmb ∪ (rightPart σ).map inrEmb = σ := by
  ext x
  cases x with
  | inl v₁ => simp
  | inr v₂ => simp

lemma card_eq_card_leftPart_add_card_rightPart (σ : Finset (V₁ ⊕ V₂)) :
    σ.card = (leftPart σ).card + (rightPart σ).card := by
  conv_lhs => rw [← union_map_leftPart_rightPart σ]
  rw [Finset.card_union_of_disjoint (disjoint_map_inl_inr _ _),
    Finset.card_map, Finset.card_map]

/-- The Cartesian product `S₁ × S₂` of two simplicial fans. -/
def prod (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) :
    SimplicialFan (V₁ ⊕ V₂) where
  dim := S₁.dim + S₂.dim
  cones := Finset.univ.filter fun σ ↦ leftPart σ ∈ S₁.cones ∧ rightPart σ ∈ S₂.cones
  empty_mem := by
    simp [S₁.empty_mem, S₂.empty_mem]
  singleton_mem x := by
    cases x with
    | inl v₁ =>
      have h1 : leftPart ({Sum.inl v₁} : Finset (V₁ ⊕ V₂)) = {v₁} := by
        simpa using leftPart_insert_inl (V₂ := V₂) v₁ ∅
      have h2 : rightPart ({Sum.inl v₁} : Finset (V₁ ⊕ V₂)) = ∅ := by
        simpa using rightPart_insert_inl (V₂ := V₂) v₁ ∅
      simp [h1, h2, S₁.singleton_mem v₁, S₂.empty_mem]
    | inr v₂ =>
      have h1 : leftPart ({Sum.inr v₂} : Finset (V₁ ⊕ V₂)) = ∅ := by
        simpa using leftPart_insert_inr (V₁ := V₁) v₂ ∅
      have h2 : rightPart ({Sum.inr v₂} : Finset (V₁ ⊕ V₂)) = {v₂} := by
        simpa using rightPart_insert_inr (V₁ := V₁) v₂ ∅
      simp [h1, h2, S₁.empty_mem, S₂.singleton_mem v₂]
  down_closed {σ τ} hσ hτσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨S₁.down_closed hσ.1 (leftPart_mono hτσ),
      S₂.down_closed hσ.2 (rightPart_mono hτσ)⟩
  card_le_dim {σ} hσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [card_eq_card_leftPart_add_card_rightPart]
    exact Nat.add_le_add (S₁.card_le_dim hσ.1) (S₂.card_le_dim hσ.2)
  pure {σ} hσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨τ₁, hτ₁, hsub₁, hcard₁⟩ := S₁.pure hσ.1
    obtain ⟨τ₂, hτ₂, hsub₂, hcard₂⟩ := S₂.pure hσ.2
    refine ⟨τ₁.map inlEmb ∪ τ₂.map inrEmb, ?_, ?_, ?_⟩
    · simp [hτ₁, hτ₂]
    · intro x hx
      cases x with
      | inl v₁ =>
        exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨v₁, hsub₁ (mem_leftPart.mpr hx), rfl⟩)
      | inr v₂ =>
        exact Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨v₂, hsub₂ (mem_rightPart.mpr hx), rfl⟩)
    · rw [Finset.card_union_of_disjoint (disjoint_map_inl_inr _ _),
        Finset.card_map, Finset.card_map, hcard₁, hcard₂]
  linForms :=
    { carrier := {f : V₁ ⊕ V₂ → ℝ |
        (f ∘ Sum.inl) ∈ S₁.linForms ∧ (f ∘ Sum.inr) ∈ S₂.linForms}
      add_mem' := fun {f g} hf hg ↦
        ⟨S₁.linForms.add_mem hf.1 hg.1, S₂.linForms.add_mem hf.2 hg.2⟩
      zero_mem' := ⟨S₁.linForms.zero_mem, S₂.linForms.zero_mem⟩
      smul_mem' := fun c {f} hf ↦
        ⟨S₁.linForms.smul_mem c hf.1, S₂.linForms.smul_mem c hf.2⟩ }
  simplicial {σ} hσ c := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨f₁, hf₁, hc₁⟩ := S₁.simplicial hσ.1 (c ∘ Sum.inl)
    obtain ⟨f₂, hf₂, hc₂⟩ := S₂.simplicial hσ.2 (c ∘ Sum.inr)
    refine ⟨Sum.elim f₁ f₂, ⟨hf₁, hf₂⟩, fun x hx ↦ ?_⟩
    cases x with
    | inl v₁ => exact hc₁ v₁ (mem_leftPart.mpr hx)
    | inr v₂ => exact hc₂ v₂ (mem_rightPart.mpr hx)

@[simp] lemma prod_dim (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) :
    (S₁.prod S₂).dim = S₁.dim + S₂.dim := rfl

@[simp] lemma mem_prod_cones_iff (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    {σ : Finset (V₁ ⊕ V₂)} :
    σ ∈ (S₁.prod S₂).cones ↔
      leftPart σ ∈ S₁.cones ∧ rightPart σ ∈ S₂.cones := by
  simp [prod]

@[simp] lemma mem_prod_linForms_iff (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    {f : V₁ ⊕ V₂ → ℝ} :
    f ∈ (S₁.prod S₂).linForms ↔
      (f ∘ Sum.inl) ∈ S₁.linForms ∧ (f ∘ Sum.inr) ∈ S₂.linForms :=
  Iff.rfl

/-- Balancing is preserved under Cartesian products. -/
lemma IsBalanced.prod {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (h₁ : S₁.IsBalanced) (h₂ : S₂.IsBalanced) : (S₁.prod S₂).IsBalanced := by
  intro τ hτ hcard f hf hfz
  rw [mem_prod_cones_iff] at hτ
  have hle₁ := S₁.card_le_dim hτ.1
  have hle₂ := S₂.card_le_dim hτ.2
  have hsum : (leftPart τ).card + (rightPart τ).card + 1 = S₁.dim + S₂.dim := by
    rw [← card_eq_card_leftPart_add_card_rightPart]; exact hcard
  have hcases : ((leftPart τ).card + 1 = S₁.dim ∧ (rightPart τ).card = S₂.dim) ∨
      ((leftPart τ).card = S₁.dim ∧ (rightPart τ).card + 1 = S₂.dim) := by omega
  rcases hcases with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · have hbal₁ := h₁ (leftPart τ) hτ.1 hc₁ (f ∘ Sum.inl) hf.1
      (fun v₁ hv₁ ↦ hfz (Sum.inl v₁) (mem_leftPart.mp hv₁))
    rw [← hbal₁]
    refine (Finset.sum_nbij Sum.inl ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
      (fun _ _ ↦ rfl)).symm
    · intro v₁ hv₁
      obtain ⟨hv_not, hv_ins⟩ := (Finset.mem_filter.mp hv₁).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prod_cones_iff,
        leftPart_insert_inl, rightPart_insert_inl]
      exact ⟨fun h ↦ hv_not (mem_leftPart.mpr h), hv_ins, hτ.2⟩
    · intro x hx
      obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
      cases x with
      | inl v₁ =>
        rw [mem_prod_cones_iff, leftPart_insert_inl] at hx_ins
        exact ⟨v₁, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun hv ↦ hx_not (mem_leftPart.mp hv), hx_ins.1⟩, rfl⟩
      | inr v₂ =>
        rw [mem_prod_cones_iff, rightPart_insert_inr] at hx_ins
        have hv₂ : v₂ ∉ rightPart τ := fun hv ↦ hx_not (mem_rightPart.mp hv)
        have hgt := S₂.card_le_dim hx_ins.2
        rw [Finset.card_insert_of_notMem hv₂, hc₂] at hgt
        omega
  · have hbal₂ := h₂ (rightPart τ) hτ.2 hc₂ (f ∘ Sum.inr) hf.2
      (fun v₂ hv₂ ↦ hfz (Sum.inr v₂) (mem_rightPart.mp hv₂))
    rw [← hbal₂]
    refine (Finset.sum_nbij Sum.inr ?_ (fun _ _ _ _ h ↦ Sum.inr.inj h) ?_
      (fun _ _ ↦ rfl)).symm
    · intro v₂ hv₂
      obtain ⟨hv_not, hv_ins⟩ := (Finset.mem_filter.mp hv₂).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prod_cones_iff,
        leftPart_insert_inr, rightPart_insert_inr]
      exact ⟨fun h ↦ hv_not (mem_rightPart.mpr h), hτ.1, hv_ins⟩
    · intro x hx
      obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
      cases x with
      | inr v₂ =>
        rw [mem_prod_cones_iff, rightPart_insert_inr] at hx_ins
        exact ⟨v₂, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun hv ↦ hx_not (mem_rightPart.mp hv), hx_ins.2⟩, rfl⟩
      | inl v₁ =>
        rw [mem_prod_cones_iff, leftPart_insert_inl] at hx_ins
        have hv₁ : v₁ ∉ leftPart τ := fun hv ↦ hx_not (mem_leftPart.mp hv)
        have hgt := S₁.card_le_dim hx_ins.1
        rw [Finset.card_insert_of_notMem hv₁, hc₁] at hgt
        omega

/-- Left factor inclusion `A^*(S₁) →ₐ A^*(S₁ × S₂)`. -/
noncomputable def prodInlHom (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) :
    S₁.ChowRing →ₐ[ℝ] (S₁.prod S₂).ChowRing :=
  S₁.liftChowHom (fun v₁ ↦ (S₁.prod S₂).rayClass (Sum.inl v₁))
    (fun τ hτ ↦ by
      have hprod : ∏ v₁ ∈ τ, (S₁.prod S₂).rayClass (Sum.inl v₁) =
          (S₁.prod S₂).coneMonomial (τ.map inlEmb) := by
        rw [coneMonomial_def, Finset.prod_map]; rfl
      rw [hprod]
      refine (S₁.prod S₂).coneMonomial_eq_zero_of_notMem ?_
      rw [mem_prod_cones_iff, leftPart_map_inl]
      exact fun h ↦ hτ h.1)
    (fun f hf ↦ by
      have hf' : Sum.elim f (0 : V₂ → ℝ) ∈ (S₁.prod S₂).linForms :=
        ⟨hf, S₂.linForms.zero_mem⟩
      have h0 := (S₁.prod S₂).sum_smul_rayClass_eq_zero hf'
      rw [Fintype.sum_sum_type] at h0
      simpa using h0)

/-- Right factor inclusion `A^*(S₂) →ₐ A^*(S₁ × S₂)`. -/
noncomputable def prodInrHom (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) :
    S₂.ChowRing →ₐ[ℝ] (S₁.prod S₂).ChowRing :=
  S₂.liftChowHom (fun v₂ ↦ (S₁.prod S₂).rayClass (Sum.inr v₂))
    (fun τ hτ ↦ by
      have hprod : ∏ v₂ ∈ τ, (S₁.prod S₂).rayClass (Sum.inr v₂) =
          (S₁.prod S₂).coneMonomial (τ.map inrEmb) := by
        rw [coneMonomial_def, Finset.prod_map]; rfl
      rw [hprod]
      refine (S₁.prod S₂).coneMonomial_eq_zero_of_notMem ?_
      rw [mem_prod_cones_iff, rightPart_map_inr]
      exact fun h ↦ hτ h.2)
    (fun f hf ↦ by
      have hf' : Sum.elim (0 : V₁ → ℝ) f ∈ (S₁.prod S₂).linForms :=
        ⟨S₁.linForms.zero_mem, hf⟩
      have h0 := (S₁.prod S₂).sum_smul_rayClass_eq_zero hf'
      rw [Fintype.sum_sum_type] at h0
      simpa using h0)

@[simp] lemma prodInlHom_rayClass (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    (v₁ : V₁) :
    prodInlHom S₁ S₂ (S₁.rayClass v₁) = (S₁.prod S₂).rayClass (Sum.inl v₁) :=
  S₁.liftChowHom_rayClass _ _ _ v₁

@[simp] lemma prodInrHom_rayClass (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    (v₂ : V₂) :
    prodInrHom S₁ S₂ (S₂.rayClass v₂) = (S₁.prod S₂).rayClass (Sum.inr v₂) :=
  S₂.liftChowHom_rayClass _ _ _ v₂

lemma prodInlHom_coneMonomial (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    (σ₁ : Finset V₁) :
    prodInlHom S₁ S₂ (S₁.coneMonomial σ₁) =
      (S₁.prod S₂).coneMonomial (σ₁.map inlEmb) := by
  rw [coneMonomial_def, map_prod, coneMonomial_def, Finset.prod_map]
  exact Finset.prod_congr rfl fun v₁ _ ↦ by simp

lemma prodInrHom_coneMonomial (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    (σ₂ : Finset V₂) :
    prodInrHom S₁ S₂ (S₂.coneMonomial σ₂) =
      (S₁.prod S₂).coneMonomial (σ₂.map inrEmb) := by
  rw [coneMonomial_def, map_prod, coneMonomial_def, Finset.prod_map]
  exact Finset.prod_congr rfl fun v₂ _ ↦ by simp

lemma prodInlHom_mem_piece (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) {k : ℕ}
    {x : S₁.ChowRing} (hx : x ∈ S₁.piece k) :
    prodInlHom S₁ S₂ x ∈ (S₁.prod S₂).piece k := by
  rw [S₁.piece_eq_span_coneMonomial] at hx
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rw [hEq, prodInlHom_coneMonomial]
  have hc : (σ.map (inlEmb (V₂ := V₂))).card = k := by rw [Finset.card_map, hcard]
  exact hc ▸ (S₁.prod S₂).coneMonomial_mem_piece _

lemma prodInrHom_mem_piece (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) {k : ℕ}
    {y : S₂.ChowRing} (hy : y ∈ S₂.piece k) :
    prodInrHom S₁ S₂ y ∈ (S₁.prod S₂).piece k := by
  rw [S₂.piece_eq_span_coneMonomial] at hy
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hy
  rw [hEq, prodInrHom_coneMonomial]
  have hc : (σ.map (inrEmb (V₁ := V₁))).card = k := by rw [Finset.card_map, hcard]
  exact hc ▸ (S₁.prod S₂).coneMonomial_mem_piece _

/-- Künneth algebra isomorphism `A^*(S₁) ⊗[ℝ] A^*(S₂) ≃ₐ[ℝ] A^*(S₁ × S₂)`. -/
noncomputable def prodTensorEquiv (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) :
    (S₁.ChowRing ⊗[ℝ] S₂.ChowRing) ≃ₐ[ℝ] (S₁.prod S₂).ChowRing := by
  let fwd : (S₁.ChowRing ⊗[ℝ] S₂.ChowRing) →ₐ[ℝ] (S₁.prod S₂).ChowRing :=
    Algebra.TensorProduct.lift (prodInlHom S₁ S₂) (prodInrHom S₁ S₂)
      (fun _ _ ↦ Commute.all _ _)
  let ψ : V₁ ⊕ V₂ → (S₁.ChowRing ⊗[ℝ] S₂.ChowRing) :=
    Sum.elim (fun v₁ ↦ S₁.rayClass v₁ ⊗ₜ[ℝ] (1 : S₂.ChowRing))
      (fun v₂ ↦ (1 : S₁.ChowRing) ⊗ₜ[ℝ] S₂.rayClass v₂)
  let bwd : (S₁.prod S₂).ChowRing →ₐ[ℝ] (S₁.ChowRing ⊗[ℝ] S₂.ChowRing) :=
    (S₁.prod S₂).liftChowHom ψ
      (fun τ hτ ↦ by
        rw [← union_map_leftPart_rightPart τ,
          Finset.prod_union (disjoint_map_inl_inr _ _), Finset.prod_map, Finset.prod_map]
        have hL : ∏ v₁ ∈ leftPart τ, ψ (inlEmb v₁) =
            S₁.coneMonomial (leftPart τ) ⊗ₜ[ℝ] (1 : S₂.ChowRing) := by
          rw [coneMonomial_def]
          induction leftPart τ using Finset.cons_induction with
          | empty => simp [Algebra.TensorProduct.one_def]
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons, ih]
            simp [ψ, Algebra.TensorProduct.tmul_mul_tmul]
        have hR : ∏ v₂ ∈ rightPart τ, ψ (inrEmb v₂) =
            (1 : S₁.ChowRing) ⊗ₜ[ℝ] S₂.coneMonomial (rightPart τ) := by
          rw [coneMonomial_def]
          induction rightPart τ using Finset.cons_induction with
          | empty => simp [Algebra.TensorProduct.one_def]
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons, ih]
            simp [ψ, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [mem_prod_cones_iff, not_and_or] at hτ
        rcases hτ with h₁ | h₂
        · rw [S₁.coneMonomial_eq_zero_of_notMem h₁, TensorProduct.zero_tmul]
        · rw [S₂.coneMonomial_eq_zero_of_notMem h₂, TensorProduct.tmul_zero])
      (fun f hf ↦ by
        rw [Fintype.sum_sum_type]
        have h1 : ∑ v₁ : V₁, f (Sum.inl v₁) • ψ (Sum.inl v₁) =
            (∑ v₁ : V₁, (f ∘ Sum.inl) v₁ • S₁.rayClass v₁) ⊗ₜ[ℝ]
              (1 : S₂.ChowRing) := by
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun v₁ _ ↦ by
            simp [ψ, TensorProduct.smul_tmul']
        have h2 : ∑ v₂ : V₂, f (Sum.inr v₂) • ψ (Sum.inr v₂) =
            (1 : S₁.ChowRing) ⊗ₜ[ℝ]
              (∑ v₂ : V₂, (f ∘ Sum.inr) v₂ • S₂.rayClass v₂) := by
          rw [TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun v₂ _ ↦ by simp [ψ]
        rw [h1, h2, S₁.sum_smul_rayClass_eq_zero hf.1, S₂.sum_smul_rayClass_eq_zero hf.2,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero])
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine (S₁.prod S₂).chowRing_algHom_ext fun x ↦ ?_
    cases x with
    | inl v₁ => simp [fwd, bwd, ψ]
    | inr v₂ => simp [fwd, bwd, ψ]
  · apply Algebra.TensorProduct.ext
    · refine S₁.chowRing_algHom_ext fun v₁ ↦ ?_
      simp [fwd, bwd, ψ]
    · refine S₂.chowRing_algHom_ext fun v₂ ↦ ?_
      simp [fwd, bwd, ψ]

@[simp] lemma prodTensorEquiv_tmul (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂)
    (x : S₁.ChowRing) (y : S₂.ChowRing) :
    prodTensorEquiv S₁ S₂ (x ⊗ₜ[ℝ] y) =
      prodInlHom S₁ S₂ x * prodInrHom S₁ S₂ y := rfl

/-- Multiplicativity of `balancedDeg` under Cartesian products. -/
theorem balancedDeg_prod_mul {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (h₁ : S₁.IsBalanced) (h₂ : S₂.IsBalanced)
    (x : S₁.piece S₁.dim) (y : S₂.piece S₂.dim) :
    (S₁.prod S₂).balancedDeg (h₁.prod h₂)
        ⟨prodInlHom S₁ S₂ x.1 * prodInrHom S₁ S₂ y.1,
          SetLike.GradedMul.mul_mem (prodInlHom_mem_piece S₁ S₂ x.2)
            (prodInrHom_mem_piece S₁ S₂ y.2)⟩ =
      S₁.balancedDeg h₁ x * S₂.balancedDeg h₂ y := by
  let φ : S₁.piece S₁.dim →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ (S₁.prod S₂).balancedDeg (h₁.prod h₂)
        ⟨prodInlHom S₁ S₂ a.1 * prodInrHom S₁ S₂ y.1,
          SetLike.GradedMul.mul_mem (prodInlHom_mem_piece S₁ S₂ a.2)
            (prodInrHom_mem_piece S₁ S₂ y.2)⟩
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change prodInlHom S₁ S₂ (a₁.1 + a₂.1) * _ = _ + _
        rw [map_add, add_mul]
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply]
        refine (congrArg ((S₁.prod S₂).balancedDeg (h₁.prod h₂)) ?_).trans
          (map_smul ((S₁.prod S₂).balancedDeg (h₁.prod h₂)) r _)
        apply Subtype.ext
        change prodInlHom S₁ S₂ (r • a.1) * prodInrHom S₁ S₂ y.1 =
          r • (prodInlHom S₁ S₂ a.1 * prodInrHom S₁ S₂ y.1)
        rw [map_smul, smul_mul_assoc] }
  have hφ : φ = S₂.balancedDeg h₂ y • S₁.balancedDeg h₁ := by
    refine S₁.linearMap_piece_dim_eq_of_coneMonomial fun σ₁ hσ₁ hc₁ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, S₁.balancedDeg_coneMonomial h₁ hσ₁ hc₁, mul_one]
    let ψ : S₂.piece S₂.dim →ₗ[ℝ] ℝ :=
      { toFun := fun b ↦ (S₁.prod S₂).balancedDeg (h₁.prod h₂)
          ⟨prodInlHom S₁ S₂ (S₁.coneMonomial σ₁) * prodInrHom S₁ S₂ b.1,
            SetLike.GradedMul.mul_mem
              (prodInlHom_mem_piece S₁ S₂ (hc₁ ▸ S₁.coneMonomial_mem_piece σ₁))
              (prodInrHom_mem_piece S₁ S₂ b.2)⟩
        map_add' := fun b₁ b₂ ↦ by
          rw [← map_add]; congr 1; apply Subtype.ext
          change _ * prodInrHom S₁ S₂ (b₁.1 + b₂.1) = _ + _
          rw [map_add, mul_add]
        map_smul' := fun r b ↦ by
          rw [RingHom.id_apply]
          refine (congrArg ((S₁.prod S₂).balancedDeg (h₁.prod h₂)) ?_).trans
            (map_smul ((S₁.prod S₂).balancedDeg (h₁.prod h₂)) r _)
          apply Subtype.ext
          change prodInlHom S₁ S₂ (S₁.coneMonomial σ₁) * prodInrHom S₁ S₂ (r • b.1) =
            r • (prodInlHom S₁ S₂ (S₁.coneMonomial σ₁) * prodInrHom S₁ S₂ b.1)
          rw [map_smul, mul_smul_comm] }
    have hψ : ψ = S₂.balancedDeg h₂ :=
      S₂.balancedDeg_eq_of_coneMonomial h₂ ψ fun σ₂ hσ₂ hc₂ ↦ by
        have hσ : σ₁.map inlEmb ∪ σ₂.map inrEmb ∈ (S₁.prod S₂).cones := by
          rw [mem_prod_cones_iff, leftPart_union_map, rightPart_union_map]
          exact ⟨hσ₁, hσ₂⟩
        have hc : (σ₁.map inlEmb ∪ σ₂.map inrEmb).card = (S₁.prod S₂).dim := by
          rw [Finset.card_union_of_disjoint (disjoint_map_inl_inr _ _),
            Finset.card_map, Finset.card_map, hc₁, hc₂]; rfl
        have hEq : (⟨prodInlHom S₁ S₂ (S₁.coneMonomial σ₁) *
              prodInrHom S₁ S₂ (S₂.coneMonomial σ₂),
            SetLike.GradedMul.mul_mem
              (prodInlHom_mem_piece S₁ S₂ (hc₁ ▸ S₁.coneMonomial_mem_piece σ₁))
              (prodInrHom_mem_piece S₁ S₂ (hc₂ ▸ S₂.coneMonomial_mem_piece σ₂))⟩ :
            (S₁.prod S₂).piece (S₁.prod S₂).dim) =
            ⟨(S₁.prod S₂).coneMonomial (σ₁.map inlEmb ∪ σ₂.map inrEmb),
              hc ▸ (S₁.prod S₂).coneMonomial_mem_piece _⟩ := by
          apply Subtype.ext
          change prodInlHom S₁ S₂ (S₁.coneMonomial σ₁) *
            prodInrHom S₁ S₂ (S₂.coneMonomial σ₂) =
            (S₁.prod S₂).coneMonomial (σ₁.map inlEmb ∪ σ₂.map inrEmb)
          rw [prodInlHom_coneMonomial, prodInrHom_coneMonomial,
            coneMonomial_union _ (disjoint_map_inl_inr _ _)]
        exact (congrArg ((S₁.prod S₂).balancedDeg (h₁.prod h₂)) hEq).trans
          ((S₁.prod S₂).balancedDeg_coneMonomial (h₁.prod h₂) hσ hc)
    exact congrArg (fun f : S₂.piece S₂.dim →ₗ[ℝ] ℝ ↦ f y) hψ
  have hx := congrArg (fun f : S₁.piece S₁.dim →ₗ[ℝ] ℝ ↦ f x) hφ
  simpa [φ, mul_comm] using hx

/-- Star of a product fan at a left ray `Sum.inl v₁` is isomorphic to
`(S₁.star v₁).prod S₂`. -/
def prodStarInlIso (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) (v₁ : V₁) :
    FanIso ((S₁.prod S₂).star (Sum.inl v₁)) ((S₁.star v₁).prod S₂) := by
  let eqv : (S₁.prod S₂).StarVert (Sum.inl v₁) ≃ (S₁.StarVert v₁ ⊕ V₂) :=
    { toFun := fun w ↦
        match h : w.1 with
        | Sum.inl x =>
          Sum.inl ⟨x, fun hx ↦ w.2.1 (by rw [h, hx]), by
            have h2 := w.2.2
            rw [h, mem_prod_cones_iff, leftPart_insert_inl,
              show leftPart ({Sum.inl x} : Finset (V₁ ⊕ V₂)) = {x} by
                simpa using leftPart_insert_inl (V₂ := V₂) x ∅] at h2
            exact h2.1⟩
        | Sum.inr y => Sum.inr y
      invFun := fun s ↦
        match s with
        | Sum.inl u => ⟨Sum.inl u.1, fun h ↦ u.2.1 (Sum.inl.inj h), by
            rw [mem_prod_cones_iff, leftPart_insert_inl, rightPart_insert_inl,
              show leftPart ({Sum.inl u.1} : Finset (V₁ ⊕ V₂)) = {u.1} by
                simpa using leftPart_insert_inl (V₂ := V₂) u.1 ∅,
              show rightPart ({Sum.inl u.1} : Finset (V₁ ⊕ V₂)) = ∅ by
                simpa using rightPart_insert_inl (V₂ := V₂) u.1 ∅]
            exact ⟨u.2.2, S₂.empty_mem⟩⟩
        | Sum.inr y => ⟨Sum.inr y, Sum.inr_ne_inl, by
            rw [mem_prod_cones_iff, leftPart_insert_inl, rightPart_insert_inl,
              show leftPart ({Sum.inr y} : Finset (V₁ ⊕ V₂)) = ∅ by
                simpa using leftPart_insert_inr (V₁ := V₁) y ∅,
              show rightPart ({Sum.inr y} : Finset (V₁ ⊕ V₂)) = {y} by
                simpa using rightPart_insert_inr (V₁ := V₁) y ∅]
            exact ⟨S₁.singleton_mem v₁, S₂.singleton_mem y⟩⟩
      left_inv := fun w ↦ by
        rcases w with ⟨x | y, hw⟩ <;> rfl
      right_inv := fun s ↦ by cases s <;> simp }
  have hdim₁ : 1 ≤ S₁.dim := by
    have := S₁.card_le_dim (S₁.singleton_mem v₁); simpa using this
  exact
    { toEquiv := eqv
      dim_eq := by simp; omega
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff, mem_prod_cones_iff, mem_prod_cones_iff, mem_star_cones_iff,
          leftPart_insert_inl, rightPart_insert_inl]
        have hL : leftPart ((S₁.prod S₂).starLift (Sum.inl v₁) σ) =
            S₁.starLift v₁ (leftPart (σ.map eqv.toEmbedding)) := by
          ext x
          simp only [mem_leftPart, mem_starLift_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, hwσ, hwEq⟩
            refine ⟨⟨x, fun hx ↦ w.2.1 (by rw [hwEq, hx]), ?_⟩, ?_, rfl⟩
            · have h2 := w.2.2
              rw [hwEq, mem_prod_cones_iff, leftPart_insert_inl,
                show leftPart ({Sum.inl x} : Finset (V₁ ⊕ V₂)) = {x} by
                  simpa using leftPart_insert_inl (V₂ := V₂) x ∅] at h2
              exact h2.1
            · refine ⟨w, hwσ, ?_⟩
              dsimp [eqv]
              split
              next y hy =>
                have hxy : y = x := Sum.inl.inj (hy.symm.trans hwEq)
                subst hxy; rfl
              next y hy => exact absurd (hy.symm.trans hwEq) Sum.inr_ne_inl
          · rintro ⟨u, ⟨w, hwσ, hwu⟩, rfl⟩
            refine ⟨w, hwσ, ?_⟩
            have hinv := congrArg eqv.symm hwu
            rw [eqv.symm_apply_apply] at hinv
            exact congrArg Subtype.val hinv
        have hR : rightPart ((S₁.prod S₂).starLift (Sum.inl v₁) σ) =
            rightPart (σ.map eqv.toEmbedding) := by
          ext y
          simp only [mem_rightPart, mem_starLift_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, hwσ, hwEq⟩
            refine ⟨w, hwσ, ?_⟩
            dsimp [eqv]
            split
            next x hx => exact absurd (hx.symm.trans hwEq) Sum.inl_ne_inr
            next z hz => rw [Sum.inr.inj (hz.symm.trans hwEq)]
          · rintro ⟨w, hwσ, hwy⟩
            refine ⟨w, hwσ, ?_⟩
            have hinv := congrArg eqv.symm hwy
            rw [eqv.symm_apply_apply] at hinv
            exact congrArg Subtype.val hinv
        rw [hL, hR]
      linForms_iff := fun g ↦ by
        constructor
        · rintro ⟨⟨f₁, hf₁, hfv₁, hgf₁⟩, hg₂⟩
          refine ⟨Sum.elim f₁ (g ∘ Sum.inr), ⟨hf₁, hg₂⟩, hfv₁, fun w ↦ ?_⟩
          cases hw : w.1 with
          | inl x =>
            change (g (eqv w)) = f₁ x
            have h1 : eqv w = Sum.inl ⟨x, fun hx ↦ w.2.1 (by rw [hw, hx]), by
              have h2 := w.2.2
              rw [hw, mem_prod_cones_iff, leftPart_insert_inl,
                show leftPart ({Sum.inl x} : Finset (V₁ ⊕ V₂)) = {x} by
                  simpa using leftPart_insert_inl (V₂ := V₂) x ∅] at h2
              exact h2.1⟩ := by
              dsimp [eqv]; split
              next y hy =>
                have hxy : y = x := Sum.inl.inj (hy.symm.trans hw)
                subst hxy; rfl
              next y hy => exact absurd (hy.symm.trans hw) Sum.inr_ne_inl
            rw [h1]; exact hgf₁ _
          | inr y =>
            have h1 : eqv w = Sum.inr y := by
              dsimp [eqv]; split
              next x hx => exact absurd (hx.symm.trans hw) Sum.inl_ne_inr
              next z hz => rw [Sum.inr.inj (hz.symm.trans hw)]
            simp [Function.comp_def, h1]
        · rintro ⟨f, hf, hfv, hgf⟩
          refine ⟨⟨f ∘ Sum.inl, hf.1, hfv, fun u ↦ ?_⟩, ?_⟩
          · have h1 := hgf (eqv.symm (Sum.inl u))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1
            exact h1
          · have h2 : g ∘ Sum.inr = f ∘ Sum.inr := funext fun y ↦ by
              have h1 := hgf (eqv.symm (Sum.inr y))
              rw [Function.comp_apply, eqv.apply_symm_apply] at h1
              exact h1
            rw [h2]; exact hf.2 }

/-- Swap isomorphism `S₁ × S₂ ≅ S₂ × S₁`. -/
def prodSwapIso (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) :
    FanIso (S₁.prod S₂) (S₂.prod S₁) where
  toEquiv := Equiv.sumComm V₁ V₂
  dim_eq := Nat.add_comm S₁.dim S₂.dim
  cones_iff σ := by
    rw [mem_prod_cones_iff, mem_prod_cones_iff]
    have hL : leftPart (σ.map (Equiv.sumComm V₁ V₂).toEmbedding) = rightPart σ := by
      ext y; simp
    have hR : rightPart (σ.map (Equiv.sumComm V₁ V₂).toEmbedding) = leftPart σ := by
      ext x; simp
    rw [hL, hR, and_comm]
  linForms_iff g := by
    rw [mem_prod_linForms_iff, mem_prod_linForms_iff, and_comm]
    rfl

/-- Star of a product fan at a right ray `Sum.inr v₂` is isomorphic to
`S₁.prod (S₂.star v₂)`. -/
def prodStarInrIso (S₁ : SimplicialFan V₁) (S₂ : SimplicialFan V₂) (v₂ : V₂) :
    FanIso ((S₁.prod S₂).star (Sum.inr v₂)) (S₁.prod (S₂.star v₂)) :=
  ((prodSwapIso S₁ S₂).star (Sum.inr v₂)).trans
    ((prodStarInlIso S₂ S₁ v₂).trans (prodSwapIso (S₂.star v₂) S₁))

/-- Product degree-`1` class `prodInlHom h₁ + prodInrHom h₂` in `(S₁.prod S₂).piece 1`. -/
noncomputable def prodClass {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (h₁ : S₁.piece 1) (h₂ : S₂.piece 1) : (S₁.prod S₂).piece 1 :=
  ⟨prodInlHom S₁ S₂ h₁.1 + prodInrHom S₁ S₂ h₂.1,
    Submodule.add_mem _ (prodInlHom_mem_piece S₁ S₂ h₁.2)
      (prodInrHom_mem_piece S₁ S₂ h₂.2)⟩

private lemma hasConeRep_prod {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {P : ℝ → Prop} {h₁ : S₁.piece 1} {h₂ : S₂.piece 1}
    (hh₁ : ∀ τ ∈ S₁.cones, ∃ c : V₁ → ℝ,
      (h₁ : S₁.ChowRing) = ∑ v : V₁, c v • S₁.rayClass v ∧
      (∀ v ∈ τ, c v = 0) ∧ (∀ v, v ∉ τ → insert v τ ∈ S₁.cones → P (c v)))
    (hh₂ : ∀ τ ∈ S₂.cones, ∃ c : V₂ → ℝ,
      (h₂ : S₂.ChowRing) = ∑ v : V₂, c v • S₂.rayClass v ∧
      (∀ v ∈ τ, c v = 0) ∧ (∀ v, v ∉ τ → insert v τ ∈ S₂.cones → P (c v))) :
    ∀ τ ∈ (S₁.prod S₂).cones, ∃ c : V₁ ⊕ V₂ → ℝ,
      ((prodClass h₁ h₂ : (S₁.prod S₂).piece 1) : (S₁.prod S₂).ChowRing) =
        ∑ x : V₁ ⊕ V₂, c x • (S₁.prod S₂).rayClass x ∧
      (∀ x ∈ τ, c x = 0) ∧
      (∀ x, x ∉ τ → insert x τ ∈ (S₁.prod S₂).cones → P (c x)) := by
  intro τ hτ
  rw [mem_prod_cones_iff] at hτ
  obtain ⟨c₁, heq₁, hz₁, hp₁⟩ := hh₁ (leftPart τ) hτ.1
  obtain ⟨c₂, heq₂, hz₂, hp₂⟩ := hh₂ (rightPart τ) hτ.2
  refine ⟨Sum.elim c₁ c₂, ?_, ?_, ?_⟩
  · change prodInlHom S₁ S₂ h₁.1 + prodInrHom S₁ S₂ h₂.1 = _
    rw [heq₁, heq₂, map_sum, map_sum, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun v₁ _ ↦ by simp
    · refine Finset.sum_congr rfl fun v₂ _ ↦ by simp
  · intro x hx
    cases x with
    | inl v₁ => exact hz₁ v₁ (mem_leftPart.mpr hx)
    | inr v₂ => exact hz₂ v₂ (mem_rightPart.mpr hx)
  · intro x hx hi
    cases x with
    | inl v₁ =>
      rw [mem_prod_cones_iff, leftPart_insert_inl] at hi
      exact hp₁ v₁ (fun h ↦ hx (mem_leftPart.mp h)) hi.1
    | inr v₂ =>
      rw [mem_prod_cones_iff, rightPart_insert_inr] at hi
      exact hp₂ v₂ (fun h ↦ hx (mem_rightPart.mp h)) hi.2

lemma IsNef.prod {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {h₁ : S₁.piece 1} {h₂ : S₂.piece 1}
    (hh₁ : S₁.IsNef h₁) (hh₂ : S₂.IsNef h₂) :
    (S₁.prod S₂).IsNef (prodClass h₁ h₂) :=
  hasConeRep_prod hh₁ hh₂

lemma IsAmple.prod {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    {h₁ : S₁.piece 1} {h₂ : S₂.piece 1}
    (hh₁ : S₁.IsAmple h₁) (hh₂ : S₂.IsAmple h₂) :
    (S₁.prod S₂).IsAmple (prodClass h₁ h₂) :=
  hasConeRep_prod hh₁ hh₂

end ProductFan

end SimplicialFan
