module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurgerMozesAlt
import PaperLib.GroupTheory.FreeGroup.HallSeparability
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness

/-!
# Ambient Burger–Mozes Complex and Non-Discreteness (`BurgerMozesComplex`)

Assembles the canonical ambient Burger–Mozes square complex `burgerMozesComplex f₀` and its
finite-index parity-preserving lattice `burgerMozesAmbient f₀ ≤ BMWGroup (burgerMozesComplex f₀)`
satisfying:

1. **Alternating local action**: every element of `burgerMozesAmbient f₀` induces an alternating
   local permutation at every vertex of both trees (`burgerMozesAmbient_localPerm₁_mem_alt`,
   `burgerMozesAmbient_localPerm₂_mem_alt`), and the point stabilizer at `1` surjects onto the full
   alternating group on both factors (`burgerMozesAmbient_localPerm₁_surj`,
   `burgerMozesAmbient_localPerm₂_surj`).
2. **Non-residually-finite witnesses on both factors**: explicit elements
   `bmWitness₁ f₀, bmWitness₂ f₀ ∈ burgerMozesAmbient f₀` that vanish in every finite quotient of
   `burgerMozesAmbient f₀` while acting nontrivially on `T₁` and `T₂` respectively.
3. **Non-discrete projections**: the vertex stabilizers of the projections of
   `burgerMozesAmbient f₀` to `Aut(T₁)` and `Aut(T₂)` are both infinite
   (`burgerMozesAmbient_proj₁_stab_infinite`, `burgerMozesAmbient_proj₂_stab_infinite`).
-/

@[expose] public section

open SimpleGraph

namespace Group.BurgerMozes

/-! ### 1. Local Permutation Surjectivity for `altGridComplex` -/

section AltGridSurj

lemma freeGroupParity_map {A B : Type*} (f : A → B) (u : FreeGroup A) :
    freeGroupParity B (FreeGroup.map f u) = freeGroupParity A u := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of a => simp only [FreeGroup.map.of, freeGroupParity_of]
  | inv_of a _ => simp only [map_inv, FreeGroup.map.of, freeGroupParity_of]
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- On `altGridComplex D₁`, the vertex stabilizer at `1` in `evenSubgroup` surjects onto the full
alternating group `alternatingGroup (GridA A₁ × Bool)` under `localPerm (freeCayleyColor _)`. -/
theorem altGridComplex_localPerm₁_surj {A₁ B₁ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁]
    (D₁ : BMWSquareComplex A₁ B₁) (hA₁ : 2 ≤ Fintype.card A₁) (hB₁ : 2 ≤ Fintype.card B₁)
    (σ : Equiv.Perm (GridA A₁ × Bool)) (hσ : σ ∈ alternatingGroup (GridA A₁ × Bool)) :
    ∃ g : BMWGroup (altGridComplex D₁ hA₁ hB₁),
      g ∈ BMWGroup.evenSubgroup (altGridComplex D₁ hA₁ hB₁) ∧
        BMWGroup.pr₁ (altGridComplex D₁ hA₁ hB₁) g 1 = 1 ∧
        localPerm (freeCayleyColor (GridA A₁))
          (BMWGroup.pr₁ (altGridComplex D₁ hA₁ hB₁) g) 1 = σ := by
  let D := altGridComplex D₁ hA₁ hB₁
  let φ : FreeGroup (GridB B₁) →* Equiv.Perm (GridA A₁ × Bool) :=
    FreeGroup.lift fun b ↦ D.stepPermA (b, true)
  let E : Subgroup (FreeGroup (GridB B₁)) := (freeGroupParity (GridB B₁)).ker
  let H : Subgroup (Equiv.Perm (GridA A₁ × Bool)) := E.map φ
  have hmem_of_H : ∀ τ ∈ H, ∃ g : BMWGroup D,
      g ∈ BMWGroup.evenSubgroup D ∧ BMWGroup.pr₁ D g 1 = 1 ∧
        localPerm (freeCayleyColor (GridA A₁)) (BMWGroup.pr₁ D g) 1 = τ := by
    rintro τ ⟨v, hv, rfl⟩
    refine ⟨BMWGroup.inr D v, inr_mem_evenSubgroup_of_parity D hv, BMWGroup.pr₁_inr_one v, ?_⟩
    exact localPerm_freeCayleyColor_pr₁_inr_one D v
  suffices hle : alternatingGroup (GridA A₁ × Bool) ≤ H from hmem_of_H σ (hle hσ)
  let e123 := permCongrMulEquiv (gridSplit123 A₁)
  let H' : Subgroup (Equiv.Perm ((A₁ × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool))) := H.map e123
  have hA_card : 2 ≤ Fintype.card (A₁ ⊕ GridIdx) := by
    rw [Fintype.card_sum]; omega
  let gA := altGen (X := A₁ ⊕ GridIdx) hA_card
  have hcol2 : ∀ ρ ∈ alternatingGroup ((A₁ ⊕ GridIdx) × Bool),
      (permCongrMulEquiv (gridSplit13 A₁)).symm (Equiv.Perm.sumCongr ρ 1) ∈ H := by
    let ψ : Equiv.Perm ((A₁ ⊕ GridIdx) × Bool) →* Equiv.Perm (GridA A₁ × Bool) :=
      (permCongrMulEquiv (gridSplit13 A₁)).symm.toMonoidHom.comp
        { toFun := fun ρ ↦ Equiv.Perm.sumCongr ρ 1
          map_one' := by ext x; cases x <;> rfl
          map_mul' := fun ρ₁ ρ₂ ↦ by ext x; cases x <;> rfl }
    suffices hsub : alternatingGroup ((A₁ ⊕ GridIdx) × Bool) ≤ H.comap ψ from fun ρ hρ ↦ hsub hρ
    rw [← closure_altGen_eq_alt hA_card, Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    let b_k : GridB B₁ := Sum.inr (Sum.inl (k, false))
    let b_0 : GridB B₁ := Sum.inr (Sum.inl (0, false))
    let v : FreeGroup (GridB B₁) := (FreeGroup.of b_k)⁻¹ * FreeGroup.of b_0
    have hvE : v ∈ E := by
      change freeGroupParity (GridB B₁) v = 1
      simp only [v, map_mul, map_inv, freeGroupParity_of]
      decide
    refine ⟨v, hvE, ?_⟩
    apply (permCongrMulEquiv (gridSplit13 A₁)).injective
    rw [permCongrMulEquiv_apply, show (permCongrMulEquiv (gridSplit13 A₁)) (ψ (gA k)) =
      Equiv.Perm.sumCongr (gA k) 1 from
      (permCongrMulEquiv (gridSplit13 A₁)).apply_symm_apply _]
    have hφv : φ v = (D.stepPermA (b_k, true))⁻¹ * D.stepPermA (b_0, true) := by
      simp [φ, v]
    rw [hφv, ← permCongrMulEquiv_apply, map_mul, map_inv, permCongrMulEquiv_apply,
      permCongrMulEquiv_apply]
    have hk := altGridComplexOf_stepPermA_col2 D₁ gA gA
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) k false true
    have h0 := altGridComplexOf_stepPermA_col2 D₁ gA gA
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) 0 false true
    change (gridSplit13 A₁).permCongr (D.stepPermA (b_k, true)) = _ at hk
    change (gridSplit13 A₁).permCongr (D.stepPermA (b_0, true)) = _ at h0
    rw [hk, h0, permPairComplex_stepPermA_false_true, permPairComplex_stepPermA_false_true,
      show gA 0 = 1 from altGen_zero hA_card]
    apply Equiv.ext
    rintro (x | y)
    · simp [Equiv.Perm.inv_def]
    · simp [Equiv.Perm.inv_def]
  have hcol3 : ∀ ρ ∈ alternatingGroup ((A₁ ⊕ GridIdx) × Bool),
      (permCongrMulEquiv (gridSplit12 A₁)).symm (Equiv.Perm.sumCongr ρ 1) ∈ H := by
    let ψ : Equiv.Perm ((A₁ ⊕ GridIdx) × Bool) →* Equiv.Perm (GridA A₁ × Bool) :=
      (permCongrMulEquiv (gridSplit12 A₁)).symm.toMonoidHom.comp
        { toFun := fun ρ ↦ Equiv.Perm.sumCongr ρ 1
          map_one' := by ext x; cases x <;> rfl
          map_mul' := fun ρ₁ ρ₂ ↦ by ext x; cases x <;> rfl }
    suffices hsub : alternatingGroup ((A₁ ⊕ GridIdx) × Bool) ≤ H.comap ψ from fun ρ hρ ↦ hsub hρ
    rw [← closure_altGen_eq_alt hA_card, Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    let c_k : GridB B₁ := Sum.inr (Sum.inr (k, false))
    let c_0 : GridB B₁ := Sum.inr (Sum.inr (0, false))
    let v : FreeGroup (GridB B₁) := (FreeGroup.of c_k)⁻¹ * FreeGroup.of c_0
    have hvE : v ∈ E := by
      change freeGroupParity (GridB B₁) v = 1
      simp only [v, map_mul, map_inv, freeGroupParity_of]
      decide
    refine ⟨v, hvE, ?_⟩
    apply (permCongrMulEquiv (gridSplit12 A₁)).injective
    rw [permCongrMulEquiv_apply, show (permCongrMulEquiv (gridSplit12 A₁)) (ψ (gA k)) =
      Equiv.Perm.sumCongr (gA k) 1 from
      (permCongrMulEquiv (gridSplit12 A₁)).apply_symm_apply _]
    have hφv : φ v = (D.stepPermA (c_k, true))⁻¹ * D.stepPermA (c_0, true) := by
      simp [φ, v]
    rw [hφv, ← permCongrMulEquiv_apply, map_mul, map_inv, permCongrMulEquiv_apply,
      permCongrMulEquiv_apply]
    have hk := altGridComplexOf_stepPermA_col3 D₁ gA gA
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) k false true
    have h0 := altGridComplexOf_stepPermA_col3 D₁ gA gA
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := B₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) 0 false true
    change (gridSplit12 A₁).permCongr (D.stepPermA (c_k, true)) = _ at hk
    change (gridSplit12 A₁).permCongr (D.stepPermA (c_0, true)) = _ at h0
    rw [hk, h0, permPairComplex_stepPermA_false_true, permPairComplex_stepPermA_false_true,
      show gA 0 = 1 from altGen_zero hA_card]
    apply Equiv.ext
    rintro (x | y)
    · simp [Equiv.Perm.inv_def]
    · simp [Equiv.Perm.inv_def]
  have hH' : alternatingGroup ((A₁ × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool)) ≤ H' := by
    apply alt_le_of_overlap (by rw [Fintype.card_prod, Fintype.card_bool]; omega)
    · intro τ hτ hfix3
      let π : GridA A₁ × Bool → GridA A₁ × Bool := e123.symm τ
      let ρ' : Equiv.Perm (((A₁ ⊕ GridIdx) × Bool) ⊕ (GridIdx × Bool)) :=
        permCongrMulEquiv (gridSplit12 A₁) (e123.symm τ)
      have hfix : ∀ y : GridIdx × Bool, ρ' (Sum.inr y) = Sum.inr y := by
        rintro ⟨i, s⟩
        have h1 : (gridSplit123 A₁).symm (Sum.inr (Sum.inr (i, s))) = (Sum.inr (Sum.inr i), s) :=
          rfl
        have h2 : (gridSplit12 A₁).symm (Sum.inr (i, s)) = (Sum.inr (Sum.inr i), s) := rfl
        change gridSplit12 A₁ ((gridSplit123 A₁).symm
          (τ (gridSplit123 A₁ ((gridSplit12 A₁).symm (Sum.inr (i, s)))))) = Sum.inr (i, s)
        rw [h2, show gridSplit123 A₁ (Sum.inr (Sum.inr i), s) = Sum.inr (Sum.inr (i, s)) from rfl,
          hfix3 (i, s), h1]
        rfl
      obtain ⟨ρ, hρeq⟩ := exists_sumCongr_one_of_fixes_inr ρ' hfix
      have hρ_alt : ρ ∈ alternatingGroup ((A₁ ⊕ GridIdx) × Bool) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        have hsign : Equiv.Perm.sign ρ' = 1 := by
          dsimp only [ρ']
          rw [permCongrMulEquiv_apply, Equiv.Perm.sign_permCongr]
          change Equiv.Perm.sign ((gridSplit123 A₁).symm.permCongr τ) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact (Equiv.Perm.mem_alternatingGroup).mp hτ
        rw [hρeq, Equiv.Perm.sign_sumCongr, map_one, mul_one] at hsign
        exact hsign
      have heq_pre : e123.symm τ =
          (permCongrMulEquiv (gridSplit12 A₁)).symm (Equiv.Perm.sumCongr ρ 1) := by
        apply (permCongrMulEquiv (gridSplit12 A₁)).injective
        rw [(permCongrMulEquiv (gridSplit12 A₁)).apply_symm_apply]
        exact hρeq
      refine ⟨e123.symm τ, ?_, e123.apply_symm_apply τ⟩
      rw [heq_pre]
      exact hcol3 ρ hρ_alt
    · intro τ hτ hfix2
      let ρ' : Equiv.Perm (((A₁ ⊕ GridIdx) × Bool) ⊕ (GridIdx × Bool)) :=
        permCongrMulEquiv (gridSplit13 A₁) (e123.symm τ)
      have hfix : ∀ y : GridIdx × Bool, ρ' (Sum.inr y) = Sum.inr y := by
        rintro ⟨i, s⟩
        have h1 : (gridSplit123 A₁).symm (Sum.inr (Sum.inl (i, s))) = (Sum.inr (Sum.inl i), s) :=
          rfl
        have h2 : (gridSplit13 A₁).symm (Sum.inr (i, s)) = (Sum.inr (Sum.inl i), s) := rfl
        change gridSplit13 A₁ ((gridSplit123 A₁).symm
          (τ (gridSplit123 A₁ ((gridSplit13 A₁).symm (Sum.inr (i, s)))))) = Sum.inr (i, s)
        rw [h2, show gridSplit123 A₁ (Sum.inr (Sum.inl i), s) = Sum.inr (Sum.inl (i, s)) from rfl,
          hfix2 (i, s), h1]
        rfl
      obtain ⟨ρ, hρeq⟩ := exists_sumCongr_one_of_fixes_inr ρ' hfix
      have hρ_alt : ρ ∈ alternatingGroup ((A₁ ⊕ GridIdx) × Bool) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        have hsign : Equiv.Perm.sign ρ' = 1 := by
          dsimp only [ρ']
          rw [permCongrMulEquiv_apply, Equiv.Perm.sign_permCongr]
          change Equiv.Perm.sign ((gridSplit123 A₁).symm.permCongr τ) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact (Equiv.Perm.mem_alternatingGroup).mp hτ
        rw [hρeq, Equiv.Perm.sign_sumCongr, map_one, mul_one] at hsign
        exact hsign
      have heq_pre : e123.symm τ =
          (permCongrMulEquiv (gridSplit13 A₁)).symm (Equiv.Perm.sumCongr ρ 1) := by
        apply (permCongrMulEquiv (gridSplit13 A₁)).injective
        rw [(permCongrMulEquiv (gridSplit13 A₁)).apply_symm_apply]
        exact hρeq
      refine ⟨e123.symm τ, ?_, e123.apply_symm_apply τ⟩
      rw [heq_pre]
      exact hcol2 ρ hρ_alt
  intro τ hτ
  have hτ' : e123 τ ∈ alternatingGroup ((A₁ × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool)) := by
    rw [Equiv.Perm.mem_alternatingGroup, permCongrMulEquiv_apply, Equiv.Perm.sign_permCongr]
    exact (Equiv.Perm.mem_alternatingGroup).mp hτ
  rcases hH' hτ' with ⟨τ₀, hτ₀, heq⟩
  rwa [e123.injective heq] at hτ₀

/-- Symmetric statement on the second tree: on `altGridComplex D₁`, the vertex stabilizer at `1` in
`evenSubgroup` surjects onto `alternatingGroup (GridB B₁ × Bool)` under
`localPerm (freeCayleyColor _)`. -/
theorem altGridComplex_localPerm₂_surj {A₁ B₁ : Type*}
    [Fintype A₁] [Fintype B₁] [DecidableEq B₁]
    (D₁ : BMWSquareComplex A₁ B₁) (hA₁ : 2 ≤ Fintype.card A₁) (hB₁ : 2 ≤ Fintype.card B₁)
    (σ : Equiv.Perm (GridB B₁ × Bool)) (hσ : σ ∈ alternatingGroup (GridB B₁ × Bool)) :
    ∃ g : BMWGroup (altGridComplex D₁ hA₁ hB₁),
      g ∈ BMWGroup.evenSubgroup (altGridComplex D₁ hA₁ hB₁) ∧
        BMWGroup.pr₂ (altGridComplex D₁ hA₁ hB₁) g 1 = 1 ∧
        localPerm (freeCayleyColor (GridB B₁))
          (BMWGroup.pr₂ (altGridComplex D₁ hA₁ hB₁) g) 1 = σ := by
  let D := altGridComplex D₁ hA₁ hB₁
  let φ : FreeGroup (GridA A₁) →* Equiv.Perm (GridB B₁ × Bool) :=
    FreeGroup.lift fun a ↦ D.symm.stepPermA (a, true)
  let E : Subgroup (FreeGroup (GridA A₁)) := (freeGroupParity (GridA A₁)).ker
  let H : Subgroup (Equiv.Perm (GridB B₁ × Bool)) := E.map φ
  have hmem_of_H : ∀ τ ∈ H, ∃ g : BMWGroup D,
      g ∈ BMWGroup.evenSubgroup D ∧ BMWGroup.pr₂ D g 1 = 1 ∧
        localPerm (freeCayleyColor (GridB B₁)) (BMWGroup.pr₂ D g) 1 = τ := by
    rintro τ ⟨u, hu, rfl⟩
    refine ⟨BMWGroup.inl D u, inl_mem_evenSubgroup_of_parity D hu, BMWGroup.pr₂_inl_one u, ?_⟩
    change localPerm (freeCayleyColor (GridB B₁))
      (BMWGroup.pr₁ D.symm (BMWGroup.symmEquiv D (BMWGroup.inl D u))) 1 = φ u
    rw [BMWGroup.symmEquiv_inl]
    exact localPerm_freeCayleyColor_pr₁_inr_one D.symm u
  suffices hle : alternatingGroup (GridB B₁ × Bool) ≤ H from hmem_of_H σ (hle hσ)
  let e123 := permCongrMulEquiv (gridSplit123 B₁)
  let H' : Subgroup (Equiv.Perm ((B₁ × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool))) := H.map e123
  have hB_card : 2 ≤ Fintype.card (B₁ ⊕ GridIdx) := by
    rw [Fintype.card_sum]; omega
  let gB := altGen (X := B₁ ⊕ GridIdx) hB_card
  have hrow2 : ∀ ρ ∈ alternatingGroup ((B₁ ⊕ GridIdx) × Bool),
      (permCongrMulEquiv (gridSplit12 B₁)).symm (Equiv.Perm.sumCongr ρ 1) ∈ H := by
    let ψ : Equiv.Perm ((B₁ ⊕ GridIdx) × Bool) →* Equiv.Perm (GridB B₁ × Bool) :=
      (permCongrMulEquiv (gridSplit12 B₁)).symm.toMonoidHom.comp
        { toFun := fun ρ ↦ Equiv.Perm.sumCongr ρ 1
          map_one' := by ext x; cases x <;> rfl
          map_mul' := fun ρ₁ ρ₂ ↦ by ext x; cases x <;> rfl }
    suffices hsub : alternatingGroup ((B₁ ⊕ GridIdx) × Bool) ≤ H.comap ψ from fun ρ hρ ↦ hsub hρ
    rw [← closure_altGen_eq_alt hB_card, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    let a_j : GridA A₁ := Sum.inr (Sum.inl (j, false))
    let a_0 : GridA A₁ := Sum.inr (Sum.inl (0, false))
    let u : FreeGroup (GridA A₁) := (FreeGroup.of a_j)⁻¹ * FreeGroup.of a_0
    have huE : u ∈ E := by
      change freeGroupParity (GridA A₁) u = 1
      simp only [u, map_mul, map_inv, freeGroupParity_of]
      decide
    refine ⟨u, huE, ?_⟩
    apply (permCongrMulEquiv (gridSplit12 B₁)).injective
    rw [permCongrMulEquiv_apply, show (permCongrMulEquiv (gridSplit12 B₁)) (ψ (gB j)) =
      Equiv.Perm.sumCongr (gB j) 1 from
      (permCongrMulEquiv (gridSplit12 B₁)).apply_symm_apply _]
    have hφu : φ u = (D.symm.stepPermA (a_j, true))⁻¹ * D.symm.stepPermA (a_0, true) := by
      simp [φ, u]
    rw [hφu, ← permCongrMulEquiv_apply, map_mul, map_inv, permCongrMulEquiv_apply,
      permCongrMulEquiv_apply]
    have hj := altGridComplexOf_symm_stepPermA_row2 D₁
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) gB gB j false true
    have h0 := altGridComplexOf_symm_stepPermA_row2 D₁
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) gB gB 0 false true
    change (gridSplit12 B₁).permCongr (D.symm.stepPermA (a_j, true)) = _ at hj
    change (gridSplit12 B₁).permCongr (D.symm.stepPermA (a_0, true)) = _ at h0
    rw [hj, h0, permPairComplex_stepPermA_false_true, permPairComplex_stepPermA_false_true,
      show gB 0 = 1 from altGen_zero hB_card]
    apply Equiv.ext
    rintro (x | y)
    · simp [Equiv.Perm.inv_def]
    · simp [Equiv.Perm.inv_def]
  have hrow3 : ∀ ρ ∈ alternatingGroup ((B₁ ⊕ GridIdx) × Bool),
      (permCongrMulEquiv (gridSplit13 B₁)).symm (Equiv.Perm.sumCongr ρ 1) ∈ H := by
    let ψ : Equiv.Perm ((B₁ ⊕ GridIdx) × Bool) →* Equiv.Perm (GridB B₁ × Bool) :=
      (permCongrMulEquiv (gridSplit13 B₁)).symm.toMonoidHom.comp
        { toFun := fun ρ ↦ Equiv.Perm.sumCongr ρ 1
          map_one' := by ext x; cases x <;> rfl
          map_mul' := fun ρ₁ ρ₂ ↦ by ext x; cases x <;> rfl }
    suffices hsub : alternatingGroup ((B₁ ⊕ GridIdx) × Bool) ≤ H.comap ψ from fun ρ hρ ↦ hsub hρ
    rw [← closure_altGen_eq_alt hB_card, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    let a_j : GridA A₁ := Sum.inr (Sum.inr (j, false))
    let a_0 : GridA A₁ := Sum.inr (Sum.inr (0, false))
    let u : FreeGroup (GridA A₁) := (FreeGroup.of a_j)⁻¹ * FreeGroup.of a_0
    have huE : u ∈ E := by
      change freeGroupParity (GridA A₁) u = 1
      simp only [u, map_mul, map_inv, freeGroupParity_of]
      decide
    refine ⟨u, huE, ?_⟩
    apply (permCongrMulEquiv (gridSplit13 B₁)).injective
    rw [permCongrMulEquiv_apply, show (permCongrMulEquiv (gridSplit13 B₁)) (ψ (gB j)) =
      Equiv.Perm.sumCongr (gB j) 1 from
      (permCongrMulEquiv (gridSplit13 B₁)).apply_symm_apply _]
    have hφu : φ u = (D.symm.stepPermA (a_j, true))⁻¹ * D.symm.stepPermA (a_0, true) := by
      simp [φ, u]
    rw [hφu, ← permCongrMulEquiv_apply, map_mul, map_inv, permCongrMulEquiv_apply,
      permCongrMulEquiv_apply]
    have hj := altGridComplexOf_symm_stepPermA_row3 D₁
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) gB gB j false true
    have h0 := altGridComplexOf_symm_stepPermA_row3 D₁
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega))
      (altGen (X := A₁ ⊕ GridIdx) (by rw [Fintype.card_sum]; omega)) gB gB 0 false true
    change (gridSplit13 B₁).permCongr (D.symm.stepPermA (a_j, true)) = _ at hj
    change (gridSplit13 B₁).permCongr (D.symm.stepPermA (a_0, true)) = _ at h0
    rw [hj, h0, permPairComplex_stepPermA_false_true, permPairComplex_stepPermA_false_true,
      show gB 0 = 1 from altGen_zero hB_card]
    apply Equiv.ext
    rintro (x | y)
    · simp [Equiv.Perm.inv_def]
    · simp [Equiv.Perm.inv_def]
  have hH' : alternatingGroup ((B₁ × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool)) ≤ H' := by
    apply alt_le_of_overlap (by rw [Fintype.card_prod, Fintype.card_bool]; omega)
    · intro τ hτ hfix3
      let ρ' : Equiv.Perm (((B₁ ⊕ GridIdx) × Bool) ⊕ (GridIdx × Bool)) :=
        permCongrMulEquiv (gridSplit12 B₁) (e123.symm τ)
      have hfix : ∀ y : GridIdx × Bool, ρ' (Sum.inr y) = Sum.inr y := by
        rintro ⟨i, s⟩
        have h1 : (gridSplit123 B₁).symm (Sum.inr (Sum.inr (i, s))) = (Sum.inr (Sum.inr i), s) :=
          rfl
        have h2 : (gridSplit12 B₁).symm (Sum.inr (i, s)) = (Sum.inr (Sum.inr i), s) := rfl
        change gridSplit12 B₁ ((gridSplit123 B₁).symm
          (τ (gridSplit123 B₁ ((gridSplit12 B₁).symm (Sum.inr (i, s)))))) = Sum.inr (i, s)
        rw [h2, show gridSplit123 B₁ (Sum.inr (Sum.inr i), s) = Sum.inr (Sum.inr (i, s)) from rfl,
          hfix3 (i, s), h1]
        rfl
      obtain ⟨ρ, hρeq⟩ := exists_sumCongr_one_of_fixes_inr ρ' hfix
      have hρ_alt : ρ ∈ alternatingGroup ((B₁ ⊕ GridIdx) × Bool) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        have hsign : Equiv.Perm.sign ρ' = 1 := by
          dsimp only [ρ']
          rw [permCongrMulEquiv_apply, Equiv.Perm.sign_permCongr]
          change Equiv.Perm.sign ((gridSplit123 B₁).symm.permCongr τ) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact (Equiv.Perm.mem_alternatingGroup).mp hτ
        rw [hρeq, Equiv.Perm.sign_sumCongr, map_one, mul_one] at hsign
        exact hsign
      have heq_pre : e123.symm τ =
          (permCongrMulEquiv (gridSplit12 B₁)).symm (Equiv.Perm.sumCongr ρ 1) := by
        apply (permCongrMulEquiv (gridSplit12 B₁)).injective
        rw [(permCongrMulEquiv (gridSplit12 B₁)).apply_symm_apply]
        exact hρeq
      refine ⟨e123.symm τ, ?_, e123.apply_symm_apply τ⟩
      rw [heq_pre]
      exact hrow2 ρ hρ_alt
    · intro τ hτ hfix2
      let ρ' : Equiv.Perm (((B₁ ⊕ GridIdx) × Bool) ⊕ (GridIdx × Bool)) :=
        permCongrMulEquiv (gridSplit13 B₁) (e123.symm τ)
      have hfix : ∀ y : GridIdx × Bool, ρ' (Sum.inr y) = Sum.inr y := by
        rintro ⟨i, s⟩
        have h1 : (gridSplit123 B₁).symm (Sum.inr (Sum.inl (i, s))) = (Sum.inr (Sum.inl i), s) :=
          rfl
        have h2 : (gridSplit13 B₁).symm (Sum.inr (i, s)) = (Sum.inr (Sum.inl i), s) := rfl
        change gridSplit13 B₁ ((gridSplit123 B₁).symm
          (τ (gridSplit123 B₁ ((gridSplit13 B₁).symm (Sum.inr (i, s)))))) = Sum.inr (i, s)
        rw [h2, show gridSplit123 B₁ (Sum.inr (Sum.inl i), s) = Sum.inr (Sum.inl (i, s)) from rfl,
          hfix2 (i, s), h1]
        rfl
      obtain ⟨ρ, hρeq⟩ := exists_sumCongr_one_of_fixes_inr ρ' hfix
      have hρ_alt : ρ ∈ alternatingGroup ((B₁ ⊕ GridIdx) × Bool) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        have hsign : Equiv.Perm.sign ρ' = 1 := by
          dsimp only [ρ']
          rw [permCongrMulEquiv_apply, Equiv.Perm.sign_permCongr]
          change Equiv.Perm.sign ((gridSplit123 B₁).symm.permCongr τ) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact (Equiv.Perm.mem_alternatingGroup).mp hτ
        rw [hρeq, Equiv.Perm.sign_sumCongr, map_one, mul_one] at hsign
        exact hsign
      have heq_pre : e123.symm τ =
          (permCongrMulEquiv (gridSplit13 B₁)).symm (Equiv.Perm.sumCongr ρ 1) := by
        apply (permCongrMulEquiv (gridSplit13 B₁)).injective
        rw [(permCongrMulEquiv (gridSplit13 B₁)).apply_symm_apply]
        exact hρeq
      refine ⟨e123.symm τ, ?_, e123.apply_symm_apply τ⟩
      rw [heq_pre]
      exact hrow3 ρ hρ_alt
  intro τ hτ
  have hτ' : e123 τ ∈ alternatingGroup ((B₁ × Bool) ⊕ (GridIdx × Bool) ⊕ (GridIdx × Bool)) := by
    rw [Equiv.Perm.mem_alternatingGroup, permCongrMulEquiv_apply, Equiv.Perm.sign_permCongr]
    exact (Equiv.Perm.mem_alternatingGroup).mp hτ
  rcases hH' hτ' with ⟨τ₀, hτ₀, heq⟩
  rwa [e123.injective heq] at hτ₀

end AltGridSurj

/-! ### 2. The Canonical Ambient Burger–Mozes Complex and Lattice -/

section BurgerMozesAmbient

/-- Base horizontal generator alphabet containing `nonRFComplex`, `nonRFComplex.symm`, and a
commuting pad block. -/
abbrev BaseA : Type := A5 ⊕ (Option A5 ⊕ Unit)

/-- Base vertical generator alphabet parametrized by `f₀ : ℕ` to ensure arbitrary target rank. -/
abbrev BaseB (f₀ : ℕ) : Type := Option A5 ⊕ (A5 ⊕ Fin (f₀ + 1))

/-- Block-diagonal base square complex combining `nonRFComplex`, `nonRFComplex.symm`, and a
rank-padding trivial block. -/
noncomputable def baseComplex (f₀ : ℕ) : BMWSquareComplex BaseA (BaseB f₀) :=
  blockDiag nonRFComplex (blockDiag nonRFComplex.symm (idComplex Unit (Fin (f₀ + 1))))

/-- Sign-corrected base complex whose horizontal and vertical local steps are all even. -/
noncomputable def evenBaseComplex (f₀ : ℕ) :
    BMWSquareComplex (Option BaseA) (Option (BaseB f₀)) :=
  signFixComplex (baseComplex f₀)

/-- Horizontal alphabet of the canonical Burger–Mozes square complex (`|BMA| = 135 ≥ 3`). -/
abbrev BMA : Type := GridA (Option BaseA)

/-- Vertical alphabet of the canonical Burger–Mozes square complex (`|BMB f₀| = f₀ + 135`). -/
abbrev BMB (f₀ : ℕ) : Type := GridB (Option (BaseB f₀))

instance instDecidableEqBMA : DecidableEq BMA :=
  inferInstanceAs (DecidableEq (Option BaseA ⊕ GridIdx ⊕ GridIdx))

instance instDecidableEqBMB (f₀ : ℕ) : DecidableEq (BMB f₀) :=
  inferInstanceAs (DecidableEq (Option (BaseB f₀) ⊕ GridIdx ⊕ GridIdx))

instance instDecidableEqBMABool : DecidableEq (BMA × Bool) :=
  @instDecidableEqProd BMA Bool instDecidableEqBMA inferInstance

instance instDecidableEqBMBBool (f₀ : ℕ) : DecidableEq (BMB f₀ × Bool) :=
  @instDecidableEqProd (BMB f₀) Bool (instDecidableEqBMB f₀) inferInstance

lemma two_le_card_option_baseA : 2 ≤ Fintype.card (Option BaseA) := by
  simp only [BaseA, Fintype.card_option, Fintype.card_sum, Fintype.card_unit, card_A5]
  omega

lemma two_le_card_option_baseB (f₀ : ℕ) : 2 ≤ Fintype.card (Option (BaseB f₀)) := by
  simp only [BaseB, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, card_A5]
  omega

lemma card_BMA : Fintype.card BMA = 135 := by
  change Fintype.card (GridA (Option BaseA)) = 135
  rw [card_gridA]
  simp only [BaseA, Fintype.card_option, Fintype.card_sum, Fintype.card_unit, card_A5]

lemma card_BMB (f₀ : ℕ) : Fintype.card (BMB f₀) = f₀ + 135 := by
  change Fintype.card (GridB (Option (BaseB f₀))) = f₀ + 135
  rw [card_gridB]
  simp only [BaseB, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, card_A5]
  omega

lemma card_BMA_ge : 3 ≤ Fintype.card BMA := by
  rw [card_BMA]
  omega

lemma card_BMB_ge (f₀ : ℕ) : f₀ + 3 ≤ Fintype.card (BMB f₀) := by
  rw [card_BMB]
  omega

/-- The canonical Burger–Mozes BMW square complex parametrized by `f₀ : ℕ`. -/
noncomputable def burgerMozesComplex (f₀ : ℕ) : BMWSquareComplex BMA (BMB f₀) :=
  altGridComplex (evenBaseComplex f₀) two_le_card_option_baseA (two_le_card_option_baseB f₀)

/-- The canonical ambient parity-preserving Burger–Mozes tree-product lattice `Γ₀(f₀)`. -/
noncomputable abbrev burgerMozesAmbient (f₀ : ℕ) :
    Subgroup (BMWGroup (burgerMozesComplex f₀)) :=
  BMWGroup.evenSubgroup (burgerMozesComplex f₀)

lemma burgerMozesAmbient_fg (f₀ : ℕ) : Group.FG (burgerMozesAmbient f₀) :=
  Subgroup.fg_of_index_ne_zero (burgerMozesAmbient f₀)

theorem burgerMozesAmbient_localPerm₁_mem_alt (f₀ : ℕ)
    (g : burgerMozesAmbient f₀) (u : FreeGroup BMA) :
    localPerm (freeCayleyColor BMA) (BMWGroup.pr₁ (burgerMozesComplex f₀) g.1) u ∈
      alternatingGroup (BMA × Bool) :=
  localPerm_mem_alternatingGroup_of_even_stepPermA (burgerMozesComplex f₀)
    (altGridComplex_stepPermA_mem_alt (evenBaseComplex f₀) _ _
      (signFixComplex_stepPermA_mem_alt (baseComplex f₀)))
    g.2 u

theorem burgerMozesAmbient_localPerm₂_mem_alt (f₀ : ℕ)
    (g : burgerMozesAmbient f₀) (v : FreeGroup (BMB f₀)) :
    localPerm (freeCayleyColor (BMB f₀)) (BMWGroup.pr₂ (burgerMozesComplex f₀) g.1) v ∈
      alternatingGroup (BMB f₀ × Bool) :=
  localPerm_mem_alternatingGroup_of_even_stepPermA (burgerMozesComplex f₀).symm
    (altGridComplex_symm_stepPermA_mem_alt (evenBaseComplex f₀) _ _
      (signFixComplex_symm_stepPermA_mem_alt (baseComplex f₀)))
    (BMWGroup.symmEquiv_mem_evenSubgroup g.2) v

theorem burgerMozesAmbient_localPerm₁_surj (f₀ : ℕ)
    (σ : Equiv.Perm (BMA × Bool)) (hσ : σ ∈ alternatingGroup (BMA × Bool)) :
    ∃ g : burgerMozesAmbient f₀,
      BMWGroup.pr₁ (burgerMozesComplex f₀) g.1 1 = 1 ∧
        localPerm (freeCayleyColor BMA) (BMWGroup.pr₁ (burgerMozesComplex f₀) g.1) 1 = σ := by
  obtain ⟨g, hg, h1, hloc⟩ := altGridComplex_localPerm₁_surj (evenBaseComplex f₀)
    two_le_card_option_baseA (two_le_card_option_baseB f₀) σ hσ
  exact ⟨⟨g, hg⟩, h1, hloc⟩

theorem burgerMozesAmbient_localPerm₂_surj (f₀ : ℕ)
    (σ : Equiv.Perm (BMB f₀ × Bool)) (hσ : σ ∈ alternatingGroup (BMB f₀ × Bool)) :
    ∃ g : burgerMozesAmbient f₀,
      BMWGroup.pr₂ (burgerMozesComplex f₀) g.1 1 = 1 ∧
        localPerm (freeCayleyColor (BMB f₀)) (BMWGroup.pr₂ (burgerMozesComplex f₀) g.1) 1 = σ := by
  obtain ⟨g, hg, h1, hloc⟩ := altGridComplex_localPerm₂_surj (evenBaseComplex f₀)
    two_le_card_option_baseA (two_le_card_option_baseB f₀) σ hσ
  exact ⟨⟨g, hg⟩, h1, hloc⟩

theorem burgerMozesAmbient_isFreeCocompactTreeProductAction (f₀ : ℕ) :
    IsFreeCocompactTreeProductAction (freeCayleyTree BMA) (freeCayleyTree (BMB f₀))
      (2 * Fintype.card BMA) (2 * Fintype.card (BMB f₀))
      ((BMWGroup.pr₁ (burgerMozesComplex f₀)).comp (burgerMozesAmbient f₀).subtype)
      ((BMWGroup.pr₂ (burgerMozesComplex f₀)).comp (burgerMozesAmbient f₀).subtype) :=
  BMWGroup.isFreeCocompactTreeProductAction_evenSubgroup (D := burgerMozesComplex f₀)
    (by have := card_BMA_ge; omega) (by have := card_BMB_ge f₀; omega)

theorem burgerMozesAmbient_proj₁_evenTrans (f₀ : ℕ) (u : FreeGroup BMA)
    (hu : freeGroupParity BMA u = 1) :
    ∃ g : burgerMozesAmbient f₀, BMWGroup.pr₁ (burgerMozesComplex f₀) g.1 1 = u :=
  ⟨⟨BMWGroup.inl (burgerMozesComplex f₀) u, inl_mem_evenSubgroup_of_parity _ hu⟩, by
    rw [BMWGroup.pr₁_inl, mul_one]⟩

theorem burgerMozesAmbient_proj₂_evenTrans (f₀ : ℕ) (v : FreeGroup (BMB f₀))
    (hv : freeGroupParity (BMB f₀) v = 1) :
    ∃ g : burgerMozesAmbient f₀, BMWGroup.pr₂ (burgerMozesComplex f₀) g.1 1 = v :=
  ⟨⟨BMWGroup.inr (burgerMozesComplex f₀) v, inr_mem_evenSubgroup_of_parity _ hv⟩, by
    rw [BMWGroup.pr₂_inr, mul_one]⟩

end BurgerMozesAmbient

/-! ### 3. Non-Residually-Finite Witnesses on Both Factors -/

section NonRFWitnesses

/-- Embedding of `BMWGroup nonRFComplex` into `BMWGroup (burgerMozesComplex f₀)` whose witness
acts nontrivially on the second tree `freeCayleyTree (BMB f₀)`. -/
noncomputable def embedNonRF₂ (f₀ : ℕ) :
    BMWGroup nonRFComplex →* BMWGroup (burgerMozesComplex f₀) :=
  BMWGroup.mapHom
    (fun a : A5 ↦ (Sum.inl (some (Sum.inl a)) : BMA))
    (fun b : Option A5 ↦ (Sum.inl (some (Sum.inl b)) : BMB f₀))
    (fun _ _ ↦ rfl)

/-- Embedding of `BMWGroup nonRFComplex.symm` into `BMWGroup (burgerMozesComplex f₀)` whose witness
acts nontrivially on the first tree `freeCayleyTree BMA`. -/
noncomputable def embedNonRF₁ (f₀ : ℕ) :
    BMWGroup nonRFComplex.symm →* BMWGroup (burgerMozesComplex f₀) :=
  BMWGroup.mapHom
    (fun a : Option A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl a))) : BMA))
    (fun b : A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl b))) : BMB f₀))
    (fun _ _ ↦ rfl)

lemma embedNonRF₂_witness_mem (f₀ : ℕ) :
    embedNonRF₂ f₀ nonRFWitness ∈ burgerMozesAmbient f₀ := by
  have h0 := nonRFWitness_mem_evenSubgroup
  change (freeGroupParity A5 (BMWGroup.pr₁ nonRFComplex nonRFWitness 1),
    freeGroupParity (Option A5) (BMWGroup.pr₂ nonRFComplex nonRFWitness 1)) = (1, 1) at h0
  change (freeGroupParity BMA
      (BMWGroup.pr₁ (burgerMozesComplex f₀) (embedNonRF₂ f₀ nonRFWitness) 1),
    freeGroupParity (BMB f₀)
      (BMWGroup.pr₂ (burgerMozesComplex f₀) (embedNonRF₂ f₀ nonRFWitness) 1)) = (1, 1)
  have h1 := BMWGroup.pr₁_mapHom (D₁ := nonRFComplex) (D₂ := burgerMozesComplex f₀)
    (fun a : A5 ↦ (Sum.inl (some (Sum.inl a)) : BMA))
    (fun b : Option A5 ↦ (Sum.inl (some (Sum.inl b)) : BMB f₀))
    (fun _ _ ↦ rfl) nonRFWitness 1
  have h2 := BMWGroup.pr₂_mapHom (D₁ := nonRFComplex) (D₂ := burgerMozesComplex f₀)
    (fun a : A5 ↦ (Sum.inl (some (Sum.inl a)) : BMA))
    (fun b : Option A5 ↦ (Sum.inl (some (Sum.inl b)) : BMB f₀))
    (fun _ _ ↦ rfl) nonRFWitness 1
  simp only [map_one] at h1 h2
  change BMWGroup.pr₁ (burgerMozesComplex f₀) (embedNonRF₂ f₀ nonRFWitness) 1 = _ at h1
  change BMWGroup.pr₂ (burgerMozesComplex f₀) (embedNonRF₂ f₀ nonRFWitness) 1 = _ at h2
  rw [h1, h2, freeGroupParity_map, freeGroupParity_map]
  exact h0

lemma embedNonRF₁_witness_mem (f₀ : ℕ) :
    embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness) ∈ burgerMozesAmbient f₀ := by
  have h0 := nonRFWitness_mem_evenSubgroup
  change (freeGroupParity A5 (BMWGroup.pr₁ nonRFComplex nonRFWitness 1),
    freeGroupParity (Option A5) (BMWGroup.pr₂ nonRFComplex nonRFWitness 1)) = (1, 1) at h0
  change (freeGroupParity BMA
      (BMWGroup.pr₁ (burgerMozesComplex f₀)
        (embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness)) 1),
    freeGroupParity (BMB f₀)
      (BMWGroup.pr₂ (burgerMozesComplex f₀)
        (embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness)) 1)) = (1, 1)
  have h1 := BMWGroup.pr₁_mapHom (D₁ := nonRFComplex.symm) (D₂ := burgerMozesComplex f₀)
    (fun a : Option A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl a))) : BMA))
    (fun b : A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl b))) : BMB f₀))
    (fun _ _ ↦ rfl) (BMWGroup.symmEquiv nonRFComplex nonRFWitness) 1
  have h2 := BMWGroup.pr₂_mapHom (D₁ := nonRFComplex.symm) (D₂ := burgerMozesComplex f₀)
    (fun a : Option A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl a))) : BMA))
    (fun b : A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl b))) : BMB f₀))
    (fun _ _ ↦ rfl) (BMWGroup.symmEquiv nonRFComplex nonRFWitness) 1
  simp only [map_one] at h1 h2
  change BMWGroup.pr₁ (burgerMozesComplex f₀)
    (embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness)) 1 = _ at h1
  change BMWGroup.pr₂ (burgerMozesComplex f₀)
    (embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness)) 1 = _ at h2
  rw [h1, h2, freeGroupParity_map, freeGroupParity_map, BMWGroup.pr₂_symmEquiv_one]
  exact Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)

/-- Non-residually-finite witness in `burgerMozesAmbient f₀` acting nontrivially on `T₂`. -/
noncomputable def bmWitness₂ (f₀ : ℕ) : burgerMozesAmbient f₀ :=
  ⟨embedNonRF₂ f₀ nonRFWitness, embedNonRF₂_witness_mem f₀⟩

@[simp] lemma bmWitness₂_coe (f₀ : ℕ) :
    (bmWitness₂ f₀ : BMWGroup (burgerMozesComplex f₀)) = embedNonRF₂ f₀ nonRFWitness := rfl

/-- Non-residually-finite witness in `burgerMozesAmbient f₀` acting nontrivially on `T₁`. -/
noncomputable def bmWitness₁ (f₀ : ℕ) : burgerMozesAmbient f₀ :=
  ⟨embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness), embedNonRF₁_witness_mem f₀⟩

@[simp] lemma bmWitness₁_coe (f₀ : ℕ) :
    (bmWitness₁ f₀ : BMWGroup (burgerMozesComplex f₀)) =
      embedNonRF₁ f₀ (BMWGroup.symmEquiv nonRFComplex nonRFWitness) := rfl

private lemma freeGroup_map_ne_one_of_injective {α β : Type*} [Inhabited α]
    (f : α → β) (hf : Function.Injective f) {u : FreeGroup α} (hu : u ≠ 1) :
    FreeGroup.map f u ≠ 1 := by
  let g : β → α := Function.invFun f
  have hgf : ∀ a : α, g (f a) = a := fun a ↦ Function.leftInverse_invFun hf a
  have hcomp : FreeGroup.map g (FreeGroup.map f u) = u := by
    clear hu
    induction u using FreeGroup.induction_on with
    | one => simp
    | of a => simp [hgf]
    | inv_of a _ => simp [hgf]
    | mul x y hx hy => simp [map_mul, hx, hy]
  intro h1
  rw [h1, map_one] at hcomp
  exact hu hcomp.symm

theorem pr₂_bmWitness₂_one_ne_one (f₀ : ℕ) :
    BMWGroup.pr₂ (burgerMozesComplex f₀) (bmWitness₂ f₀).1 1 ≠ 1 := by
  have h2 := BMWGroup.pr₂_mapHom (D₁ := nonRFComplex) (D₂ := burgerMozesComplex f₀)
    (fun a : A5 ↦ (Sum.inl (some (Sum.inl a)) : BMA))
    (fun b : Option A5 ↦ (Sum.inl (some (Sum.inl b)) : BMB f₀))
    (fun _ _ ↦ rfl) nonRFWitness 1
  simp only [map_one] at h2
  change BMWGroup.pr₂ (burgerMozesComplex f₀) (bmWitness₂ f₀).1 1 = _ at h2
  rw [h2]
  exact freeGroup_map_ne_one_of_injective
    (fun b : Option A5 ↦ (Sum.inl (some (Sum.inl b)) : BMB f₀))
    (fun _ _ h ↦ Sum.inl.inj (Option.some.inj (Sum.inl.inj h)))
    pr₂_nonRFWitness_one_ne_one

theorem pr₁_bmWitness₁_one_ne_one (f₀ : ℕ) :
    BMWGroup.pr₁ (burgerMozesComplex f₀) (bmWitness₁ f₀).1 1 ≠ 1 := by
  have h1 := BMWGroup.pr₁_mapHom (D₁ := nonRFComplex.symm) (D₂ := burgerMozesComplex f₀)
    (fun a : Option A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl a))) : BMA))
    (fun b : A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl b))) : BMB f₀))
    (fun _ _ ↦ rfl) (BMWGroup.symmEquiv nonRFComplex nonRFWitness) 1
  simp only [map_one] at h1
  change BMWGroup.pr₁ (burgerMozesComplex f₀) (bmWitness₁ f₀).1 1 = _ at h1
  rw [h1]
  exact freeGroup_map_ne_one_of_injective
    (fun a : Option A5 ↦ (Sum.inl (some (Sum.inr (Sum.inl a))) : BMA))
    (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Option.some.inj (Sum.inl.inj h))))
    pr₂_nonRFWitness_one_ne_one

theorem bmWitness₂_ne_one (f₀ : ℕ) : bmWitness₂ f₀ ≠ 1 := by
  intro h
  have h1 : (bmWitness₂ f₀).1 = 1 := congrArg Subtype.val h
  exact pr₂_bmWitness₂_one_ne_one f₀ (by rw [h1, MonoidHom.map_one]; rfl)

theorem bmWitness₁_ne_one (f₀ : ℕ) : bmWitness₁ f₀ ≠ 1 := by
  intro h
  have h1 : (bmWitness₁ f₀).1 = 1 := congrArg Subtype.val h
  exact pr₁_bmWitness₁_one_ne_one f₀ (by rw [h1, MonoidHom.map_one]; rfl)

/-- Every homomorphism from `burgerMozesAmbient f₀` to a finite group annihilates `bmWitness₂ f₀`.
-/
theorem bmWitness₂_mem_ker_of_finite {f₀ : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ψ : burgerMozesAmbient f₀ →* Q) : ψ (bmWitness₂ f₀) = 1 := by
  let Γ₀ := burgerMozesAmbient f₀
  let G := BMWGroup (burgerMozesComplex f₀)
  have hK_fi : ψ.ker.FiniteIndex := Subgroup.finiteIndex_ker ψ
  let K : Subgroup G := ψ.ker.map Γ₀.subtype
  have hK_G_fi : K.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hK_fi.index_ne_zero (BMWGroup.evenSubgroup_finiteIndex _).index_ne_zero⟩
  let N : Subgroup G := K.normalCore
  have hN_fi : N.FiniteIndex := @Subgroup.finiteIndex_normalCore G _ K hK_G_fi
  have hQ_fin : Finite (G ⧸ N) := @Subgroup.finite_quotient_of_finiteIndex G _ N hN_fi
  have hker := @nonRFWitness_mem_ker_of_finite (G ⧸ N) _ hQ_fin
    ((QuotientGroup.mk' N).comp (embedNonRF₂ f₀))
  have hmemN : (bmWitness₂ f₀).1 ∈ N := (QuotientGroup.eq_one_iff _).mp hker
  have hmemK : (bmWitness₂ f₀).1 ∈ K := K.normalCore_le hmemN
  rcases hmemK with ⟨x, hxker, hxeq⟩
  have hx : x = bmWitness₂ f₀ := Subtype.ext hxeq
  rw [← hx]
  exact hxker

/-- Every homomorphism from `burgerMozesAmbient f₀` to a finite group annihilates `bmWitness₁ f₀`.
-/
theorem bmWitness₁_mem_ker_of_finite {f₀ : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ψ : burgerMozesAmbient f₀ →* Q) : ψ (bmWitness₁ f₀) = 1 := by
  let Γ₀ := burgerMozesAmbient f₀
  let G := BMWGroup (burgerMozesComplex f₀)
  have hK_fi : ψ.ker.FiniteIndex := Subgroup.finiteIndex_ker ψ
  let K : Subgroup G := ψ.ker.map Γ₀.subtype
  have hK_G_fi : K.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hK_fi.index_ne_zero (BMWGroup.evenSubgroup_finiteIndex _).index_ne_zero⟩
  let N : Subgroup G := K.normalCore
  have hN_fi : N.FiniteIndex := @Subgroup.finiteIndex_normalCore G _ K hK_G_fi
  have hQ_fin : Finite (G ⧸ N) := @Subgroup.finite_quotient_of_finiteIndex G _ N hN_fi
  have hker := @nonRFWitness_mem_ker_of_finite (G ⧸ N) _ hQ_fin
    (((QuotientGroup.mk' N).comp (embedNonRF₁ f₀)).comp
      (BMWGroup.symmEquiv nonRFComplex).toMonoidHom)
  have hmemN : (bmWitness₁ f₀).1 ∈ N := (QuotientGroup.eq_one_iff _).mp hker
  have hmemK : (bmWitness₁ f₀).1 ∈ K := K.normalCore_le hmemN
  rcases hmemK with ⟨x, hxker, hxeq⟩
  have hx : x = bmWitness₁ f₀ := Subtype.ext hxeq
  rw [← hx]
  exact hxker

end NonRFWitnesses

/-! ### 4. Non-Discreteness of Both Projections -/

section NonDiscreteness

lemma residuallyFinite_of_injective {G H : Type*} [Group G] [Group H]
    (hRF : Group.ResiduallyFinite H) (f : G →* H) (hf : Function.Injective f) :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  have hfg : f g ≠ 1 := fun h1 ↦ hg (hf (h1.trans (map_one f).symm))
  obtain ⟨K, hK_fi, hfgK⟩ :=
    Group.residuallyFinite_iff_exists_finiteIndex.mp hRF (f g) hfg
  have hfinHK : Finite (H ⧸ K) := @Subgroup.finite_quotient_of_finiteIndex H _ K hK_fi
  let emb : G ⧸ K.comap f → H ⧸ K :=
    Quotient.lift (fun x : G ↦ (QuotientGroup.mk (f x) : H ⧸ K)) fun a b hab ↦ by
      rw [QuotientGroup.eq]
      have hrel : a⁻¹ * b ∈ K.comap f := QuotientGroup.leftRel_apply.mp hab
      simpa [map_mul, map_inv] using hrel
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
        change QuotientGroup.mk (f a) = (QuotientGroup.mk (f b) : H ⧸ K) at hq
        rw [QuotientGroup.eq] at hq ⊢
        change f (a⁻¹ * b) ∈ K
        simpa [map_mul, map_inv] using hq
  have hfinGK : Finite (G ⧸ K.comap f) := @Finite.of_injective _ _ hfinHK emb hemb_inj
  exact ⟨K.comap f, @Subgroup.finiteIndex_of_finite_quotient G _ (K.comap f) hfinGK, hfgK⟩

/-- The projection of `burgerMozesAmbient f₀` to `Aut(freeCayleyTree BMA)` has infinite vertex
stabilizer at `1` (hence its closure is non-discrete). -/
theorem burgerMozesAmbient_proj₁_stab_infinite (f₀ : ℕ) :
    Infinite
      {p : ((BMWGroup.pr₁ (burgerMozesComplex f₀)).comp (burgerMozesAmbient f₀).subtype).range |
        p.1 1 = 1} := by
  let D := burgerMozesComplex f₀
  let ρ₁ : burgerMozesAmbient f₀ →* (freeCayleyTree BMA ≃g freeCayleyTree BMA) :=
    (BMWGroup.pr₁ D).comp (burgerMozesAmbient f₀).subtype
  let P₁ := ρ₁.range
  by_contra hnotinf
  have hfinK : Finite {p : P₁ | p.1 1 = 1} := not_infinite_iff_finite.mp hnotinf
  let E : Subgroup (FreeGroup BMA) := (freeGroupParity BMA).ker
  let ι : E →* P₁ :=
    { toFun := fun u ↦ ⟨BMWGroup.pr₁ D (BMWGroup.inl D u.1),
        ⟨⟨BMWGroup.inl D u.1, inl_mem_evenSubgroup_of_parity D u.2⟩, rfl⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun x y ↦ by apply Subtype.ext; simp [map_mul] }
  have hι_eval : ∀ u : E, (ι u).1 1 = u.1 := fun u ↦ by
    change BMWGroup.pr₁ D (BMWGroup.inl D u.1) 1 = u.1
    rw [BMWGroup.pr₁_inl, mul_one]
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    Subtype.ext (by rw [← hι_eval x, ← hι_eval y, hxy])
  let F₀ : Subgroup P₁ := ι.range
  have hF₀_rf : Group.ResiduallyFinite F₀ :=
    residuallyFinite_of_injective (IsFreeGroup.residuallyFinite (FreeGroup BMA))
      (E.subtype.comp (MulEquiv.ofBijective ι.rangeRestrict
        ⟨fun x y h ↦ hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).symm.toMonoidHom)
      (E.subtype_injective.comp (MulEquiv.injective _))
  let surjMap : {p : P₁ | p.1 1 = 1} → P₁ ⧸ F₀ := fun k ↦ QuotientGroup.mk k.1⁻¹
  have hsurj : Function.Surjective surjMap := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      let p : P₁ := x⁻¹
      rcases p.2 with ⟨g, hg⟩
      have huE : p.1 1 ∈ E := by
        change freeGroupParity BMA (p.1 1) = 1
        rw [← hg]
        change freeGroupParity BMA (BMWGroup.pr₁ D g.1 1) = 1
        simpa using BMWGroup.evenSubgroup_preserves_parity₁ g.2 1
      let q₀ : P₁ := ι ⟨p.1 1, huE⟩
      let k : P₁ := q₀⁻¹ * p
      have hk1 : k.1 1 = 1 := by
        change q₀.1.symm (p.1 1) = 1
        apply q₀.1.injective
        rw [q₀.1.apply_symm_apply]
        exact (hι_eval ⟨p.1 1, huE⟩).symm
      refine ⟨⟨k, hk1⟩, ?_⟩
      change QuotientGroup.mk k⁻¹ = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      have hrel : (k⁻¹)⁻¹ * x = q₀⁻¹ := by
        dsimp only [k, p]
        rw [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [hrel]
      exact inv_mem ⟨⟨p.1 1, huE⟩, rfl⟩
  have hQ_fin : Finite (P₁ ⧸ F₀) := @Finite.of_surjective _ _ hfinK surjMap hsurj
  have hF₀_fi : F₀.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient P₁ _ F₀ hQ_fin
  have hP₁_rf : Group.ResiduallyFinite P₁ :=
    @Group.residuallyFinite_of_finiteIndex P₁ _ F₀ hF₀_fi hF₀_rf
  let w : P₁ := ρ₁.rangeRestrict (bmWitness₁ f₀)
  have hw_ne : w ≠ 1 := by
    intro h
    have h1 := congrArg (fun p : P₁ ↦ p.1 1) h
    exact pr₁_bmWitness₁_one_ne_one f₀ h1
  obtain ⟨K, hK_fi, hwK⟩ :=
    Group.residuallyFinite_iff_exists_finiteIndex.mp hP₁_rf w hw_ne
  let N : Subgroup P₁ := K.normalCore
  have hN_fi : N.FiniteIndex := @Subgroup.finiteIndex_normalCore P₁ _ K hK_fi
  have hQN_fin : Finite (P₁ ⧸ N) := @Subgroup.finite_quotient_of_finiteIndex P₁ _ N hN_fi
  have hkill := @bmWitness₁_mem_ker_of_finite f₀ (P₁ ⧸ N) _ hQN_fin
    ((QuotientGroup.mk' N).comp ρ₁.rangeRestrict)
  have hwN : w ∈ N := (QuotientGroup.eq_one_iff w).mp hkill
  exact hwK (K.normalCore_le hwN)

/-- The projection of `burgerMozesAmbient f₀` to `Aut(freeCayleyTree (BMB f₀))` has infinite vertex
stabilizer at `1` (hence its closure is non-discrete). -/
theorem burgerMozesAmbient_proj₂_stab_infinite (f₀ : ℕ) :
    Infinite
      {p : ((BMWGroup.pr₂ (burgerMozesComplex f₀)).comp (burgerMozesAmbient f₀).subtype).range |
        p.1 1 = 1} := by
  let D := burgerMozesComplex f₀
  let ρ₂ : burgerMozesAmbient f₀ →* (freeCayleyTree (BMB f₀) ≃g freeCayleyTree (BMB f₀)) :=
    (BMWGroup.pr₂ D).comp (burgerMozesAmbient f₀).subtype
  let P₂ := ρ₂.range
  by_contra hnotinf
  have hfinK : Finite {p : P₂ | p.1 1 = 1} := not_infinite_iff_finite.mp hnotinf
  let E : Subgroup (FreeGroup (BMB f₀)) := (freeGroupParity (BMB f₀)).ker
  let ι : E →* P₂ :=
    { toFun := fun v ↦ ⟨BMWGroup.pr₂ D (BMWGroup.inr D v.1),
        ⟨⟨BMWGroup.inr D v.1, inr_mem_evenSubgroup_of_parity D v.2⟩, rfl⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun x y ↦ by apply Subtype.ext; simp [map_mul] }
  have hι_eval : ∀ v : E, (ι v).1 1 = v.1 := fun v ↦ by
    change BMWGroup.pr₂ D (BMWGroup.inr D v.1) 1 = v.1
    rw [BMWGroup.pr₂_inr, mul_one]
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    Subtype.ext (by rw [← hι_eval x, ← hι_eval y, hxy])
  let F₀ : Subgroup P₂ := ι.range
  have hF₀_rf : Group.ResiduallyFinite F₀ :=
    residuallyFinite_of_injective (IsFreeGroup.residuallyFinite (FreeGroup (BMB f₀)))
      (E.subtype.comp (MulEquiv.ofBijective ι.rangeRestrict
        ⟨fun x y h ↦ hι_inj (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).symm.toMonoidHom)
      (E.subtype_injective.comp (MulEquiv.injective _))
  let surjMap : {p : P₂ | p.1 1 = 1} → P₂ ⧸ F₀ := fun k ↦ QuotientGroup.mk k.1⁻¹
  have hsurj : Function.Surjective surjMap := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      let p : P₂ := x⁻¹
      rcases p.2 with ⟨g, hg⟩
      have hvE : p.1 1 ∈ E := by
        change freeGroupParity (BMB f₀) (p.1 1) = 1
        rw [← hg]
        change freeGroupParity (BMB f₀) (BMWGroup.pr₂ D g.1 1) = 1
        simpa using BMWGroup.evenSubgroup_preserves_parity₂ g.2 1
      let q₀ : P₂ := ι ⟨p.1 1, hvE⟩
      let k : P₂ := q₀⁻¹ * p
      have hk1 : k.1 1 = 1 := by
        change q₀.1.symm (p.1 1) = 1
        apply q₀.1.injective
        rw [q₀.1.apply_symm_apply]
        exact (hι_eval ⟨p.1 1, hvE⟩).symm
      refine ⟨⟨k, hk1⟩, ?_⟩
      change QuotientGroup.mk k⁻¹ = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      have hrel : (k⁻¹)⁻¹ * x = q₀⁻¹ := by
        dsimp only [k, p]
        rw [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [hrel]
      exact inv_mem ⟨⟨p.1 1, hvE⟩, rfl⟩
  have hQ_fin : Finite (P₂ ⧸ F₀) := @Finite.of_surjective _ _ hfinK surjMap hsurj
  have hF₀_fi : F₀.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient P₂ _ F₀ hQ_fin
  have hP₂_rf : Group.ResiduallyFinite P₂ :=
    @Group.residuallyFinite_of_finiteIndex P₂ _ F₀ hF₀_fi hF₀_rf
  let w : P₂ := ρ₂.rangeRestrict (bmWitness₂ f₀)
  have hw_ne : w ≠ 1 := by
    intro h
    have h1 := congrArg (fun p : P₂ ↦ p.1 1) h
    exact pr₂_bmWitness₂_one_ne_one f₀ h1
  obtain ⟨K, hK_fi, hwK⟩ :=
    Group.residuallyFinite_iff_exists_finiteIndex.mp hP₂_rf w hw_ne
  let N : Subgroup P₂ := K.normalCore
  have hN_fi : N.FiniteIndex := @Subgroup.finiteIndex_normalCore P₂ _ K hK_fi
  have hQN_fin : Finite (P₂ ⧸ N) := @Subgroup.finite_quotient_of_finiteIndex P₂ _ N hN_fi
  have hkill := @bmWitness₂_mem_ker_of_finite f₀ (P₂ ⧸ N) _ hQN_fin
    ((QuotientGroup.mk' N).comp ρ₂.rangeRestrict)
  have hwN : w ∈ N := (QuotientGroup.eq_one_iff w).mp hkill
  exact hwK (K.normalCore_le hwN)

end NonDiscreteness

end Group.BurgerMozes
