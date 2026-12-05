module

public import PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2

/-!
# Dual Polar Graph on Lagrangians of $\mathrm{Sp}(6, \mathbb{F}_2)$

This module establishes the geometry and incidence combinatorics of the $135$ Lagrangian
$3$-subspaces of $(\mathbb{F}_2^6, \omega)$ under $\mathrm{Sp}(6, \mathbb{F}_2)$, together with
the exact intersection numbers of the dual polar graph $C_3(2)$:

1. **Lagrangian subspaces and distance**:
   `TauCeti.LagrangianSp6`, its $\mathrm{Sp}(6, \mathbb{F}_2)$-action, self-orthogonality
   (`TauCeti.lagrangianSp6_orthogonal_eq`), and the $\mathrm{Sp}(6, \mathbb{F}_2)$-invariant
   dual polar graph distance `TauCeti.lagDist L₁ L₂ := 3 - dim (L₁ ∩ L₂) ∈ {0, 1, 2, 3}`.
2. **Exact incidence counts**:
   every isotropic plane lies in $3$ Lagrangians (`TauCeti.natCard_lagrangian_containing_plane`),
   every Lagrangian contains $7$ isotropic planes (`TauCeti.natCard_plane_le_lagrangian`),
   giving `TauCeti.card_lagrangianSp6` ($|\mathcal{L}| = 135$); every nonzero vector lies in $15$
   Lagrangians (`TauCeti.natCard_lagrangian_containing_vec`).
3. **Witt pair-transitivity**:
   two ordered pairs of Lagrangians lie in the same $\mathrm{Sp}(6, \mathbb{F}_2)$-orbit if and
   only if they have equal distance (`TauCeti.exists_sp6_smul_pair_eq`).
4. **Dual polar intersection numbers**:
   the neighbor dichotomy (`TauCeti.dual_polar_neighbor_dichotomy`) yields the exact collapsed
   intersection array `TauCeti.dualPolarB` of the dual polar graph $C_3(2)$
   (`TauCeti.card_dual_polar_intersection`), supplying the Bose–Mesner structure constants used in
   `PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2Rep15`.

## Main declarations

* `TauCeti.LagrangianSp6`, `TauCeti.lagDist`, `TauCeti.lagDist_def`, `TauCeti.lagDist_le_three`,
  `TauCeti.lagDist_comm`, `TauCeti.lagDist_eq_zero_iff`, `TauCeti.lagDist_smul`
* `TauCeti.lagrangianSp6_orthogonal_eq`, `TauCeti.sp6_orthogonal_sup`
* `TauCeti.natCard_lagrangian_containing_plane`, `TauCeti.natCard_plane_le_lagrangian`,
  `TauCeti.card_lagrangianSp6`, `TauCeti.natCard_plane_in_lagrangian_containing_vec`,
  `TauCeti.natCard_lagrangian_containing_vec`
* `TauCeti.exists_sp6_smul_pair_eq`, `TauCeti.exists_lagrangian_pair_at_dist`
* `TauCeti.dualPolarB`, `TauCeti.card_dual_polar_intersection`
-/

@[expose] public section

open Finset Matrix PaperLib.LinearMap.BilinForm

namespace TauCeti

/-! ### Section 1: Lagrangian $3$-subspaces, incidence counts, and Witt pair-transitivity -/

section LagrangianGeometry

/-- The type of $3$-dimensional totally isotropic (Lagrangian) subspaces in
$(\mathbb{F}_2^6, \omega)$. -/
abbrev LagrangianSp6 : Type :=
  {L : Submodule (ZMod 2) (Fin 6 → ZMod 2) //
    Module.finrank (ZMod 2) L = 3 ∧ IsIsotropic sp6F2Bilin L}

/-- Canonical `Fintype` instance on `TauCeti.LagrangianSp6`. -/
noncomputable instance instFintypeLagrangianSp6 : Fintype LagrangianSp6 :=
  Fintype.ofFinite LagrangianSp6

/-- Left action of $\mathrm{Sp}(6, \mathbb{F}_2)$ on `TauCeti.LagrangianSp6`. -/
instance instMulActionSp6F2Lagrangian :
    MulAction (GLSymplecticFin 3 (ZMod 2)) LagrangianSp6 where
  smul g L := ⟨L.1.map (sp6Mat g).mulVecLin,
    by rw [sp6_map_finrank, L.2.1], sp6_map_isIsotropic g L.2.2⟩
  one_smul L := Subtype.ext (by
    change L.1.map (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).mulVecLin = L.1
    rw [Matrix.mulVecLin_one, Submodule.map_id])
  mul_smul g₁ g₂ L := Subtype.ext (by
    change L.1.map (sp6Mat g₁ * sp6Mat g₂).mulVecLin =
      (L.1.map (sp6Mat g₂).mulVecLin).map (sp6Mat g₁).mulVecLin
    rw [Matrix.mulVecLin_mul, Submodule.map_comp])

/-- Every Lagrangian subspace in $(\mathbb{F}_2^6, \omega)$ is self-orthogonal: $L^\perp = L$. -/
theorem lagrangianSp6_orthogonal_eq (L : LagrangianSp6) :
    sp6F2Bilin.orthogonal L.1 = L.1 :=
  (Submodule.eq_of_le_of_finrank_eq (isIsotropic_iff_le.mp L.2.2)
    (by rw [finrank_orthogonal_sp6, L.2.1])).symm

/-- Orthogonal complement of a join equals the intersection of orthogonal complements. -/
theorem sp6_orthogonal_sup (A B : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    sp6F2Bilin.orthogonal (A ⊔ B) = sp6F2Bilin.orthogonal A ⊓ sp6F2Bilin.orthogonal B := by
  ext v
  simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun u hu ↦ h u (Submodule.mem_sup_right hu)⟩, fun ⟨hA, hB⟩ u hu ↦ ?_⟩
  rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, LinearMap.add_apply, hA a ha, hB b hb, add_zero]

/-- Dual polar graph distance between two Lagrangians: $d(L_1, L_2) := 3 - \dim(L_1 \cap L_2)$. -/
noncomputable def lagDist (L₁ L₂ : LagrangianSp6) : ℕ :=
  3 - Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2)))

/-- Definitional expansion of `TauCeti.lagDist`. -/
theorem lagDist_def (L₁ L₂ : LagrangianSp6) :
    lagDist L₁ L₂ =
      3 - Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := rfl

/-- `TauCeti.lagDist` takes values in $\{0, 1, 2, 3\}$. -/
theorem lagDist_le_three (L₁ L₂ : LagrangianSp6) : lagDist L₁ L₂ ≤ 3 := Nat.sub_le _ _

/-- Symmetry of `TauCeti.lagDist`. -/
theorem lagDist_comm (L₁ L₂ : LagrangianSp6) : lagDist L₁ L₂ = lagDist L₂ L₁ := by
  rw [lagDist_def, lagDist_def, inf_comm]

/-- `lagDist L₁ L₂ = 0` if and only if `L₁ = L₂`. -/
@[simp]
theorem lagDist_eq_zero_iff (L₁ L₂ : LagrangianSp6) : lagDist L₁ L₂ = 0 ↔ L₁ = L₂ := by
  have hle : Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 3 :=
    (Submodule.finrank_mono inf_le_left).trans_eq L₁.2.1
  rw [lagDist_def]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; rw [inf_idem, L₁.2.1]⟩
  have heq : Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 3 := by
    omega
  have h1 : L₁.1 ⊓ L₂.1 = L₁.1 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans L₁.2.1.symm)
  have h2 : L₁.1 ⊓ L₂.1 = L₂.1 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans L₂.2.1.symm)
  exact h1.symm.trans h2

@[simp]
theorem lagDist_self (L : LagrangianSp6) : lagDist L L = 0 := (lagDist_eq_zero_iff L L).mpr rfl

/-- Invariance of `TauCeti.lagDist` under $\mathrm{Sp}(6, \mathbb{F}_2)$. -/
@[simp]
theorem lagDist_smul (g : GLSymplecticFin 3 (ZMod 2)) (L₁ L₂ : LagrangianSp6) :
    lagDist (g • L₁) (g • L₂) = lagDist L₁ L₂ := by
  have hinf : (g • L₁).1 ⊓ (g • L₂).1 = (L₁.1 ⊓ L₂.1).map (sp6Mat g).mulVecLin := by
    change L₁.1.map (sp6Mat g).mulVecLin ⊓ L₂.1.map (sp6Mat g).mulVecLin = _
    exact (Submodule.map_inf (sp6Mat g).mulVecLin (sp6_mulVec_injective g)).symm
  rw [lagDist_def, lagDist_def, hinf, sp6_map_finrank]

private lemma finrank_sup_span_singleton {U : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {v : Fin 6 → ZMod 2} (hv : v ∉ U) :
    Module.finrank (ZMod 2) ((U ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)) :
        Submodule (ZMod 2) (Fin 6 → ZMod 2))) = Module.finrank (ZMod 2) U + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ U.zero_mem)
  have hinf : U ⊓ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxU, hxv⟩
    rcases mem_span_singleton_zmod_two.mp hxv with rfl | rfl
    · exact Submodule.zero_mem _
    · exact absurd hxU hv
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U
    (Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
  exact hsum

private lemma isIsotropic_sup_span_singleton {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hW : IsIsotropic sp6F2Bilin W) {v : Fin 6 → ZMod 2} (hv : v ∈ sp6F2Bilin.orthogonal W) :
    IsIsotropic sp6F2Bilin (W ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))) := by
  rw [isIsotropic_iff_forall] at hW ⊢
  intro x hx y hy
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, s, hs, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨b, hb, t, ht, rfl⟩
  have hav : sp6F2Bilin a v = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hv a ha
  have hbv : sp6F2Bilin b v = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hv b hb
  have hva : sp6F2Bilin v a = 0 := (sp6F2Bilin_comm v a).trans hav
  have hvb : sp6F2Bilin v b = 0 := (sp6F2Bilin_comm v b).trans hbv
  rcases mem_span_singleton_zmod_two.mp hs with rfl | rfl <;>
    rcases mem_span_singleton_zmod_two.mp ht with rfl | rfl
  · simp [hW a ha b hb]
  · simp [hW a ha b hb, hav]
  · simp [hW a ha b hb, hvb]
  · simp [hW a ha b hb, hav, hvb]

/-- Every isotropic plane in $(\mathbb{F}_2^6, \omega)$ is contained in exactly $3$ Lagrangians. -/
theorem natCard_lagrangian_containing_plane (W : IsotropicPlaneSp6) :
    Nat.card {L : LagrangianSp6 // W.1 ≤ L.1} = 3 := by
  let V := {v : Fin 6 → ZMod 2 // v ∈ sp6F2Bilin.orthogonal W.1 ∧ v ∉ W.1}
  have hV : Nat.card V = 12 := by
    have h := natCard_orthogonal_sdiff W.2.2; rw [W.2.1] at h; norm_num at h; exact h
  let φ : V → {L : LagrangianSp6 // W.1 ≤ L.1} := fun ⟨v, hvorth, hvnot⟩ ↦
    ⟨⟨W.1 ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)),
        by rw [finrank_sup_span_singleton hvnot, W.2.1],
        isIsotropic_sup_span_singleton W.2.2 hvorth⟩,
      le_sup_left⟩
  have hfib := natCard_eq_mul_of_fiber_card φ 4 fun ⟨L, hWL⟩ ↦ by
    have h4 : Nat.card {v : Fin 6 → ZMod 2 // v ∈ L.1 ∧ v ∉ W.1} = 4 := by
      have h := natCard_sdiff_submodules hWL; rw [L.2.1, W.2.1] at h; norm_num at h; exact h
    let eqv : {a : V // φ a = ⟨L, hWL⟩} ≃ {v : Fin 6 → ZMod 2 // v ∈ L.1 ∧ v ∉ W.1} :=
      { toFun := fun ⟨⟨v, _, hvnot⟩, hφ⟩ ↦
          have hsup : W.1 ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)) = L.1 :=
            congrArg (fun x : {L : LagrangianSp6 // W.1 ≤ L.1} ↦ x.1.1) hφ
          ⟨v, hsup ▸ Submodule.mem_sup_right (Submodule.subset_span rfl), hvnot⟩
        invFun := fun ⟨v, hvL, hvnot⟩ ↦
          ⟨⟨v, LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
              isIsotropic_iff_forall.mp L.2.2 w (hWL hw) v hvL, hvnot⟩,
            Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
              (sup_le hWL (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)))
              (by rw [finrank_sup_span_singleton hvnot, W.2.1, L.2.1])))⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans h4
  omega

/-- Every Lagrangian $3$-subspace contains exactly $7$ isotropic planes. -/
theorem natCard_plane_le_lagrangian (L : LagrangianSp6) :
    Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L.1} = 7 := by
  let P := {p : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) //
    p.1 ∈ L.1 ∧ p.1 ≠ 0 ∧ p.2 ∈ L.1 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}
  have hP : Nat.card P = 42 := by
    have h1 := natCard_eq_mul_of_fiber_card
      (f := fun p : P ↦ (⟨p.1.1, p.2.1, p.2.2.1⟩ : {u : Fin 6 → ZMod 2 // u ∈ L.1 ∧ u ≠ 0})) 6
      fun ⟨u, huL, hu0⟩ ↦ by
        have h6 : Nat.card {v : Fin 6 → ZMod 2 //
            v ∈ L.1 ∧ v ∉ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))} = 6 := by
          have h := natCard_sdiff_submodules (U := L.1)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL))
          rw [L.2.1, finrank_span_singleton hu0] at h; norm_num at h; exact h
        let eqv : {a : P // (⟨a.1.1, a.2.1, a.2.2.1⟩ :
            {u : Fin 6 → ZMod 2 // u ∈ L.1 ∧ u ≠ 0}) = ⟨u, huL, hu0⟩} ≃
            {v : Fin 6 → ZMod 2 //
              v ∈ L.1 ∧ v ∉ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))} :=
          { toFun := fun ⟨⟨⟨_, v⟩, _, _, hvL, hv0, huv⟩, hfst⟩ ↦ ⟨v, hvL, fun hvmem ↦ by
              rcases mem_span_singleton_zmod_two.mp hvmem with rfl | rfl
              · exact hv0 rfl
              · exact huv (congrArg Subtype.val hfst)⟩
            invFun := fun ⟨v, hvL, hvnot⟩ ↦ ⟨⟨(u, v), huL, hu0, hvL,
              fun (h : v = 0) ↦ hvnot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl)),
              fun (h : u = v) ↦
                hvnot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))⟩, rfl⟩
            left_inv := fun ⟨⟨⟨u', v⟩, _⟩, hfst⟩ ↦ by
              have hu' : u' = u := congrArg Subtype.val hfst; subst hu'; rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        exact (Nat.card_congr eqv).trans h6
    have hLnz := natCard_nonzero_mem_submodule L.1; rw [L.2.1] at hLnz; norm_num at hLnz
    rw [h1, hLnz]
  let φ : P → {W : IsotropicPlaneSp6 // W.1 ≤ L.1} := fun p ↦
    ⟨⟨Submodule.span (ZMod 2) ({p.1.1, p.1.2} : Set (Fin 6 → ZMod 2)),
        span_pair_of_isotropic_pair p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
          (isIsotropic_iff_forall.mp L.2.2 _ p.2.1 _ p.2.2.2.1)⟩,
      Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> [exact p.2.1; exact p.2.2.2.1])⟩
  have hfib := natCard_eq_mul_of_fiber_card φ 6 fun ⟨W, hWL⟩ ↦ by
    let Q := {q : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) //
      q.1 ∈ W.1 ∧ q.1 ≠ 0 ∧ q.2 ∈ W.1 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2}
    have hQ : Nat.card Q = 6 := by
      have hQ1 := natCard_eq_mul_of_fiber_card
        (f := fun q : Q ↦ (⟨q.1.1, q.2.1, q.2.2.1⟩ : {u : Fin 6 → ZMod 2 // u ∈ W.1 ∧ u ≠ 0})) 2
        fun ⟨u, huW, hu0⟩ ↦ by
          have h2 : Nat.card {v : Fin 6 → ZMod 2 //
              v ∈ W.1 ∧ v ∉ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))} = 2 := by
            have h := natCard_sdiff_submodules (U := W.1)
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW))
            rw [W.2.1, finrank_span_singleton hu0] at h; norm_num at h; exact h
          let eqv : {a : Q // (⟨a.1.1, a.2.1, a.2.2.1⟩ :
              {u : Fin 6 → ZMod 2 // u ∈ W.1 ∧ u ≠ 0}) = ⟨u, huW, hu0⟩} ≃
              {v : Fin 6 → ZMod 2 //
                v ∈ W.1 ∧ v ∉ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))} :=
            { toFun := fun ⟨⟨⟨_, v⟩, _, _, hvW, hv0, huv⟩, hfst⟩ ↦ ⟨v, hvW, fun hvmem ↦ by
                rcases mem_span_singleton_zmod_two.mp hvmem with rfl | rfl
                · exact hv0 rfl
                · exact huv (congrArg Subtype.val hfst)⟩
              invFun := fun ⟨v, hvW, hvnot⟩ ↦ ⟨⟨(u, v), huW, hu0, hvW,
                fun (h : v = 0) ↦ hvnot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl)),
                fun (h : u = v) ↦
                  hvnot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))⟩, rfl⟩
              left_inv := fun ⟨⟨⟨u', v⟩, _⟩, hfst⟩ ↦ by
                have hu' : u' = u := congrArg Subtype.val hfst; subst hu'; rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }
          exact (Nat.card_congr eqv).trans h2
      have hWnz := natCard_nonzero_mem_submodule W.1; rw [W.2.1] at hWnz; norm_num at hWnz
      rw [hQ1, hWnz]
    let eqv : {a : P // φ a = ⟨W, hWL⟩} ≃ Q :=
      { toFun := fun ⟨⟨⟨u, v⟩, _, hu0, _, hv0, huv⟩, hφ⟩ ↦
          have hspan : Submodule.span (ZMod 2) ({u, v} : Set (Fin 6 → ZMod 2)) = W.1 :=
            congrArg (fun x : {W : IsotropicPlaneSp6 // W.1 ≤ L.1} ↦ x.1.1) hφ
          ⟨(u, v), hspan ▸ Submodule.subset_span (by simp), hu0,
            hspan ▸ Submodule.subset_span (by simp), hv0, huv⟩
        invFun := fun ⟨⟨u, v⟩, huW, hu0, hvW, hv0, huv⟩ ↦
          have hB := isIsotropic_iff_forall.mp W.2.2 u huW v hvW
          ⟨⟨(u, v), hWL huW, hu0, hWL hvW, hv0, huv⟩, Subtype.ext (Subtype.ext
            (Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))
              ((span_pair_of_isotropic_pair hu0 hv0 huv hB).1.trans W.2.1.symm)))⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans hQ
  omega

/-- Exact count of Lagrangian $3$-subspaces in $(\mathbb{F}_2^6, \omega)$: $135$. -/
theorem card_lagrangianSp6 : Fintype.card LagrangianSp6 = 135 := by
  let Flag := {p : IsotropicPlaneSp6 × LagrangianSp6 // p.1.1 ≤ p.2.1}
  have h1 := natCard_eq_mul_of_fiber_card (f := fun p : Flag ↦ p.1.1) 3 fun W ↦ by
    let eqv : {a : Flag // a.1.1 = W} ≃ {L : LagrangianSp6 // W.1 ≤ L.1} :=
      { toFun := fun ⟨⟨⟨_, L⟩, hWL⟩, hfst⟩ ↦ ⟨L, hfst ▸ hWL⟩
        invFun := fun ⟨L, hWL⟩ ↦ ⟨⟨(W, L), hWL⟩, rfl⟩
        left_inv := fun ⟨⟨⟨W', L⟩, _⟩, hfst⟩ ↦ by subst hfst; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans (natCard_lagrangian_containing_plane W)
  have h2 := natCard_eq_mul_of_fiber_card (f := fun p : Flag ↦ p.1.2) 7 fun L ↦ by
    let eqv : {a : Flag // a.1.2 = L} ≃ {W : IsotropicPlaneSp6 // W.1 ≤ L.1} :=
      { toFun := fun ⟨⟨⟨W, _⟩, hWL⟩, hsnd⟩ ↦ ⟨W, hsnd ▸ hWL⟩
        invFun := fun ⟨W, hWL⟩ ↦ ⟨⟨(W, L), hWL⟩, rfl⟩
        left_inv := fun ⟨⟨⟨W, L'⟩, _⟩, hsnd⟩ ↦ by subst hsnd; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans (natCard_plane_le_lagrangian L)
  have hWcard : Nat.card IsotropicPlaneSp6 = 315 := by
    rw [Nat.card_eq_fintype_card]; exact card_isotropicPlaneSp6
  have hLcard : Nat.card LagrangianSp6 = Fintype.card LagrangianSp6 := Nat.card_eq_fintype_card
  rw [hWcard] at h1
  rw [hLcard] at h2
  omega

/-- Every nonzero vector in a Lagrangian $L$ lies in exactly $3$ planes inside $L$. -/
theorem natCard_plane_in_lagrangian_containing_vec (L : LagrangianSp6)
    {v : Fin 6 → ZMod 2} (hvL : v ∈ L.1) (hv0 : v ≠ 0) :
    Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L.1 ∧ v ∈ W.1} = 3 := by
  let S := {u : Fin 6 → ZMod 2 //
    u ∈ L.1 ∧ u ∉ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))}
  have hS : Nat.card S = 6 := by
    have h := natCard_sdiff_submodules (U := L.1)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
    rw [L.2.1, finrank_span_singleton hv0] at h; norm_num at h; exact h
  let φ : S → {W : IsotropicPlaneSp6 // W.1 ≤ L.1 ∧ v ∈ W.1} := fun ⟨u, huL, hunot⟩ ↦
    have hu0 : u ≠ 0 := fun h ↦ hunot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl))
    have hvu : v ≠ u := fun h ↦ hunot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))
    have hB := isIsotropic_iff_forall.mp L.2.2 v hvL u huL
    ⟨⟨Submodule.span (ZMod 2) ({v, u} : Set (Fin 6 → ZMod 2)),
        span_pair_of_isotropic_pair hv0 hu0 hvu hB⟩,
      Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> [exact hvL; exact huL]),
      Submodule.subset_span (by simp)⟩
  have hfib := natCard_eq_mul_of_fiber_card φ 2 fun ⟨W, hWL, hvW⟩ ↦ by
    have h2 : Nat.card {u : Fin 6 → ZMod 2 //
        u ∈ W.1 ∧ u ∉ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))} = 2 := by
      have h := natCard_sdiff_submodules (U := W.1)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
      rw [W.2.1, finrank_span_singleton hv0] at h; norm_num at h; exact h
    let eqv : {a : S // φ a = ⟨W, hWL, hvW⟩} ≃
        {u : Fin 6 → ZMod 2 //
          u ∈ W.1 ∧ u ∉ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))} :=
      { toFun := fun ⟨⟨u, _, hunot⟩, hφ⟩ ↦
          have hspan : Submodule.span (ZMod 2) ({v, u} : Set (Fin 6 → ZMod 2)) = W.1 :=
            congrArg (fun x : {W : IsotropicPlaneSp6 // W.1 ≤ L.1 ∧ v ∈ W.1} ↦ x.1.1) hφ
          ⟨u, hspan ▸ Submodule.subset_span (by simp), hunot⟩
        invFun := fun ⟨u, huW, hunot⟩ ↦
          have hu0 : u ≠ 0 := fun h ↦ hunot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl))
          have hvu : v ≠ u := fun h ↦ hunot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))
          have hB := isIsotropic_iff_forall.mp W.2.2 v hvW u huW
          ⟨⟨u, hWL huW, hunot⟩, Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> [exact hvW; exact huW]))
            ((span_pair_of_isotropic_pair hv0 hu0 hvu hB).1.trans W.2.1.symm)))⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans h2
  omega

/-- Every nonzero vector in $(\mathbb{F}_2^6, \omega)$ lies in exactly $15$ Lagrangians. -/
theorem natCard_lagrangian_containing_vec {v : Fin 6 → ZMod 2} (hv0 : v ≠ 0) :
    Nat.card {L : LagrangianSp6 // v ∈ L.1} = 15 := by
  let P := {W : IsotropicPlaneSp6 // v ∈ W.1}
  have hP : Nat.card P = 15 := by
    let V := {u : Fin 6 → ZMod 2 //
      u ∈ sp6F2Bilin.orthogonal (Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))) ∧
      u ∉ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))}
    have hiso : IsIsotropic sp6F2Bilin (Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))) :=
      isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
        rcases mem_span_singleton_zmod_two.mp hx with rfl | rfl <;>
          rcases mem_span_singleton_zmod_two.mp hy with rfl | rfl <;> simp
    have hV : Nat.card V = 30 := by
      have h := natCard_orthogonal_sdiff hiso; rw [finrank_span_singleton hv0] at h
      norm_num at h; exact h
    let φ : V → P := fun ⟨u, huorth, hunot⟩ ↦
      have hu0 : u ≠ 0 := fun h ↦ hunot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl))
      have hvu : v ≠ u := fun h ↦ hunot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))
      have hB := LinearMap.BilinForm.mem_orthogonal_iff.mp huorth v (Submodule.subset_span rfl)
      ⟨⟨Submodule.span (ZMod 2) ({v, u} : Set (Fin 6 → ZMod 2)),
          span_pair_of_isotropic_pair hv0 hu0 hvu hB⟩, Submodule.subset_span (by simp)⟩
    have hfib := natCard_eq_mul_of_fiber_card φ 2 fun ⟨W, hvW⟩ ↦ by
      have h2 : Nat.card {u : Fin 6 → ZMod 2 //
          u ∈ W.1 ∧ u ∉ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))} = 2 := by
        have h := natCard_sdiff_submodules (U := W.1)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
        rw [W.2.1, finrank_span_singleton hv0] at h; norm_num at h; exact h
      let eqv : {a : V // φ a = ⟨W, hvW⟩} ≃
          {u : Fin 6 → ZMod 2 //
            u ∈ W.1 ∧ u ∉ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2))} :=
        { toFun := fun ⟨⟨u, _, hunot⟩, hφ⟩ ↦
            have hspan : Submodule.span (ZMod 2) ({v, u} : Set (Fin 6 → ZMod 2)) = W.1 :=
              congrArg (fun x : P ↦ x.1.1) hφ
            ⟨u, hspan ▸ Submodule.subset_span (by simp), hunot⟩
          invFun := fun ⟨u, huW, hunot⟩ ↦
            have hu0 : u ≠ 0 := fun h ↦ hunot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl))
            have hvu : v ≠ u :=
              fun h ↦ hunot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))
            have hB := isIsotropic_iff_forall.mp W.2.2 v hvW u huW
            ⟨⟨u, LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
                rcases mem_span_singleton_zmod_two.mp hx with rfl | rfl
                · simp
                · exact hB, hunot⟩,
              Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
                (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> [exact hvW; exact huW]))
                ((span_pair_of_isotropic_pair hv0 hu0 hvu hB).1.trans W.2.1.symm)))⟩
          left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      exact (Nat.card_congr eqv).trans h2
    omega
  let Flag := {p : P × {L : LagrangianSp6 // v ∈ L.1} // p.1.1.1 ≤ p.2.1.1}
  have h1 := natCard_eq_mul_of_fiber_card (f := fun p : Flag ↦ p.1.1) 3 fun ⟨W, hvW⟩ ↦ by
    let eqv : {a : Flag // a.1.1 = ⟨W, hvW⟩} ≃ {L : LagrangianSp6 // W.1 ≤ L.1} :=
      { toFun := fun ⟨⟨⟨_, ⟨L, _⟩⟩, hWL⟩, hfst⟩ ↦
          ⟨L, (congrArg (fun x : P ↦ x.1.1) hfst) ▸ hWL⟩
        invFun := fun ⟨L, hWL⟩ ↦ ⟨⟨(⟨W, hvW⟩, ⟨L, hWL hvW⟩), hWL⟩, rfl⟩
        left_inv := fun ⟨⟨⟨W', ⟨L, hvL'⟩⟩, hWL⟩, hfst⟩ ↦ by
          refine Subtype.ext (Subtype.ext (Prod.ext hfst.symm rfl))
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans (natCard_lagrangian_containing_plane W)
  have h2 := natCard_eq_mul_of_fiber_card (f := fun p : Flag ↦ p.1.2) 3 fun ⟨L, hvL⟩ ↦ by
    let eqv : {a : Flag // a.1.2 = ⟨L, hvL⟩} ≃
        {W : IsotropicPlaneSp6 // W.1 ≤ L.1 ∧ v ∈ W.1} :=
      { toFun := fun ⟨⟨⟨⟨W, hvW⟩, _⟩, hWL⟩, hsnd⟩ ↦
          ⟨W, (congrArg (fun x : {L : LagrangianSp6 // v ∈ L.1} ↦ x.1.1) hsnd) ▸ hWL, hvW⟩
        invFun := fun ⟨W, hWL, hvW⟩ ↦ ⟨⟨(⟨W, hvW⟩, ⟨L, hvL⟩), hWL⟩, rfl⟩
        left_inv := fun ⟨⟨⟨⟨W, hvW⟩, L'⟩, hWL⟩, hsnd⟩ ↦ by
          refine Subtype.ext (Subtype.ext (Prod.ext rfl hsnd.symm))
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).trans (natCard_plane_in_lagrangian_containing_vec L hvL hv0)
  omega

private lemma exists_symplectic_pair_basis (L₁ L₂ : LagrangianSp6) :
    let d := Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2)))
    let k := 3 - d
    ∃ (u : Fin d → Fin 6 → ZMod 2) (p q : Fin k → Fin 6 → ZMod 2),
      L₁.1 = Submodule.span (ZMod 2) (Set.range (Sum.elim u p)) ∧
      L₂.1 = Submodule.span (ZMod 2) (Set.range (Sum.elim u q)) ∧
      LinearIndependent (ZMod 2) (Sum.elim u (Sum.elim p q)) ∧
      (∀ a b, sp6F2Bilin (u a) (u b) = 0) ∧
      (∀ a i, sp6F2Bilin (u a) (p i) = 0) ∧
      (∀ a i, sp6F2Bilin (u a) (q i) = 0) ∧
      (∀ i j, sp6F2Bilin (p i) (p j) = 0) ∧
      (∀ i j, sp6F2Bilin (q i) (q j) = 0) ∧
      (∀ i j, sp6F2Bilin (p i) (q j) = if i = j then 1 else 0) := by
  intro d k
  set I : Submodule (ZMod 2) (Fin 6 → ZMod 2) := L₁.1 ⊓ L₂.1
  have hd3 : d ≤ 3 := (Submodule.finrank_mono inf_le_left).trans_eq L₁.2.1
  let I_in_L₁ : Submodule (ZMod 2) L₁.1 := I.comap L₁.1.subtype
  have hdimI₁ : Module.finrank (ZMod 2) I_in_L₁ = d := by
    have e : I_in_L₁ ≃ₗ[ZMod 2] I :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl I_in_L₁
  have hdimC : Module.finrank (ZMod 2) C = k := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq I_in_L₁ C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimI₁, L₁.2.1] at hsum
    omega
  let eI : (Fin d → ZMod 2) ≃ₗ[ZMod 2] I :=
    (Module.finBasisOfFinrankEq (ZMod 2) I rfl).equivFun.symm
  let eC : (Fin k → ZMod 2) ≃ₗ[ZMod 2] C :=
    (Module.finBasisOfFinrankEq (ZMod 2) C hdimC).equivFun.symm
  let u : Fin d → Fin 6 → ZMod 2 := fun a ↦ (eI (Pi.single a 1) : Fin 6 → ZMod 2)
  let p : Fin k → Fin 6 → ZMod 2 := fun i ↦ ((eC (Pi.single i 1) : L₁.1) : Fin 6 → ZMod 2)
  have huI : ∀ a, u a ∈ I := fun a ↦ (eI (Pi.single a 1)).2
  have hpL₁ : ∀ i, p i ∈ L₁.1 := fun i ↦ (eC (Pi.single i 1)).1.2
  have hup_li : LinearIndependent (ZMod 2) (Sum.elim u p) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fintype.sum_sum_type] at hc
    set xI : L₁.1 := ∑ a : Fin d, c (Sum.inl a) • ⟨u a, (huI a).1⟩
    set xC : L₁.1 := ∑ i : Fin k, c (Sum.inr i) • (eC (Pi.single i 1)).1
    have hxI_mem : xI ∈ I_in_L₁ := Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (huI a)
    have hxC_mem : xC ∈ C := Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (eC (Pi.single i 1)).2
    have hsum0 : xI + xC = 0 := Subtype.ext (by
      simpa [xI, xC, Submodule.coe_sum, p] using hc)
    have hxI0 : xI = 0 := by
      have hmem : xI ∈ I_in_L₁ ⊓ C := ⟨hxI_mem, by
        have h : xI = -xC := eq_neg_of_add_eq_zero_left hsum0
        rw [h]; exact C.neg_mem hxC_mem⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have hxC0 : xC = 0 := by simpa [hxI0] using hsum0
    intro s; rcases s with a | i
    · have h0 : eI (fun a' ↦ c (Sum.inl a')) = 0 := Subtype.ext (by
        have hvec : (fun a' ↦ c (Sum.inl a')) =
            ∑ a' : Fin d, c (Sum.inl a') • Pi.single a' 1 := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hvec, map_sum, Submodule.coe_sum]
        simpa [xI, u, Submodule.coe_sum] using congrArg Subtype.val hxI0)
      exact congrFun (eI.injective (by simpa using h0)) a
    · have h0 : eC (fun i' ↦ c (Sum.inr i')) = 0 := Subtype.ext (by
        have hvec : (fun i' ↦ c (Sum.inr i')) =
            ∑ i' : Fin k, c (Sum.inr i') • Pi.single i' 1 := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hvec, map_sum, Submodule.coe_sum]
        simpa [xC, Submodule.coe_sum] using hxC0)
      exact congrFun (eC.injective (by simpa using h0)) i
  have hL₁_span : L₁.1 = Submodule.span (ZMod 2) (Set.range (Sum.elim u p)) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ ⟨a | i, rfl⟩
      · exact (huI a).1
      · exact hpL₁ i
    · rw [finrank_span_eq_card hup_li, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        L₁.2.1]
      omega
  let Ψ : L₂.1 →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun y j ↦ sp6F2Bilin y.1 (p j), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  have hkerΨ : LinearMap.ker Ψ = I.comap L₂.1.subtype := by
    ext ⟨y, hy₂⟩; simp only [Ψ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Pi.zero_apply, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun hy ↦ ⟨?_, hy₂⟩, fun hy j ↦
      isIsotropic_iff_forall.mp L₁.2.2 y hy.1 (p j) (hpL₁ j)⟩
    have horth : y ∈ sp6F2Bilin.orthogonal L₁.1 := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      rw [hL₁_span] at hx
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hx
      rcases hz with ⟨a | i, rfl⟩
      · exact isIsotropic_iff_forall.mp L₂.2.2 _ (huI a).2 y hy₂
      · rw [sp6F2Bilin_comm]; exact hy i
    rwa [lagrangianSp6_orthogonal_eq L₁] at horth
  have hsurjΨ : Function.Surjective Ψ := by
    have hdimker : Module.finrank (ZMod 2) (LinearMap.ker Ψ) = d := by
      rw [hkerΨ]
      have e : I.comap L₂.1.subtype ≃ₗ[ZMod 2] I :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hdimker, L₂.2.1] at hrn
    have hdim : Module.finrank (ZMod 2) (LinearMap.range Ψ) =
        Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
      rw [Module.finrank_fin_fun]; omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose qsub hqsub using fun i : Fin k ↦ hsurjΨ (Pi.single i 1)
  let q : Fin k → Fin 6 → ZMod 2 := fun i ↦ (qsub i).1
  have hqL₂ : ∀ i, q i ∈ L₂.1 := fun i ↦ (qsub i).2
  have hpq : ∀ i j, sp6F2Bilin (p i) (q j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [sp6F2Bilin_comm]
    simpa [Ψ, q, Pi.single_apply] using congrFun (hqsub j) i
  have huu : ∀ a b, sp6F2Bilin (u a) (u b) = 0 := fun a b ↦
    isIsotropic_iff_forall.mp L₁.2.2 _ (huI a).1 _ (huI b).1
  have hup : ∀ a i, sp6F2Bilin (u a) (p i) = 0 := fun a i ↦
    isIsotropic_iff_forall.mp L₁.2.2 _ (huI a).1 _ (hpL₁ i)
  have huq : ∀ a i, sp6F2Bilin (u a) (q i) = 0 := fun a i ↦
    isIsotropic_iff_forall.mp L₂.2.2 _ (huI a).2 _ (hqL₂ i)
  have hpp : ∀ i j, sp6F2Bilin (p i) (p j) = 0 := fun i j ↦
    isIsotropic_iff_forall.mp L₁.2.2 _ (hpL₁ i) _ (hpL₁ j)
  have hqq : ∀ i j, sp6F2Bilin (q i) (q j) = 0 := fun i j ↦
    isIsotropic_iff_forall.mp L₂.2.2 _ (hqL₂ i) _ (hqL₂ j)
  have hli_all : LinearIndependent (ZMod 2) (Sum.elim u (Sum.elim p q)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hq0 : ∀ j : Fin k, c (Sum.inr (Sum.inr j)) = 0 := fun j ↦ by
      have hpair := congrArg (sp6F2Bilin (p j)) hc
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hpair
      simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul, map_zero, smul_eq_mul,
        sp6F2Bilin_comm (p j) (u _), hup, hpp, hpq, mul_zero, sum_const_zero, zero_add,
        mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hpair
      exact hpair
    have hc' : ∑ x : Fin d ⊕ Fin k,
        (Sum.elim (fun a ↦ c (Sum.inl a)) (fun i ↦ c (Sum.inr (Sum.inl i))) x) •
          Sum.elim u p x = 0 := by
      rw [Fintype.sum_sum_type] at hc ⊢
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hq0, zero_smul, sum_const_zero,
        add_zero] at hc ⊢
      exact hc
    have hup0 := Fintype.linearIndependent_iff.mp hup_li _ hc'
    rintro (a | i | j)
    · exact hup0 (Sum.inl a)
    · exact hup0 (Sum.inr i)
    · exact hq0 j
  have huq_li : LinearIndependent (ZMod 2) (Sum.elim u q) := by
    have hcomp : Sum.elim u q = Sum.elim u (Sum.elim p q) ∘ Sum.map id Sum.inr := by
      ext (a | i) <;> rfl
    rw [hcomp]
    exact hli_all.comp _ (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩)
  have hL₂_span : L₂.1 = Submodule.span (ZMod 2) (Set.range (Sum.elim u q)) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ ⟨a | i, rfl⟩
      · exact (huI a).2
      · exact hqL₂ i
    · rw [finrank_span_eq_card huq_li, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        L₂.2.1]
      omega
  exact ⟨u, p, q, hL₁_span, hL₂_span, hli_all, huu, hup, huq, hpp, hqq, hpq⟩

/-- **Witt pair-transitivity on Lagrangians**: two ordered pairs of Lagrangians lie in the same
$\mathrm{Sp}(6, \mathbb{F}_2)$-orbit iff they have the same distance `TauCeti.lagDist`. -/
theorem exists_sp6_smul_pair_eq {L₁ L₂ M₁ M₂ : LagrangianSp6}
    (h : lagDist L₁ L₂ = lagDist M₁ M₂) :
    ∃ g : GLSymplecticFin 3 (ZMod 2), g • L₁ = M₁ ∧ g • L₂ = M₂ := by
  have hd : Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) =
      Module.finrank (ZMod 2) ((M₁.1 ⊓ M₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
    have h1 : Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 3 :=
      (Submodule.finrank_mono inf_le_left).trans_eq L₁.2.1
    have h2 : Module.finrank (ZMod 2) ((M₁.1 ⊓ M₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 3 :=
      (Submodule.finrank_mono inf_le_left).trans_eq M₁.2.1
    rw [lagDist_def, lagDist_def] at h; omega
  obtain ⟨u, p, q, hL₁, hL₂, hli, huu, hup, huq, hpp, hqq, hpq⟩ :=
    exists_symplectic_pair_basis L₁ L₂
  obtain ⟨u', p', q', hM₁, hM₂, hli', huu', hup', huq', hpp', hqq', hpq'⟩ :=
    exists_symplectic_pair_basis M₁ M₂
  let d := Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2)))
  let k := 3 - d
  have hk : k = 3 -
      Module.finrank (ZMod 2) ((M₁.1 ⊓ M₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by omega
  let eD : Fin d ≃
      Fin (Module.finrank (ZMod 2) ((M₁.1 ⊓ M₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2)))) :=
    finCongr hd
  let eK : Fin k ≃
      Fin (3 - Module.finrank (ZMod 2) ((M₁.1 ⊓ M₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2)))) :=
    finCongr hk
  let u₂ : Fin d → Fin 6 → ZMod 2 := u' ∘ eD
  let p₂ : Fin k → Fin 6 → ZMod 2 := p' ∘ eK
  let q₂ : Fin k → Fin 6 → ZMod 2 := q' ∘ eK
  let v₁ : Fin d ⊕ (Fin k ⊕ Fin k) → Fin 6 → ZMod 2 := Sum.elim u (Sum.elim p q)
  let v₂ : Fin d ⊕ (Fin k ⊕ Fin k) → Fin 6 → ZMod 2 := Sum.elim u₂ (Sum.elim p₂ q₂)
  have hv₂_li : LinearIndependent (ZMod 2) v₂ := by
    have hcomp :
        v₂ = Sum.elim u' (Sum.elim p' q') ∘ (Equiv.sumCongr eD (Equiv.sumCongr eK eK)) := by
      ext (a | i | j) <;> rfl
    rw [hcomp]
    exact hli'.comp _ (Equiv.sumCongr eD (Equiv.sumCongr eK eK)).injective
  have hgram : ∀ x y, sp6F2Bilin (v₂ x) (v₂ y) = sp6F2Bilin (v₁ x) (v₁ y) := by
    rintro (a | i | i) (b | j | j)
    · exact (huu' (eD a) (eD b)).trans (huu a b).symm
    · exact (hup' (eD a) (eK j)).trans (hup a j).symm
    · exact (huq' (eD a) (eK j)).trans (huq a j).symm
    · rw [sp6F2Bilin_comm (v₂ _) (v₂ _), sp6F2Bilin_comm (v₁ _) (v₁ _)]
      exact (hup' (eD b) (eK i)).trans (hup b i).symm
    · exact (hpp' (eK i) (eK j)).trans (hpp i j).symm
    · change sp6F2Bilin (p' (eK i)) (q' (eK j)) = sp6F2Bilin (p i) (q j)
      rw [hpq', hpq]; simp [eK.injective.eq_iff]
    · rw [sp6F2Bilin_comm (v₂ _) (v₂ _), sp6F2Bilin_comm (v₁ _) (v₁ _)]
      exact (huq' (eD b) (eK i)).trans (huq b i).symm
    · rw [sp6F2Bilin_comm (v₂ _) (v₂ _), sp6F2Bilin_comm (v₁ _) (v₁ _)]
      change sp6F2Bilin (p' (eK j)) (q' (eK i)) = sp6F2Bilin (p j) (q i)
      rw [hpq', hpq]; simp [eK.injective.eq_iff]
    · exact (hqq' (eK i) (eK j)).trans (hqq i j).symm
  let b₁ : Module.Basis (Fin d ⊕ (Fin k ⊕ Fin k)) (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range v₁)) := Module.Basis.span hli
  let f : Submodule.span (ZMod 2) (Set.range v₁) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    b₁.constr (ZMod 2) v₂
  have hfw : ∀ x, f (b₁ x) = v₂ x := b₁.constr_basis (ZMod 2) v₂
  have hbi : ∀ x, (b₁ x : Fin 6 → ZMod 2) = v₁ x := fun x ↦
    congrArg Subtype.val (Module.Basis.span_apply hli x)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hx' := (b₁.sum_repr x).symm
    rw [hx', map_sum] at hx; simp only [map_smul, hfw] at hx
    have h0 := Fintype.linearIndependent_iff.mp hv₂_li (b₁.repr x) hx
    rw [hx']; exact Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_smul]
  have hf_iso : ∀ x y, sp6F2Bilin (f x) (f y) = sp6F2Bilin (x : Fin 6 → ZMod 2) y := fun x y ↦ by
    have hval : ∀ z : Submodule.span (ZMod 2) (Set.range v₁),
        (z : Fin 6 → ZMod 2) = ∑ i, b₁.repr z i • v₁ i := fun z ↦ by
      conv_lhs => rw [(b₁.sum_repr z).symm]; rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hbi]
    have hfz : ∀ z : Submodule.span (ZMod 2) (Set.range v₁),
        f z = ∑ i, b₁.repr z i • v₂ i := fun z ↦ by
      conv_lhs => rw [(b₁.sum_repr z).symm]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hfw]
    rw [hfz x, hfz y, hval x, hval y]; simp [map_sum, map_smul, hgram]
  obtain ⟨Φ, hΦ⟩ := (isAlt_stdJFinBilin 3 (ZMod 2)).exists_isometryGroup_extend
    (nondegenerate_stdJFinBilin 3 (ZMod 2)) f hf_inj hf_iso
  let g : GLSymplecticFin 3 (ZMod 2) := (glSymplecticFinMulEquivIsometryGroup 3 (ZMod 2)).symm Φ
  have hgv : ∀ x, sp6Mat g *ᵥ v₁ x = v₂ x := fun x ↦ by
    rw [← hbi x, coe_glSymplecticFinMulEquivIsometryGroup_symm_mulVec, hΦ (b₁ x), hfw]
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · change L₁.1.map (sp6Mat g).mulVecLin = M₁.1
    rw [hL₁, hM₁, Submodule.map_span, ← Set.range_comp]
    congr 1; ext y; simp only [Set.mem_range, Function.comp_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl (eD a), (hgv (Sum.inl a)).symm⟩
      · exact ⟨Sum.inr (eK i), (hgv (Sum.inr (Sum.inl i))).symm⟩
    · rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl (eD.symm a), by simpa [v₁, v₂, u₂] using hgv (Sum.inl (eD.symm a))⟩
      · exact ⟨Sum.inr (eK.symm i),
          by simpa [v₁, v₂, p₂] using hgv (Sum.inr (Sum.inl (eK.symm i)))⟩
  · change L₂.1.map (sp6Mat g).mulVecLin = M₂.1
    rw [hL₂, hM₂, Submodule.map_span, ← Set.range_comp]
    congr 1; ext y; simp only [Set.mem_range, Function.comp_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl (eD a), (hgv (Sum.inl a)).symm⟩
      · exact ⟨Sum.inr (eK i), (hgv (Sum.inr (Sum.inr i))).symm⟩
    · rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl (eD.symm a), by simpa [v₁, v₂, u₂] using hgv (Sum.inl (eD.symm a))⟩
      · exact ⟨Sum.inr (eK.symm i),
          by simpa [v₁, v₂, q₂] using hgv (Sum.inr (Sum.inr (eK.symm i)))⟩

/-- Concrete witness that every distance $k \in \{0, 1, 2, 3\}$ occurs between a pair of
Lagrangians in $(\mathbb{F}_2^6, \omega)$. -/
theorem exists_lagrangian_pair_at_dist (k : Fin 4) :
    ∃ L₁ L₂ : LagrangianSp6, lagDist L₁ L₂ = k.val := by
  let mkLag : ∀ (a b c : Fin 6), (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      sp6F2Bilin (Pi.single a 1) (Pi.single b 1) = 0 →
      sp6F2Bilin (Pi.single a 1) (Pi.single c 1) = 0 →
      sp6F2Bilin (Pi.single b 1) (Pi.single c 1) = 0 →
      LagrangianSp6 := fun a b c ⟨hab, hac, hbc⟩ h1 h2 h3 ↦
    ⟨Submodule.span (ZMod 2)
        ({Pi.single a 1, Pi.single b 1, Pi.single c 1} : Set (Fin 6 → ZMod 2)),
      by
        have hli : LinearIndependent (ZMod 2)
            (![Pi.single a (1 : ZMod 2), Pi.single b 1, Pi.single c 1] :
              Fin 3 → Fin 6 → ZMod 2) := by
          rw [Fintype.linearIndependent_iff]; intro d hd i
          have ha : d 0 = 0 := by
            simpa [Fin.sum_univ_three, Pi.single_apply, hab.symm, hac.symm] using congrFun hd a
          have hb : d 1 = 0 := by
            simpa [Fin.sum_univ_three, Pi.single_apply, hab, hbc.symm] using congrFun hd b
          have hc : d 2 = 0 := by
            simpa [Fin.sum_univ_three, Pi.single_apply, hac, hbc] using congrFun hd c
          fin_cases i <;> assumption
        have hrange :
            Set.range (![Pi.single a (1 : ZMod 2), Pi.single b 1, Pi.single c 1] :
              Fin 3 → Fin 6 → ZMod 2) =
            ({Pi.single a 1, Pi.single b 1, Pi.single c 1} : Set (Fin 6 → ZMod 2)) := by
          ext; simp [or_comm, or_left_comm]
        rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin],
      isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
        refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
          (fun u w _ _ hu hw ↦ by rw [map_add, LinearMap.add_apply, hu, hw, add_zero])
          (fun r u _ hu ↦ by rw [map_smul, LinearMap.smul_apply, hu, smul_zero]) hx
        refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
          (fun w z _ _ hw hz ↦ by rw [map_add, hw, hz, add_zero])
          (fun r w _ hw ↦ by rw [map_smul, hw, smul_zero]) hy
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          simp [sp6F2Bilin_self, h1, h2, h3, sp6F2Bilin_comm]⟩
  have hmem_span : ∀ (a b c : Fin 6) (v : Fin 6 → ZMod 2),
      v ∈ Submodule.span (ZMod 2) ({Pi.single a 1, Pi.single b 1, Pi.single c 1} :
          Set (Fin 6 → ZMod 2)) →
      ∀ j : Fin 6, j ≠ a → j ≠ b → j ≠ c → v j = 0 := fun a b c v hv j hja hjb hjc ↦ by
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun u w _ _ hu hw ↦ by simp [hu, hw]) (fun r u _ hu ↦ by simp [hu]) hv
    rcases hu with rfl | rfl | rfl <;> simp [Pi.single_eq_of_ne, hja, hjb, hjc]
  let L0 := mkLag 0 1 2 (by decide) (by rw [sp6F2Bilin_apply_explicit]; simp)
    (by rw [sp6F2Bilin_apply_explicit]; simp) (by rw [sp6F2Bilin_apply_explicit]; simp)
  fin_cases k
  · exact ⟨L0, L0, lagDist_self L0⟩
  · let L1 := mkLag 0 1 5 (by decide) (by rw [sp6F2Bilin_apply_explicit]; simp)
      (by rw [sp6F2Bilin_apply_explicit]; simp) (by rw [sp6F2Bilin_apply_explicit]; simp)
    refine ⟨L0, L1, ?_⟩
    have hinf : L0.1 ⊓ L1.1 = Submodule.span (ZMod 2)
        ({Pi.single (0 : Fin 6) 1, Pi.single 1 1} : Set (Fin 6 → ZMod 2)) := by
      refine le_antisymm ?_ (le_inf
        (Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp))
        (Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)))
      intro v ⟨hv0, hv1⟩
      have hv2 : v 2 = 0 := hmem_span 0 1 5 v hv1 2 (by decide) (by decide) (by decide)
      have hv3 : v 3 = 0 := hmem_span 0 1 2 v hv0 3 (by decide) (by decide) (by decide)
      have hv4 : v 4 = 0 := hmem_span 0 1 2 v hv0 4 (by decide) (by decide) (by decide)
      have hv5 : v 5 = 0 := hmem_span 0 1 2 v hv0 5 (by decide) (by decide) (by decide)
      have hveq : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp [hv2, hv3, hv4, hv5]
      rw [hveq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hdim : Module.finrank (ZMod 2) ((L0.1 ⊓ L1.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) =
        2 := by
      rw [hinf]
      exact (span_pair_of_isotropic_pair (u := Pi.single 0 1) (v := Pi.single 1 1)
        (fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0))
        (fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 1))
        (fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0))
        (by rw [sp6F2Bilin_apply_explicit]; simp)).1
    rw [lagDist_def, hdim]
  · let L2 := mkLag 0 4 5 (by decide) (by rw [sp6F2Bilin_apply_explicit]; simp)
      (by rw [sp6F2Bilin_apply_explicit]; simp) (by rw [sp6F2Bilin_apply_explicit]; simp)
    refine ⟨L0, L2, ?_⟩
    have hinf : L0.1 ⊓ L2.1 =
        Submodule.span (ZMod 2) ({Pi.single (0 : Fin 6) 1} : Set (Fin 6 → ZMod 2)) := by
      refine le_antisymm ?_ (le_inf
        (Submodule.span_mono (by intro x hx; rcases hx with rfl; simp))
        (Submodule.span_mono (by intro x hx; rcases hx with rfl; simp)))
      intro v ⟨hv0, hv2⟩
      have h1 : v 1 = 0 := hmem_span 0 4 5 v hv2 1 (by decide) (by decide) (by decide)
      have h2 : v 2 = 0 := hmem_span 0 4 5 v hv2 2 (by decide) (by decide) (by decide)
      have h3 : v 3 = 0 := hmem_span 0 1 2 v hv0 3 (by decide) (by decide) (by decide)
      have h4 : v 4 = 0 := hmem_span 0 1 2 v hv0 4 (by decide) (by decide) (by decide)
      have h5 : v 5 = 0 := hmem_span 0 1 2 v hv0 5 (by decide) (by decide) (by decide)
      have hveq : v = v 0 • Pi.single 0 1 := by
        ext j; fin_cases j <;> simp [h1, h2, h3, h4, h5]
      rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hdim : Module.finrank (ZMod 2) ((L0.1 ⊓ L2.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) =
        1 := by
      rw [hinf]
      exact finrank_span_singleton fun h ↦
        (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0)
    rw [lagDist_def, hdim]
  · let L3 := mkLag 3 4 5 (by decide) (by rw [sp6F2Bilin_apply_explicit]; simp)
      (by rw [sp6F2Bilin_apply_explicit]; simp) (by rw [sp6F2Bilin_apply_explicit]; simp)
    refine ⟨L0, L3, ?_⟩
    have hinf : L0.1 ⊓ L3.1 = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hv0, hv3⟩
      ext j; fin_cases j
      · exact hmem_span 3 4 5 v hv3 0 (by decide) (by decide) (by decide)
      · exact hmem_span 3 4 5 v hv3 1 (by decide) (by decide) (by decide)
      · exact hmem_span 3 4 5 v hv3 2 (by decide) (by decide) (by decide)
      · exact hmem_span 0 1 2 v hv0 3 (by decide) (by decide) (by decide)
      · exact hmem_span 0 1 2 v hv0 4 (by decide) (by decide) (by decide)
      · exact hmem_span 0 1 2 v hv0 5 (by decide) (by decide) (by decide)
    rw [lagDist_def, hinf, finrank_bot]

end LagrangianGeometry

/-! ### Section 2: Dual polar graph intersection numbers for $C_3(2)$ -/

section DualPolarIntersection

private lemma lagDist_eq_one_iff (L₁ L' : LagrangianSp6) :
    lagDist L₁ L' = 1 ↔ ∃ W : IsotropicPlaneSp6, W.1 ≤ L₁.1 ∧ W.1 ≤ L'.1 ∧ L' ≠ L₁ := by
  have hle : Module.finrank (ZMod 2) ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 3 :=
    (Submodule.finrank_mono inf_le_left).trans_eq L₁.2.1
  constructor
  · intro h
    have hdim :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 2 := by
      rw [lagDist_def] at h; omega
    have hiso : IsIsotropic sp6F2Bilin (L₁.1 ⊓ L'.1) :=
      isIsotropic_iff_forall.mpr fun u hu v hv ↦
        isIsotropic_iff_forall.mp L₁.2.2 u hu.1 v hv.1
    refine ⟨⟨L₁.1 ⊓ L'.1, hdim, hiso⟩, inf_le_left, inf_le_right, fun heq ↦ ?_⟩
    rw [heq, lagDist_self] at h; omega
  · rintro ⟨W, hWL₁, hWL', hne⟩
    have hleW : W.1 ≤ L₁.1 ⊓ L'.1 := le_inf hWL₁ hWL'
    have hge2 :
        2 ≤ Module.finrank (ZMod 2) ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
      have h := Submodule.finrank_mono hleW; rw [W.2.1] at h; exact h
    have hlt3 :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) < 3 := by
      by_contra h3
      have heq3 :
          Module.finrank (ZMod 2) ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 3 := by
        omega
      exact hne ((lagDist_eq_zero_iff L₁ L').mp (by rw [lagDist_def, heq3])).symm
    rw [lagDist_def]; omega

private lemma natCard_subtype_erase {α : Type*} [Finite α]
    (p : α → Prop) {a : α} (ha : p a) :
    Nat.card {x : α // p x} = Nat.card {x : α // p x ∧ x ≠ a} + 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  have hmem : a ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have herase : Finset.univ.filter (fun x ↦ p x ∧ x ≠ a) = (Finset.univ.filter p).erase a := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_comm]
  rw [herase, Finset.card_erase_of_mem hmem]
  exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨a, hmem⟩)).symm

/-- Uniform intersection dichotomy for a plane $W \le L_1$ and a second Lagrangian $L_2$:
among the two neighbors $L' \ne L_1$ containing $W$,
- if $L_1 \cap L_2 \le W$, one neighbor has distance $d(L_1, L_2) - 1$ to $L_2$ and the other has
  distance $d(L_1, L_2)$;
- if $L_1 \cap L_2 \not\le W$, both neighbors have distance $d(L_1, L_2) + 1$ to $L_2$. -/
private lemma dual_polar_neighbor_dichotomy (L₁ L₂ : LagrangianSp6)
    (W : IsotropicPlaneSp6) (hWL₁ : W.1 ≤ L₁.1) :
    (L₁.1 ⊓ L₂.1 ≤ W.1 →
      ∃ L_near L_same : LagrangianSp6,
        W.1 ≤ L_near.1 ∧ L_near ≠ L₁ ∧ W.1 ≤ L_same.1 ∧ L_same ≠ L₁ ∧ L_near ≠ L_same ∧
        (∀ L' : LagrangianSp6, W.1 ≤ L'.1 → L' ≠ L₁ → L' = L_near ∨ L' = L_same) ∧
        lagDist L_near L₂ = lagDist L₁ L₂ - 1 ∧ lagDist L_same L₂ = lagDist L₁ L₂) ∧
    (¬ (L₁.1 ⊓ L₂.1 ≤ W.1) →
      Nat.card {L' : LagrangianSp6 // W.1 ≤ L'.1 ∧ L' ≠ L₁} = 2 ∧
      ∀ L' : LagrangianSp6, W.1 ≤ L'.1 → L' ≠ L₁ → lagDist L' L₂ = lagDist L₁ L₂ + 1) := by
  classical
  have hcard2 : Nat.card {L' : LagrangianSp6 // W.1 ≤ L'.1 ∧ L' ≠ L₁} = 2 := by
    have h3 := natCard_lagrangian_containing_plane W
    have hsplit := natCard_subtype_erase (fun L' : LagrangianSp6 ↦ W.1 ≤ L'.1) hWL₁
    omega
  set M : Submodule (ZMod 2) (Fin 6 → ZMod 2) := sp6F2Bilin.orthogonal W.1 ⊓ L₂.1
  have hM_dim : Module.finrank (ZMod 2) M =
      Module.finrank (ZMod 2) ((W.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) + 1 := by
    have hM_eq : M = sp6F2Bilin.orthogonal (W.1 ⊔ L₂.1) := by
      rw [sp6_orthogonal_sup, lagrangianSp6_orthogonal_eq L₂]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.1 L₂.1
    rw [W.2.1, L₂.2.1] at hsup
    rw [hM_eq, finrank_orthogonal_sp6]
    have hle :
        Module.finrank (ZMod 2) ((W.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 2 :=
      (Submodule.finrank_mono inf_le_left).trans_eq W.2.1
    omega
  have hWL'_inf : ∀ L' : LagrangianSp6, W.1 ≤ L'.1 → L' ≠ L₁ → L₁.1 ⊓ L'.1 = W.1 :=
    fun L' hWL' hne ↦ by
      have hdist : lagDist L₁ L' = 1 := (lagDist_eq_one_iff L₁ L').mpr ⟨W, hWL₁, hWL', hne⟩
      have hdim :
          Module.finrank (ZMod 2) ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 2 := by
        have hle := (Submodule.finrank_mono (inf_le_left : L₁.1 ⊓ L'.1 ≤ L₁.1)).trans_eq L₁.2.1
        rw [lagDist_def] at hdist; omega
      exact (Submodule.eq_of_le_of_finrank_eq (le_inf hWL₁ hWL') (W.2.1.trans hdim.symm)).symm
  have hL'_le_M : ∀ L' : LagrangianSp6, W.1 ≤ L'.1 → L'.1 ⊓ L₂.1 ≤ M := fun L' hWL' x hx ↦
    ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
      isIsotropic_iff_forall.mp L'.2.2 w (hWL' hw) x hx.1, hx.2⟩
  constructor
  · intro hle
    have hWinf : W.1 ⊓ L₂.1 = L₁.1 ⊓ L₂.1 :=
      le_antisymm (inf_le_inf_right L₂.1 hWL₁) (le_inf hle inf_le_right)
    have hneL₁ : L₁ ≠ L₂ := fun h ↦ by
      rw [h] at hle; have := Submodule.finrank_mono hle
      rw [inf_idem, L₂.2.1, W.2.1] at this; omega
    have hI_le_M : L₁.1 ⊓ L₂.1 ≤ M := fun x hx ↦
      ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
        isIsotropic_iff_forall.mp L₁.2.2 w (hWL₁ hw) x hx.1, hx.2⟩
    have hMsdiff : Nat.card {v : Fin 6 → ZMod 2 // v ∈ M ∧ v ∉ L₁.1 ⊓ L₂.1} =
        2 ^ (Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) + 1) -
        2 ^ Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
      rw [natCard_sdiff_submodules hI_le_M, hM_dim, hWinf]
    have hpos : 0 < Nat.card {v : Fin 6 → ZMod 2 // v ∈ M ∧ v ∉ L₁.1 ⊓ L₂.1} := by
      rw [hMsdiff, pow_succ]
      have : 0 < 2 ^ Module.finrank (ZMod 2)
          ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by positivity
      omega
    obtain ⟨⟨v, hvM, hvnotI⟩⟩ := Nat.card_pos_iff.mp hpos
    have hvnotL₁ : v ∉ L₁.1 := fun hvL₁ ↦ hvnotI ⟨hvL₁, hvM.2⟩
    have hvnotW : v ∉ W.1 := fun hvW ↦ hvnotL₁ (hWL₁ hvW)
    let L_near : LagrangianSp6 :=
      ⟨W.1 ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)),
        by rw [finrank_sup_span_singleton hvnotW, W.2.1],
        isIsotropic_sup_span_singleton W.2.2 hvM.1⟩
    have hWnear : W.1 ≤ L_near.1 := le_sup_left
    have hnear_ne : L_near ≠ L₁ := fun h ↦
      hvnotL₁ (h ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hcard1 :
        Nat.card {L' : LagrangianSp6 // (W.1 ≤ L'.1 ∧ L' ≠ L₁) ∧ L' ≠ L_near} = 1 := by
      have hsplit := natCard_subtype_erase
        (fun L' : LagrangianSp6 ↦ W.1 ≤ L'.1 ∧ L' ≠ L₁) ⟨hWnear, hnear_ne⟩
      omega
    have hpos1 :
        0 < Nat.card {L' : LagrangianSp6 // (W.1 ≤ L'.1 ∧ L' ≠ L₁) ∧ L' ≠ L_near} := by omega
    obtain ⟨⟨L_same, ⟨hWsame, hsame_ne⟩, hsame_ne_near⟩⟩ := Nat.card_pos_iff.mp hpos1
    have hexh : ∀ L' : LagrangianSp6, W.1 ≤ L'.1 → L' ≠ L₁ → L' = L_near ∨ L' = L_same := by
      intro L' hWL' hne₁
      by_cases h1 : L' = L_near
      · exact Or.inl h1
      · right
        have hcard_le :
            Fintype.card {x : LagrangianSp6 // (W.1 ≤ x.1 ∧ x ≠ L₁) ∧ x ≠ L_near} ≤ 1 := by
          rw [← Nat.card_eq_fintype_card]; omega
        have hsub : Subsingleton
            {x : LagrangianSp6 // (W.1 ≤ x.1 ∧ x ≠ L₁) ∧ x ≠ L_near} :=
          Fintype.card_le_one_iff_subsingleton.mp hcard_le
        exact congrArg Subtype.val
          (Subsingleton.elim (⟨L', ⟨hWL', hne₁⟩, h1⟩ :
              {x : LagrangianSp6 // (W.1 ≤ x.1 ∧ x ≠ L₁) ∧ x ≠ L_near})
            ⟨L_same, ⟨hWsame, hsame_ne⟩, hsame_ne_near⟩)
    have hnear_inf : L_near.1 ⊓ L₂.1 = M := by
      refine Submodule.eq_of_le_of_finrank_eq (hL'_le_M L_near hWnear) ?_
      have hle_sub : (W.1 ⊓ L₂.1) ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)) ≤
          L_near.1 ⊓ L₂.1 :=
        sup_le (inf_le_inf_right L₂.1 hWnear)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            ⟨Submodule.mem_sup_right (Submodule.subset_span rfl), hvM.2⟩))
      have hvnotWL₂ : v ∉ W.1 ⊓ L₂.1 := fun h ↦ hvnotW h.1
      have hge := Submodule.finrank_mono hle_sub
      rw [finrank_sup_span_singleton hvnotWL₂] at hge
      have hle_top := Submodule.finrank_mono (hL'_le_M L_near hWnear)
      omega
    have hsame_inf : L_same.1 ⊓ L₂.1 = L₁.1 ⊓ L₂.1 := by
      have hge : L₁.1 ⊓ L₂.1 ≤ L_same.1 ⊓ L₂.1 := hWinf ▸ inf_le_inf_right L₂.1 hWsame
      refine (Submodule.eq_of_le_of_finrank_eq hge ?_).symm
      have hleM := Submodule.finrank_mono (hL'_le_M L_same hWsame)
      rw [hM_dim, hWinf] at hleM
      have hneM : L_same.1 ⊓ L₂.1 ≠ M := fun heq ↦ by
        have hv_in : v ∈ L_same.1 := (heq.symm ▸ hvM).1
        have hle_near : L_near.1 ≤ L_same.1 :=
          sup_le hWsame (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_in))
        exact hsame_ne_near
          (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle_near
            (L_near.2.1.trans L_same.2.1.symm))).symm
      have hge_dim := Submodule.finrank_mono hge
      have hltM :
          Module.finrank (ZMod 2) ((L_same.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) <
          Module.finrank (ZMod 2) M := by
        by_contra hgeM
        rw [hM_dim, hWinf] at hgeM
        exact hneM (Submodule.eq_of_le_of_finrank_eq (hL'_le_M L_same hWsame)
          (by rw [hM_dim, hWinf]; omega))
      rw [hM_dim, hWinf] at hltM; omega
    have hdist_pos : 1 ≤ lagDist L₁ L₂ := by
      have hne0 : lagDist L₁ L₂ ≠ 0 := fun h ↦ hneL₁ ((lagDist_eq_zero_iff L₁ L₂).mp h)
      omega
    refine ⟨L_near, L_same, hWnear, hnear_ne, hWsame, hsame_ne, hsame_ne_near.symm, hexh, ?_, ?_⟩
    · rw [lagDist_def, lagDist_def, hnear_inf, hM_dim, hWinf]; omega
    · rw [lagDist_def, lagDist_def, hsame_inf]
  · intro hnle
    refine ⟨hcard2, fun L' hWL' hne₁ ↦ ?_⟩
    have hWlt : W.1 ⊓ L₂.1 < L₁.1 ⊓ L₂.1 :=
      lt_of_le_of_ne (inf_le_inf_right L₂.1 hWL₁) fun heq ↦ hnle (heq ▸ inf_le_left)
    have hdim_lt : Module.finrank (ZMod 2) ((W.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) <
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) :=
      Submodule.finrank_lt_finrank_of_lt hWlt
    have hI_le_M : L₁.1 ⊓ L₂.1 ≤ M := fun x hx ↦
      ⟨LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦
        isIsotropic_iff_forall.mp L₁.2.2 w (hWL₁ hw) x hx.1, hx.2⟩
    have hI_le_M_dim := Submodule.finrank_mono hI_le_M
    have hMeq : L₁.1 ⊓ L₂.1 = M := Submodule.eq_of_le_of_finrank_eq hI_le_M (by omega)
    have hinf_eq : L'.1 ⊓ L₂.1 = W.1 ⊓ L₂.1 := by
      refine le_antisymm ?_ (inf_le_inf_right L₂.1 hWL')
      intro x hx
      have hxI : x ∈ L₁.1 ⊓ L₂.1 := hMeq.symm ▸ hL'_le_M L' hWL' hx
      have hxW : x ∈ W.1 := hWL'_inf L' hWL' hne₁ ▸ ⟨hxI.1, hx.1⟩
      exact ⟨hxW, hx.2⟩
    have hle3 :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 3 :=
      (Submodule.finrank_mono inf_le_left).trans_eq L₁.2.1
    rw [lagDist_def, lagDist_def, hinf_eq]; omega

/-- Collapsed intersection matrix $B_{i,j}$ of the dual polar graph $C_3(2)$. -/
def dualPolarB (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 1 => 14
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 12
  | 2, 1 => 3 | 2, 2 => 3 | 2, 3 => 8
  | 3, 2 => 7 | 3, 3 => 7
  | _, _ => 0

@[simp] theorem dualPolarB_zero_zero : dualPolarB 0 0 = 0 := rfl

@[simp] theorem dualPolarB_zero_one : dualPolarB 0 1 = 14 := rfl

@[simp] theorem dualPolarB_zero_two : dualPolarB 0 2 = 0 := rfl

@[simp] theorem dualPolarB_zero_three : dualPolarB 0 3 = 0 := rfl

@[simp] theorem dualPolarB_one_zero : dualPolarB 1 0 = 1 := rfl

@[simp] theorem dualPolarB_one_one : dualPolarB 1 1 = 1 := rfl

@[simp] theorem dualPolarB_one_two : dualPolarB 1 2 = 12 := rfl

@[simp] theorem dualPolarB_one_three : dualPolarB 1 3 = 0 := rfl

@[simp] theorem dualPolarB_two_zero : dualPolarB 2 0 = 0 := rfl

@[simp] theorem dualPolarB_two_one : dualPolarB 2 1 = 3 := rfl

@[simp] theorem dualPolarB_two_two : dualPolarB 2 2 = 3 := rfl

@[simp] theorem dualPolarB_two_three : dualPolarB 2 3 = 8 := rfl

@[simp] theorem dualPolarB_three_zero : dualPolarB 3 0 = 0 := rfl

@[simp] theorem dualPolarB_three_one : dualPolarB 3 1 = 0 := rfl

@[simp] theorem dualPolarB_three_two : dualPolarB 3 2 = 7 := rfl

@[simp] theorem dualPolarB_three_three : dualPolarB 3 3 = 7 := rfl

private lemma natCard_plane_containing_inter (L₁ L₂ : LagrangianSp6) :
    Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ L₁.1 ⊓ L₂.1 ≤ W.1} =
      match lagDist L₁ L₂ with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | _ => 0 := by
  have hle3 :
      Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) ≤ 3 :=
    (Submodule.finrank_mono inf_le_left).trans_eq L₁.2.1
  have hd_cases :
      lagDist L₁ L₂ = 0 ∨ lagDist L₁ L₂ = 1 ∨ lagDist L₁ L₂ = 2 ∨ lagDist L₁ L₂ = 3 := by
    have := lagDist_le_three L₁ L₂; omega
  rcases hd_cases with h0 | h1 | h2 | h3
  · rw [h0]; simp only
    have heq : L₁ = L₂ := (lagDist_eq_zero_iff L₁ L₂).mp h0
    subst heq
    have : IsEmpty {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ L₁.1 ⊓ L₁.1 ≤ W.1} :=
      ⟨fun ⟨W, _, hle⟩ ↦ by
        have := Submodule.finrank_mono hle; rw [inf_idem, L₁.2.1, W.2.1] at this; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  · rw [h1]; simp only
    have hdim2 :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 2 := by
      rw [lagDist_def] at h1; omega
    let W₀ : IsotropicPlaneSp6 :=
      ⟨L₁.1 ⊓ L₂.1, hdim2, isIsotropic_iff_forall.mpr fun u hu v hv ↦
        isIsotropic_iff_forall.mp L₁.2.2 u hu.1 v hv.1⟩
    have : Unique {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ L₁.1 ⊓ L₂.1 ≤ W.1} :=
      { default := ⟨W₀, inf_le_left, le_rfl⟩
        uniq := fun ⟨W, _, hle⟩ ↦ Subtype.ext (Subtype.ext
          (Submodule.eq_of_le_of_finrank_eq hle (hdim2.trans W.2.1.symm)).symm) }
    exact Nat.card_unique
  · rw [h2]; simp only
    have hdim1 :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 1 := by
      rw [lagDist_def] at h2; omega
    have hnz : 0 < Nat.card {v : Fin 6 → ZMod 2 // v ∈ L₁.1 ⊓ L₂.1 ∧ v ≠ 0} := by
      rw [natCard_nonzero_mem_submodule, hdim1]; norm_num
    obtain ⟨⟨v, hvI, hv0⟩⟩ := Nat.card_pos_iff.mp hnz
    have hspan : Submodule.span (ZMod 2) ({v} : Set (Fin 6 → ZMod 2)) = L₁.1 ⊓ L₂.1 :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvI))
        ((finrank_span_singleton hv0).trans hdim1.symm)
    have heq : Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ L₁.1 ⊓ L₂.1 ≤ W.1} =
        Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ v ∈ W.1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ by
        rw [← hspan, Submodule.span_le, Set.singleton_subset_iff]; rfl)
    rw [heq, natCard_plane_in_lagrangian_containing_vec L₁ hvI.1 hv0]
  · rw [h3]; simp only
    have hdim0 :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ L₂.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 0 := by
      rw [lagDist_def] at h3; omega
    have hbot : L₁.1 ⊓ L₂.1 = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    have heq : Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ L₁.1 ⊓ L₂.1 ≤ W.1} =
        Nat.card {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ by simp [hbot])
    rw [heq, natCard_plane_le_lagrangian L₁]

/-- Exact intersection count in the dual polar graph $C_3(2)$: for any two Lagrangians $L_1, L_2$
and any $j \in \mathbb{N}$, the number of neighbors $L'$ of $L_1$ at distance $j$ from $L_2$ equals
`TauCeti.dualPolarB (lagDist L₁ L₂) j`. -/
theorem card_dual_polar_intersection (L₁ L₂ : LagrangianSp6) (j : ℕ) :
    Nat.card {L' : LagrangianSp6 // lagDist L₁ L' = 1 ∧ lagDist L' L₂ = j} =
      dualPolarB (lagDist L₁ L₂) j := by
  classical
  let Planes := {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1}
  let S := {L' : LagrangianSp6 // lagDist L₁ L' = 1 ∧ lagDist L' L₂ = j}
  have hmap : ∀ a : S, ∃ W : Planes, W.1.1 = L₁.1 ⊓ a.1.1 := fun a ↦ by
    obtain ⟨W, hWL₁, hWa, _⟩ := (lagDist_eq_one_iff L₁ a.1).mp a.2.1
    have hdim :
        Module.finrank (ZMod 2) ((L₁.1 ⊓ a.1.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 2 := by
      have hle := (Submodule.finrank_mono (inf_le_left : L₁.1 ⊓ a.1.1 ≤ L₁.1)).trans_eq L₁.2.1
      have hd := a.2.1; rw [lagDist_def] at hd; omega
    exact ⟨⟨W, hWL₁⟩, Submodule.eq_of_le_of_finrank_eq (le_inf hWL₁ hWa) (W.2.1.trans hdim.symm)⟩
  let f : S → Planes := fun a ↦ ⟨⟨L₁.1 ⊓ a.1.1,
    by obtain ⟨W, hW⟩ := hmap a; rw [← hW]; exact W.1.2.1,
    by obtain ⟨W, hW⟩ := hmap a; rw [← hW]; exact W.1.2.2⟩, inf_le_left⟩
  have hfib_sum : Nat.card S = ∑ W : Planes, Nat.card {a : S // f a = W} := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  have hfib_val : ∀ W : Planes, Nat.card {a : S // f a = W} =
      if L₁.1 ⊓ L₂.1 ≤ W.1.1 then
        (if j = lagDist L₁ L₂ - 1 then 1 else 0) + (if j = lagDist L₁ L₂ then 1 else 0)
      else
        if j = lagDist L₁ L₂ + 1 then 2 else 0 := fun ⟨W, hWL₁⟩ ↦ by
    have hfib_eqv : {a : S // f a = ⟨W, hWL₁⟩} ≃
        {L' : LagrangianSp6 // (W.1 ≤ L'.1 ∧ L' ≠ L₁) ∧ lagDist L' L₂ = j} :=
      { toFun := fun ⟨⟨L', h1, hj⟩, hf⟩ ↦
          have hW : L₁.1 ⊓ L'.1 = W.1 := congrArg (fun x : Planes ↦ x.1.1) hf
          ⟨L', ⟨hW ▸ inf_le_right, fun h ↦ by rw [h, lagDist_self] at h1; omega⟩, hj⟩
        invFun := fun ⟨L', ⟨hWL', hne⟩, hj⟩ ↦
          have h1 : lagDist L₁ L' = 1 := (lagDist_eq_one_iff L₁ L').mpr ⟨W, hWL₁, hWL', hne⟩
          have hdim : Module.finrank (ZMod 2)
              ((L₁.1 ⊓ L'.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 2 := by
            have hle :=
              (Submodule.finrank_mono (inf_le_left : L₁.1 ⊓ L'.1 ≤ L₁.1)).trans_eq L₁.2.1
            rw [lagDist_def] at h1; omega
          ⟨⟨L', h1, hj⟩, Subtype.ext (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
            (le_inf hWL₁ hWL') (W.2.1.trans hdim.symm)).symm)⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl }
    rw [Nat.card_congr hfib_eqv]
    have hdich := dual_polar_neighbor_dichotomy L₁ L₂ W hWL₁
    by_cases hle : L₁.1 ⊓ L₂.1 ≤ W.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      obtain ⟨Ln, Ls, hWn, hnen, hWs, hnes, hns, hexh, hdn, hds⟩ := hdich.1 hle
      have hpos : 1 ≤ lagDist L₁ L₂ := by
        by_contra h0
        have heq : L₁ = L₂ := (lagDist_eq_zero_iff L₁ L₂).mp (by omega)
        rw [heq] at hle; have := Submodule.finrank_mono hle
        rw [inf_idem, L₂.2.1, W.2.1] at this; omega
      have hset : Finset.univ.filter (fun L' : LagrangianSp6 ↦
          (W.1 ≤ L'.1 ∧ L' ≠ L₁) ∧ lagDist L' L₂ = j) =
          (if j = lagDist L₁ L₂ - 1 then ({Ln} : Finset LagrangianSp6) else ∅) ∪
          (if j = lagDist L₁ L₂ then ({Ls} : Finset LagrangianSp6) else ∅) := by
        ext L'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨⟨hWL', hne⟩, hj⟩
          rcases hexh L' hWL' hne with rfl | rfl
          · left; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hj.symm.trans hdn) h)]; simp
          · right; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hj.symm.trans hds) h)]; simp
        · rintro (h | h)
          · split_ifs at h with hj
            · rw [Finset.mem_singleton.mp h]; exact ⟨⟨hWn, hnen⟩, hdn.trans hj.symm⟩
            · simp at h
          · split_ifs at h with hj
            · rw [Finset.mem_singleton.mp h]; exact ⟨⟨hWs, hnes⟩, hds.trans hj.symm⟩
            · simp at h
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        split_ifs at hx1 hx2
        · exact hns ((Finset.mem_singleton.mp hx1).symm.trans (Finset.mem_singleton.mp hx2))
        all_goals simp at hx1 hx2
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      obtain ⟨hc2, hall⟩ := hdich.2 hle
      split_ifs with hj
      · refine (Nat.card_congr (Equiv.subtypeEquivRight fun L' ↦ ?_)).trans hc2
        exact and_iff_left_of_imp fun ⟨hWL', hne⟩ ↦ (hall L' hWL' hne).trans hj.symm
      · have : IsEmpty {L' : LagrangianSp6 // (W.1 ≤ L'.1 ∧ L' ≠ L₁) ∧ lagDist L' L₂ = j} :=
          ⟨fun ⟨L', ⟨hWL', hne⟩, hEq⟩ ↦ hj (hEq.symm.trans (hall L' hWL' hne))⟩
        exact Nat.card_eq_zero.mpr (Or.inl this)
  rw [hfib_sum]; simp_rw [hfib_val]
  let c := (Finset.univ.filter (fun W : Planes ↦ L₁.1 ⊓ L₂.1 ≤ W.1.1)).card
  have hc_val : c = match lagDist L₁ L₂ with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | _ => 0 := by
    have hcard := natCard_plane_containing_inter L₁ L₂
    have heqv : {W : Planes // L₁.1 ⊓ L₂.1 ≤ W.1.1} ≃
        {W : IsotropicPlaneSp6 // W.1 ≤ L₁.1 ∧ L₁.1 ⊓ L₂.1 ≤ W.1} :=
      { toFun := fun ⟨⟨W, h1⟩, h2⟩ ↦ ⟨W, h1, h2⟩
        invFun := fun ⟨W, h1, h2⟩ ↦ ⟨⟨W, h1⟩, h2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    exact hcard
  have htot : (Finset.univ : Finset Planes).card = 7 := by
    rw [← Fintype.card, ← Nat.card_eq_fintype_card]; exact natCard_plane_le_lagrangian L₁
  have hcomp : (Finset.univ.filter (fun W : Planes ↦ ¬ L₁.1 ⊓ L₂.1 ≤ W.1.1)).card = 7 - c := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Planes))
      (p := fun W : Planes ↦ L₁.1 ⊓ L₂.1 ≤ W.1.1)
    rw [htot] at hadd; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  change c * _ + (Finset.univ.filter (fun W : Planes ↦ ¬ L₁.1 ⊓ L₂.1 ≤ W.1.1)).card * _ = _
  rw [hcomp, hc_val]
  have hd_cases :
      lagDist L₁ L₂ = 0 ∨ lagDist L₁ L₂ = 1 ∨ lagDist L₁ L₂ = 2 ∨ lagDist L₁ L₂ = 3 := by
    have := lagDist_le_three L₁ L₂; omega
  rcases hd_cases with h | h | h | h <;> rw [h] <;>
    (by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;>
      by_cases hj2 : j = 2 <;> by_cases hj3 : j = 3 <;>
      simp [dualPolarB, hj0, hj1, hj2, hj3])

end DualPolarIntersection

end TauCeti
