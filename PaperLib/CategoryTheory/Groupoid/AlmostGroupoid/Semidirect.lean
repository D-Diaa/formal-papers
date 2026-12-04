module

public import PaperLib.CategoryTheory.Groupoid.AlmostGroupoid.Basic

/-!
# Actions and Semidirect Products of Almost Groupoids

Develops actions and semidirect products of almost groupoids (Gh. Ivan 2025):

1. **Almost groupoid actions (`AlmostGroupoidAction 𝒜 ℬ`)**: fiber-preserving actions
   `smul : G → H → H` commuting with composable multiplication on both sides and fixing local
   units, together with automatic homomorphism (`smul_isHom`), local-unit preservation
   (`θ_smul_apply`), inversion compatibility (`smul_inv`), and product compatibility (`smul_mul`).
2. **Semidirect product (`AlmostGroupoid.semidirectProduct α`)**: the twisted almost groupoid
   structure on `G × H` over `𝒜.units ×ˢ ℬ.units` with `(g₁, h₁) * (g₂, h₂) = (g₁ * g₂,
   h₁ * (g₁ • h₂))` and `(g, h)⁻¹ = (g⁻¹, g⁻¹ • h⁻¹)`, first-projection morphism
   `semidirectProductFstHom`, reduction to `𝒜.prod ℬ` under `trivialAction`, and the internal
   conjugation action `conjAction`.
3. **Concrete `[Nontrivial]` non-abelian witness**: `ofGroup (Multiplicative (ZMod 2))` acting on
   `ofGroup (Multiplicative (ZMod 3))` by inversion yields a finite order-6 non-abelian semidirect
   product of two abelian almost groupoids.

## Main definitions

- `PaperLib.CategoryTheory.AlmostGroupoidAction`: fiber-preserving action of an almost groupoid on
  another almost groupoid.
- `PaperLib.CategoryTheory.AlmostGroupoid.semidirectProduct`,
  `PaperLib.CategoryTheory.AlmostGroupoid.semidirectProductFstHom`: semidirect product almost
  groupoid and its first-projection morphism.
- `PaperLib.CategoryTheory.AlmostGroupoid.trivialAction`,
  `PaperLib.CategoryTheory.AlmostGroupoid.conjAction`,
  `PaperLib.CategoryTheory.AlmostGroupoid.zmod2InversionAction`: trivial, internal conjugation, and
  finite inversion action constructors.

## Main results

- `PaperLib.CategoryTheory.AlmostGroupoidAction.smul_isHom`,
  `PaperLib.CategoryTheory.AlmostGroupoidAction.θ_smul_apply`,
  `PaperLib.CategoryTheory.AlmostGroupoidAction.smul_inv`,
  `PaperLib.CategoryTheory.AlmostGroupoidAction.smul_mul`: automatic endomorphism,
  fiber-preservation, inversion, and multiplication laws for almost groupoid actions.
- `PaperLib.CategoryTheory.AlmostGroupoid.semidirectProduct_comp_iff`,
  `PaperLib.CategoryTheory.AlmostGroupoid.semidirectProduct_isHom_fst`,
  `PaperLib.CategoryTheory.AlmostGroupoid.semidirectProduct_trivialAction`: composability,
  projection homomorphism, and reduction of the trivial semidirect product to the direct product.
- `PaperLib.CategoryTheory.AlmostGroupoid.semidirect_zmod2_zmod3_units`,
  `PaperLib.CategoryTheory.AlmostGroupoid.not_isAbelian_semidirect_zmod2_zmod3`: finite order-6
  non-abelian semidirect product of two abelian almost groupoids.

## References

- P. J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold, 1971.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, 1998, `doi:10.1007/978-1-4757-4721-8`, ISBN 978-0-387-98403-2.
- Gh. Ivan, *On three generalizations of the group concept: groupoid, generalized group and almost
  groupoid*, `arXiv:2510.27652` (2025).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
universe u v

/-- An *almost groupoid action* of `𝒜 : AlmostGroupoid G` on `ℬ : AlmostGroupoid H`
(Gh. Ivan 2025), given by a map `smul : G → H → H` compatible with composable multiplication in
both arguments and fixing local units on both sides. -/
@[ext] structure AlmostGroupoidAction {G : Type u} {H : Type v}
    (𝒜 : AlmostGroupoid G) (ℬ : AlmostGroupoid H) where
  /-- Action operation `(g, h) ↦ g • h`. -/
  smul : G → H → H
  /-- Associativity over composable products in `G`: `(g₁ * g₂) • h = g₁ • (g₂ • h)`. -/
  mul_smul : ∀ {g₁ g₂ : G} (h₁₂ : 𝒜.Comp g₁ g₂) (h : H),
    smul (𝒜.mul g₁ g₂ h₁₂) h = smul g₁ (smul g₂ h)
  /-- Multiplicativity over composable products in `H`. -/
  smul_mul? : ∀ (g : G) {h₁ h₂ : H}, ℬ.Comp h₁ h₂ →
    ℬ.mul? (smul g h₁) (smul g h₂) = (ℬ.mul? h₁ h₂).map (smul g)
  /-- Local units of `𝒜` act as the identity on `H`. -/
  θ_smul : ∀ (g : G) (h : H), smul (𝒜.θ g) h = h
  /-- Every element of `G` fixes local units of `ℬ`. -/
  smul_θ : ∀ (g : G) (h : H), smul g (ℬ.θ h) = ℬ.θ h

attribute [simp, grind =] AlmostGroupoidAction.θ_smul AlmostGroupoidAction.smul_θ

namespace AlmostGroupoidAction
variable {G : Type u} {H : Type v} {𝒜 : AlmostGroupoid G} {ℬ : AlmostGroupoid H}
variable (α : AlmostGroupoidAction 𝒜 ℬ)

lemma mem_units_smul {u : G} (hu : u ∈ 𝒜.units) (h : H) : α.smul u h = h := by
  rw [← 𝒜.mem_units_iff.mp hu, α.θ_smul]

lemma smul_mem_units (g : G) {v : H} (hv : v ∈ ℬ.units) : α.smul g v = v := by
  rw [← ℬ.mem_units_iff.mp hv, α.smul_θ]

/-- For every `g : G`, `α.smul g : H → H` is an almost groupoid endomorphism of `ℬ`. -/
theorem smul_isHom (g : G) : ℬ.IsHom ℬ (α.smul g) := by
  rw [AlmostGroupoid.isHom_def]
  exact fun _ _ hh ↦ α.smul_mul? g hh

/-- An almost groupoid action preserves every local unit fiber of `ℬ`: `θ (g • h) = θ h`. -/
@[simp, grind =] theorem θ_smul_apply (g : G) (h : H) : ℬ.θ (α.smul g h) = ℬ.θ h := by
  rw [← (α.smul_isHom g).map_θ h, α.smul_θ]

lemma comp_smul_iff (g : G) {h₁ h₂ : H} :
    ℬ.Comp (α.smul g h₁) (α.smul g h₂) ↔ ℬ.Comp h₁ h₂ := by
  simp

/-- Action by `g` commutes with inversion in `ℬ`: `g • h⁻¹ = (g • h)⁻¹`. -/
@[simp, grind =] theorem smul_inv (g : G) (h : H) :
    α.smul g (ℬ.inv h) = ℬ.inv (α.smul g h) :=
  (α.smul_isHom g).map_inv h

/-- Action by `g` distributes over totalized composable multiplication in `ℬ`. -/
theorem smul_mul (g : G) {h₁ h₂ : H} (hh : ℬ.Comp h₁ h₂) :
    α.smul g (ℬ.mul h₁ h₂ hh) =
      ℬ.mul (α.smul g h₁) (α.smul g h₂) ((α.smul_isHom g).comp_map hh) :=
  ((α.smul_isHom g).map_mul hh).symm

@[simp, grind =] lemma inv_smul_smul (g : G) (h : H) :
    α.smul (𝒜.inv g) (α.smul g h) = h := by
  rw [← α.mul_smul (𝒜.comp_inv_self g), 𝒜.mul_inv_self, α.θ_smul]

@[simp, grind =] lemma smul_inv_smul (g : G) (h : H) :
    α.smul g (α.smul (𝒜.inv g) h) = h := by
  rw [← α.mul_smul (𝒜.comp_self_inv g), 𝒜.mul_self_inv, α.θ_smul]

end AlmostGroupoidAction

namespace AlmostGroupoid

section SemidirectProduct
variable {G : Type u} {H : Type v} {𝒜 : AlmostGroupoid G} {ℬ : AlmostGroupoid H}
variable (α : AlmostGroupoidAction 𝒜 ℬ)

/-- The *semidirect product* `G ⋉_α H` of two almost groupoids along an action
`α : AlmostGroupoidAction 𝒜 ℬ`. -/
def semidirectProduct : AlmostGroupoid (G × H) where
  θ p := (𝒜.θ p.1, ℬ.θ p.2)
  mul? p q := match 𝒜.mul? p.1 q.1, ℬ.mul? p.2 (α.smul p.1 q.2) with
    | some g, some h => some (g, h)
    | _, _ => none
  inv p := (𝒜.inv p.1, α.smul (𝒜.inv p.1) (ℬ.inv p.2))
  comp_iff_θ_eq p q := by
    have h1 := 𝒜.comp_iff_θ_eq p.1 q.1
    have h2 := (ℬ.comp_iff_θ_eq p.2 (α.smul p.1 q.2)).trans (by rw [α.θ_smul_apply])
    rw [Prod.ext_iff, ← h1, ← h2]
    cases 𝒜.mul? p.1 q.1 <;> cases ℬ.mul? p.2 (α.smul p.1 q.2) <;> simp
  mul?_assoc p q r := by
    by_cases h12 : 𝒜.Comp p.1 q.1 ∧ ℬ.Comp p.2 q.2
    · by_cases h23 : 𝒜.Comp q.1 r.1 ∧ ℬ.Comp q.2 r.2
      · have hc1 : ℬ.Comp p.2 (α.smul p.1 q.2) := by simp [ℬ.comp_iff.mp h12.2]
        have hc2 : ℬ.Comp q.2 (α.smul q.1 r.2) := by simp [ℬ.comp_iff.mp h23.2]
        have hc_lhs_g : 𝒜.Comp p.1 (𝒜.mul q.1 r.1 h23.1) := 𝒜.comp_mul_right h12.1 h23.1
        have hc_rhs_g : 𝒜.Comp (𝒜.mul p.1 q.1 h12.1) r.1 := 𝒜.comp_mul_left h12.1 h23.1
        have hc_lhs_h : ℬ.Comp p.2 (α.smul p.1 (ℬ.mul q.2 (α.smul q.1 r.2) hc2)) := by
          simp [ℬ.comp_iff.mp h12.2]
        have hc_rhs_h : ℬ.Comp (ℬ.mul p.2 (α.smul p.1 q.2) hc1)
            (α.smul (𝒜.mul p.1 q.1 h12.1) r.2) := by
          simp [(ℬ.comp_iff.mp h12.2).trans (ℬ.comp_iff.mp h23.2)]
        rw [𝒜.mul?_eq_some h23.1, ℬ.mul?_eq_some hc2, 𝒜.mul?_eq_some h12.1, ℬ.mul?_eq_some hc1]
        dsimp only [Option.bind_some]
        rw [𝒜.mul?_eq_some hc_lhs_g, ℬ.mul?_eq_some hc_lhs_h,
          𝒜.mul?_eq_some hc_rhs_g, ℬ.mul?_eq_some hc_rhs_h]
        refine congrArg some (Prod.ext (𝒜.mul_assoc h12.1 h23.1).symm ?_)
        have hsmul : α.smul p.1 (ℬ.mul q.2 (α.smul q.1 r.2) hc2) =
            ℬ.mul (α.smul p.1 q.2) (α.smul (𝒜.mul p.1 q.1 h12.1) r.2)
              (by simp [ℬ.comp_iff.mp h23.2]) := by
          rw [α.smul_mul p.1 hc2]
          congr 1
          exact (α.mul_smul h12.1 r.2).symm
        have hlhs : ℬ.mul p.2 (α.smul p.1 (ℬ.mul q.2 (α.smul q.1 r.2) hc2)) hc_lhs_h =
            ℬ.mul p.2 (ℬ.mul (α.smul p.1 q.2) (α.smul (𝒜.mul p.1 q.1 h12.1) r.2)
              (by simp [ℬ.comp_iff.mp h23.2])) (by simp [ℬ.comp_iff.mp h12.2]) := by
          congr 1
        rw [hlhs, ← ℬ.mul_assoc]
      · have hc1 : ℬ.Comp p.2 (α.smul p.1 q.2) := by simp [ℬ.comp_iff.mp h12.2]
        rw [𝒜.mul?_eq_some h12.1, ℬ.mul?_eq_some hc1]
        dsimp only [Option.bind_some]
        refine Eq.trans (b := none) ?_ ?_
        · rcases hg : 𝒜.mul? q.1 r.1 with _ | g
          · rfl
          · rcases hh : ℬ.mul? q.2 (α.smul q.1 r.2) with _ | h
            · rfl
            · exfalso
              refine h23 ⟨𝒜.comp_iff_isSome.mpr (by rw [hg]; rfl), ?_⟩
              have hc : ℬ.Comp q.2 (α.smul q.1 r.2) := ℬ.comp_iff_isSome.mpr (by rw [hh]; rfl)
              simpa using hc
        · rcases hg : 𝒜.mul? (𝒜.mul p.1 q.1 h12.1) r.1 with _ | g
          · rfl
          · rcases hh : ℬ.mul? (ℬ.mul p.2 (α.smul p.1 q.2) hc1)
                (α.smul (𝒜.mul p.1 q.1 h12.1) r.2) with _ | h
            · rfl
            · exfalso
              have hcg : 𝒜.Comp q.1 r.1 := by
                have := 𝒜.comp_iff.mp (𝒜.comp_iff_isSome.mpr (by rw [hg]; rfl))
                rw [𝒜.θ_mul, 𝒜.comp_iff.mp h12.1] at this
                exact 𝒜.comp_iff.mpr this
              have hch : ℬ.Comp q.2 r.2 := by
                have := ℬ.comp_iff.mp (ℬ.comp_iff_isSome.mpr (by rw [hh]; rfl))
                rw [ℬ.θ_mul, α.θ_smul_apply, ℬ.comp_iff.mp h12.2] at this
                exact ℬ.comp_iff.mpr this
              exact h23 ⟨hcg, hch⟩
    · refine Eq.trans (b := none) ?_ ?_
      · rcases hqrg : 𝒜.mul? q.1 r.1 with _ | g23
        · rfl
        · rcases hqrh : ℬ.mul? q.2 (α.smul q.1 r.2) with _ | h23
          · rfl
          · dsimp only [Option.bind_some]
            rcases hg : 𝒜.mul? p.1 g23 with _ | g
            · rfl
            · rcases hh : ℬ.mul? p.2 (α.smul p.1 h23) with _ | h
              · rfl
              · exfalso
                have hcg : 𝒜.Comp p.1 q.1 := by
                  have := 𝒜.comp_iff.mp (𝒜.comp_iff_isSome.mpr (by rw [hg]; rfl))
                  rw [𝒜.θ_mul_of_mul?_eq_some hqrg] at this
                  exact 𝒜.comp_iff.mpr this
                have hch : ℬ.Comp p.2 q.2 := by
                  have := ℬ.comp_iff.mp (ℬ.comp_iff_isSome.mpr (by rw [hh]; rfl))
                  rw [α.θ_smul_apply, ℬ.θ_mul_of_mul?_eq_some hqrh] at this
                  exact ℬ.comp_iff.mpr this
                exact h12 ⟨hcg, hch⟩
      · symm
        rcases hg : 𝒜.mul? p.1 q.1 with _ | g
        · rfl
        · rcases hh : ℬ.mul? p.2 (α.smul p.1 q.2) with _ | h
          · rfl
          · exfalso
            refine h12 ⟨𝒜.comp_iff_isSome.mpr (by rw [hg]; rfl), ?_⟩
            have hc : ℬ.Comp p.2 (α.smul p.1 q.2) := ℬ.comp_iff_isSome.mpr (by rw [hh]; rfl)
            simpa using hc
  mul?_θ_self p := by simp
  mul?_self_θ p := by simp
  mul?_inv_self p := by
    dsimp only
    rw [𝒜.mul?_inv_self p.1, α.smul_mul? (𝒜.inv p.1) (ℬ.comp_inv_self p.2),
      ℬ.mul?_inv_self p.2, Option.map_some, α.smul_θ]
  mul?_self_inv p := by
    dsimp only
    rw [𝒜.mul?_self_inv p.1, α.smul_inv_smul p.1 (ℬ.inv p.2), ℬ.mul?_self_inv p.2]

@[simp, grind =] lemma semidirectProduct_θ (p : G × H) :
    (semidirectProduct α).θ p = (𝒜.θ p.1, ℬ.θ p.2) := by rfl

lemma semidirectProduct_mul? (p q : G × H) : (semidirectProduct α).mul? p q =
    match 𝒜.mul? p.1 q.1, ℬ.mul? p.2 (α.smul p.1 q.2) with
    | some g, some h => some (g, h)
    | _, _ => none := by rfl

lemma semidirectProduct_comp_iff {p q : G × H} :
    (semidirectProduct α).Comp p q ↔ 𝒜.Comp p.1 q.1 ∧ ℬ.Comp p.2 q.2 := by
  simp [Prod.ext_iff]

@[simp, grind =] lemma semidirectProduct_mul {p q : G × H}
    (h : (semidirectProduct α).Comp p q) :
    (semidirectProduct α).mul p q h =
      (𝒜.mul p.1 q.1 ((semidirectProduct_comp_iff α).mp h).1,
        ℬ.mul p.2 (α.smul p.1 q.2)
          (ℬ.comp_iff.mpr ((ℬ.comp_iff.mp ((semidirectProduct_comp_iff α).mp h).2).trans
            (α.θ_smul_apply p.1 q.2).symm))) := by
  have hc := (semidirectProduct_comp_iff α).mp h
  have hc2 : ℬ.Comp p.2 (α.smul p.1 q.2) :=
    ℬ.comp_iff.mpr ((ℬ.comp_iff.mp hc.2).trans (α.θ_smul_apply p.1 q.2).symm)
  refine (semidirectProduct α).mul_eq_of_mul?_eq_some ?_ h
  rw [semidirectProduct_mul?, 𝒜.mul?_eq_some hc.1, ℬ.mul?_eq_some hc2]

@[simp, grind =] lemma semidirectProduct_inv (p : G × H) :
    (semidirectProduct α).inv p = (𝒜.inv p.1, α.smul (𝒜.inv p.1) (ℬ.inv p.2)) := by rfl

@[simp, grind =] lemma semidirectProduct_units :
    (semidirectProduct α).units = 𝒜.units ×ˢ ℬ.units := by
  ext ⟨g, h⟩; simp

/-- The first projection `(g, h) ↦ g` from `semidirectProduct α` to `𝒜` is an almost groupoid
morphism. -/
theorem semidirectProduct_isHom_fst : (semidirectProduct α).IsHom 𝒜 _root_.Prod.fst :=
  isHom_iff.mpr fun _ _ h ↦ ⟨((semidirectProduct_comp_iff α).mp h).1, by simp⟩

/-- First-projection bundled morphism `(semidirectProduct α) → 𝒜`. -/
def semidirectProductFstHom : (semidirectProduct α).Hom 𝒜 :=
  ⟨_root_.Prod.fst, semidirectProduct_isHom_fst α⟩

@[simp, grind =] lemma semidirectProductFstHom_apply (p : G × H) :
    semidirectProductFstHom α p = p.1 := by rfl

end SemidirectProduct

section TrivialAction
variable {G : Type u} {H : Type v} (𝒜 : AlmostGroupoid G) (ℬ : AlmostGroupoid H)

/-- The *trivial action* of `𝒜` on `ℬ`, fixing every element of `H`. -/
def trivialAction : AlmostGroupoidAction 𝒜 ℬ where
  smul _ h := h
  mul_smul _ _ := rfl
  smul_mul? _ _ _ _ := by rw [Option.map_id']
  θ_smul _ _ := rfl
  smul_θ _ _ := rfl

@[simp, grind =] lemma trivialAction_smul (g : G) (h : H) :
    (𝒜.trivialAction ℬ).smul g h = h := by rfl

/-- The semidirect product along `trivialAction` coincides strictly with `𝒜.prod ℬ`. -/
@[simp, grind =] theorem semidirectProduct_trivialAction :
    semidirectProduct (𝒜.trivialAction ℬ) = 𝒜.prod ℬ := by
  refine AlmostGroupoid.ext ?_ ?_ ?_
  · funext p; rw [semidirectProduct_θ, prod_θ]
  · funext p q; rw [semidirectProduct_mul?, prod_mul?, trivialAction_smul]; rfl
  · funext p; rw [semidirectProduct_inv, prod_inv, trivialAction_smul]

end TrivialAction

section ConjAction
variable {G : Type u} (𝒜 : AlmostGroupoid G)

private lemma conj_eq_isotropy {u : G} (hu : u ∈ 𝒜.units) (g h : 𝒜.IsotropyGroup u hu) :
    𝒜.conj g.1 h.1 (𝒜.comp_iff.mpr (g.2.trans h.2.symm)) =
      (g * h * g⁻¹ : 𝒜.IsotropyGroup u hu).1 := by
  simp only [conj_def, IsotropyGroup.coe_mul, IsotropyGroup.coe_inv]

/-- The *conjugation action* of an almost groupoid `𝒜` on itself: `g • h = g * h * g⁻¹` when
`θ g = θ h`, and `g • h = h` otherwise. -/
noncomputable def conjAction : AlmostGroupoidAction 𝒜 𝒜 where
  smul g h := by classical exact if hgh : 𝒜.θ g = 𝒜.θ h then 𝒜.conj g h (𝒜.comp_iff.mpr hgh) else h
  mul_smul {g₁ g₂} h₁₂ h := by
    classical
    have hg12 : 𝒜.θ g₁ = 𝒜.θ g₂ := 𝒜.comp_iff.mp h₁₂
    by_cases hgh : 𝒜.θ g₁ = 𝒜.θ h
    · have h2h : 𝒜.θ g₂ = 𝒜.θ h := hg12.symm.trans hgh
      have h12h : 𝒜.θ (𝒜.mul g₁ g₂ h₁₂) = 𝒜.θ h := (𝒜.θ_mul h₁₂).trans hgh
      have hc2 : 𝒜.Comp g₂ h := 𝒜.comp_iff.mpr h2h
      have h1c2 : 𝒜.θ g₁ = 𝒜.θ (𝒜.conj g₂ h hc2) := by rw [𝒜.θ_conj]; exact hg12
      rw [dite_eq_left_of_eq_true (eq_true h12h), dite_eq_left_of_eq_true (eq_true h2h),
        dite_eq_left_of_eq_true (eq_true h1c2)]
      let hu : 𝒜.θ h ∈ 𝒜.units := 𝒜.θ_mem_units h
      let G₁ : 𝒜.IsotropyGroup (𝒜.θ h) hu := ⟨g₁, hgh⟩
      let G₂ : 𝒜.IsotropyGroup (𝒜.θ h) hu := ⟨g₂, h2h⟩
      let H₀ : 𝒜.IsotropyGroup (𝒜.θ h) hu := ⟨h, rfl⟩
      have hgrp : (G₁ * G₂) * H₀ * (G₁ * G₂)⁻¹ = G₁ * (G₂ * H₀ * G₂⁻¹) * G₁⁻¹ := by
        rw [_root_.mul_inv_rev]; simp only [_root_.mul_assoc]
      have hlhs : 𝒜.conj (𝒜.mul g₁ g₂ h₁₂) h (𝒜.comp_iff.mpr h12h) =
          ((G₁ * G₂) * H₀ * (G₁ * G₂)⁻¹).1 :=
        conj_eq_isotropy 𝒜 hu (G₁ * G₂) H₀
      have hrhs : 𝒜.conj g₁ (𝒜.conj g₂ h hc2) (𝒜.comp_iff.mpr h1c2) =
          (G₁ * (G₂ * H₀ * G₂⁻¹) * G₁⁻¹).1 := by
        have hc2_eq : (⟨𝒜.conj g₂ h hc2, (𝒜.θ_conj hc2).trans h2h⟩ :
            𝒜.IsotropyGroup (𝒜.θ h) hu) = G₂ * H₀ * G₂⁻¹ :=
          Subtype.ext (conj_eq_isotropy 𝒜 hu G₂ H₀)
        simpa only [← hc2_eq] using
          conj_eq_isotropy 𝒜 hu G₁ ⟨𝒜.conj g₂ h hc2, (𝒜.θ_conj hc2).trans h2h⟩
      rw [hlhs, hrhs, hgrp]
    · have h2h : ¬ 𝒜.θ g₂ = 𝒜.θ h := fun hc ↦ hgh (hg12.trans hc)
      have h12h : ¬ 𝒜.θ (𝒜.mul g₁ g₂ h₁₂) = 𝒜.θ h := fun hc ↦ hgh ((𝒜.θ_mul h₁₂) ▸ hc)
      rw [dite_eq_right_of_eq_false (eq_false h12h), dite_eq_right_of_eq_false (eq_false h2h),
        dite_eq_right_of_eq_false (eq_false hgh)]
  smul_mul? g {h₁ h₂} hh := by
    classical
    have hh12 : 𝒜.θ h₁ = 𝒜.θ h₂ := 𝒜.comp_iff.mp hh
    rw [𝒜.mul?_eq_some hh, Option.map_some]
    by_cases hgh : 𝒜.θ g = 𝒜.θ h₁
    · have hgh2 : 𝒜.θ g = 𝒜.θ h₂ := hgh.trans hh12
      have hgh12 : 𝒜.θ g = 𝒜.θ (𝒜.mul h₁ h₂ hh) := by rw [𝒜.θ_mul]; exact hgh
      rw [dite_eq_left_of_eq_true (eq_true hgh), dite_eq_left_of_eq_true (eq_true hgh2),
        dite_eq_left_of_eq_true (eq_true hgh12)]
      have hc_c12 : 𝒜.Comp (𝒜.conj g h₁ (𝒜.comp_iff.mpr hgh))
          (𝒜.conj g h₂ (𝒜.comp_iff.mpr hgh2)) := by simp
      rw [𝒜.mul?_eq_some hc_c12]
      refine congrArg some ?_
      let hu : 𝒜.θ g ∈ 𝒜.units := 𝒜.θ_mem_units g
      let G₀ : 𝒜.IsotropyGroup (𝒜.θ g) hu := ⟨g, rfl⟩
      let H₁ : 𝒜.IsotropyGroup (𝒜.θ g) hu := ⟨h₁, hgh.symm⟩
      let H₂ : 𝒜.IsotropyGroup (𝒜.θ g) hu := ⟨h₂, hgh2.symm⟩
      have hgrp : (G₀ * H₁ * G₀⁻¹) * (G₀ * H₂ * G₀⁻¹) = G₀ * (H₁ * H₂) * G₀⁻¹ := by
        simp only [_root_.mul_assoc, inv_mul_cancel_left]
      have hrhs : 𝒜.conj g (𝒜.mul h₁ h₂ hh) (𝒜.comp_iff.mpr hgh12) =
          (G₀ * (H₁ * H₂) * G₀⁻¹).1 :=
        conj_eq_isotropy 𝒜 hu G₀ (H₁ * H₂)
      have hlhs : 𝒜.mul (𝒜.conj g h₁ (𝒜.comp_iff.mpr hgh))
          (𝒜.conj g h₂ (𝒜.comp_iff.mpr hgh2)) hc_c12 =
            ((G₀ * H₁ * G₀⁻¹) * (G₀ * H₂ * G₀⁻¹)).1 := by
        have e1 : (⟨𝒜.conj g h₁ (𝒜.comp_iff.mpr hgh), 𝒜.θ_conj _⟩ :
            𝒜.IsotropyGroup (𝒜.θ g) hu) = G₀ * H₁ * G₀⁻¹ :=
          Subtype.ext (conj_eq_isotropy 𝒜 hu G₀ H₁)
        have e2 : (⟨𝒜.conj g h₂ (𝒜.comp_iff.mpr hgh2), 𝒜.θ_conj _⟩ :
            𝒜.IsotropyGroup (𝒜.θ g) hu) = G₀ * H₂ * G₀⁻¹ :=
          Subtype.ext (conj_eq_isotropy 𝒜 hu G₀ H₂)
        rw [← e1, ← e2, IsotropyGroup.coe_mul]
      rw [hlhs, hrhs, hgrp]
    · have hgh2 : ¬ 𝒜.θ g = 𝒜.θ h₂ := fun hc ↦ hgh (hc.trans hh12.symm)
      have hgh12 : ¬ 𝒜.θ g = 𝒜.θ (𝒜.mul h₁ h₂ hh) := fun hc ↦ hgh (hc.trans (𝒜.θ_mul hh))
      rw [dite_eq_right_of_eq_false (eq_false hgh), dite_eq_right_of_eq_false (eq_false hgh2),
        dite_eq_right_of_eq_false (eq_false hgh12)]
      exact 𝒜.mul?_eq_some hh
  θ_smul g h := by
    classical
    by_cases hgh : 𝒜.θ (𝒜.θ g) = 𝒜.θ h
    · rw [dite_eq_left_of_eq_true (eq_true hgh), conj_def]
      have hg' : 𝒜.θ g = 𝒜.θ h := (𝒜.θ_θ g) ▸ hgh
      have h1 : 𝒜.mul (𝒜.θ g) h (𝒜.comp_iff.mpr hgh) = h :=
        𝒜.mul_left_of_mem_units (𝒜.θ_mem_units g) (𝒜.comp_iff.mpr hgh)
      have hinv : 𝒜.inv (𝒜.θ g) = 𝒜.θ g := 𝒜.inv_eq_of_mem_units (𝒜.θ_mem_units g)
      refine 𝒜.mul_eq_of_mul?_eq_some ?_ _
      rw [h1, hinv, hg', 𝒜.mul?_self_θ h]
    · exact dite_eq_right_of_eq_false (eq_false hgh)
  smul_θ g h := by
    classical
    by_cases hgh : 𝒜.θ g = 𝒜.θ (𝒜.θ h)
    · rw [dite_eq_left_of_eq_true (eq_true hgh), conj_def]
      have hg' : 𝒜.θ g = 𝒜.θ h := hgh.trans (𝒜.θ_θ h)
      have h1 : 𝒜.mul g (𝒜.θ h) (𝒜.comp_iff.mpr hgh) = g :=
        𝒜.mul_right_of_mem_units (𝒜.θ_mem_units h) (𝒜.comp_iff.mpr hgh)
      refine (𝒜.mul_eq_of_mul?_eq_some ?_ _).trans hg'
      rw [h1, 𝒜.mul?_self_inv g]
    · exact dite_eq_right_of_eq_false (eq_false hgh)

@[simp, grind =] lemma conjAction_smul_of_eq {g h : G} (hgh : 𝒜.θ g = 𝒜.θ h) :
    𝒜.conjAction.smul g h = 𝒜.conj g h (𝒜.comp_iff.mpr hgh) := by
  classical exact dite_eq_left_of_eq_true (eq_true hgh)

@[simp, grind =] lemma conjAction_smul_of_ne {g h : G} (hgh : 𝒜.θ g ≠ 𝒜.θ h) :
    𝒜.conjAction.smul g h = h := by
  classical exact dite_eq_right_of_eq_false (eq_false hgh)

end ConjAction

/-! ### Concrete `[Nontrivial]` Non-Abelian Semidirect Product Witness -/

section Witness

/-- Action of `ofGroup (Multiplicative (ZMod 2))` on `ofGroup (Multiplicative (ZMod 3))` by group
inversion (`1 ↦ id`, non-identity `↦ (·⁻¹)`). -/
def zmod2InversionAction :
    AlmostGroupoidAction
      (ofGroup (Multiplicative (ZMod 2))) (ofGroup (Multiplicative (ZMod 3))) where
  smul g h := if g = 1 then h else h⁻¹
  mul_smul {g₁ g₂} h₁₂ h := by
    rw [ofGroup_mul g₁ g₂ h₁₂]
    clear h₁₂
    revert g₁ g₂ h
    decide
  smul_mul? g {h₁ h₂} _ := by
    rw [ofGroup_mul?, ofGroup_mul?, Option.map_some]
    by_cases hg : g = 1
    · simp [hg]
    · simp [hg, mul_inv_rev, mul_comm]
  θ_smul _ _ := by simp
  smul_θ g _ := by
    rw [ofGroup_θ]
    by_cases hg : g = 1 <;> simp [hg]

/-- The semidirect product `semidirectProduct zmod2InversionAction` has unique unit `(1, 1)`. -/
theorem semidirect_zmod2_zmod3_units :
    (semidirectProduct zmod2InversionAction).units = {(1, 1)} := by
  ext ⟨g, h⟩
  simp [semidirectProduct_units, ofGroup_units]

/-- Although both `ofGroup (Multiplicative (ZMod 2))` and `ofGroup (Multiplicative (ZMod 3))` are
abelian almost groupoids, `semidirectProduct zmod2InversionAction` is non-abelian. -/
theorem not_isAbelian_semidirect_zmod2_zmod3 :
    (ofGroup (Multiplicative (ZMod 2))).IsAbelian ∧
      (ofGroup (Multiplicative (ZMod 3))).IsAbelian ∧
      ¬ (semidirectProduct zmod2InversionAction).IsAbelian := by
  refine ⟨ofCommGroup_isAbelian, ofCommGroup_isAbelian, ?_⟩
  rw [(semidirectProduct zmod2InversionAction).isAbelian_iff_comp_mul_comm]
  intro hab
  have hc : (semidirectProduct zmod2InversionAction).Comp
      (Multiplicative.ofAdd 1, 1) (1, Multiplicative.ofAdd 1) := by simp
  have heq := hab (Multiplicative.ofAdd 1, 1) (1, Multiplicative.ofAdd 1) hc
  simp only [semidirectProduct_mul, ofGroup_mul] at heq
  have h2 : (1 : Multiplicative (ZMod 3)) *
        (if (Multiplicative.ofAdd (1 : ZMod 2)) = 1 then Multiplicative.ofAdd 1
          else (Multiplicative.ofAdd 1)⁻¹) =
      Multiplicative.ofAdd 1 *
        (if (1 : Multiplicative (ZMod 2)) = 1 then 1 else 1⁻¹) :=
    (Prod.mk.inj heq).2
  revert h2
  decide

end Witness

end AlmostGroupoid
end PaperLib.CategoryTheory
