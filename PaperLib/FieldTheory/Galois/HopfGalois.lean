module

public import PaperLib.GroupTheory.Holomorph.RightHolomorph
public import PaperLib.RingTheory.OreLocalization.HopfModuleAlgebra
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Hopf–Galois Structures, Byott's Translation Formula, and Dedekind's Isomorphism

This module develops Hopf–Galois module-algebra structures on finite Galois field extensions,
proves Byott's holomorph translation formula counting regular permutation subgroups of a prescribed
isomorphism type, establishes basic structural properties of Hopf–Galois actions over fields, and
proves Dedekind's endomorphism isomorphism.

## Mathematical background

* C. Greither and B. Pareigis, *Hopf Galois theory for separable field extensions*, J. Algebra
  **106** (1987), 239–258.
* N. P. Byott, *Uniqueness of Hopf Galois structure for separable field extensions*, Comm. Algebra
  **24** (1996), 3217–3228.
* L. N. Childs, *Taming Wild Extensions: Hopf Algebras and Local Galois Module Theory*,
  Mathematical Surveys and Monographs, vol. 80, American Mathematical Society, 2000.

## Main declarations

* `Holomorph.HopfGaloisRegSubgroup`, `Holomorph.HopfGaloisLeftRegSubgroup`,
  `Holomorph.HolomorphRegSubgroup`, `Holomorph.hopfGaloisLeftRightEquiv`,
  `Holomorph.hopfGaloisLeftRightMulEquiv`: regular permutation subgroups normalized by right/left
  translations and regular subgroups of the right holomorph.
* `Holomorph.hopfGaloisRegCount`, `Holomorph.holomorphRegCount`, `Holomorph.byottRegIsoEquiv`,
  `Holomorph.mul_aut_hopfGaloisRegCount_eq`, `Holomorph.cast_hopfGaloisRegCount_eq`,
  `Holomorph.hopfGaloisRegCount_self`, `Holomorph.classicalHopfGaloisRegSubgroup`,
  `Holomorph.hopfGaloisRegCount_self_pos`: Byott's explicit isomorphism-marked correspondence and
  counting duality.
* `Bialgebra.actionEndAlgHom`, `Bialgebra.galoisEndMap`, `Bialgebra.IsHopfGaloisAction`,
  `Bialgebra.galoisEndEquiv`, `Bialgebra.HopfGaloisStructure`,
  `Bialgebra.HopfGaloisStructureEquiv`, `Bialgebra.hopfGaloisStructureSetoid`,
  `Bialgebra.HopfGaloisClass`: Hopf–Galois actions and isomorphism classes of Hopf–Galois
  structures.
* `Bialgebra.actionEndAlgHom_injective`, `Bialgebra.invariantSubalgebra_eq_bot`,
  `Bialgebra.finite_of_isHopfGaloisAction`, `Bialgebra.finrank_eq_of_isHopfGaloisAction`,
  `Bialgebra.dedekindEquiv`: faithfulness, invariant-field, dimension, and Dedekind properties.
-/

public section

open scoped Coalgebra TensorProduct

universe u

/-! ### 1. Byott's regular-subgroup correspondence and translation formula -/

namespace Holomorph

/-- Subtype of regular subgroups `N ≤ Equiv.Perm Γ` normalized by `rightRegSubgroup Γ`. -/
abbrev HopfGaloisRegSubgroup (Γ : Type*) [Group Γ] : Type _ :=
  {N : Subgroup (Equiv.Perm Γ) //
    MulAction.IsRegular N Γ ∧ rightRegSubgroup Γ ≤ Subgroup.normalizer (N : Set (Equiv.Perm Γ))}

/-- Subtype of regular subgroups `N ≤ Equiv.Perm Γ` normalized by `leftRegSubgroup Γ`. -/
abbrev HopfGaloisLeftRegSubgroup (Γ : Type*) [Group Γ] : Type _ :=
  {N : Subgroup (Equiv.Perm Γ) //
    MulAction.IsRegular N Γ ∧ leftRegSubgroup Γ ≤ Subgroup.normalizer (N : Set (Equiv.Perm Γ))}

/-- Subtype of regular subgroups `M ≤ Equiv.Perm G` contained in `rightHolomorph G`. -/
abbrev HolomorphRegSubgroup (G : Type*) [Group G] : Type _ :=
  {M : Subgroup (Equiv.Perm G) // MulAction.IsRegular M G ∧ M ≤ rightHolomorph G}

private lemma map_conj_inv_involutive {Γ : Type*} [Group Γ] (N : Subgroup (Equiv.Perm Γ)) :
    Subgroup.map (MulAut.conj (Equiv.inv Γ)).toMonoidHom
      (Subgroup.map (MulAut.conj (Equiv.inv Γ)).toMonoidHom N) = N := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id N
  ext π x; simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Conjugation by group inversion `Equiv.inv Γ` identifies regular subgroups normalized by
`leftRegSubgroup Γ` with regular subgroups normalized by `rightRegSubgroup Γ`. -/
def hopfGaloisLeftRightEquiv (Γ : Type*) [Group Γ] :
    HopfGaloisLeftRegSubgroup Γ ≃ HopfGaloisRegSubgroup Γ where
  toFun N := ⟨Subgroup.map (MulAut.conj (Equiv.inv Γ)).toMonoidHom N.1,
    (Equiv.Perm.isRegular_map_conj_iff (Equiv.inv Γ) N.1).mpr N.2.1, by
      rw [← map_conj_inv_leftRegSubgroup Γ, ← Subgroup.normalizer_map_mulEquiv]
      exact Subgroup.map_mono N.2.2⟩
  invFun N := ⟨Subgroup.map (MulAut.conj (Equiv.inv Γ)).toMonoidHom N.1,
    (Equiv.Perm.isRegular_map_conj_iff (Equiv.inv Γ) N.1).mpr N.2.1, by
      rw [← map_conj_inv_rightRegSubgroup Γ, ← Subgroup.normalizer_map_mulEquiv]
      exact Subgroup.map_mono N.2.2⟩
  left_inv N := Subtype.ext (map_conj_inv_involutive N.1)
  right_inv N := Subtype.ext (map_conj_inv_involutive N.1)

/-- Underlying subgroup of `hopfGaloisLeftRightEquiv Γ N`. -/
@[simp, grind =]
theorem coe_hopfGaloisLeftRightEquiv_apply {Γ : Type*} [Group Γ]
    (N : HopfGaloisLeftRegSubgroup Γ) :
    (hopfGaloisLeftRightEquiv Γ N).1 =
      Subgroup.map (MulAut.conj (Equiv.inv Γ)).toMonoidHom N.1 := by rfl

/-- Underlying subgroup of `(hopfGaloisLeftRightEquiv Γ).symm N`. -/
@[simp, grind =]
theorem coe_hopfGaloisLeftRightEquiv_symm_apply {Γ : Type*} [Group Γ]
    (N : HopfGaloisRegSubgroup Γ) :
    ((hopfGaloisLeftRightEquiv Γ).symm N).1 =
      Subgroup.map (MulAut.conj (Equiv.inv Γ)).toMonoidHom N.1 := by rfl

/-- Group isomorphism between `N.1` and `(hopfGaloisLeftRightEquiv Γ N).1` induced by conjugation
by `Equiv.inv Γ`. -/
def hopfGaloisLeftRightMulEquiv {Γ : Type*} [Group Γ] (N : HopfGaloisLeftRegSubgroup Γ) :
    N.1 ≃* (hopfGaloisLeftRightEquiv Γ N).1 :=
  (MulAut.conj (Equiv.inv Γ)).subgroupMap N.1

/-- Number of regular subgroups `N ≤ Equiv.Perm Γ` normalized by `rightRegSubgroup Γ` and
isomorphic to `G`. -/
noncomputable def hopfGaloisRegCount (Γ G : Type*) [Group Γ] [Group G] : ℕ :=
  Nat.card {N : Subgroup (Equiv.Perm Γ) //
    MulAction.IsRegular N Γ ∧ rightRegSubgroup Γ ≤ Subgroup.normalizer (N : Set (Equiv.Perm Γ)) ∧
      Nonempty (N ≃* G)}

/-- Definitional unfolding of `Holomorph.hopfGaloisRegCount`. -/
theorem hopfGaloisRegCount_def (Γ G : Type*) [Group Γ] [Group G] :
    hopfGaloisRegCount Γ G = Nat.card {N : Subgroup (Equiv.Perm Γ) //
      MulAction.IsRegular N Γ ∧
        rightRegSubgroup Γ ≤ Subgroup.normalizer (N : Set (Equiv.Perm Γ)) ∧
        Nonempty (N ≃* G)} := by rfl

/-- Number of regular subgroups `M ≤ Equiv.Perm G` contained in `rightHolomorph G` and isomorphic
to `Γ`. -/
noncomputable def holomorphRegCount (Γ G : Type*) [Group Γ] [Group G] : ℕ :=
  Nat.card {M : Subgroup (Equiv.Perm G) //
    MulAction.IsRegular M G ∧ M ≤ rightHolomorph G ∧ Nonempty (M ≃* Γ)}

/-- Definitional unfolding of `Holomorph.holomorphRegCount`. -/
theorem holomorphRegCount_def (Γ G : Type*) [Group Γ] [Group G] :
    holomorphRegCount Γ G = Nat.card {M : Subgroup (Equiv.Perm G) //
      MulAction.IsRegular M G ∧ M ≤ rightHolomorph G ∧ Nonempty (M ≃* Γ)} := by rfl

private noncomputable def regEvalEquiv {X H : Type*} [Group X] [Group H]
    {K : Subgroup (Equiv.Perm X)} (hK : MulAction.IsRegular K X) (φ : H ≃* K) : H ≃ X :=
  (Equiv.inv H).trans (φ.toEquiv.trans (Equiv.ofBijective (fun k : K ↦ (k : Equiv.Perm X) 1)
    ((Equiv.Perm.isRegular_iff_bijective_eval K (1 : X)).mp hK)))

private lemma regEvalEquiv_one {X H : Type*} [Group X] [Group H]
    {K : Subgroup (Equiv.Perm X)} (hK : MulAction.IsRegular K X) (φ : H ≃* K) :
    regEvalEquiv hK φ 1 = 1 := by
  change (φ (1 : H)⁻¹ : Equiv.Perm X) 1 = 1; simp

private lemma permCongrHom_symm_apply_regEvalEquiv {X H : Type*} [Group X] [Group H]
    {K : Subgroup (Equiv.Perm X)} (hK : MulAction.IsRegular K X) (φ : H ≃* K) (g : H) :
    (regEvalEquiv hK φ).symm.permCongrHom (φ g : Equiv.Perm X) = Equiv.mulRight g⁻¹ := by
  ext x
  have hmul : (φ g : Equiv.Perm X) (regEvalEquiv hK φ x) = regEvalEquiv hK φ (x * g⁻¹) := by
    change ((φ g * φ x⁻¹ : K) : Equiv.Perm X) 1 = (φ (x * g⁻¹)⁻¹ : Equiv.Perm X) 1
    rw [← map_mul, mul_inv_rev, inv_inv]
  simp [Equiv.permCongrHom_coe, hmul]

private lemma map_permCongrHom_symm_regEvalEquiv {X H : Type*} [Group X] [Group H]
    {K : Subgroup (Equiv.Perm X)} (hK : MulAction.IsRegular K X) (φ : H ≃* K) :
    K.map (regEvalEquiv hK φ).symm.permCongrHom.toMonoidHom = rightRegSubgroup H := by
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    mem_rightRegSubgroup_iff]
  refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨(φ.symm ⟨k, hk⟩)⁻¹, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨φ g⁻¹, (φ g⁻¹).2, ?_⟩⟩
  · rw [← h, ← permCongrHom_symm_apply_regEvalEquiv hK φ (φ.symm ⟨k, hk⟩)]
    exact congrArg ((regEvalEquiv hK φ).symm.permCongrHom)
      (congrArg Subtype.val (φ.apply_symm_apply ⟨k, hk⟩))
  · rw [← hg, permCongrHom_symm_apply_regEvalEquiv hK φ g⁻¹, inv_inv]

private noncomputable def rightRegMulEquiv (G : Type*) [Group G] : G ≃* rightRegSubgroup G :=
  MulEquiv.ofBijective ((toPerm.comp (rightRegHom G)).codRestrict (rightRegSubgroup G) fun g ↦ by
      simp [toPerm_rightRegHom])
    ⟨fun _ _ hab ↦ rightRegHom_injective (toPerm_injective (congrArg Subtype.val hab)),
      fun ⟨_, hπ⟩ ↦ by
        rcases mem_rightRegSubgroup_iff.mp hπ with ⟨g, rfl⟩
        exact ⟨g⁻¹, Subtype.ext (by simp [toPerm_rightRegHom])⟩⟩

private lemma coe_rightRegMulEquiv_apply {G : Type*} [Group G] (g : G) :
    (rightRegMulEquiv G g : Equiv.Perm G) = Equiv.mulRight g⁻¹ := toPerm_rightRegHom g

private lemma sigma_reg_ext {X H : Type*} [Group H]
    {P : Subgroup (Equiv.Perm X) → Prop}
    {p q : Σ N : {N : Subgroup (Equiv.Perm X) // P N}, (H ≃* N.1)}
    (hN : p.1.1 = q.1.1)
    (hφ : ∀ h : H, (p.2 h : Equiv.Perm X) = (q.2 h : Equiv.Perm X)) : p = q := by
  rcases p with ⟨⟨N₁, _⟩, φ₁⟩; rcases q with ⟨⟨N₂, _⟩, φ₂⟩
  dsimp at hN hφ; subst hN; congr 1
  exact MulEquiv.ext fun h ↦ Subtype.ext (hφ h)

private noncomputable def byottFwd {Γ G : Type*} [Group Γ] [Group G]
    (p : Σ N : HopfGaloisRegSubgroup Γ, (G ≃* N.1)) :
    Σ M : HolomorphRegSubgroup G, (Γ ≃* M.1) :=
  let ev := regEvalEquiv p.1.2.1 p.2
  ⟨⟨(rightRegSubgroup Γ).map ev.symm.permCongrHom.toMonoidHom,
    (Equiv.Perm.isRegular_map_permCongrHom_iff ev.symm (rightRegSubgroup Γ)).mpr
      (rightRegSubgroup_isRegular Γ),
    by rw [rightHolomorph_def, ← map_permCongrHom_symm_regEvalEquiv p.1.2.1 p.2,
        ← Subgroup.normalizer_map_mulEquiv]; exact Subgroup.map_mono p.1.2.2⟩,
    (rightRegMulEquiv Γ).trans (ev.symm.permCongrHom.subgroupMap (rightRegSubgroup Γ))⟩

private noncomputable def byottBwd {Γ G : Type*} [Group Γ] [Group G]
    (q : Σ M : HolomorphRegSubgroup G, (Γ ≃* M.1)) :
    Σ N : HopfGaloisRegSubgroup Γ, (G ≃* N.1) :=
  let ev' := regEvalEquiv q.1.2.1 q.2
  ⟨⟨(rightRegSubgroup G).map ev'.symm.permCongrHom.toMonoidHom,
    (Equiv.Perm.isRegular_map_permCongrHom_iff ev'.symm (rightRegSubgroup G)).mpr
      (rightRegSubgroup_isRegular G),
    by rw [← map_permCongrHom_symm_regEvalEquiv q.1.2.1 q.2, ← Subgroup.normalizer_map_mulEquiv]
       exact Subgroup.map_mono (rightHolomorph_def G ▸ q.1.2.2)⟩,
    (rightRegMulEquiv G).trans (ev'.symm.permCongrHom.subgroupMap (rightRegSubgroup G))⟩

private lemma byott_half_inv {X H : Type*} [Group X] [Group H]
    {N : Subgroup (Equiv.Perm X)} (hN : MulAction.IsRegular N X) (φ : H ≃* N)
    {M : Subgroup (Equiv.Perm H)} (hM : MulAction.IsRegular M H) (ψ : X ≃* M)
    (hψ : ∀ x : X, (ψ x : Equiv.Perm H) =
      (regEvalEquiv hN φ).symm.permCongrHom (Equiv.mulRight x⁻¹)) :
    (regEvalEquiv hM ψ).symm = regEvalEquiv hN φ ∧
      (rightRegSubgroup H).map (regEvalEquiv hM ψ).symm.permCongrHom.toMonoidHom = N ∧
      ∀ h : H, (regEvalEquiv hM ψ).symm.permCongrHom (rightRegMulEquiv H h : Equiv.Perm H) =
        (φ h : Equiv.Perm X) := by
  have hev : (regEvalEquiv hM ψ).symm = regEvalEquiv hN φ := by
    apply Equiv.symm_bijective.injective; ext x
    change ((ψ x⁻¹ : M) : Equiv.Perm H) 1 = (regEvalEquiv hN φ).symm x
    rw [hψ, inv_inv]
    simp [Equiv.permCongrHom_coe, regEvalEquiv_one hN φ]
  refine ⟨hev, ?_, fun h ↦ ?_⟩
  · rw [hev, ← map_permCongrHom_symm_regEvalEquiv hN φ, Subgroup.map_map]
    convert Subgroup.map_id N; ext π x; simp [Equiv.permCongrHom_coe]
  · rw [hev, coe_rightRegMulEquiv_apply, ← permCongrHom_symm_apply_regEvalEquiv hN φ h]
    ext x; simp [Equiv.permCongrHom_coe]

/-- Byott's explicit bijection between isomorphism-marked regular subgroups of `Equiv.Perm Γ`
normalized by `rightRegSubgroup Γ` and isomorphism-marked regular subgroups of `rightHolomorph G`.
-/
noncomputable def byottRegIsoEquiv (Γ G : Type*) [Group Γ] [Group G] :
    (Σ N : HopfGaloisRegSubgroup Γ, (G ≃* N.1)) ≃
      (Σ M : HolomorphRegSubgroup G, (Γ ≃* M.1)) where
  toFun := byottFwd
  invFun := byottBwd
  left_inv p := by
    obtain ⟨_, h1, h2⟩ := byott_half_inv p.1.2.1 p.2 (byottFwd p).1.2.1 (byottFwd p).2 fun γ ↦ by
      change (regEvalEquiv p.1.2.1 p.2).symm.permCongrHom
        (rightRegMulEquiv Γ γ : Equiv.Perm Γ) = _
      rw [coe_rightRegMulEquiv_apply]
    exact sigma_reg_ext h1 h2
  right_inv q := by
    obtain ⟨_, h1, h2⟩ := byott_half_inv q.1.2.1 q.2 (byottBwd q).1.2.1 (byottBwd q).2 fun g ↦ by
      change (regEvalEquiv q.1.2.1 q.2).symm.permCongrHom
        (rightRegMulEquiv G g : Equiv.Perm G) = _
      rw [coe_rightRegMulEquiv_apply]
    exact sigma_reg_ext h1 h2

private noncomputable def sigmaMulEquivEquivProd {X H : Type*} [Group H]
    (P : Subgroup (Equiv.Perm X) → Prop) :
    (Σ N : {N : Subgroup (Equiv.Perm X) // P N}, (H ≃* N.1)) ≃
      MulAut H × {N : Subgroup (Equiv.Perm X) // P N ∧ Nonempty (N ≃* H)} where
  toFun p := (p.2.trans (Classical.choice (⟨p.2.symm⟩ : Nonempty (p.1.1 ≃* H))),
    ⟨p.1.1, p.1.2, ⟨p.2.symm⟩⟩)
  invFun q := ⟨⟨q.2.1, q.2.2.1⟩, q.1.trans (Classical.choice q.2.2.2).symm⟩
  left_inv p := sigma_reg_ext rfl fun h ↦ by
    set e₀ := Classical.choice (⟨p.2.symm⟩ : Nonempty (p.1.1 ≃* H))
    change (e₀.symm (e₀ (p.2 h)) : Equiv.Perm X) = (p.2 h : Equiv.Perm X); rw [e₀.symm_apply_apply]
  right_inv := fun ⟨α, ⟨_, _, hne⟩⟩ ↦ Prod.ext
    (MulEquiv.ext fun h ↦ (Classical.choice hne).apply_symm_apply (α h)) rfl

/-- **Byott's translation formula** (polynomial/product form): for arbitrary groups `Γ` and `G`,
`Nat.card (MulAut G) * hopfGaloisRegCount Γ G = Nat.card (MulAut Γ) * holomorphRegCount Γ G`. -/
theorem mul_aut_hopfGaloisRegCount_eq (Γ G : Type*) [Group Γ] [Group G] :
    Nat.card (MulAut G) * hopfGaloisRegCount Γ G =
      Nat.card (MulAut Γ) * holomorphRegCount Γ G := by
  rw [hopfGaloisRegCount_def, holomorphRegCount_def, ← Nat.card_prod, ← Nat.card_prod]
  let eL := (sigmaMulEquivEquivProd (H := G) fun N : Subgroup (Equiv.Perm Γ) ↦
    MulAction.IsRegular N Γ ∧
      rightRegSubgroup Γ ≤ Subgroup.normalizer (N : Set (Equiv.Perm Γ))).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ and_assoc))
  let eR := (sigmaMulEquivEquivProd (H := Γ) fun M : Subgroup (Equiv.Perm G) ↦
    MulAction.IsRegular M G ∧ M ≤ rightHolomorph G).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ and_assoc))
  exact Nat.card_congr (eL.symm.trans ((byottRegIsoEquiv Γ G).trans eR))

private lemma finite_mulAut_of_finite (G : Type*) [Group G] [Finite G] : Finite (MulAut G) :=
  Finite.of_injective (MulAut.toPerm G) fun _ _ h ↦ MulEquiv.ext (Equiv.Perm.ext_iff.mp h)

/-- **Byott's translation formula** (rational division form): when `G` is finite,
`hopfGaloisRegCount Γ G = (Nat.card (MulAut Γ) / Nat.card (MulAut G)) * holomorphRegCount Γ G`
in `ℚ`. -/
theorem cast_hopfGaloisRegCount_eq (Γ G : Type*) [Group Γ] [Group G] [Finite G] :
    (hopfGaloisRegCount Γ G : ℚ) =
      ((Nat.card (MulAut Γ) : ℚ) / (Nat.card (MulAut G) : ℚ)) * (holomorphRegCount Γ G : ℚ) := by
  have : Finite (MulAut G) := finite_mulAut_of_finite G
  have hpos : (0 : ℚ) < (Nat.card (MulAut G) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hmul : (Nat.card (MulAut G) : ℚ) * (hopfGaloisRegCount Γ G : ℚ) =
      (Nat.card (MulAut Γ) : ℚ) * (holomorphRegCount Γ G : ℚ) := by
    exact_mod_cast mul_aut_hopfGaloisRegCount_eq Γ G
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm, hmul]

/-- For any finite group `G`, `hopfGaloisRegCount G G = holomorphRegCount G G`. -/
theorem hopfGaloisRegCount_self (G : Type*) [Group G] [Finite G] :
    hopfGaloisRegCount G G = holomorphRegCount G G := by
  have : Finite (MulAut G) := finite_mulAut_of_finite G
  exact Nat.mul_left_cancel Nat.card_pos (mul_aut_hopfGaloisRegCount_eq G G)

/-- For every group `G`, `leftRegSubgroup G` is a regular subgroup of `Equiv.Perm G` normalized
by `rightRegSubgroup G` (since left and right translations commute). -/
def classicalHopfGaloisRegSubgroup (G : Type*) [Group G] : HopfGaloisRegSubgroup G :=
  ⟨leftRegSubgroup G, by
    rw [← map_conj_inv_rightRegSubgroup G]
    exact (Equiv.Perm.isRegular_map_conj_iff (Equiv.inv G) (rightRegSubgroup G)).mpr
      (rightRegSubgroup_isRegular G),
    fun π hπ ↦ by
      rcases mem_rightRegSubgroup_iff.mp hπ with ⟨g, rfl⟩
      rw [Subgroup.mem_normalizer_iff]; intro σ; simp only [mem_leftRegSubgroup_iff]
      refine ⟨fun ⟨h, hh⟩ ↦ ⟨h, by subst hh; ext x; simp [Equiv.Perm.mul_apply, mul_assoc]⟩,
        fun ⟨h, hh⟩ ↦ ⟨h, ?_⟩⟩
      ext x
      have hx : h * (x * g) = σ x * g := by
        simpa [Equiv.Perm.mul_apply, mul_assoc] using Equiv.Perm.ext_iff.mp hh (x * g)
      exact mul_right_cancel (by simpa [mul_assoc] using hx)⟩

/-- For every finite group `G`, `hopfGaloisRegCount G G` is positive. -/
theorem hopfGaloisRegCount_self_pos (G : Type*) [Group G] [Finite G] :
    0 < hopfGaloisRegCount G G := by
  rw [hopfGaloisRegCount_def]
  have : Nonempty {N : Subgroup (Equiv.Perm G) //
      MulAction.IsRegular N G ∧ rightRegSubgroup G ≤ Subgroup.normalizer (N : Set (Equiv.Perm G)) ∧
        Nonempty (N ≃* G)} := by
    refine ⟨⟨(classicalHopfGaloisRegSubgroup G).1, (classicalHopfGaloisRegSubgroup G).2.1,
      (classicalHopfGaloisRegSubgroup G).2.2, ?_⟩⟩
    have hmap := hopfGaloisLeftRightMulEquiv
      ⟨leftRegSubgroup G, (classicalHopfGaloisRegSubgroup G).2.1, Subgroup.le_normalizer⟩
    have heq : (hopfGaloisLeftRightEquiv G
        ⟨leftRegSubgroup G, (classicalHopfGaloisRegSubgroup G).2.1, Subgroup.le_normalizer⟩).1 =
        rightRegSubgroup G := map_conj_inv_leftRegSubgroup G
    exact ⟨hmap.trans ((MulEquiv.subgroupCongr heq).trans (rightRegMulEquiv G).symm)⟩
  exact Nat.card_pos

end Holomorph

/-! ### 2. Hopf–Galois module-algebra actions and bundled structures -/

namespace Bialgebra

section GaloisEndMap

variable (K H L : Type*) [CommSemiring K] [Semiring H] [Algebra K H]
  [CommSemiring L] [Algebra K L] [Module H L] [IsScalarTower K H L]

/-- The `K`-algebra homomorphism `H →ₐ[K] Module.End K L` sending `h ↦ (x ↦ h • x)`. -/
def actionEndAlgHom : H →ₐ[K] Module.End K L := Algebra.lsmul K K L

/-- Definitional unfolding of `Bialgebra.actionEndAlgHom`. -/
theorem actionEndAlgHom_def : actionEndAlgHom K H L = Algebra.lsmul K K L := by rfl

variable {K H L} in
/-- Pointwise evaluation of `Bialgebra.actionEndAlgHom`. -/
@[simp, grind =]
theorem actionEndAlgHom_apply (h : H) (x : L) : actionEndAlgHom K H L h x = h • x := by rfl

/-- The canonical Galois endomorphism map `L ⊗[K] H →ₗ[L] (L →ₗ[K] L)` sending
`a ⊗ₜ[K] h ↦ (x ↦ a * (h • x))`. -/
noncomputable def galoisEndMap : L ⊗[K] H →ₗ[L] (L →ₗ[K] L) :=
  (actionEndAlgHom K H L).toLinearMap.liftBaseChange L

/-- Definitional unfolding of `Bialgebra.galoisEndMap`. -/
theorem galoisEndMap_def :
    galoisEndMap K H L = (actionEndAlgHom K H L).toLinearMap.liftBaseChange L := by rfl

variable {K H L} in
/-- Evaluation of `Bialgebra.galoisEndMap` on `a ⊗ₜ[K] h` as an `L`-multiple. -/
theorem galoisEndMap_tmul (a : L) (h : H) :
    galoisEndMap K H L (a ⊗ₜ[K] h) = a • (actionEndAlgHom K H L h) := by
  rw [galoisEndMap_def, LinearMap.liftBaseChange_tmul]; rfl

variable {K H L} in
/-- Pointwise evaluation of `galoisEndMap K H L (a ⊗ₜ[K] h)` at `x : L`. -/
@[simp, grind =]
theorem galoisEndMap_tmul_apply (a : L) (h : H) (x : L) :
    galoisEndMap K H L (a ⊗ₜ[K] h) x = a * (h • x) := by
  rw [galoisEndMap_tmul, LinearMap.smul_apply, actionEndAlgHom_apply, smul_eq_mul]

variable {K H L} in
/-- Multiplication compatibility `galoisEndMap K H L (z * (1 ⊗ₜ[K] h)) x = galoisEndMap z (h • x)`.
-/
theorem galoisEndMap_mul_one_tmul (z : L ⊗[K] H) (h : H) (x : L) :
    galoisEndMap K H L (z * (1 ⊗ₜ[K] h)) x = galoisEndMap K H L z (h • x) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h₁ =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, galoisEndMap_tmul_apply, mul_smul,
      galoisEndMap_tmul_apply]
  | add u v hu hv =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv]

end GaloisEndMap

/-- Predicate asserting that a left `H`-module algebra action on a commutative `K`-algebra `L` is
**Hopf–Galois**, i.e., `galoisEndMap K H L : L ⊗[K] H →ₗ[L] (L →ₗ[K] L)` is bijective. -/
class IsHopfGaloisAction (K H L : Type*) [CommSemiring K] [Semiring H] [Bialgebra K H]
    [CommSemiring L] [Algebra K L] [Module H L] [IsScalarTower K H L]
    [LeftModuleAlgebra K H L] : Prop where
  /-- Bijectivity of `galoisEndMap K H L : L ⊗[K] H →ₗ[L] (L →ₗ[K] L)`. -/
  bijective_galoisEndMap : Function.Bijective (galoisEndMap K H L)

section IsHopfGaloisActionAPI

variable {K H L : Type*} [CommSemiring K] [Semiring H] [Bialgebra K H]
  [CommSemiring L] [Algebra K L] [Module H L] [IsScalarTower K H L] [LeftModuleAlgebra K H L]

variable (K H L) in
/-- Propositional equality unfolding `Bialgebra.IsHopfGaloisAction`. -/
theorem isHopfGaloisAction_def :
    IsHopfGaloisAction K H L = Function.Bijective (galoisEndMap K H L) :=
  propext ⟨fun h ↦ h.bijective_galoisEndMap, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Bialgebra.IsHopfGaloisAction` via bijectivity of `galoisEndMap`. -/
@[grind =]
theorem isHopfGaloisAction_iff :
    IsHopfGaloisAction K H L ↔ Function.Bijective (galoisEndMap K H L) :=
  ⟨fun h ↦ h.bijective_galoisEndMap, fun h ↦ ⟨h⟩⟩

variable (K H L) in
/-- Bundled `L`-linear equivalence `L ⊗[K] H ≃ₗ[L] (L →ₗ[K] L)` attached to a Hopf–Galois action.
-/
noncomputable def galoisEndEquiv [IsHopfGaloisAction K H L] : L ⊗[K] H ≃ₗ[L] (L →ₗ[K] L) :=
  LinearEquiv.ofBijective (galoisEndMap K H L) IsHopfGaloisAction.bijective_galoisEndMap

@[simp, grind =]
theorem galoisEndEquiv_apply [IsHopfGaloisAction K H L] (z : L ⊗[K] H) :
    galoisEndEquiv K H L z = galoisEndMap K H L z := by rfl

end IsHopfGaloisActionAPI

section FieldProperties

private lemma one_tmul_injective (K L W : Type*) [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module K W] :
    Function.Injective (fun w : W ↦ (1 : L) ⊗ₜ[K] w) := by
  let e1 : K ≃ₗ[K] ↥(K ∙ (1 : L)) := LinearEquiv.toSpanNonzeroSingleton K L (1 : L) one_ne_zero
  obtain ⟨p, hp⟩ := LinearMap.exists_extend e1.symm.toLinearMap
  have hp1 : p 1 = 1 := by
    have hmem : (1 : L) ∈ K ∙ (1 : L) := Submodule.mem_span_singleton_self 1
    have happ : p ((K ∙ (1 : L)).subtype ⟨1, hmem⟩) = e1.symm ⟨1, hmem⟩ :=
      LinearMap.congr_fun hp ⟨1, hmem⟩
    have he1 : e1 1 = ⟨1, hmem⟩ := Subtype.ext (by simp [e1])
    rw [← he1, e1.symm_apply_apply] at happ; simpa [he1] using happ
  let ret : L ⊗[K] W →ₗ[K] W :=
    (_root_.TensorProduct.lid K W).toLinearMap ∘ₗ _root_.TensorProduct.map p LinearMap.id
  intro w₁ w₂ hw
  have hret : ∀ w : W, ret ((1 : L) ⊗ₜ[K] w) = w := fun w ↦ by simp [ret, hp1]
  have hrw : ret ((1 : L) ⊗ₜ[K] w₁) = ret ((1 : L) ⊗ₜ[K] w₂) := congrArg ret hw
  rwa [hret w₁, hret w₂] at hrw

/-- Over fields `K` and `L`, any Hopf–Galois action of `H` on `L` is faithful. -/
theorem actionEndAlgHom_injective (K H L : Type*) [Field K] [Ring H] [Bialgebra K H]
    [Field L] [Algebra K L] [Module H L] [IsScalarTower K H L] [LeftModuleAlgebra K H L]
    [IsHopfGaloisAction K H L] :
    Function.Injective (actionEndAlgHom K H L) := fun _ _ hh ↦
  one_tmul_injective K L H <|
    (IsHopfGaloisAction.bijective_galoisEndMap (K := K) (H := H) (L := L)).1 <| by
      rw [galoisEndMap_tmul, galoisEndMap_tmul, hh]

private lemma galoisEndMap_smul_invariant {K H L : Type*} [CommSemiring K] [Semiring H]
    [Bialgebra K H] [CommSemiring L] [Algebra K L] [Module H L] [IsScalarTower K H L]
    [LeftModuleAlgebra K H L] {s : L} (hs : s ∈ invariantSubalgebra K H L)
    (z : L ⊗[K] H) (x : L) :
    galoisEndMap K H L z (s * x) = s * galoisEndMap K H L z x := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a h =>
    rw [galoisEndMap_tmul_apply, galoisEndMap_tmul_apply,
      smul_mul_of_mem_invariantSubalgebra_left hs, mul_left_comm]
  | add u v hu hv => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv, mul_add]

/-- Over fields `K` and `L`, the `H`-invariant subalgebra `L^H` of any Hopf–Galois action equals
the base field `⊥`. -/
theorem invariantSubalgebra_eq_bot (K H L : Type*) [Field K] [Ring H] [Bialgebra K H]
    [Field L] [Algebra K L] [Module H L] [IsScalarTower K H L] [LeftModuleAlgebra K H L]
    [IsHopfGaloisAction K H L] :
    invariantSubalgebra K H L = ⊥ := by
  rw [eq_bot_iff]; intro s hs; by_contra hs_not_bot
  have h1_not_mem : (1 : L) ∉ K ∙ s := fun hmem ↦ by
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact (one_ne_zero : (1 : L) ≠ 0) (by simpa using hc.symm)
    have hs_eq : s = algebraMap K L c⁻¹ := by
      rw [Algebra.algebraMap_eq_smul_one, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    exact hs_not_bot (hs_eq ▸ Subalgebra.algebraMap_mem ⊥ c⁻¹)
  let q : Submodule K L := K ∙ s
  let v : L ⧸ q := q.mkQ 1
  have hv : v ≠ 0 := fun hv0 ↦ h1_not_mem ((Submodule.Quotient.mk_eq_zero q).mp hv0)
  let ev : K ≃ₗ[K] ↥(K ∙ v) := LinearEquiv.toSpanNonzeroSingleton K (L ⧸ q) v hv
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Algebra.linearMap K L) ∘ₗ ev.symm.toLinearMap)
  let f : L →ₗ[K] L := g ∘ₗ q.mkQ
  have hf1 : f 1 = 1 := by
    have hmem : v ∈ K ∙ v := Submodule.mem_span_singleton_self v
    have happ : g v = Algebra.linearMap K L (ev.symm ⟨v, hmem⟩) :=
      LinearMap.congr_fun hg ⟨v, hmem⟩
    have hev : ev 1 = ⟨v, hmem⟩ := Subtype.ext (by simp [ev])
    rw [← hev, ev.symm_apply_apply] at happ; simpa [f, v] using happ
  have hfs : f s = 0 := by
    simp [f, (Submodule.Quotient.mk_eq_zero q).mpr (Submodule.mem_span_singleton_self s)]
  obtain ⟨z, hz⟩ :=
    (IsHopfGaloisAction.bijective_galoisEndMap (K := K) (H := H) (L := L)).2 f
  have key := galoisEndMap_smul_invariant hs z 1
  rw [hz, mul_one, hfs, hf1, mul_one] at key
  exact hs_not_bot (key.symm ▸ zero_mem ⊥)

private lemma finiteDimensional_end_and_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    FiniteDimensional L (L →ₗ[K] L) ∧ Module.finrank L (L →ₗ[K] L) = Module.finrank K L := by
  let bL := Module.Basis.ofVectorSpace K L
  have : Finite (Module.Basis.ofVectorSpaceIndex K L) := Module.Finite.finite_basis bL
  let bEnd : Module.Basis (Module.Basis.ofVectorSpaceIndex K L) L (L →ₗ[K] L) :=
    (Pi.basisFun L (Module.Basis.ofVectorSpaceIndex K L)).map (bL.constr L)
  exact ⟨Module.Finite.of_basis bEnd, by
    rw [Module.finrank_eq_nat_card_basis bEnd, Module.finrank_eq_nat_card_basis bL]⟩

/-- If `L / K` is finite-dimensional and `H` acts Hopf–Galois on `L`, then `Module.Finite K H`. -/
theorem finite_of_isHopfGaloisAction (K H L : Type*) [Field K] [Ring H] [Bialgebra K H]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Module H L] [IsScalarTower K H L]
    [LeftModuleAlgebra K H L] [IsHopfGaloisAction K H L] :
    Module.Finite K H := by
  obtain ⟨_, _⟩ := finiteDimensional_end_and_finrank K L
  have : FiniteDimensional L (L ⊗[K] H) := Module.Finite.equiv (galoisEndEquiv K H L).symm
  let bH := Module.Basis.ofVectorSpace K H
  have : Finite (Module.Basis.ofVectorSpaceIndex K H) :=
    Module.Finite.finite_basis (bH.baseChange L)
  exact Module.Finite.of_basis bH

/-- If `L / K` is finite-dimensional and `H` acts Hopf–Galois on `L`, then
`Module.finrank K H = Module.finrank K L`. -/
theorem finrank_eq_of_isHopfGaloisAction (K H L : Type*) [Field K] [Ring H] [Bialgebra K H]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Module H L] [IsScalarTower K H L]
    [LeftModuleAlgebra K H L] [IsHopfGaloisAction K H L] :
    Module.finrank K H = Module.finrank K L := by
  obtain ⟨_, hfr⟩ := finiteDimensional_end_and_finrank K L
  let bH := Module.Basis.ofVectorSpace K H
  rw [Module.finrank_eq_nat_card_basis bH, ← Module.finrank_eq_nat_card_basis (bH.baseChange L),
    LinearEquiv.finrank_eq (galoisEndEquiv K H L), hfr]

end FieldProperties

/-! ### 3. Bundled Hopf–Galois structures, equivalences, and Dedekind's isomorphism -/

/-- A bundled **Hopf–Galois structure** on a field extension `L / K`, consisting of a `K`-Hopf
algebra `hopfAlg` acting on `L` as a left module algebra whose `galoisEndMap` is bijective. -/
structure HopfGaloisStructure (K L : Type u) [Field K] [Field L] [Algebra K L] where
  /-- Underlying `K`-Hopf algebra acting on `L`. -/
  hopfAlg : Type u
  /-- Ring structure on `hopfAlg`. -/
  [ring : Ring hopfAlg]
  /-- `K`-Hopf algebra structure on `hopfAlg`. -/
  [hopfAlgebra : HopfAlgebra K hopfAlg]
  /-- Left module action of `hopfAlg` on `L`. -/
  [module : Module hopfAlg L]
  /-- Scalar tower compatibility `K → hopfAlg → L`. -/
  [isScalarTower : IsScalarTower K hopfAlg L]
  /-- Left module-algebra measuring laws on `L`. -/
  [leftModuleAlgebra : LeftModuleAlgebra K hopfAlg L]
  /-- Bijectivity of `galoisEndMap K hopfAlg L`. -/
  [isHopfGaloisAction : IsHopfGaloisAction K hopfAlg L]

attribute [instance] HopfGaloisStructure.ring HopfGaloisStructure.hopfAlgebra
  HopfGaloisStructure.module HopfGaloisStructure.isScalarTower
  HopfGaloisStructure.leftModuleAlgebra HopfGaloisStructure.isHopfGaloisAction

/-- Equivalence of Hopf–Galois structures on `L / K`: a `K`-bialgebra isomorphism
`S₁.hopfAlg ≃ₐc[K] S₂.hopfAlg` intertwining the actions on `L`. -/
structure HopfGaloisStructureEquiv {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S₁ S₂ : HopfGaloisStructure K L) where
  /-- Underlying `K`-bialgebra isomorphism. -/
  toBialgEquiv : S₁.hopfAlg ≃ₐc[K] S₂.hopfAlg
  /-- Compatibility with the module actions on `L`. -/
  map_smul' : ∀ (h : S₁.hopfAlg) (x : L), (toBialgEquiv h) • x = h • x

namespace HopfGaloisStructureEquiv

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Two equivalences of Hopf–Galois structures agree iff they agree pointwise on `S₁.hopfAlg`. -/
@[ext]
theorem ext {S₁ S₂ : HopfGaloisStructure K L} {e₁ e₂ : HopfGaloisStructureEquiv S₁ S₂}
    (h : ∀ x : S₁.hopfAlg, e₁.toBialgEquiv x = e₂.toBialgEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr 1; exact BialgEquiv.ext h

/-- Action compatibility `(e.toBialgEquiv h) • x = h • x`. -/
@[simp, grind =]
theorem map_smul {S₁ S₂ : HopfGaloisStructure K L} (e : HopfGaloisStructureEquiv S₁ S₂)
    (h : S₁.hopfAlg) (x : L) : (e.toBialgEquiv h) • x = h • x := e.map_smul' h x

/-- Identity equivalence on a `HopfGaloisStructure`. -/
def refl (S : HopfGaloisStructure K L) : HopfGaloisStructureEquiv S S :=
  ⟨BialgEquiv.refl K S.hopfAlg, fun _ _ ↦ rfl⟩

/-- Symmetric inverse of a `HopfGaloisStructureEquiv`. -/
def symm {S₁ S₂ : HopfGaloisStructure K L} (e : HopfGaloisStructureEquiv S₁ S₂) :
    HopfGaloisStructureEquiv S₂ S₁ :=
  ⟨e.toBialgEquiv.symm, fun h x ↦ by simpa using (e.map_smul (e.toBialgEquiv.symm h) x).symm⟩

/-- Transitive composition of `HopfGaloisStructureEquiv`s. -/
def trans {S₁ S₂ S₃ : HopfGaloisStructure K L} (e₁₂ : HopfGaloisStructureEquiv S₁ S₂)
    (e₂₃ : HopfGaloisStructureEquiv S₂ S₃) : HopfGaloisStructureEquiv S₁ S₃ :=
  ⟨e₁₂.toBialgEquiv.trans e₂₃.toBialgEquiv, fun h x ↦ by
    change (e₂₃.toBialgEquiv (e₁₂.toBialgEquiv h)) • x = h • x
    rw [e₂₃.map_smul, e₁₂.map_smul]⟩

end HopfGaloisStructureEquiv

/-- Equivalence relation on `HopfGaloisStructure K L` given by existence of a
`HopfGaloisStructureEquiv`. -/
@[instance_reducible]
instance hopfGaloisStructureSetoid (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Setoid (HopfGaloisStructure K L) where
  r S₁ S₂ := Nonempty (HopfGaloisStructureEquiv S₁ S₂)
  iseqv := ⟨fun S ↦ ⟨.refl S⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁₂⟩ ⟨e₂₃⟩ ↦ ⟨e₁₂.trans e₂₃⟩⟩

/-- Equivalence relation characterization of `hopfGaloisStructureSetoid`. -/
@[simp, grind =]
theorem hopfGaloisStructureSetoid_rel_iff {K L : Type u} [Field K] [Field L] [Algebra K L]
    (S₁ S₂ : HopfGaloisStructure K L) :
    (hopfGaloisStructureSetoid K L).r S₁ S₂ ↔ Nonempty (HopfGaloisStructureEquiv S₁ S₂) := Iff.rfl

/-- Isomorphism classes of Hopf–Galois structures on `L / K`. -/
@[expose] def HopfGaloisClass (K L : Type u) [Field K] [Field L] [Algebra K L] : Type (u + 1) :=
  Quotient (hopfGaloisStructureSetoid K L)

/-- Definitional unfolding of `Bialgebra.HopfGaloisClass`. -/
theorem hopfGaloisClass_def (K L : Type u) [Field K] [Field L] [Algebra K L] :
    HopfGaloisClass K L = Quotient (hopfGaloisStructureSetoid K L) := by rfl

section Dedekind

private noncomputable def dedekindLinearMap (K L : Type*) [CommSemiring K] [CommSemiring L]
    [Algebra K L] : MonoidAlgebra L (L ≃ₐ[K] L) →ₗ[L] (L →ₗ[K] L) :=
  (MonoidAlgebra.basis (L ≃ₐ[K] L) L).constr L fun σ : L ≃ₐ[K] L ↦ σ.toLinearMap

private lemma dedekindLinearMap_single_apply {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (c x : L) :
    dedekindLinearMap K L (MonoidAlgebra.single σ c) x = c * σ x := by
  have h1 : MonoidAlgebra.single σ c = c • (MonoidAlgebra.basis (L ≃ₐ[K] L) L σ) := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single', mul_one]
  rw [h1, map_smul, dedekindLinearMap, Module.Basis.constr_basis, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, smul_eq_mul]

private lemma dedekindLinearMap_injective (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Function.Injective (dedekindLinearMap K L) := by
  have hli : LinearIndependent L (fun σ : L ≃ₐ[K] L ↦ (σ : L → L)) :=
    (linearIndependent_monoidHom L L).comp (fun σ : L ≃ₐ[K] L ↦ (σ : L →* L))
      fun _ _ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
  let b := MonoidAlgebra.basis (L ≃ₐ[K] L) L
  have hcomb : Finsupp.linearCombination L (fun σ : L ≃ₐ[K] L ↦ (σ : L → L)) (b.repr w) = 0 := by
    ext x; have hx := LinearMap.congr_fun hw x
    rw [LinearMap.zero_apply, dedekindLinearMap, Module.Basis.constr_apply] at hx
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, smul_eq_mul] using hx
  exact b.repr.injective (by simpa using linearIndependent_iff.mp hli (b.repr w) hcomb)

/-- **Dedekind's isomorphism**: for a finite Galois extension `L / K`, the evaluation map
`MonoidAlgebra L (L ≃ₐ[K] L) ≃ₗ[L] (L →ₗ[K] L)` sending `single σ c` to `x ↦ c * σ x` is an
`L`-linear equivalence. -/
noncomputable def dedekindEquiv (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    MonoidAlgebra L (L ≃ₐ[K] L) ≃ₗ[L] (L →ₗ[K] L) :=
  LinearEquiv.ofBijective (dedekindLinearMap K L) <| by
    have : Finite (L ≃ₐ[K] L) := IsGaloisGroup.finite (L ≃ₐ[K] L) K L
    obtain ⟨_, hfrEnd⟩ := finiteDimensional_end_and_finrank K L
    let bMA := MonoidAlgebra.basis (L ≃ₐ[K] L) L
    have : FiniteDimensional L (MonoidAlgebra L (L ≃ₐ[K] L)) := Module.Finite.of_basis bMA
    have hfrMA :
        Module.finrank L (MonoidAlgebra L (L ≃ₐ[K] L)) = Module.finrank L (L →ₗ[K] L) := by
      rw [Module.finrank_eq_nat_card_basis bMA, IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L,
        hfrEnd]
    have hinj := dedekindLinearMap_injective K L
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfrMA).mp hinj⟩

/-- Pointwise evaluation of `Bialgebra.dedekindEquiv` on `MonoidAlgebra.single σ c`. -/
@[simp, grind =]
theorem dedekindEquiv_single_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (σ : L ≃ₐ[K] L) (c x : L) :
    dedekindEquiv K L (MonoidAlgebra.single σ c) x = c * σ x :=
  dedekindLinearMap_single_apply σ c x

/-- Evaluating `Bialgebra.dedekindEquiv K L w` at `1 : L` recovers the `L`-counit of `w`. -/
theorem dedekindEquiv_apply_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (w : MonoidAlgebra L (L ≃ₐ[K] L)) :
    dedekindEquiv K L w 1 = Coalgebra.counit (R := L) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv]
  | single σ c =>
    rw [dedekindEquiv_single_apply, map_one, mul_one, MonoidAlgebra.counit_single]; rfl

end Dedekind

end Bialgebra
