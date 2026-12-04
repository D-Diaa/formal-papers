module

public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Orthogonal.TraceSplitting
public import TauCeti.RepresentationTheory.ExteriorPower

import TauCeti.Data.Fin.Basic

/-!
# Orthogonal Two-Strand Tensor-Square Splitting and Shared Subrepresentation Helpers

This module provides shared equivariant subrepresentation splitting and exterior-square helpers
for two-strand tensor squares, and proves the three-summand `O_n(k)`-decomposition of
`(stdOrthogonalRep k n).tensorPower 2` into traceless symmetric tensors, the exterior square, and
the trace line along with their dimension formulas away from characteristic `2`.

## Main declarations

- `TauCeti.repEquivProdCongr`, `TauCeti.repEquivProdAssoc`, `TauCeti.subrepComap`,
  `TauCeti.isCompl_subrepComap_of_disjoint_of_sup_eq`, `TauCeti.subrepEquivProdOfInfSupEq`,
  `TauCeti.isCompl_eqLocus_eigenspace_involution`, `TauCeti.sup_inf_traceLine_eq_of_isCompl`,
  `TauCeti.swap_comp_exteriorPower_toTensorPower`,
  `TauCeti.exteriorPower_fromTensorPower_half_toTensorPower`,
  `TauCeti.half_exteriorPower_toTensorPower_fromTensorPower`
- `TauCeti.symmetricOrthogonalTensors`, `TauCeti.antisymmetricOrthogonalTensors`,
  `TauCeti.symmetricOrthogonalSubrep`, `TauCeti.antisymmetricOrthogonalSubrep`,
  `TauCeti.tracelessSymmetricOrthogonalTensors`, `TauCeti.tracelessSymmetricOrthogonalSubrep`
- `TauCeti.isCompl_comap_harmonicOrthogonalTwo`, `TauCeti.harmonicOrthogonalTwoEquiv`,
  `TauCeti.antisymmetricOrthogonalLinearEquiv`, `TauCeti.antisymmetricOrthogonalSubrepEquiv`,
  `TauCeti.stdOrthogonalRepTensorSquareThreeSummandEquiv`
- `TauCeti.finrank_antisymmetricOrthogonalTensors`,
  `TauCeti.finrank_tracelessSymmetricOrthogonalTensors_add_one`
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti

/-! ### Shared two-strand subrepresentation and exterior-square helpers -/

section TwoStrandSubmodules

/-- Product congruence of two representation equivalences. -/
noncomputable def repEquivProdCongr {R G V₁ V₂ W₁ W₂ : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid W₁] [Module R W₁] [AddCommMonoid W₂] [Module R W₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    {σ₁ : Representation R G W₁} {σ₂ : Representation R G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (ρ₁.prod ρ₂).Equiv (σ₁.prod σ₂) :=
  .mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) fun g ↦
    LinearMap.ext fun x ↦ Prod.ext
      (LinearMap.congr_fun (e₁.isIntertwining' g) x.1)
      (LinearMap.congr_fun (e₂.isIntertwining' g) x.2)

/-- Coordinatewise evaluation of `repEquivProdCongr e₁ e₂`. -/
@[simp, grind =] theorem repEquivProdCongr_apply {R G V₁ V₂ W₁ W₂ : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid W₁] [Module R W₁] [AddCommMonoid W₂] [Module R W₂]
    {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    {σ₁ : Representation R G W₁} {σ₂ : Representation R G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) (x : V₁ × V₂) :
    repEquivProdCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) := (rfl)

/-- Associativity equivalence for the direct product of three representations. -/
noncomputable def repEquivProdAssoc {R G V₁ V₂ V₃ : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid V₃] [Module R V₃]
    (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂) (ρ₃ : Representation R G V₃) :
    ((ρ₁.prod ρ₂).prod ρ₃).Equiv (ρ₁.prod (ρ₂.prod ρ₃)) :=
  .mk (LinearEquiv.prodAssoc R V₁ V₂ V₃) fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- Coordinatewise evaluation of `repEquivProdAssoc`. -/
@[simp, grind =] theorem repEquivProdAssoc_apply {R G V₁ V₂ V₃ : Type*} [Semiring R] [Monoid G]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid V₃] [Module R V₃]
    (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂) (ρ₃ : Representation R G V₃)
    (x : (V₁ × V₂) × V₃) :
    repEquivProdAssoc ρ₁ ρ₂ ρ₃ x = (x.1.1, (x.1.2, x.2)) := (rfl)

/-- Pullback of `A : Subrepresentation ρ` along `(H : Subrepresentation ρ).subtype`. -/
def subrepComap {R G W : Type u} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] {ρ : Representation R G W}
    (H A : Subrepresentation ρ) : Subrepresentation H.toRepresentation where
  toSubmodule := A.toSubmodule.comap H.toSubmodule.subtype
  apply_mem_toSubmodule g _ hx := A.apply_mem_toSubmodule g hx

/-- Underlying submodule of `subrepComap H A`. -/
@[simp] theorem subrepComap_toSubmodule {R G W : Type u} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] {ρ : Representation R G W} (H A : Subrepresentation ρ) :
    (subrepComap H A).toSubmodule = A.toSubmodule.comap H.toSubmodule.subtype := (rfl)

/-- Membership in `subrepComap H A` reduces to ambient membership in `A`. -/
@[simp, grind =] theorem mem_subrepComap_iff {R G W : Type u} [Semiring R] [Monoid G]
    [AddCommMonoid W] [Module R W] {ρ : Representation R G W} {H A : Subrepresentation ρ}
    {x : H.toSubmodule} :
    x ∈ subrepComap H A ↔ (x : W) ∈ A := Iff.rfl

/-- If `A` and `B` are disjoint subrepresentations with join `H`, then their pullbacks to `H` are
complementary subrepresentations of `H.toRepresentation`. -/
theorem isCompl_subrepComap_of_disjoint_of_sup_eq {R G W : Type u} [Ring R] [Monoid G]
    [AddCommGroup W] [Module R W] {ρ : Representation R G W} {H A B : Subrepresentation ρ}
    (hdisj : Disjoint A B) (hsup : A ⊔ B = H) :
    IsCompl (subrepComap H A) (subrepComap H B) := by
  have hA : A ≤ H := hsup ▸ le_sup_left
  have hB : B ≤ H := hsup ▸ le_sup_right
  rw [← Subrepresentation.isCompl_toSubmodule]
  refine ⟨Submodule.disjoint_def.mpr fun ⟨x, _⟩ h₁ h₂ ↦ Subtype.ext ?_,
    Submodule.codisjoint_iff_exists_add_eq.mpr fun ⟨x, hx⟩ ↦ ?_⟩
  · have hd : Disjoint A.toSubmodule B.toSubmodule := by
      simpa only [disjoint_iff, ← Subrepresentation.toSubmodule_inf,
        ← Subrepresentation.toSubmodule_bot (ρ := ρ),
        Subrepresentation.toSubmodule_injective.eq_iff] using hdisj
    exact Submodule.disjoint_def.mp hd x h₁ h₂
  · have hmem : x ∈ A.toSubmodule ⊔ B.toSubmodule := by
      rwa [← Subrepresentation.toSubmodule_sup, hsup]
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hmem
    exact ⟨⟨u, Subrepresentation.toSubmodule_le_toSubmodule.mpr hA hu⟩,
      ⟨v, Subrepresentation.toSubmodule_le_toSubmodule.mpr hB hv⟩, hu, hv, rfl⟩

/-- Equivariant product decomposition of `H.toRepresentation` into `A.toRepresentation.prod
B.toRepresentation` when `A` and `B` are disjoint subrepresentations with `A ⊔ B = H`. -/
noncomputable def subrepEquivProdOfInfSupEq {R G W : Type u} [Ring R] [Monoid G]
    [AddCommGroup W] [Module R W] {ρ : Representation R G W} {H A B : Subrepresentation ρ}
    (hdisj : Disjoint A B) (hsup : A ⊔ B = H) :
    H.toRepresentation.Equiv (A.toRepresentation.prod B.toRepresentation) := by
  have hA : A ≤ H := hsup ▸ le_sup_left
  have hB : B ≤ H := hsup ▸ le_sup_right
  let e₁ : (subrepComap H A).toRepresentation.Equiv A.toRepresentation :=
    .mk ⟨⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun y ↦ ⟨⟨y.1, Subrepresentation.toSubmodule_le_toSubmodule.mpr hA y.2⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl
  let e₂ : (subrepComap H B).toRepresentation.Equiv B.toRepresentation :=
    .mk ⟨⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun y ↦ ⟨⟨y.1, Subrepresentation.toSubmodule_le_toSubmodule.mpr hB y.2⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ ↦ rfl
  exact (Subrepresentation.equivProdOfIsCompl
    (isCompl_subrepComap_of_disjoint_of_sup_eq hdisj hsup)).trans (repEquivProdCongr e₁ e₂)

/-- The `+1`-eigenspace (`LinearMap.eqLocus F LinearMap.id`) and `-1`-eigenspace of an involution
`F` (`F * F = 1`) are complementary submodules when `2` is invertible. -/
theorem isCompl_eqLocus_eigenspace_involution {R M : Type u} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] {F : M →ₗ[R] M} (hF : F * F = 1) :
    IsCompl (LinearMap.eqLocus F LinearMap.id) (Module.End.eigenspace F (-1)) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hs ha ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.mpr fun x ↦ ?_⟩
  · rw [LinearMap.mem_eqLocus, LinearMap.id_apply] at hs
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at ha
    have h2 : (2 : R) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← hs]; rw [ha, neg_add_cancel]
    calc x = (⅟(2 : R) * 2) • x := by rw [invOf_mul_self, one_smul]
      _ = ⅟(2 : R) • (2 : R) • x := mul_smul _ _ _
      _ = 0 := by rw [h2, smul_zero]
  · have hsq : F (F x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun hF x
    refine ⟨⅟(2 : R) • (x + F x), ⅟(2 : R) • (x - F x), ?_, ?_, ?_⟩
    · rw [LinearMap.mem_eqLocus, LinearMap.id_apply, map_smul, map_add, hsq, add_comm]
    · rw [Module.End.mem_eigenspace_iff, neg_one_smul, map_smul, map_sub, hsq,
        smul_sub, smul_sub, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul, invOf_mul_self, one_smul]

/-- Modular law splitting of a subrepresentation `S ≥ L` along complementary subrepresentations
`H` and `L`: `(H ⊓ S) ⊔ L = S` and `Disjoint (H ⊓ S) L`. -/
theorem sup_inf_traceLine_eq_of_isCompl {R G W : Type u} [Ring R] [Monoid G]
    [AddCommGroup W] [Module R W] {ρ : Representation R G W} {H S L : Subrepresentation ρ}
    (hc : IsCompl H L) (hle : L ≤ S) :
    (H ⊓ S) ⊔ L = S ∧ Disjoint (H ⊓ S) L := by
  refine ⟨?_, hc.disjoint.mono_left inf_le_left⟩
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_sup, Subrepresentation.toSubmodule_inf]
  have hle' : L.toSubmodule ≤ S.toSubmodule := Subrepresentation.toSubmodule_le_toSubmodule.mpr hle
  refine le_antisymm (sup_le inf_le_right hle') fun x hx ↦ ?_
  obtain ⟨y, z, hy, hz, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.mp (Subrepresentation.isCompl_toSubmodule.mpr hc).2 x
  have hyS : y ∈ S.toSubmodule := by
    have hsub := Submodule.sub_mem _ hx (hle' hz)
    rwa [add_sub_cancel_right] at hsub
  exact Submodule.add_mem_sup ⟨hy, hyS⟩ hz

/-- Swapping the two tensor factors negates the image of `exteriorPower.toTensorPower R M 2`. -/
theorem swap_comp_exteriorPower_toTensorPower {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] (w : ⋀[R]^2 M) :
    (PiTensorProduct.reindex R (fun _ : Fin 2 ↦ M) (Equiv.swap 0 1))
      (exteriorPower.toTensorPower R M 2 w) = -exteriorPower.toTensorPower R M 2 w := by
  have hcomp : (PiTensorProduct.reindex R (fun _ : Fin 2 ↦ M) (Equiv.swap 0 1)).toLinearMap ∘ₗ
      exteriorPower.toTensorPower R M 2 = -exteriorPower.toTensorPower R M 2 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, LinearEquiv.coe_coe]
    have htwo : exteriorPower.toTensorPower R M 2 (exteriorPower.ιMulti R 2 f) =
        PiTensorProduct.tprod R f - PiTensorProduct.tprod R (fun i ↦ f (Equiv.swap 0 1 i)) := by
      classical
      rw [exteriorPower.toTensorPower_apply_ιMulti, Equiv.Perm.univ_fin_two,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp [sub_eq_add_neg]
    rw [htwo, map_sub, PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod,
      Equiv.symm_swap]
    simp only [Equiv.swap_apply_self, neg_sub]
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe] using
    LinearMap.congr_fun hcomp w

/-- Left inverse identity `fromTensorPower (⅟2 • toTensorPower w) = w` on `⋀[R]^2 M`. -/
theorem exteriorPower_fromTensorPower_half_toTensorPower {R M : Type u} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] (w : ⋀[R]^2 M) :
    exteriorPower.fromTensorPower R M 2 (⅟(2 : R) • exteriorPower.toTensorPower R M 2 w) = w := by
  have hw := LinearMap.congr_fun
    (exteriorPower.fromTensorPower_comp_toTensorPower (R := R) (M := M) 2) w
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hw
  rw [map_smul, hw, ← Nat.cast_smul_eq_nsmul R, show (Nat.factorial 2 : R) = 2 by norm_num,
    smul_smul, invOf_mul_self, one_smul]

/-- Right inverse identity `⅟2 • toTensorPower (fromTensorPower z) = z` for antisymmetric
two-tensors `z : ⨂[R]^2 M`. -/
theorem half_exteriorPower_toTensorPower_fromTensorPower {R M : Type u} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] {z : ⨂[R]^2 M}
    (hz : (PiTensorProduct.reindex R (fun _ : Fin 2 ↦ M) (Equiv.swap 0 1)) z = -z) :
    ⅟(2 : R) • exteriorPower.toTensorPower R M 2 (exteriorPower.fromTensorPower R M 2 z) = z := by
  have hcomp := LinearMap.congr_fun
    (exteriorPower.toTensorPower_comp_fromTensorPower (R := R) (M := M) 2) z
  rw [LinearMap.comp_apply] at hcomp; rw [hcomp]
  classical
  rw [Equiv.Perm.univ_fin_two, Finset.sum_insert (by decide), Finset.sum_singleton,
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul, LinearMap.add_apply,
    LinearMap.neg_apply, LinearEquiv.coe_coe, Equiv.Perm.one_def, PiTensorProduct.reindex_refl,
    LinearEquiv.refl_apply, hz, neg_neg]
  rw [← two_smul R z, smul_smul, invOf_mul_self, one_smul]

/-! #### Orthogonal two-strand submodules and subrepresentations -/

section Orthogonal
variable (k : Type u) [CommRing k] (n : ℕ)

/-- The symmetric tensor submodule of `⨂[k]^2 (Fin n → k)` (`+1`-eigenspace of the crossing). -/
noncomputable def symmetricOrthogonalTensors : Submodule k (⨂[k]^2 (Fin n → k)) :=
  LinearMap.eqLocus (permTensorAction k n 2 (Equiv.swap 0 1)) LinearMap.id

/-- Explicit formula for `symmetricOrthogonalTensors`. -/
theorem symmetricOrthogonalTensors_def :
    symmetricOrthogonalTensors k n =
      LinearMap.eqLocus (permTensorAction k n 2 (Equiv.swap 0 1)) LinearMap.id := (rfl)

/-- Membership criterion for `symmetricOrthogonalTensors`. -/
@[simp, grind =] theorem mem_symmetricOrthogonalTensors_iff {x : ⨂[k]^2 (Fin n → k)} :
    x ∈ symmetricOrthogonalTensors k n ↔ permTensorAction k n 2 (Equiv.swap 0 1) x = x := Iff.rfl

/-- Antisymmetric tensor submodule of `⨂[k]^2 (Fin n → k)` (`-1`-eigenspace of crossing). -/
noncomputable def antisymmetricOrthogonalTensors : Submodule k (⨂[k]^2 (Fin n → k)) :=
  Module.End.eigenspace (permTensorAction k n 2 (Equiv.swap 0 1)) (-1)

/-- Explicit formula for `antisymmetricOrthogonalTensors`. -/
theorem antisymmetricOrthogonalTensors_def :
    antisymmetricOrthogonalTensors k n =
      Module.End.eigenspace (permTensorAction k n 2 (Equiv.swap 0 1)) (-1) := (rfl)

/-- Membership criterion for `antisymmetricOrthogonalTensors`. -/
@[simp, grind =] theorem mem_antisymmetricOrthogonalTensors_iff {x : ⨂[k]^2 (Fin n → k)} :
    x ∈ antisymmetricOrthogonalTensors k n ↔ permTensorAction k n 2 (Equiv.swap 0 1) x = -x := by
  rw [antisymmetricOrthogonalTensors_def, Module.End.mem_eigenspace_iff, neg_one_smul]

/-- Symmetric and antisymmetric orthogonal two-strand submodules are complementary (`2 ∈ kˣ`). -/
theorem isCompl_symmetricOrthogonalTensors_antisymmetricOrthogonalTensors [Invertible (2 : k)] :
    IsCompl (symmetricOrthogonalTensors k n) (antisymmetricOrthogonalTensors k n) :=
  isCompl_eqLocus_eigenspace_involution (permTensorAction_swap_mul_self k n)

private theorem commute_permTensorAction_swap (g : Matrix.orthogonalGroup (Fin n) k)
    (x : ⨂[k]^2 (Fin n → k)) :
    permTensorAction k n 2 (Equiv.swap 0 1) ((stdOrthogonalRep k n).tensorPower 2 g x) =
      (stdOrthogonalRep k n).tensorPower 2 g (permTensorAction k n 2 (Equiv.swap 0 1) x) := by
  rw [permTensorAction_def, Representation.tensorPower_apply]
  exact LinearMap.congr_fun (PiTensorProduct.commute_reindexRepresentation_map k (Fin n → k)
    (Fin 2) (Equiv.swap 0 1) (stdOrthogonalRep k n g)) x

/-- Symmetric two-strand subrepresentation of `(stdOrthogonalRep k n).tensorPower 2`. -/
noncomputable def symmetricOrthogonalSubrep :
    Subrepresentation ((stdOrthogonalRep k n).tensorPower 2) where
  toSubmodule := symmetricOrthogonalTensors k n
  apply_mem_toSubmodule g x hx := by
    rw [mem_symmetricOrthogonalTensors_iff] at hx ⊢
    rw [commute_permTensorAction_swap, hx]

/-- Underlying submodule of `symmetricOrthogonalSubrep k n`. -/
@[simp] theorem symmetricOrthogonalSubrep_toSubmodule :
    (symmetricOrthogonalSubrep k n).toSubmodule = symmetricOrthogonalTensors k n := (rfl)

/-- Membership criterion for `symmetricOrthogonalSubrep k n`. -/
@[simp, grind =] theorem mem_symmetricOrthogonalSubrep_iff {x : ⨂[k]^2 (Fin n → k)} :
    x ∈ symmetricOrthogonalSubrep k n ↔ permTensorAction k n 2 (Equiv.swap 0 1) x = x := Iff.rfl

/-- Antisymmetric two-strand subrepresentation of `(stdOrthogonalRep k n).tensorPower 2`. -/
noncomputable def antisymmetricOrthogonalSubrep :
    Subrepresentation ((stdOrthogonalRep k n).tensorPower 2) where
  toSubmodule := antisymmetricOrthogonalTensors k n
  apply_mem_toSubmodule g x hx := by
    rw [mem_antisymmetricOrthogonalTensors_iff] at hx ⊢
    rw [commute_permTensorAction_swap, hx, map_neg]

/-- Underlying submodule of `antisymmetricOrthogonalSubrep k n`. -/
@[simp] theorem antisymmetricOrthogonalSubrep_toSubmodule :
    (antisymmetricOrthogonalSubrep k n).toSubmodule = antisymmetricOrthogonalTensors k n := (rfl)

/-- Membership criterion for `antisymmetricOrthogonalSubrep k n`. -/
@[simp, grind =] theorem mem_antisymmetricOrthogonalSubrep_iff {x : ⨂[k]^2 (Fin n → k)} :
    x ∈ antisymmetricOrthogonalSubrep k n ↔ permTensorAction k n 2 (Equiv.swap 0 1) x = -x := by
  rw [← Subrepresentation.mem_toSubmodule, antisymmetricOrthogonalSubrep_toSubmodule,
    mem_antisymmetricOrthogonalTensors_iff]

/-- Traceless symmetric orthogonal submodule `harmonicTensors ⊓ symmetricOrthogonalTensors`. -/
noncomputable def tracelessSymmetricOrthogonalTensors : Submodule k (⨂[k]^2 (Fin n → k)) :=
  harmonicTensors k n 2 ⊓ symmetricOrthogonalTensors k n

/-- Explicit formula for `tracelessSymmetricOrthogonalTensors`. -/
theorem tracelessSymmetricOrthogonalTensors_def :
    tracelessSymmetricOrthogonalTensors k n =
      harmonicTensors k n 2 ⊓ symmetricOrthogonalTensors k n := (rfl)

/-- Membership criterion for `tracelessSymmetricOrthogonalTensors k n`. -/
@[simp, grind =] theorem mem_tracelessSymmetricOrthogonalTensors_iff {x : ⨂[k]^2 (Fin n → k)} :
    x ∈ tracelessSymmetricOrthogonalTensors k n ↔
      x ∈ harmonicTensors k n 2 ∧ permTensorAction k n 2 (Equiv.swap 0 1) x = x := Iff.rfl

/-- Traceless symmetric orthogonal subrepresentation `harmonic ⊓ symmetricOrthogonalSubrep`. -/
noncomputable def tracelessSymmetricOrthogonalSubrep :
    Subrepresentation ((stdOrthogonalRep k n).tensorPower 2) :=
  harmonicTensorsSubrep k n 2 ⊓ symmetricOrthogonalSubrep k n

/-- Explicit formula for `tracelessSymmetricOrthogonalSubrep`. -/
theorem tracelessSymmetricOrthogonalSubrep_def :
    tracelessSymmetricOrthogonalSubrep k n =
      harmonicTensorsSubrep k n 2 ⊓ symmetricOrthogonalSubrep k n := (rfl)

/-- Underlying submodule of `tracelessSymmetricOrthogonalSubrep k n`. -/
@[simp] theorem tracelessSymmetricOrthogonalSubrep_toSubmodule :
    (tracelessSymmetricOrthogonalSubrep k n).toSubmodule =
      tracelessSymmetricOrthogonalTensors k n := by
  rw [tracelessSymmetricOrthogonalSubrep_def, Subrepresentation.toSubmodule_inf,
    harmonicTensorsSubrep_toSubmodule, symmetricOrthogonalSubrep_toSubmodule,
    tracelessSymmetricOrthogonalTensors_def]

/-- Membership criterion for `tracelessSymmetricOrthogonalSubrep k n`. -/
@[simp, grind =] theorem mem_tracelessSymmetricOrthogonalSubrep_iff {x : ⨂[k]^2 (Fin n → k)} :
    x ∈ tracelessSymmetricOrthogonalSubrep k n ↔
      x ∈ harmonicTensors k n 2 ∧ permTensorAction k n 2 (Equiv.swap 0 1) x = x := by
  rw [← Subrepresentation.mem_toSubmodule, tracelessSymmetricOrthogonalSubrep_toSubmodule,
    mem_tracelessSymmetricOrthogonalTensors_iff]

/-- Every tensor in `orthogonalTraceLine k n` is symmetric under the two-strand flip. -/
theorem orthogonalTraceLine_le_symmetricOrthogonalSubrep :
    orthogonalTraceLine k n ≤ symmetricOrthogonalSubrep k n := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, orthogonalTraceLine_toSubmodule,
    symmetricOrthogonalSubrep_toSubmodule]
  rintro _ ⟨c, rfl⟩
  exact LinearMap.congr_fun (permTensorAction_swap_comp_orthogonalCup k n) c

/-- When `2` is invertible in `k`, `antisymmetricOrthogonalTensors k n ≤ harmonicTensors k n 2`. -/
theorem antisymmetricOrthogonalTensors_le_harmonicTensors [Invertible (2 : k)] :
    antisymmetricOrthogonalTensors k n ≤ harmonicTensors k n 2 := fun _ hx ↦ by
  rw [mem_antisymmetricOrthogonalTensors_iff] at hx
  refine mem_harmonicTensors_of_forall_swap_eq_neg fun i j hij ↦ ?_
  rcases (by decide : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · rwa [Equiv.swap_comm]

/-- Inclusion `antisymmetricOrthogonalSubrep k n ≤ harmonicTensorsSubrep k n 2` (`2 ∈ kˣ`). -/
theorem antisymmetricOrthogonalSubrep_le_harmonicTensorsSubrep [Invertible (2 : k)] :
    antisymmetricOrthogonalSubrep k n ≤ harmonicTensorsSubrep k n 2 := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, antisymmetricOrthogonalSubrep_toSubmodule,
    harmonicTensorsSubrep_toSubmodule]
  exact antisymmetricOrthogonalTensors_le_harmonicTensors k n

/-- Disjointness of `tracelessSymmetricOrthogonalSubrep` and `antisymmetricOrthogonalSubrep`. -/
theorem disjoint_tracelessSymmetric_antisymmetric_orthogonal [Invertible (2 : k)] :
    Disjoint (tracelessSymmetricOrthogonalSubrep k n) (antisymmetricOrthogonalSubrep k n) := by
  rw [disjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff,
    Subrepresentation.toSubmodule_inf, Subrepresentation.toSubmodule_bot,
    tracelessSymmetricOrthogonalSubrep_toSubmodule, antisymmetricOrthogonalSubrep_toSubmodule]
  exact ((isCompl_symmetricOrthogonalTensors_antisymmetricOrthogonalTensors k n).disjoint.mono_left
    inf_le_right).eq_bot

/-- Join identity `tracelessSymmetricOrthogonalSubrep k n ⊔ antisymmetricOrthogonalSubrep k n =
harmonicTensorsSubrep k n 2` when `2` is invertible in `k`. -/
theorem tracelessSymmetric_sup_antisymmetric_eq_harmonicTensorsSubrep [Invertible (2 : k)] :
    tracelessSymmetricOrthogonalSubrep k n ⊔ antisymmetricOrthogonalSubrep k n =
      harmonicTensorsSubrep k n 2 := by
  apply Subrepresentation.toSubmodule_injective
  rw [Subrepresentation.toSubmodule_sup, tracelessSymmetricOrthogonalSubrep_toSubmodule,
    antisymmetricOrthogonalSubrep_toSubmodule, harmonicTensorsSubrep_toSubmodule]
  refine le_antisymm
    (sup_le inf_le_left (antisymmetricOrthogonalTensors_le_harmonicTensors k n)) fun x hx ↦ ?_
  have hsq : permTensorAction k n 2 (Equiv.swap 0 1)
      (permTensorAction k n 2 (Equiv.swap 0 1) x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      LinearMap.congr_fun (permTensorAction_swap_mul_self k n) x
  have hsym : ⅟(2 : k) • (x + permTensorAction k n 2 (Equiv.swap 0 1) x) ∈
      tracelessSymmetricOrthogonalTensors k n :=
    (mem_tracelessSymmetricOrthogonalTensors_iff k n).mpr
      ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hx (permTensorAction_mem_harmonicTensors _ hx)),
        by rw [map_smul, map_add, hsq, add_comm]⟩
  have halt : ⅟(2 : k) • (x - permTensorAction k n 2 (Equiv.swap 0 1) x) ∈
      antisymmetricOrthogonalTensors k n := by
    rw [mem_antisymmetricOrthogonalTensors_iff, map_smul, map_sub, hsq, smul_sub, smul_sub, neg_sub]
  have hsum : ⅟(2 : k) • (x + permTensorAction k n 2 (Equiv.swap 0 1) x) +
      ⅟(2 : k) • (x - permTensorAction k n 2 (Equiv.swap 0 1) x) = x := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul k x, smul_smul, invOf_mul_self, one_smul]
  exact hsum ▸ Submodule.add_mem_sup hsym halt

/-- Pullbacks of `tracelessSymmetricOrthogonalSubrep k n` and `antisymmetricOrthogonalSubrep k n`
are complementary in `(harmonicTensorsSubrep k n 2).toRepresentation` when `2` is invertible. -/
theorem isCompl_comap_harmonicOrthogonalTwo [Invertible (2 : k)] :
    IsCompl
      (subrepComap (harmonicTensorsSubrep k n 2) (tracelessSymmetricOrthogonalSubrep k n))
      (subrepComap (harmonicTensorsSubrep k n 2) (antisymmetricOrthogonalSubrep k n)) :=
  isCompl_subrepComap_of_disjoint_of_sup_eq
    (disjoint_tracelessSymmetric_antisymmetric_orthogonal k n)
    (tracelessSymmetric_sup_antisymmetric_eq_harmonicTensorsSubrep k n)

/-- Equivariant splitting of `(harmonicTensorsSubrep k n 2).toRepresentation` into traceless
symmetric and antisymmetric summands when `2` is invertible in `k`. -/
noncomputable def harmonicOrthogonalTwoEquiv [Invertible (2 : k)] :
    (harmonicTensorsSubrep k n 2).toRepresentation.Equiv
      ((tracelessSymmetricOrthogonalSubrep k n).toRepresentation.prod
        (antisymmetricOrthogonalSubrep k n).toRepresentation) :=
  subrepEquivProdOfInfSupEq
    (disjoint_tracelessSymmetric_antisymmetric_orthogonal k n)
    (tracelessSymmetric_sup_antisymmetric_eq_harmonicTensorsSubrep k n)

/-- When `n` is a unit in `k`, `tracelessSymmetricOrthogonalSubrep k n` and
`orthogonalTraceLine k n` have trivial intersection and join `symmetricOrthogonalSubrep k n`. -/
theorem tracelessSymmetric_sup_orthogonalTraceLine_eq_symmetric
    (hn : IsUnit (n : k)) :
    tracelessSymmetricOrthogonalSubrep k n ⊔ orthogonalTraceLine k n =
      symmetricOrthogonalSubrep k n ∧
    Disjoint (tracelessSymmetricOrthogonalSubrep k n) (orthogonalTraceLine k n) :=
  sup_inf_traceLine_eq_of_isCompl
    (isCompl_harmonicTensorsSubrep_orthogonalTraceLine k n hn)
    (orthogonalTraceLine_le_symmetricOrthogonalSubrep k n)

/-- Linear equivalence `antisymmetricOrthogonalTensors k n ≃ₗ[k] ⋀[k]^2 (Fin n → k)` (`2 ∈ kˣ`). -/
noncomputable def antisymmetricOrthogonalLinearEquiv [Invertible (2 : k)] :
    antisymmetricOrthogonalTensors k n ≃ₗ[k] ⋀[k]^2 (Fin n → k) :=
  LinearEquiv.ofLinearMap
    ((exteriorPower.fromTensorPower k (Fin n → k) 2).comp
      (antisymmetricOrthogonalTensors k n).subtype)
    (LinearMap.codRestrict (antisymmetricOrthogonalTensors k n)
      (⅟(2 : k) • exteriorPower.toTensorPower k (Fin n → k) 2) fun w ↦ by
        rw [mem_antisymmetricOrthogonalTensors_iff, LinearMap.smul_apply, map_smul,
          permTensorAction_apply, LinearEquiv.coe_coe, swap_comp_exteriorPower_toTensorPower,
          smul_neg])
    (LinearMap.ext fun w ↦ exteriorPower_fromTensorPower_half_toTensorPower w)
    (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
        LinearMap.id_apply]
      exact half_exteriorPower_toTensorPower_fromTensorPower (by
        simpa only [permTensorAction_apply, LinearEquiv.coe_coe] using
          (mem_antisymmetricOrthogonalTensors_iff k n).mp hz))

/-- Forward evaluation of `antisymmetricOrthogonalLinearEquiv k n` applies
`exteriorPower.fromTensorPower`. -/
@[simp, grind =] theorem antisymmetricOrthogonalLinearEquiv_apply [Invertible (2 : k)]
    (z : antisymmetricOrthogonalTensors k n) :
    antisymmetricOrthogonalLinearEquiv k n z =
      exteriorPower.fromTensorPower k (Fin n → k) 2 (z : ⨂[k]^2 (Fin n → k)) := (rfl)

/-- Inverse evaluation of `antisymmetricOrthogonalLinearEquiv k n` scales
`exteriorPower.toTensorPower` by `⅟2`. -/
@[simp, grind =] theorem coe_antisymmetricOrthogonalLinearEquiv_symm_apply [Invertible (2 : k)]
    (w : ⋀[k]^2 (Fin n → k)) :
    ((antisymmetricOrthogonalLinearEquiv k n).symm w : ⨂[k]^2 (Fin n → k)) =
      ⅟(2 : k) • exteriorPower.toTensorPower k (Fin n → k) 2 w := (rfl)

/-- Equivariant equivalence identifying `(antisymmetricOrthogonalSubrep k n).toRepresentation`
with `(stdOrthogonalRep k n).exteriorPower 2` when `2` is invertible in `k`. -/
noncomputable def antisymmetricOrthogonalSubrepEquiv [Invertible (2 : k)] :
    (antisymmetricOrthogonalSubrep k n).toRepresentation.Equiv
      ((stdOrthogonalRep k n).exteriorPower 2) :=
  .mk (antisymmetricOrthogonalLinearEquiv k n) fun g ↦
    LinearMap.ext fun z ↦ by
      let z1 : antisymmetricOrthogonalTensors k n := z
      let gz1 : antisymmetricOrthogonalTensors k n :=
        (antisymmetricOrthogonalSubrep k n).toRepresentation g z
      have hnat := LinearMap.congr_fun
        (exteriorPower.map_comp_fromTensorPower 2 (stdOrthogonalRep k n g)).symm (z1 : ⨂[k]^2 _)
      change antisymmetricOrthogonalLinearEquiv k n gz1 =
        ((stdOrthogonalRep k n).exteriorPower 2 g) (antisymmetricOrthogonalLinearEquiv k n z1)
      have hact : (gz1 : ⨂[k]^2 (Fin n → k)) =
          (PiTensorProduct.map fun _ : Fin 2 ↦ stdOrthogonalRep k n g) z1 := by
        change ((antisymmetricOrthogonalSubrep k n).toRepresentation g z : ⨂[k]^2 (Fin n → k)) = _
        rw [Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
          Representation.tensorPower_apply]
      rw [antisymmetricOrthogonalLinearEquiv_apply, antisymmetricOrthogonalLinearEquiv_apply,
        hact, Representation.exteriorPower_apply]
      simpa only [LinearMap.comp_apply] using hnat

/-- Three-summand `O_n(k)`-decomposition of `(stdOrthogonalRep k n).tensorPower 2` into traceless
symmetric tensors, exterior square, and trace line when `2` and `n` are units in `k`. -/
noncomputable def stdOrthogonalRepTensorSquareThreeSummandEquiv [Invertible (2 : k)]
    (hn : IsUnit (n : k)) :
    ((stdOrthogonalRep k n).tensorPower 2).Equiv
      ((tracelessSymmetricOrthogonalSubrep k n).toRepresentation.prod
        (((stdOrthogonalRep k n).exteriorPower 2).prod
          (orthogonalTraceLine k n).toRepresentation)) :=
  let htrace := Subrepresentation.equivProdOfIsCompl
    (isCompl_harmonicTensorsSubrep_orthogonalTraceLine k n hn)
  let e_ext := (harmonicOrthogonalTwoEquiv k n).trans
    (repEquivProdCongr (.refl _) (antisymmetricOrthogonalSubrepEquiv k n))
  (htrace.trans (repEquivProdCongr e_ext (.refl _))).trans (repEquivProdAssoc _ _ _)

end Orthogonal

/-! #### Orthogonal dimension formulas over fields away from characteristic `2` -/

section DimensionFormulas
variable (K : Type u) [Field K] (n : ℕ)

/-- Dimension formula `Module.finrank K (antisymmetricOrthogonalTensors K n) = n.choose 2`. -/
theorem finrank_antisymmetricOrthogonalTensors (h2 : (2 : K) ≠ 0) :
    Module.finrank K (antisymmetricOrthogonalTensors K n) = n.choose 2 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  rw [(antisymmetricOrthogonalLinearEquiv K n).finrank_eq, exteriorPower.finrank_eq,
    Module.finrank_fin_fun]

/-- Dimension of `tracelessSymmetricOrthogonalTensors K n` plus `1` equals `(n + 1).choose 2`. -/
theorem finrank_tracelessSymmetricOrthogonalTensors_add_one [NeZero n] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (tracelessSymmetricOrthogonalTensors K n) + 1 = (n + 1).choose 2 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hsup : tracelessSymmetricOrthogonalTensors K n ⊔ antisymmetricOrthogonalTensors K n =
      harmonicTensors K n 2 := by
    simpa only [Subrepresentation.toSubmodule_sup, tracelessSymmetricOrthogonalSubrep_toSubmodule,
      antisymmetricOrthogonalSubrep_toSubmodule, harmonicTensorsSubrep_toSubmodule] using
      congrArg Subrepresentation.toSubmodule
        (tracelessSymmetric_sup_antisymmetric_eq_harmonicTensorsSubrep K n)
  have hinf : tracelessSymmetricOrthogonalTensors K n ⊓ antisymmetricOrthogonalTensors K n = ⊥ :=
    ((isCompl_symmetricOrthogonalTensors_antisymmetricOrthogonalTensors K n).disjoint.mono_left
      inf_le_right).eq_bot
  have hharm := Submodule.finrank_sup_add_finrank_inf_eq
    (tracelessSymmetricOrthogonalTensors K n) (antisymmetricOrthogonalTensors K n)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_antisymmetricOrthogonalTensors K n h2] at hharm
  have hcodim := finrank_harmonicTensors_two K n
  have hchoose : ∀ m : ℕ, (m + 1).choose 2 + m.choose 2 = m ^ 2 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ d ih =>
      have h1 := Nat.choose_succ_succ (d + 1) 1
      have h0 := Nat.choose_succ_succ d 1
      rw [Nat.choose_one_right] at h1 h0
      change (d + 1 + 1).choose 2 = (d + 1) + (d + 1).choose 2 at h1
      change (d + 1).choose 2 = d + d.choose 2 at h0
      nlinarith
  have hcn := hchoose n
  omega

end DimensionFormulas
end TwoStrandSubmodules

end TauCeti

end
