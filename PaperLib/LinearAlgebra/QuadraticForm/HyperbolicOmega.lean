module

public import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
public import PaperLib.LinearAlgebra.QuadraticForm.SplitHyperbolic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.GroupAction.Iwasawa

/-!
# Simplicity of Characteristic-Two Split Hyperbolic Orthogonal Dickson Kernels

Constructs Siegel transvections over arbitrary commutative rings, characteristic-two Eichler
transformations and commutative root subgroups inside the Dickson kernel `dicksonKer Q hQ`, and
proves via Iwasawa's simplicity criterion that the split hyperbolic Dickson kernel
`dicksonKer (splitHyperbolic (ZMod 2) n) hQ` (`Ω⁺(2n, 2)`) is a simple group for every `3 ≤ n`,
together with sharpness results at `n = 2` and `n = 1` under standard Lean axioms.

## Main declarations

- `QuadraticForm.nonzeroIsotropicSubMulAction`: the `orthogonalGroup Q`-invariant locus of
  nonzero isotropic vectors `{x | x ≠ 0 ∧ Q x = 0}`.
- `QuadraticForm.siegelLinearEquiv`, `QuadraticForm.siegelOrthogonal`,
  `QuadraticForm.siegelOrthogonal_mem_dicksonKer`: Siegel transvections and membership in the
  characteristic-two Dickson kernel.
- `QuadraticForm.charTwoEichlerLinearEquiv`, `QuadraticForm.charTwoEichlerOrthogonal`,
  `QuadraticForm.charTwoEichlerHom`, `QuadraticForm.charTwoEichlerSubgroup`,
  `QuadraticForm.charTwoEichlerOrthogonal_mem_dicksonKer`,
  `QuadraticForm.charTwoEichlerSubgroup_smul`: characteristic-two Eichler transformations and
  conjugation-equivariant commutative root subgroups inside `dicksonKer Q hQ`.
- `QuadraticForm.iSup_charTwoEichlerSubgroup_eq_top`: generation of `Ω⁺(2n, 2)` by its Eichler
  root subgroups for every `n : ℕ`.
- `QuadraticForm.isPreprimitive_dicksonKer_splitHyperbolic_zmod_two`,
  `QuadraticForm.commutator_dicksonKer_splitHyperbolic_zmod_two`,
  `QuadraticForm.isSimpleGroup_dicksonKer_splitHyperbolic_zmod_two`: primitivity, perfectness,
  and simplicity of `Ω⁺(2n, 2)` for all `3 ≤ n`.
- `QuadraticForm.not_isSimpleGroup_dicksonKer_splitHyperbolic_zmod_two_two`,
  `QuadraticForm.subsingleton_dicksonKer_splitHyperbolic_zmod_two_one`: sharpness at `n = 2, 1`.
-/

public section

open scoped Pointwise commutatorElement
open TauCeti.QuadraticMap

namespace QuadraticForm

section NonzeroIsotropic
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The `orthogonalGroup Q`-invariant locus of nonzero isotropic vectors `{x | x ≠ 0 ∧ Q x = 0}`. -/
def nonzeroIsotropicSubMulAction (Q : QuadraticForm R M) :
    SubMulAction (orthogonalGroup Q) M where
  carrier := {x : M | x ≠ 0 ∧ Q x = 0}
  smul_mem' g {x} hx := ⟨fun h ↦ hx.1 ((g : M ≃ₗ[R] M).injective (h.trans (map_zero _).symm)),
    (map_app_of_mem_orthogonalGroup g.2 x).trans hx.2⟩

theorem nonzeroIsotropicSubMulAction_def (Q : QuadraticForm R M) :
    (nonzeroIsotropicSubMulAction Q : Set M) = {x : M | x ≠ 0 ∧ Q x = 0} := by rfl

@[simp] theorem mem_nonzeroIsotropicSubMulAction_iff {Q : QuadraticForm R M} {x : M} :
    x ∈ nonzeroIsotropicSubMulAction Q ↔ x ≠ 0 ∧ Q x = 0 := by rfl

end NonzeroIsotropic

section Siegel
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma polar_self_eq_zero_of_eq_zero {Q : QuadraticForm R M} {u : M} (hu : Q u = 0) :
    QuadraticMap.polar Q u u = 0 := by rw [QuadraticMap.polar_self, hu, smul_zero]

private def siegelLinearMap (Q : QuadraticForm R M) (u v : M) : M →ₗ[R] M :=
  LinearMap.id + (Q.polarBilin v).smulRight u - (Q.polarBilin u).smulRight v

private lemma siegelLinearMap_apply (Q : QuadraticForm R M) (u v x : M) :
    siegelLinearMap Q u v x = x + Q.polarBilin v x • u - Q.polarBilin u x • v := rfl

private lemma siegelLinearMap_comp_neg {Q : QuadraticForm R M} {u v : M} (hu : Q u = 0)
    (hv : Q v = 0) (huv : QuadraticMap.polar Q u v = 0) :
    (siegelLinearMap Q u v).comp (siegelLinearMap Q u (-v)) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have hvu : QuadraticMap.polar Q v u = 0 := by rw [QuadraticMap.polar_comm, huv]
  simp only [LinearMap.comp_apply, siegelLinearMap_apply, LinearMap.id_apply, map_neg,
    LinearMap.neg_apply, smul_neg, neg_smul, map_sub, map_add, map_smul,
    QuadraticMap.polarBilin_apply_apply, polar_self_eq_zero_of_eq_zero hu,
    polar_self_eq_zero_of_eq_zero hv, huv, hvu, zero_smul, add_zero, sub_zero]; abel

/-- Siegel transvection `x ↦ x + B(v, x) u - B(u, x) v` associated to orthogonal isotropic vectors
`u, v` over any commutative ring. -/
def siegelLinearEquiv (Q : QuadraticForm R M) (u v : M) (hu : Q u = 0) (hv : Q v = 0)
    (huv : QuadraticMap.polar Q u v = 0) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (siegelLinearMap Q u v) (siegelLinearMap Q u (-v))
    (siegelLinearMap_comp_neg hu hv huv)
    (LinearMap.ext fun x ↦ by
      have h := LinearMap.congr_fun (siegelLinearMap_comp_neg hu (by rw [QuadraticMap.map_neg, hv])
        (by rw [QuadraticMap.polar_neg_right, huv, neg_zero])) x
      simpa only [LinearMap.comp_apply, siegelLinearMap_apply, neg_neg, LinearMap.id_apply] using h)

@[simp] theorem siegelLinearEquiv_apply (Q : QuadraticForm R M) (u v : M) (hu : Q u = 0)
    (hv : Q v = 0) (huv : QuadraticMap.polar Q u v = 0) (x : M) :
    siegelLinearEquiv Q u v hu hv huv x = x + Q.polarBilin v x • u - Q.polarBilin u x • v := by
  rfl

/-- Siegel transvection as an element of `orthogonalGroup Q` over any commutative ring. -/
def siegelOrthogonal (Q : QuadraticForm R M) (u v : M) (hu : Q u = 0) (hv : Q v = 0)
    (huv : QuadraticMap.polar Q u v = 0) : orthogonalGroup Q :=
  ⟨siegelLinearEquiv Q u v hu hv huv, mem_orthogonalGroup_iff.mpr fun x ↦ by
    set a := Q.polarBilin v x; set b := Q.polarBilin u x
    rw [show siegelLinearEquiv Q u v hu hv huv x = x + (a • u + (-b) • v) by
        rw [siegelLinearEquiv_apply, neg_smul, sub_eq_add_neg, add_assoc],
      QuadraticMap.map_add Q x _, QuadraticMap.map_add Q (a • u) ((-b) • v),
      QuadraticMap.map_smul, QuadraticMap.map_smul, hu, hv, smul_zero, smul_zero, zero_add,
      zero_add, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, huv, smul_zero,
      smul_zero, add_zero, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q x u,
      QuadraticMap.polar_comm Q x v]
    simp only [a, b, QuadraticMap.polarBilin_apply_apply, smul_eq_mul]; ring⟩

@[simp] theorem coe_siegelOrthogonal (Q : QuadraticForm R M) (u v : M) (hu : Q u = 0)
    (hv : Q v = 0) (huv : QuadraticMap.polar Q u v = 0) :
    (siegelOrthogonal Q u v hu hv huv : M ≃ₗ[R] M) = siegelLinearEquiv Q u v hu hv huv := by rfl

private lemma exists_polarBilin_zero_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {u v : V} (hu : u ≠ 0)
    (hv : v ∉ Submodule.span K {u}) : ∃ z : V, Q.polarBilin u z = 0 ∧ Q.polarBilin v z ≠ 0 := by
  by_contra! hall
  have hx0 : ∃ x₀ : V, Q.polarBilin u x₀ ≠ 0 := by by_contra! h0; exact hu (hQ.1 u h0)
  obtain ⟨x₀, hx₀⟩ := hx0; set c := Q.polarBilin v x₀ * (Q.polarBilin u x₀)⁻¹
  refine hv (Submodule.mem_span_singleton.mpr
    ⟨c, (sub_eq_zero.mp (hQ.1 (v - c • u) fun y ↦ ?_)).symm⟩)
  let z := y - (Q.polarBilin u y * (Q.polarBilin u x₀)⁻¹) • x₀
  have huz : Q.polarBilin u z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one, sub_self]
  have hvz := hall z huz
  simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    c] at hvz ⊢
  linear_combination hvz

/-- Every Siegel transvection lies in `dicksonKer Q hQ` over any field of characteristic two. -/
theorem siegelOrthogonal_mem_dicksonKer {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (u v : V) (hu : Q u = 0) (hv : Q v = 0) (huv : QuadraticMap.polar Q u v = 0) :
    siegelOrthogonal Q u v hu hv huv ∈ dicksonKer Q hQ := by
  rw [mem_dicksonKer_iff hQ, coe_siegelOrthogonal]
  set L : V →ₗ[K] V := (siegelLinearEquiv Q u v hu hv huv).toLinearMap - LinearMap.id
  have hL : ∀ x : V, L x = Q.polarBilin v x • u - Q.polarBilin u x • v := fun x ↦ by
    change siegelLinearEquiv Q u v hu hv huv x - x = _
    rw [siegelLinearEquiv_apply]; abel
  by_cases hu0 : u = 0
  · rw [show L = 0 by ext x; simp [hL, hu0], LinearMap.range_zero, finrank_bot]; exact Even.zero
  · by_cases hspan : v ∈ Submodule.span K {u}
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
      rw [show L = 0 by ext x; rw [hL, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
        smul_comm, sub_self, LinearMap.zero_apply], LinearMap.range_zero, finrank_bot]
      exact Even.zero
    · have hv0 : v ≠ 0 := fun h ↦ hspan (h ▸ Submodule.zero_mem _)
      have huspan : u ∉ Submodule.span K {v} := fun h ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
        have hc0 : c ≠ 0 := fun h0 ↦ hu0 (by rw [← hc, h0, zero_smul])
        exact hspan (Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩)
      obtain ⟨z₁, huz₁, hvz₁⟩ := exists_polarBilin_zero_ne_zero hQ hu0 hspan
      obtain ⟨z₂, hvz₂, huz₂⟩ := exists_polarBilin_zero_ne_zero hQ hv0 huspan
      have hrange : LinearMap.range L = Submodule.span K {u, v} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.pair_subset_iff.mpr
          ⟨⟨(Q.polarBilin v z₁)⁻¹ • z₁, ?_⟩, ⟨(-(Q.polarBilin u z₂)⁻¹) • z₂, ?_⟩⟩))
        · rintro _ ⟨x, rfl⟩; rw [hL]
          exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rw [hL, map_smul, map_smul, smul_eq_mul, smul_eq_mul, huz₁, mul_zero, zero_smul,
            sub_zero, inv_mul_cancel₀ hvz₁, one_smul]
        · rw [hL, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvz₂, mul_zero, zero_smul,
            zero_sub, neg_mul, inv_mul_cancel₀ huz₂, neg_smul, neg_neg, one_smul]
      have hli : LinearIndependent K ![u, v] := (LinearIndependent.pair_iff' hu0).mpr fun a ha ↦
        hspan (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
      rw [hrange, ← show Submodule.span K (Set.range ![u, v]) = Submodule.span K {u, v} by
        congr 1; ext x; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin]
      exact even_two

end Siegel

private lemma add_self_charTwo (K : Type*) [Field K] [CharP K 2] {W : Type*} [AddCommGroup W]
    [Module K W] (x : W) : x + x = 0 := by rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

private lemma sub_eq_add_charTwo (K : Type*) [Field K] [CharP K 2] {W : Type*} [AddCommGroup W]
    [Module K W] (x y : W) : x - y = x + y := by
  rw [sub_eq_add_neg, ← neg_one_smul K y, CharTwo.neg_eq, one_smul]

section Eichler
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

private lemma polar_self_charTwo (Q : QuadraticForm K V) (v : V) :
    QuadraticMap.polar Q v v = 0 := by rw [QuadraticMap.polar_self, two_nsmul, add_self_charTwo K]

private def charTwoEichlerLinearMap (Q : QuadraticForm K V) (u v : V) : V →ₗ[K] V :=
  LinearMap.id + (Q.polarBilin v + Q v • Q.polarBilin u).smulRight u + (Q.polarBilin u).smulRight v

omit [CharP K 2] in
private lemma charTwoEichlerLinearMap_apply (Q : QuadraticForm K V) (u v x : V) :
    charTwoEichlerLinearMap Q u v x =
      x + (Q.polarBilin v x + Q v * Q.polarBilin u x) • u + Q.polarBilin u x • v := rfl

private lemma charTwoEichlerLinearMap_comp {Q : QuadraticForm K V} {u v₁ v₂ : V}
    (hv₁ : QuadraticMap.polar Q u v₁ = 0) (hv₂ : QuadraticMap.polar Q u v₂ = 0) (x : V) :
    charTwoEichlerLinearMap Q u v₁ (charTwoEichlerLinearMap Q u v₂ x) =
      charTwoEichlerLinearMap Q u (v₁ + v₂) x := by
  have hv₁' : QuadraticMap.polar Q v₁ u = 0 := by rw [QuadraticMap.polar_comm, hv₁]
  have huu : QuadraticMap.polar Q u u = 0 := polar_self_charTwo Q u
  have hbu : Q.polarBilin u (charTwoEichlerLinearMap Q u v₂ x) = Q.polarBilin u x := by
    simp [charTwoEichlerLinearMap_apply, QuadraticMap.polarBilin_apply_apply, huu, hv₂]
  have hbv : Q.polarBilin v₁ (charTwoEichlerLinearMap Q u v₂ x) =
      Q.polarBilin v₁ x + Q.polarBilin u x * Q.polarBilin v₁ v₂ := by
    simp [charTwoEichlerLinearMap_apply, QuadraticMap.polarBilin_apply_apply, hv₁', mul_comm]
  rw [charTwoEichlerLinearMap_apply, hbu, hbv, charTwoEichlerLinearMap_apply,
    charTwoEichlerLinearMap_apply, QuadraticMap.map_add Q v₁ v₂, LinearMap.map_add,
    LinearMap.add_apply, ← QuadraticMap.polarBilin_apply_apply, smul_add,
    show ∀ a b c d e : V, a + b + c + d + e = a + (b + d) + (e + c) from fun _ _ _ _ _ ↦ by abel,
    ← add_smul]
  congr 2; congr 1; ring

/-- Characteristic-two Eichler transformation as a linear equivalence whenever `polar Q u v = 0`. -/
def charTwoEichlerLinearEquiv (Q : QuadraticForm K V) (u v : V)
    (huv : QuadraticMap.polar Q u v = 0) : V ≃ₗ[K] V :=
  let hinv : (charTwoEichlerLinearMap Q u v).comp (charTwoEichlerLinearMap Q u v) = LinearMap.id :=
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, charTwoEichlerLinearMap_comp huv huv, add_self_charTwo K]
      simp [charTwoEichlerLinearMap_apply]
  LinearEquiv.ofLinearMap (charTwoEichlerLinearMap Q u v) (charTwoEichlerLinearMap Q u v) hinv hinv

@[simp] theorem charTwoEichlerLinearEquiv_apply (Q : QuadraticForm K V) (u v : V)
    (huv : QuadraticMap.polar Q u v = 0) (x : V) :
    charTwoEichlerLinearEquiv Q u v huv x =
      x + (Q.polarBilin v x + Q v * Q.polarBilin u x) • u + Q.polarBilin u x • v := by rfl

/-- Characteristic-two Eichler transformation in `orthogonalGroup Q`. -/
def charTwoEichlerOrthogonal (Q : QuadraticForm K V) (u v : V) (hu : Q u = 0)
    (huv : QuadraticMap.polar Q u v = 0) : orthogonalGroup Q :=
  ⟨charTwoEichlerLinearEquiv Q u v huv, mem_orthogonalGroup_iff.mpr fun x ↦ by
    set a := Q.polarBilin v x + Q v * Q.polarBilin u x; set b := Q.polarBilin u x
    rw [show charTwoEichlerLinearEquiv Q u v huv x = x + (a • u + b • v) by
        rw [charTwoEichlerLinearEquiv_apply, add_assoc],
      QuadraticMap.map_add Q x _, QuadraticMap.map_add Q (a • u) (b • v),
      QuadraticMap.map_smul, QuadraticMap.map_smul, hu, smul_zero, zero_add,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, huv, smul_zero, smul_zero,
      add_zero, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q x u,
      QuadraticMap.polar_comm Q x v]
    simp only [a, b, QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
    calc
      Q x + b * b * Q v + ((QuadraticMap.polar Q v x + Q v * b) * b + b * QuadraticMap.polar Q v x)
        = Q x + ((QuadraticMap.polar Q v x * b + QuadraticMap.polar Q v x * b) +
            (Q v * (b * b) + Q v * (b * b))) := by ring
      _ = Q x := by rw [add_self_charTwo K, add_self_charTwo K, add_zero, add_zero]⟩

@[simp] theorem coe_charTwoEichlerOrthogonal (Q : QuadraticForm K V) (u v : V) (hu : Q u = 0)
    (huv : QuadraticMap.polar Q u v = 0) :
    (charTwoEichlerOrthogonal Q u v hu huv : V ≃ₗ[K] V) =
      charTwoEichlerLinearEquiv Q u v huv := by rfl

theorem charTwoEichlerOrthogonal_mul {Q : QuadraticForm K V} {u v₁ v₂ : V} (hu : Q u = 0)
    (hv₁ : QuadraticMap.polar Q u v₁ = 0) (hv₂ : QuadraticMap.polar Q u v₂ = 0) :
    charTwoEichlerOrthogonal Q u v₁ hu hv₁ * charTwoEichlerOrthogonal Q u v₂ hu hv₂ =
      charTwoEichlerOrthogonal Q u (v₁ + v₂) hu
        (by simp [QuadraticMap.polar_add_right, hv₁, hv₂]) := by
  ext x; exact charTwoEichlerLinearMap_comp hv₁ hv₂ x

@[simp] theorem charTwoEichlerOrthogonal_zero {Q : QuadraticForm K V} {u : V} (hu : Q u = 0) :
    charTwoEichlerOrthogonal Q u 0 hu (by simp) = 1 := by
  ext x; simp [charTwoEichlerLinearEquiv_apply]

theorem charTwoEichlerOrthogonal_self {Q : QuadraticForm K V} {u : V} (hu : Q u = 0)
    (huu : QuadraticMap.polar Q u u = 0) : charTwoEichlerOrthogonal Q u u hu huu = 1 := by
  ext x; simp [charTwoEichlerLinearEquiv_apply, hu, add_assoc, add_self_charTwo K]

variable [FiniteDimensional K V]

/-- Every characteristic-two Eichler transformation lies in `dicksonKer Q hQ`. -/
theorem charTwoEichlerOrthogonal_mem_dicksonKer {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (u v : V) (hu : Q u = 0)
    (huv : QuadraticMap.polar Q u v = 0) :
    charTwoEichlerOrthogonal Q u v hu huv ∈ dicksonKer Q hQ := by
  by_cases hv : Q v = 0
  · rw [show charTwoEichlerOrthogonal Q u v hu huv = siegelOrthogonal Q u v hu hv huv by
      ext x; simp [charTwoEichlerLinearEquiv_apply, siegelLinearEquiv_apply, hv,
        sub_eq_add_charTwo K, add_assoc]]
    exact siegelOrthogonal_mem_dicksonKer hQ u v hu hv huv
  · let w := v + Q v • u
    have hQw : Q w = Q v := by
      rw [QuadraticMap.map_add Q v (Q v • u), QuadraticMap.map_smul, hu, smul_zero, add_zero,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, huv, smul_zero, add_zero]
    let _ : Invertible (Q v) := invertibleOfNonzero hv
    let _ : Invertible (Q w) := invertibleOfNonzero (hQw ▸ hv)
    have hprod : charTwoEichlerOrthogonal Q u v hu huv =
        reflectionOrthogonal Q v * reflectionOrthogonal Q w := by
      ext x; simp only [Subgroup.coe_mul, mul_apply_eq_comp, coe_charTwoEichlerOrthogonal,
        coe_reflectionOrthogonal]
      rw [reflection_apply, sub_eq_add_charTwo K, invOf_eq_inv,
        reflection_apply, sub_eq_add_charTwo K, invOf_eq_inv, hQw]
      have hvv : QuadraticMap.polar Q v v = 0 := polar_self_charTwo Q v
      have hvu : QuadraticMap.polar Q v u = 0 := by rw [QuadraticMap.polar_comm, huv]
      have hbw : QuadraticMap.polar Q w x = Q.polarBilin v x + Q v * Q.polarBilin u x := by
        dsimp only [w]; rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
          smul_eq_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply]
      have hbv : QuadraticMap.polar Q v
          (x + ((Q v)⁻¹ * (Q.polarBilin v x + Q v * Q.polarBilin u x)) • w) =
          Q.polarBilin v x := by
        dsimp only [w]; simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hvv,
          hvu, QuadraticMap.polarBilin_apply_apply]
      rw [hbw, hbv, charTwoEichlerLinearEquiv_apply]; dsimp only [w]
      rw [smul_add, smul_smul, mul_comm ((Q v)⁻¹ * _) (Q v), ← mul_assoc (Q v) (Q v)⁻¹,
        mul_inv_cancel₀ hv, one_mul, mul_add (Q v)⁻¹, ← mul_assoc (Q v)⁻¹ (Q v),
        inv_mul_cancel₀ hv, one_mul, add_smul ((Q v)⁻¹ * Q.polarBilin v x) (Q.polarBilin u x) v]
      set p := ((Q v)⁻¹ * Q.polarBilin v x) • v
      calc
        x + (Q.polarBilin v x + Q v * Q.polarBilin u x) • u + Q.polarBilin u x • v
          = x + (Q.polarBilin v x + Q v * Q.polarBilin u x) • u + Q.polarBilin u x • v +
              (p + p) := by rw [add_self_charTwo K, add_zero]
        _ = x + ((p + Q.polarBilin u x • v) +
              (Q.polarBilin v x + Q v * Q.polarBilin u x) • u) + p := by abel
    rw [dicksonKer_def, MonoidHom.mem_ker, hprod, map_mul,
      dicksonInvariant_reflectionOrthogonal hQ v, dicksonInvariant_reflectionOrthogonal hQ w,
      ← ofAdd_add]; rfl

/-- Group homomorphism from `Multiplicative ↥(LinearMap.ker (Q.polarBilin u.1))` into
`↥(dicksonKer Q hQ)` sending `v` to `charTwoEichlerOrthogonal Q u.1 v`. -/
noncomputable def charTwoEichlerHom (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (u : ↥(nonzeroIsotropicSubMulAction Q)) :
    Multiplicative ↥(LinearMap.ker (Q.polarBilin u.1)) →* ↥(dicksonKer Q hQ) where
  toFun v := ⟨charTwoEichlerOrthogonal Q u.1 (Multiplicative.toAdd v).1 u.2.2
    (LinearMap.mem_ker.mp (Multiplicative.toAdd v).2),
    charTwoEichlerOrthogonal_mem_dicksonKer hQ _ _ _ _⟩
  map_one' := Subtype.ext (charTwoEichlerOrthogonal_zero u.2.2)
  map_mul' _ _ := Subtype.ext (charTwoEichlerOrthogonal_mul u.2.2 _ _).symm

/-- Commutative Eichler root subgroup attached to a nonzero isotropic vector `u` inside
`dicksonKer Q hQ`. -/
noncomputable def charTwoEichlerSubgroup (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (u : ↥(nonzeroIsotropicSubMulAction Q)) : Subgroup ↥(dicksonKer Q hQ) :=
  (charTwoEichlerHom Q hQ u).range

theorem charTwoEichlerSubgroup_def (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (u : ↥(nonzeroIsotropicSubMulAction Q)) :
    charTwoEichlerSubgroup Q hQ u = (charTwoEichlerHom Q hQ u).range := by rfl

instance instIsMulCommutativeCharTwoEichlerSubgroup (Q : QuadraticForm K V)
    (hQ : Q.polarBilin.Nondegenerate) (u : ↥(nonzeroIsotropicSubMulAction Q)) :
    IsMulCommutative (charTwoEichlerSubgroup Q hQ u) := by
  rw [charTwoEichlerSubgroup_def]; infer_instance

private lemma conj_charTwoEichlerHom {Q : QuadraticForm K V} {hQ : Q.polarBilin.Nondegenerate}
    (h : ↥(dicksonKer Q hQ)) (w : ↥(nonzeroIsotropicSubMulAction Q))
    (v : ↥(LinearMap.ker (Q.polarBilin w.1))) :
    MulAut.conj h (charTwoEichlerHom Q hQ w (Multiplicative.ofAdd v)) =
      charTwoEichlerHom Q hQ (h • w) (Multiplicative.ofAdd ⟨(h.1 : V ≃ₗ[K] V) v.1, by
        rw [LinearMap.mem_ker, (nonzeroIsotropicSubMulAction Q).val_smul_of_tower]
        change QuadraticMap.polar Q ((h.1 : V ≃ₗ[K] V) w.1) ((h.1 : V ≃ₗ[K] V) v.1) = 0
        rw [polar_apply_of_mem_orthogonalGroup h.1.2]; exact LinearMap.mem_ker.mp v.2⟩) := by
  ext x
  change (h.1 : V ≃ₗ[K] V) (charTwoEichlerLinearMap Q w.1 v.1 ((h.1 : V ≃ₗ[K] V).symm x)) =
    charTwoEichlerLinearMap Q (h • w).1 ((h.1 : V ≃ₗ[K] V) v.1) x
  have hwval : (h • w).1 = (h.1 : V ≃ₗ[K] V) w.1 :=
    (nonzeroIsotropicSubMulAction Q).val_smul_of_tower h w
  have hQv' : Q ((h.1 : V ≃ₗ[K] V) v.1) = Q v.1 := map_app_of_mem_orthogonalGroup h.1.2 v.1
  have hpol : ∀ z : V, Q.polarBilin ((h.1 : V ≃ₗ[K] V) z) x =
      Q.polarBilin z ((h.1 : V ≃ₗ[K] V).symm x) := fun z ↦ by
    change QuadraticMap.polar Q ((h.1 : V ≃ₗ[K] V) z) x = _
    conv_lhs => rw [← LinearEquiv.apply_symm_apply (h.1 : V ≃ₗ[K] V) x]
    exact polar_apply_of_mem_orthogonalGroup h.1.2 _ _
  rw [charTwoEichlerLinearMap_apply, charTwoEichlerLinearMap_apply, hwval, hQv', hpol v.1,
    hpol w.1, map_add, map_add, LinearEquiv.apply_symm_apply, map_smul, map_smul]

theorem charTwoEichlerSubgroup_smul (Q : QuadraticForm K V) (hQ : Q.polarBilin.Nondegenerate)
    (g : ↥(dicksonKer Q hQ)) (u : ↥(nonzeroIsotropicSubMulAction Q)) :
    charTwoEichlerSubgroup Q hQ (g • u) = MulAut.conj g • charTwoEichlerSubgroup Q hQ u := by
  have hconj : ∀ (h : ↥(dicksonKer Q hQ)) (w : ↥(nonzeroIsotropicSubMulAction Q)),
      MulAut.conj h • charTwoEichlerSubgroup Q hQ w ≤ charTwoEichlerSubgroup Q hQ (h • w) := by
    intro h w; rw [Subgroup.pointwise_smul_def]; rintro _ ⟨t, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, (conj_charTwoEichlerHom h w (Multiplicative.toAdd v)).symm⟩
  refine le_antisymm (fun x hx ↦ ?_) (hconj g u)
  have hx' := hconj g⁻¹ (g • u) (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g⁻¹) _ hx)
  rw [inv_smul_smul] at hx'
  have hx'' := Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ hx'
  rwa [map_inv, smul_inv_smul] at hx''

end Eichler

section SplitHyperbolicZModTwo

private abbrev qPlus (n : ℕ) : QuadraticForm (ZMod 2) (Fin (2 * n) → ZMod 2) :=
  splitHyperbolic (ZMod 2) n

private abbrev hqPlus (n : ℕ) : (qPlus n).polarBilin.Nondegenerate :=
  nondegenerate_polarBilin_splitHyperbolic (ZMod 2) n

private noncomputable abbrev omegaPlus (n : ℕ) : Subgroup (orthogonalGroup (qPlus n)) :=
  dicksonKer (qPlus n) (hqPlus n)

private abbrev isoVec (n : ℕ) : Type := ↥(nonzeroIsotropicSubMulAction (qPlus n))

private noncomputable abbrev eichlerSub (n : ℕ) (u : isoVec n) : Subgroup ↥(omegaPlus n) :=
  charTwoEichlerSubgroup (qPlus n) (hqPlus n) u

private def unitVec (m : ℕ) (j : Fin m) : Fin m → ZMod 2 := Pi.single (M := fun _ ↦ ZMod 2) j 1

@[simp] private lemma unitVec_same (m : ℕ) (j : Fin m) : unitVec m j j = 1 :=
  Pi.single_eq_same (M := fun _ ↦ ZMod 2) j 1

private lemma unitVec_of_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) : unitVec m i j = 0 :=
  Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2) h.symm 1

private lemma zmod2_vec_cancel {m : ℕ} (a b c : Fin m → ZMod 2) : a + b + c + a + c = b :=
  funext fun i ↦ (by decide : ∀ x y z : ZMod 2, x + y + z + x + z = y) (a i) (b i) (c i)

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c; exacts [Or.inl rfl, Or.inr rfl]

private def stdIso (n : ℕ) (j : Fin (2 * n)) : isoVec n :=
  ⟨unitVec (2 * n) j, fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h j),
    splitHyperbolic_single n j 1⟩

@[simp] private lemma val_stdIso (n : ℕ) (j : Fin (2 * n)) : (stdIso n j).1 = unitVec (2 * n) j :=
  rfl

private lemma omega_smul_val {n : ℕ} (g : ↥(omegaPlus n)) (u : isoVec n) : (g • u).1 = g.1.1 u.1 :=
  rfl

private lemma omega_mul_smul {n : ℕ} (g h : ↥(omegaPlus n)) (x : isoVec n) :
    (g * h) • x = g • (h • x) := mul_smul g h x

private lemma omega_inv_smul_smul {n : ℕ} (g : ↥(omegaPlus n)) (x : isoVec n) :
    g⁻¹ • (g • x) = x := inv_smul_smul g x

private lemma omega_mul_apply {n : ℕ} (a b : ↥(omegaPlus n)) (x : Fin (2 * n) → ZMod 2) :
    (a * b).1.1 x = a.1.1 (b.1.1 x) := rfl

private noncomputable def eichlerElem {n : ℕ} (u : isoVec n) (v : Fin (2 * n) → ZMod 2)
    (huv : QuadraticMap.polar (qPlus n) u.1 v = 0) : ↥(omegaPlus n) :=
  charTwoEichlerHom (qPlus n) (hqPlus n) u (Multiplicative.ofAdd ⟨v, LinearMap.mem_ker.mpr huv⟩)

private lemma eichlerElem_mem_eichlerSub {n : ℕ} (u : isoVec n) (v : Fin (2 * n) → ZMod 2)
    (huv : QuadraticMap.polar (qPlus n) u.1 v = 0) : eichlerElem u v huv ∈ eichlerSub n u :=
  ⟨Multiplicative.ofAdd ⟨v, LinearMap.mem_ker.mpr huv⟩, rfl⟩

private lemma exists_mem_eichlerSub {n : ℕ} (u : isoVec n) (v : Fin (2 * n) → ZMod 2)
    (huv : QuadraticMap.polar (qPlus n) u.1 v = 0) :
    ∃ h ∈ eichlerSub n u,
      ∀ x : Fin (2 * n) → ZMod 2, h.1.1 x = charTwoEichlerLinearMap (qPlus n) u.1 v x :=
  ⟨eichlerElem u v huv, eichlerElem_mem_eichlerSub u v huv, fun _ ↦ rfl⟩

private lemma eichlerSub_fixes_self {n : ℕ} (u : isoVec n) {h : ↥(omegaPlus n)}
    (hh : h ∈ eichlerSub n u) : h • u = u := by
  obtain ⟨v, rfl⟩ := hh; ext j
  change charTwoEichlerLinearMap (qPlus n) u.1 (Multiplicative.toAdd v).1 u.1 j = u.1 j
  have hvu : (qPlus n).polarBilin (Multiplicative.toAdd v).1 u.1 = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    exact LinearMap.mem_ker.mp (Multiplicative.toAdd v).2
  simp only [charTwoEichlerLinearMap_apply, QuadraticMap.polarBilin_apply_apply,
    polar_self_charTwo (qPlus n) u.1,
    show QuadraticMap.polar (qPlus n) (Multiplicative.toAdd v).1 u.1 = 0 from hvu,
    mul_zero, add_zero, zero_smul]

private lemma polar_unitVec_right (n : ℕ) (x : Fin (2 * n) → ZMod 2) (j : Fin (2 * n)) :
    (qPlus n).polarBilin x (unitVec (2 * n) j) = x j.rev :=
  polarBilin_splitHyperbolic_single_right n x j

private lemma polar_unitVec_left (n : ℕ) (j : Fin (2 * n)) (x : Fin (2 * n) → ZMod 2) :
    (qPlus n).polarBilin (unitVec (2 * n) j) x = x j.rev := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply, polar_unitVec_right]

private lemma subsingleton_omegaPlus_zero : Subsingleton ↥(omegaPlus 0) :=
  ⟨fun _ _ ↦ by ext x i; exact Fin.elim0 i⟩

/-- At `n = 1`, the split hyperbolic Dickson kernel `Ω⁺(2, 2)` over `ZMod 2` is trivial. -/
theorem subsingleton_dicksonKer_splitHyperbolic_zmod_two_one :
    Subsingleton ↥(dicksonKer (splitHyperbolic (ZMod 2) 1)
      (nondegenerate_polarBilin_splitHyperbolic (ZMod 2) 1)) := by
  refine subsingleton_iff_forall_eq 1 |>.mpr fun g ↦ ?_
  set f : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) := g.1.1
  have hq1 : ∀ x : Fin 2 → ZMod 2, qPlus 1 x = x 0 * x 1 := fun x ↦ by
    rw [qPlus, splitHyperbolic_apply, Fin.sum_univ_one,
      show splitLeftIndex 1 0 = 0 from Fin.ext (by simp),
      show splitRightIndex 1 0 = 1 from Fin.ext (by simp)]
  have hiso : ∀ v : Fin 2 → ZMod 2, v ≠ 0 → qPlus 1 v = 0 → v = ![1, 0] ∨ v = ![0, 1] := by
    intro v hv0 hqv; rw [hq1, mul_eq_zero] at hqv
    rcases zmod2_cases (v 0) with h0 | h0 <;> rcases zmod2_cases (v 1) with h1 | h1
    · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hv0
    · exact Or.inr (funext fun i ↦ by fin_cases i <;> assumption)
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> assumption)
    · rcases hqv with h | h <;> simp_all
  have ha0 : f ![1, 0] ≠ 0 := by rw [← map_zero f, f.injective.ne_iff]; decide
  have hb0 : f ![0, 1] ≠ 0 := by rw [← map_zero f, f.injective.ne_iff]; decide
  have hqa : qPlus 1 (f ![1, 0]) = 0 := by rw [map_app_of_mem_orthogonalGroup g.1.2, hq1]; decide
  have hqb : qPlus 1 (f ![0, 1]) = 0 := by rw [map_app_of_mem_orthogonalGroup g.1.2, hq1]; decide
  have hab : f ![1, 0] ≠ f ![0, 1] := f.injective.ne (by decide)
  have hdecomp : ∀ x : Fin 2 → ZMod 2, x = x 0 • ![1, 0] + x 1 • ![0, 1] := fun x ↦ by
    ext i; fin_cases i <;> simp
  rcases hiso _ ha0 hqa with ha | ha <;> rcases hiso _ hb0 hqb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · ext x i; change f x i = x i; conv_lhs => rw [hdecomp x]
    rw [map_add, map_smul, map_smul, ha, hb, ← hdecomp x]
  · let w : Fin 2 → ZMod 2 := ![1, 1]
    have hqw : qPlus 1 w = 1 := by rw [hq1]; decide
    let _ : Invertible (qPlus 1 w) := ⟨1, by rw [hqw, mul_one], by rw [hqw, mul_one]⟩
    have hg_eq : g.1 = reflectionOrthogonal (qPlus 1) w := by
      ext x i; rw [coe_reflectionOrthogonal]; change f x i = reflection (qPlus 1) w x i
      have hr : ∀ y : Fin 2 → ZMod 2,
          reflection (qPlus 1) w y = y + (QuadraticMap.polar (qPlus 1) w y) • w := fun y ↦ by
        rw [reflection_apply, sub_eq_add_charTwo (ZMod 2), invOf_eq_inv, hqw, inv_one, one_mul]
      have hr0 : reflection (qPlus 1) w ![1, 0] = ![0, 1] := by
        ext j; rw [hr, QuadraticMap.polar, hq1, hq1, hq1]; fin_cases j <;> decide
      have hr1 : reflection (qPlus 1) w ![0, 1] = ![1, 0] := by
        ext j; rw [hr, QuadraticMap.polar, hq1, hq1, hq1]; fin_cases j <;> decide
      conv_lhs => rw [hdecomp x]
      conv_rhs => rw [hdecomp x]
      rw [map_add, map_smul, map_smul, ha, hb, map_add, map_smul, map_smul, hr0, hr1]
    exact absurd (hg_eq ▸ g.2) (reflectionOrthogonal_notMem_dicksonKer (hqPlus 1) w)
  · exact absurd (ha.trans hb.symm) hab

private def zeroIdx (n : ℕ) : Fin (2 * (n + 1)) := ⟨0, by omega⟩

private def revZeroIdx (n : ℕ) : Fin (2 * (n + 1)) := (zeroIdx n).rev

private def embIdx (n : ℕ) (j : Fin (2 * n)) : Fin (2 * (n + 1)) := ⟨j.1 + 1, by omega⟩

@[simp] private lemma val_zeroIdx (n : ℕ) : (zeroIdx n).1 = 0 := rfl

@[simp] private lemma val_revZeroIdx (n : ℕ) : (revZeroIdx n).1 = 2 * n + 1 := by
  simp [revZeroIdx, zeroIdx]

@[simp] private lemma val_embIdx (n : ℕ) (j : Fin (2 * n)) : (embIdx n j).1 = j.1 + 1 := rfl

@[simp] private lemma rev_zeroIdx (n : ℕ) : (zeroIdx n).rev = revZeroIdx n := rfl

@[simp] private lemma rev_revZeroIdx (n : ℕ) : (revZeroIdx n).rev = zeroIdx n := Fin.rev_rev _

private lemma zeroIdx_ne_revZeroIdx (n : ℕ) : zeroIdx n ≠ revZeroIdx n := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv

private lemma embIdx_rev (n : ℕ) (j : Fin (2 * n)) : (embIdx n j).rev = embIdx n j.rev :=
  Fin.ext (by simp [Fin.val_rev]; omega)

private lemma embIdx_ne_zeroIdx (n : ℕ) (j : Fin (2 * n)) : embIdx n j ≠ zeroIdx n := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv

private lemma embIdx_ne_revZeroIdx (n : ℕ) (j : Fin (2 * n)) : embIdx n j ≠ revZeroIdx n :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private def projLin (n : ℕ) : (Fin (2 * (n + 1)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) where
  toFun x j := x (embIdx n j); map_add' _ _ := rfl; map_smul' _ _ := rfl

private def embLin (n : ℕ) : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * (n + 1)) → ZMod 2) where
  toFun y k := if hk : 0 < k.1 ∧ k.1 < 2 * n + 1 then y ⟨k.1 - 1, by omega⟩ else 0
  map_add' _ _ := by ext k; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext k; dsimp; split_ifs <;> simp

private lemma embLin_apply (n : ℕ) (y : Fin (2 * n) → ZMod 2) (k : Fin (2 * (n + 1))) :
    embLin n y k = if hk : 0 < k.1 ∧ k.1 < 2 * n + 1 then y ⟨k.1 - 1, by omega⟩ else 0 := rfl

private lemma projLin_embLin (n : ℕ) (y : Fin (2 * n) → ZMod 2) : projLin n (embLin n y) = y := by
  ext j; change embLin n y (embIdx n j) = y j; rw [embLin_apply]; split_ifs with hk
  · rfl
  · exact absurd ⟨by simp, by simp⟩ hk

private lemma embLin_zeroIdx (n : ℕ) (y : Fin (2 * n) → ZMod 2) : embLin n y (zeroIdx n) = 0 := by
  rw [embLin_apply]; split_ifs with hk; · simp at hk
  · rfl

private lemma embLin_revZeroIdx (n : ℕ) (y : Fin (2 * n) → ZMod 2) :
    embLin n y (revZeroIdx n) = 0 := by
  rw [embLin_apply]; split_ifs with hk; · simp at hk
  · rfl

private lemma embLin_unitVec (n : ℕ) (j : Fin (2 * n)) :
    embLin n (unitVec (2 * n) j) = unitVec (2 * (n + 1)) (embIdx n j) := by
  ext k; rw [embLin_apply]; split_ifs with hk
  · by_cases hkj : k = embIdx n j
    · subst hkj; simp
    · have hne : (⟨k.1 - 1, by omega⟩ : Fin (2 * n)) ≠ j := fun h ↦ hkj (Fin.ext (by
        have := congrArg Fin.val h; simp at this ⊢; omega))
      rw [unitVec_of_ne hne.symm, unitVec_of_ne (Ne.symm hkj)]
  · exact (unitVec_of_ne fun h ↦ hk (by subst h; exact ⟨by simp, by simp⟩)).symm

private lemma decomp_succ (n : ℕ) (x : Fin (2 * (n + 1)) → ZMod 2) :
    x (zeroIdx n) • unitVec (2 * (n + 1)) (zeroIdx n) +
      x (revZeroIdx n) • unitVec (2 * (n + 1)) (revZeroIdx n) + embLin n (projLin n x) = x := by
  ext k; by_cases hk0 : k = zeroIdx n
  · subst hk0; simp [embLin_zeroIdx, unitVec_of_ne (zeroIdx_ne_revZeroIdx n).symm]
  · by_cases hkr : k = revZeroIdx n
    · subst hkr; simp [embLin_revZeroIdx, unitVec_of_ne (zeroIdx_ne_revZeroIdx n)]
    · have hk : 0 < k.1 ∧ k.1 < 2 * n + 1 := by
        have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext (by simpa using h))
        have h2 : k.1 ≠ 2 * n + 1 := fun h ↦ hkr (Fin.ext (by simpa using h))
        omega
      have hemb : embLin n (projLin n x) k = x k := by
        rw [embLin_apply]; split_ifs; exact congrArg x (Fin.ext (by simp; omega))
      simp [unitVec_of_ne (Ne.symm hk0), unitVec_of_ne (Ne.symm hkr), hemb]

private lemma splitIndices_succ (n : ℕ) :
    splitLeftIndex (n + 1) 0 = zeroIdx n ∧ splitRightIndex (n + 1) 0 = revZeroIdx n ∧
    (∀ i : Fin n, splitLeftIndex (n + 1) i.succ = embIdx n (splitLeftIndex n i)) ∧
    (∀ i : Fin n, splitRightIndex (n + 1) i.succ = embIdx n (splitRightIndex n i)) := by
  have hL0 : splitLeftIndex (n + 1) 0 = zeroIdx n := Fin.ext (by simp)
  have hLs : ∀ i : Fin n, splitLeftIndex (n + 1) i.succ = embIdx n (splitLeftIndex n i) :=
    fun _ ↦ Fin.ext (by simp)
  refine ⟨hL0, by rw [splitRightIndex_def, hL0, rev_zeroIdx], hLs, fun i ↦ ?_⟩
  rw [splitRightIndex_def, hLs, embIdx_rev, rev_splitLeftIndex]

private lemma qPlus_succ (n : ℕ) (x : Fin (2 * (n + 1)) → ZMod 2) :
    qPlus (n + 1) x = x (zeroIdx n) * x (revZeroIdx n) + qPlus n (projLin n x) := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := splitIndices_succ n
  rw [qPlus, splitHyperbolic_apply, Fin.sum_univ_succ, qPlus, splitHyperbolic_apply, hL0, hR0]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hLs, hRs]; rfl

private lemma polar_qPlus_succ (n : ℕ) (x y : Fin (2 * (n + 1)) → ZMod 2) :
    QuadraticMap.polar (qPlus (n + 1)) x y =
      (x (zeroIdx n) * y (revZeroIdx n) + x (revZeroIdx n) * y (zeroIdx n)) +
        QuadraticMap.polar (qPlus n) (projLin n x) (projLin n y) := by
  obtain ⟨hL0, hR0, hLs, hRs⟩ := splitIndices_succ n
  rw [qPlus, polar_splitHyperbolic, Fin.sum_univ_succ, qPlus, polar_splitHyperbolic, hL0, hR0]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hLs, hRs]; rfl

private def liftLinMap (n : ℕ) (f : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2)) :
    (Fin (2 * (n + 1)) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * (n + 1)) → ZMod 2) :=
  (LinearMap.proj (zeroIdx n)).smulRight (unitVec (2 * (n + 1)) (zeroIdx n)) +
    (LinearMap.proj (revZeroIdx n)).smulRight (unitVec (2 * (n + 1)) (revZeroIdx n)) +
    (embLin n).comp (f.comp (projLin n))

private lemma liftLinMap_apply (n : ℕ)
    (g : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2))
    (x : Fin (2 * (n + 1)) → ZMod 2) : liftLinMap n g x =
      x (zeroIdx n) • unitVec (2 * (n + 1)) (zeroIdx n) +
        x (revZeroIdx n) • unitVec (2 * (n + 1)) (revZeroIdx n) + embLin n (g (projLin n x)) := rfl

private lemma liftLinMap_zeroIdx (n : ℕ)
    (g : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2))
    (x : Fin (2 * (n + 1)) → ZMod 2) : liftLinMap n g x (zeroIdx n) = x (zeroIdx n) := by
  rw [liftLinMap_apply]; simp [embLin_zeroIdx, unitVec_of_ne (zeroIdx_ne_revZeroIdx n).symm]

private lemma liftLinMap_revZeroIdx (n : ℕ)
    (g : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2))
    (x : Fin (2 * (n + 1)) → ZMod 2) : liftLinMap n g x (revZeroIdx n) = x (revZeroIdx n) := by
  rw [liftLinMap_apply]; simp [embLin_revZeroIdx, unitVec_of_ne (zeroIdx_ne_revZeroIdx n)]

private lemma projLin_liftLinMap (n : ℕ)
    (g : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2))
    (x : Fin (2 * (n + 1)) → ZMod 2) : projLin n (liftLinMap n g x) = g (projLin n x) := by
  have hemb := projLin_embLin n (g (projLin n x)); ext j
  change liftLinMap n g x (embIdx n j) = g (projLin n x) j; rw [liftLinMap_apply]
  simp only [Pi.add_apply, Pi.smul_apply, unitVec_of_ne (embIdx_ne_zeroIdx n j).symm,
    unitVec_of_ne (embIdx_ne_revZeroIdx n j).symm, smul_zero, add_zero, zero_add]
  exact congrFun hemb j

private lemma liftLinMap_id (n : ℕ) : liftLinMap n LinearMap.id = LinearMap.id :=
  LinearMap.ext fun x ↦ decomp_succ n x

private lemma liftLinMap_comp (n : ℕ)
    (f g : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2)) :
    (liftLinMap n f).comp (liftLinMap n g) = liftLinMap n (f.comp g) := LinearMap.ext fun x ↦ by
  rw [LinearMap.comp_apply, liftLinMap_apply n f, liftLinMap_apply n (f.comp g),
    liftLinMap_zeroIdx, liftLinMap_revZeroIdx, projLin_liftLinMap, LinearMap.comp_apply]

private def liftOrthogonal (n : ℕ) :
    orthogonalGroup (qPlus n) →* orthogonalGroup (qPlus (n + 1)) where
  toFun g := ⟨LinearEquiv.ofLinearMap (liftLinMap n g.1.toLinearMap)
    (liftLinMap n g.1.symm.toLinearMap)
    (by rw [liftLinMap_comp]; convert liftLinMap_id n; ext x k; simp)
    (by rw [liftLinMap_comp]; convert liftLinMap_id n; ext x k; simp),
    mem_orthogonalGroup_iff.mpr fun x ↦ by
      change qPlus (n + 1) (liftLinMap n g.1.toLinearMap x) = qPlus (n + 1) x
      rw [qPlus_succ, qPlus_succ, liftLinMap_zeroIdx, liftLinMap_revZeroIdx, projLin_liftLinMap]
      congr 1; exact map_app_of_mem_orthogonalGroup g.2 (projLin n x)⟩
  map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (liftLinMap_id n))
  map_mul' f g := Subtype.ext (LinearEquiv.toLinearMap_injective (liftLinMap_comp n f.1 g.1).symm)

private lemma liftOrthogonal_mem_omegaPlus_iff (n : ℕ) (g : orthogonalGroup (qPlus n)) :
    liftOrthogonal n g ∈ omegaPlus (n + 1) ↔ g ∈ omegaPlus n := by
  rw [omegaPlus, omegaPlus, mem_dicksonKer_iff, mem_dicksonKer_iff]
  have hsub : ((liftOrthogonal n g : _ ≃ₗ[ZMod 2] _).toLinearMap - LinearMap.id) =
      (embLin n).comp ((g.1.toLinearMap - LinearMap.id).comp (projLin n)) := by
    change liftLinMap n g.1.toLinearMap - LinearMap.id = _; conv_lhs => rw [← liftLinMap_id n]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, liftLinMap_apply]; rw [map_sub]; abel
  have hinj : Function.Injective (embLin n) := Function.LeftInverse.injective (projLin_embLin n)
  have hsurj : Function.Surjective (projLin n) := fun y ↦ ⟨embLin n y, projLin_embLin n y⟩
  have hrange : LinearMap.range ((liftOrthogonal n g : _ ≃ₗ[ZMod 2] _).toLinearMap - LinearMap.id) =
      Submodule.map (embLin n) (LinearMap.range (g.1.toLinearMap - LinearMap.id)) := by
    rw [hsub, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj)]
  rw [hrange, (Submodule.equivMapOfInjective (embLin n) hinj _).finrank_eq.symm]

private noncomputable def liftOmega (n : ℕ) : ↥(omegaPlus n) →* ↥(omegaPlus (n + 1)) where
  toFun g := ⟨liftOrthogonal n g.1, (liftOrthogonal_mem_omegaPlus_iff n g.1).mpr g.2⟩
  map_one' := Subtype.ext (map_one (liftOrthogonal n))
  map_mul' f g := Subtype.ext (map_mul (liftOrthogonal n) f.1 g.1)

private def embIso (n : ℕ) (u : isoVec n) : isoVec (n + 1) :=
  ⟨embLin n u.1, fun h ↦ u.2.1 (by rw [← projLin_embLin n u.1, h, map_zero]), by
    rw [qPlus_succ, embLin_zeroIdx, zero_mul, zero_add, projLin_embLin, u.2.2]⟩

private lemma liftOmega_smul_zeroIdx (n : ℕ) (g : ↥(omegaPlus n)) :
    liftOmega n g • stdIso (n + 1) (zeroIdx n) = stdIso (n + 1) (zeroIdx n) := by
  ext k; change liftLinMap n g.1.1 (unitVec (2 * (n + 1)) (zeroIdx n)) k = _
  have hp : projLin n (unitVec (2 * (n + 1)) (zeroIdx n)) = 0 :=
    funext fun j ↦ unitVec_of_ne (embIdx_ne_zeroIdx n j).symm
  rw [liftLinMap_apply, hp, map_zero, map_zero, unitVec_same,
    unitVec_of_ne (zeroIdx_ne_revZeroIdx n), one_smul, zero_smul, add_zero, add_zero]; rfl

private lemma liftOmega_smul_embIso (n : ℕ) (g : ↥(omegaPlus n)) (u : isoVec n) :
    liftOmega n g • embIso n u = embIso n (g • u) := by
  ext k; change liftLinMap n g.1.1 (embLin n u.1) k = embLin n (g.1.1 u.1) k
  rw [liftLinMap_apply, embLin_zeroIdx, embLin_revZeroIdx, projLin_embLin, zero_smul, zero_smul,
    add_zero, zero_add]; rfl

private lemma liftOmega_eichlerElem {n : ℕ} (u : isoVec n) (v : Fin (2 * n) → ZMod 2)
    (huv : QuadraticMap.polar (qPlus n) u.1 v = 0) :
    liftOmega n (eichlerElem u v huv) = eichlerElem (embIso n u) (embLin n v) (by
      rw [polar_qPlus_succ, embIso, embLin_zeroIdx, embLin_revZeroIdx, projLin_embLin,
        projLin_embLin, huv]; ring) := by
  ext x k
  have hpol : ∀ y : Fin (2 * n) → ZMod 2,
      (qPlus (n + 1)).polarBilin (embLin n y) x = (qPlus n).polarBilin y (projLin n x) := fun y ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, polar_qPlus_succ, embLin_zeroIdx, embLin_revZeroIdx,
      projLin_embLin, zero_mul, zero_mul, add_zero, zero_add, QuadraticMap.polarBilin_apply_apply]
  have hqv : qPlus (n + 1) (embLin n v) = qPlus n v := by
    rw [qPlus_succ, embLin_zeroIdx, zero_mul, zero_add, projLin_embLin]
  change liftLinMap n (charTwoEichlerLinearMap (qPlus n) u.1 v) x k =
    charTwoEichlerLinearMap (qPlus (n + 1)) (embLin n u.1) (embLin n v) x k
  have hmap : liftLinMap n (charTwoEichlerLinearMap (qPlus n) u.1 v) x =
      charTwoEichlerLinearMap (qPlus (n + 1)) (embLin n u.1) (embLin n v) x := by
    rw [liftLinMap_apply]
    simp only [charTwoEichlerLinearMap_apply, map_add, map_smul, hpol u.1, hpol v, hqv]
    rw [show ∀ a b c d e : Fin (2 * (n + 1)) → ZMod 2, a + b + (c + d + e) = (a + b + c) + d + e
      from fun _ _ _ _ _ ↦ by abel, decomp_succ]
  exact congrFun hmap k

private lemma exists_liftOmega_of_fixes {n : ℕ} (g : ↥(omegaPlus (n + 1)))
    (he0 : g • stdIso (n + 1) (zeroIdx n) = stdIso (n + 1) (zeroIdx n))
    (her0 : g • stdIso (n + 1) (revZeroIdx n) = stdIso (n + 1) (revZeroIdx n)) :
    ∃ g' : ↥(omegaPlus n), liftOmega n g' = g := by
  set f := g.1.1
  have hf0 : f (unitVec (2 * (n + 1)) (zeroIdx n)) = unitVec (2 * (n + 1)) (zeroIdx n) :=
    congrArg Subtype.val he0
  have hfr0 : f (unitVec (2 * (n + 1)) (revZeroIdx n)) = unitVec (2 * (n + 1)) (revZeroIdx n) :=
    congrArg Subtype.val her0
  have hpres : ∀ (h : orthogonalGroup (qPlus (n + 1))),
      h.1 (unitVec (2 * (n + 1)) (zeroIdx n)) = unitVec (2 * (n + 1)) (zeroIdx n) →
      h.1 (unitVec (2 * (n + 1)) (revZeroIdx n)) = unitVec (2 * (n + 1)) (revZeroIdx n) →
      ∀ y : Fin (2 * n) → ZMod 2, embLin n (projLin n (h.1 (embLin n y))) = h.1 (embLin n y) := by
    intro h hh0 hhr0 y
    have hz : h.1 (embLin n y) (zeroIdx n) = 0 := by
      have hp := polar_apply_of_mem_orthogonalGroup h.2 (embLin n y)
        (unitVec (2 * (n + 1)) (revZeroIdx n))
      rwa [hhr0, ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply,
        polar_unitVec_right, polar_unitVec_right, rev_revZeroIdx, embLin_zeroIdx] at hp
    have hr : h.1 (embLin n y) (revZeroIdx n) = 0 := by
      have hp := polar_apply_of_mem_orthogonalGroup h.2 (embLin n y)
        (unitVec (2 * (n + 1)) (zeroIdx n))
      rwa [hh0, ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply,
        polar_unitVec_right, polar_unitVec_right, rev_zeroIdx, embLin_revZeroIdx] at hp
    have hd := decomp_succ n (h.1 (embLin n y))
    rwa [hz, hr, zero_smul, zero_smul, add_zero, zero_add] at hd
  let f' : (Fin (2 * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) :=
    LinearEquiv.ofLinearMap ((projLin n).comp (f.toLinearMap.comp (embLin n)))
      ((projLin n).comp (f.symm.toLinearMap.comp (embLin n)))
      (LinearMap.ext fun y ↦ by
        change projLin n (f (embLin n (projLin n ((g.1⁻¹).1 (embLin n y))))) = y
        rw [hpres g.1⁻¹ (f.symm_apply_eq.mpr hf0.symm) (f.symm_apply_eq.mpr hfr0.symm) y]
        exact (congrArg (projLin n) (f.apply_symm_apply (embLin n y))).trans (projLin_embLin n y))
      (LinearMap.ext fun y ↦ by
        change projLin n (f.symm (embLin n (projLin n (g.1.1 (embLin n y))))) = y
        rw [hpres g.1 hf0 hfr0 y, f.symm_apply_apply, projLin_embLin])
  have hf'_orth : f' ∈ orthogonalGroup (qPlus n) := mem_orthogonalGroup_iff.mpr fun y ↦ by
    have hq := map_app_of_mem_orthogonalGroup g.1.2 (embLin n y)
    change qPlus (n + 1) (g.1.1 (embLin n y)) = qPlus (n + 1) (embLin n y) at hq
    rwa [(hpres g.1 hf0 hfr0 y).symm, qPlus_succ, qPlus_succ, embLin_zeroIdx, embLin_zeroIdx,
      zero_mul, zero_mul, zero_add, zero_add, projLin_embLin, projLin_embLin] at hq
  have hlift_eq : liftOrthogonal n ⟨f', hf'_orth⟩ = g.1 := by
    ext x k; change liftLinMap n f'.toLinearMap x k = f x k; conv_rhs => rw [← decomp_succ n x]
    rw [liftLinMap_apply]; simp only [LinearEquiv.coe_coe, map_add, map_smul, hf0, hfr0]
    rw [show embLin n (f' (projLin n x)) = f (embLin n (projLin n x)) from
      hpres g.1 hf0 hfr0 (projLin n x)]
  exact ⟨⟨⟨f', hf'_orth⟩, (liftOrthogonal_mem_omegaPlus_iff n _).mp (hlift_eq.symm ▸ g.2)⟩,
    Subtype.ext hlift_eq⟩

private lemma exists_eichlerSub_smul_revZero_eq {n : ℕ} (z : isoVec (n + 1))
    (hz : z.1 (revZeroIdx n) = 1) :
    ∃ h ∈ eichlerSub (n + 1) (stdIso (n + 1) (zeroIdx n)),
      h • stdIso (n + 1) (revZeroIdx n) = z := by
  let e₀ := stdIso (n + 1) (zeroIdx n); let e₀' := stdIso (n + 1) (revZeroIdx n)
  let w := embLin n (projLin n z.1)
  have hw0 : w (zeroIdx n) = 0 := embLin_zeroIdx n _
  have hwr0 : w (revZeroIdx n) = 0 := embLin_revZeroIdx n _
  have huw : QuadraticMap.polar (qPlus (n + 1)) e₀.1 w = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, rev_zeroIdx, hwr0]
  obtain ⟨h, hh_mem, hh_apply⟩ := exists_mem_eichlerSub e₀ w huw
  refine ⟨h, hh_mem, Subtype.ext ?_⟩; rw [omega_smul_val, hh_apply]
  have hbu : (qPlus (n + 1)).polarBilin e₀.1 e₀'.1 = 1 := by
    rw [val_stdIso, val_stdIso, polar_unitVec_left, rev_zeroIdx, unitVec_same]
  have hbw : (qPlus (n + 1)).polarBilin w e₀'.1 = 0 := by
    rw [val_stdIso, polar_unitVec_right, rev_revZeroIdx, hw0]
  have hqw : qPlus (n + 1) w = z.1 (zeroIdx n) := by
    have hqz := z.2.2; rw [qPlus_succ, hz, mul_one] at hqz
    have hpw : projLin n w = projLin n z.1 := projLin_embLin n _
    rw [qPlus_succ, hw0, zero_mul, zero_add, hpw]
    calc
      qPlus n (projLin n z.1) = z.1 (zeroIdx n) + (z.1 (zeroIdx n) + qPlus n (projLin n z.1)) := by
        rw [← add_assoc, add_self_charTwo (ZMod 2) (z.1 (zeroIdx n)), zero_add]
      _ = z.1 (zeroIdx n) := by rw [hqz, add_zero]
  rw [charTwoEichlerLinearMap_apply, hbu, hbw, hqw, zero_add, mul_one, one_smul]
  calc
    e₀'.1 + z.1 (zeroIdx n) • e₀.1 + w = z.1 (zeroIdx n) • unitVec (2 * (n + 1)) (zeroIdx n) +
        z.1 (revZeroIdx n) • unitVec (2 * (n + 1)) (revZeroIdx n) + w := by
      rw [val_stdIso, val_stdIso, hz, one_smul]; abel
    _ = z.1 := decomp_succ n z.1

private lemma exists_eichler_smul_zero_eq_revZero (k : ℕ) (hk : 1 ≤ k)
    {H : Subgroup ↥(omegaPlus (k + 1))} (hH : ∀ u, eichlerSub (k + 1) u ≤ H) :
    ∃ s ∈ H, s • stdIso (k + 1) (zeroIdx k) = stdIso (k + 1) (revZeroIdx k) := by
  let e₀ := stdIso (k + 1) (zeroIdx k); let e₀' := stdIso (k + 1) (revZeroIdx k)
  let j₀ : Fin (2 * k) := ⟨0, by omega⟩
  let v₀ := embLin k (unitVec (2 * k) j₀ + unitVec (2 * k) j₀.rev)
  have hv₀0 : v₀ (zeroIdx k) = 0 := embLin_zeroIdx k _
  have hv₀r0 : v₀ (revZeroIdx k) = 0 := embLin_revZeroIdx k _
  have hqv₀ : qPlus (k + 1) v₀ = 1 := by
    have hq1 : qPlus k (unitVec (2 * k) j₀) = 0 := splitHyperbolic_single k j₀ 1
    have hq2 : qPlus k (unitVec (2 * k) j₀.rev) = 0 := splitHyperbolic_single k j₀.rev 1
    rw [qPlus_succ, hv₀0, zero_mul, zero_add, projLin_embLin, QuadraticMap.map_add (qPlus k),
      hq1, hq2, add_zero, zero_add, ← QuadraticMap.polarBilin_apply_apply, polar_unitVec_left,
      unitVec_same]
  have hue₀ : QuadraticMap.polar (qPlus (k + 1)) e₀.1 v₀ = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, rev_zeroIdx, hv₀r0]
  have hue₀' : QuadraticMap.polar (qPlus (k + 1)) e₀'.1 v₀ = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, rev_revZeroIdx, hv₀0]
  obtain ⟨ha, hha_sub, hha_apply⟩ := exists_mem_eichlerSub e₀ v₀ hue₀
  obtain ⟨hb, hhb_sub, hhb_apply⟩ := exists_mem_eichlerSub e₀' v₀ hue₀'
  refine ⟨ha * hb * ha, H.mul_mem (H.mul_mem (hH e₀ hha_sub) (hH e₀' hhb_sub)) (hH e₀ hha_sub), ?_⟩
  rw [mul_assoc, omega_mul_smul, omega_mul_smul, eichlerSub_fixes_self e₀ hha_sub]
  have hbe₀'e₀ : (qPlus (k + 1)).polarBilin e₀'.1 e₀.1 = 1 := by
    rw [val_stdIso, val_stdIso, polar_unitVec_left, rev_revZeroIdx, unitVec_same]
  have hbv₀e₀ : (qPlus (k + 1)).polarBilin v₀ e₀.1 = 0 := by
    rw [val_stdIso, polar_unitVec_right, rev_zeroIdx, hv₀r0]
  have hbv₀e₀' : (qPlus (k + 1)).polarBilin v₀ e₀'.1 = 0 := by
    rw [val_stdIso, polar_unitVec_right, rev_revZeroIdx, hv₀0]
  have hbe₀e₀' : (qPlus (k + 1)).polarBilin e₀.1 e₀'.1 = 1 := by
    rw [val_stdIso, val_stdIso, polar_unitVec_left, rev_zeroIdx, unitVec_same]
  have h1 : charTwoEichlerLinearMap (qPlus (k + 1)) e₀'.1 v₀ e₀.1 = e₀.1 + e₀'.1 + v₀ := by
    rw [charTwoEichlerLinearMap_apply, hbv₀e₀, hqv₀, hbe₀'e₀, zero_add, mul_one, one_smul, one_smul]
  have hbu : (qPlus (k + 1)).polarBilin e₀.1 (e₀.1 + e₀'.1 + v₀) = 1 := by
    rw [map_add, map_add, QuadraticMap.polarBilin_apply_apply, polar_self_charTwo (qPlus (k + 1)),
      hbe₀e₀', QuadraticMap.polarBilin_apply_apply, hue₀, zero_add, add_zero]
  have hbv : (qPlus (k + 1)).polarBilin v₀ (e₀.1 + e₀'.1 + v₀) = 0 := by
    rw [map_add, map_add, hbv₀e₀, hbv₀e₀', QuadraticMap.polarBilin_apply_apply,
      polar_self_charTwo (qPlus (k + 1)), add_zero, add_zero]
  refine Subtype.ext ?_
  rw [omega_smul_val, omega_smul_val, hhb_apply, hha_apply, h1, charTwoEichlerLinearMap_apply,
    hbu, hbv, hqv₀, zero_add, mul_one, one_smul, one_smul]
  exact zmod2_vec_cancel e₀.1 e₀'.1 v₀

private lemma projLin_ne_zero_of_ne_zeroIdx {n : ℕ} {z : isoVec (n + 1)}
    (hze : z ≠ stdIso (n + 1) (zeroIdx n)) (hzr : z.1 (revZeroIdx n) = 0) :
    projLin n z.1 ≠ 0 := fun hp0 ↦ by
  have hd := decomp_succ n z.1; rw [hzr, hp0, map_zero, zero_smul, add_zero, add_zero] at hd
  rcases zmod2_cases (z.1 (zeroIdx n)) with h0 | h1
  · rw [h0, zero_smul] at hd; exact z.2.1 hd.symm
  · rw [h1, one_smul] at hd; exact hze (Subtype.ext hd.symm)

private lemma exists_sub_smul_zero_eq (k : ℕ) (hk : 1 ≤ k) {H : Subgroup ↥(omegaPlus (k + 1))}
    (hH : ∀ u, eichlerSub (k + 1) u ≤ H) (z : isoVec (k + 1)) :
    ∃ h ∈ H, h • stdIso (k + 1) (zeroIdx k) = z := by
  let e₀ := stdIso (k + 1) (zeroIdx k); let e₀' := stdIso (k + 1) (revZeroIdx k)
  obtain ⟨s, hs_mem, hs_act⟩ := exists_eichler_smul_zero_eq_revZero k hk hH
  have hrev_case : ∀ y : isoVec (k + 1), y.1 (revZeroIdx k) = 1 → ∃ h ∈ H, h • e₀ = y := by
    intro y hy; obtain ⟨h₂, hh₂, hh₂y⟩ := exists_eichlerSub_smul_revZero_eq y hy
    exact ⟨h₂ * s, H.mul_mem (hH e₀ hh₂) hs_mem, by rw [omega_mul_smul, hs_act, hh₂y]⟩
  by_cases hze : z = e₀
  · exact ⟨1, H.one_mem, by rw [one_smul, hze]⟩
  · rcases zmod2_cases (z.1 (revZeroIdx k)) with hzr0 | hzr1
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (projLin_ne_zero_of_ne_zeroIdx hze hzr0)
      have hj1 : z.1 (embIdx k j) = 1 := (zmod2_cases (z.1 (embIdx k j))).resolve_left hj
      let u := stdIso (k + 1) (embIdx k j.rev)
      have hue : QuadraticMap.polar (qPlus (k + 1)) u.1 e₀'.1 = 0 := by
        rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, embIdx_rev,
          Fin.rev_rev, val_stdIso, unitVec_of_ne (embIdx_ne_revZeroIdx k j).symm]
      obtain ⟨t, ht_sub, ht_apply⟩ := exists_mem_eichlerSub u e₀'.1 hue
      have htz : (t • z).1 (revZeroIdx k) = 1 := by
        have hbz : (qPlus (k + 1)).polarBilin u.1 z.1 = 1 := by
          rw [val_stdIso, polar_unitVec_left, embIdx_rev, Fin.rev_rev, hj1]
        have hur0 : u.1 (revZeroIdx k) = 0 := by
          rw [val_stdIso, unitVec_of_ne (embIdx_ne_revZeroIdx k j.rev)]
        have her0 : e₀'.1 (revZeroIdx k) = 1 := by rw [val_stdIso, unitVec_same]
        rw [omega_smul_val, congrFun (ht_apply z.1) (revZeroIdx k), charTwoEichlerLinearMap_apply]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbz, hzr0, hur0, her0, mul_zero,
          mul_one, add_zero, zero_add]
      obtain ⟨h₃, hh₃, hh₃z⟩ := hrev_case (t • z) htz
      refine ⟨t⁻¹ * h₃, H.mul_mem (H.inv_mem (hH u ht_sub)) hh₃, ?_⟩
      change (t⁻¹ * h₃) • e₀ = z; rw [omega_mul_smul, hh₃z, omega_inv_smul_smul]
    · exact hrev_case z hzr1

private lemma top_le_of_eichlerSub_le :
    ∀ (n : ℕ) {H : Subgroup ↥(omegaPlus n)}, (∀ u, eichlerSub n u ≤ H) → ⊤ ≤ H
  | 0, H, _ => by
    have : Subsingleton ↥(omegaPlus 0) := subsingleton_omegaPlus_zero
    exact fun g _ ↦ Subsingleton.elim g 1 ▸ H.one_mem
  | 1, H, _ => by
    have : Subsingleton ↥(omegaPlus 1) := subsingleton_dicksonKer_splitHyperbolic_zmod_two_one
    exact fun g _ ↦ Subsingleton.elim g 1 ▸ H.one_mem
  | k + 2, H, hH => by
    intro g _
    let e₀ := stdIso (k + 2) (zeroIdx (k + 1)); let e₀' := stdIso (k + 2) (revZeroIdx (k + 1))
    obtain ⟨h₁, hh₁, hh₁g⟩ := exists_sub_smul_zero_eq (k + 1) (by omega) hH (g • e₀)
    let g₁ := h₁⁻¹ * g
    have hg₁e₀ : g₁ • e₀ = e₀ := by
      change (h₁⁻¹ * g) • e₀ = e₀; rw [omega_mul_smul, ← hh₁g, omega_inv_smul_smul]
    have hg₁e₀' : (g₁ • e₀').1 (revZeroIdx (k + 1)) = 1 := by
      have hp : QuadraticMap.polar (qPlus (k + 2)) (g₁ • e₀').1 e₀.1 = 1 := by
        conv_lhs => rw [← hg₁e₀]
        rw [omega_smul_val, omega_smul_val, polar_apply_of_mem_orthogonalGroup g₁.1.2,
          ← QuadraticMap.polarBilin_apply_apply, val_stdIso, val_stdIso, polar_unitVec_right,
          rev_zeroIdx, unitVec_same]
      rwa [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_right, rev_zeroIdx]
        at hp
    obtain ⟨h₂, hh₂, hh₂g₁⟩ := exists_eichlerSub_smul_revZero_eq (g₁ • e₀') hg₁e₀'
    let g₂ := h₂⁻¹ * g₁
    have hg₂e₀ : g₂ • e₀ = e₀ := by
      have hfix : h₂ • e₀ = e₀ := eichlerSub_fixes_self e₀ hh₂
      change (h₂⁻¹ * g₁) • e₀ = e₀
      rw [omega_mul_smul, hg₁e₀]; nth_rw 1 [← hfix]; exact omega_inv_smul_smul h₂ e₀
    have hg₂e₀' : g₂ • e₀' = e₀' := by
      change (h₂⁻¹ * g₁) • e₀' = e₀'; rw [omega_mul_smul, ← hh₂g₁, omega_inv_smul_smul]
    obtain ⟨g', hg'⟩ := exists_liftOmega_of_fixes g₂ hg₂e₀ hg₂e₀'
    have hcomap : (⊤ : Subgroup ↥(omegaPlus (k + 1))) ≤ H.comap (liftOmega (k + 1)) :=
      top_le_of_eichlerSub_le (k + 1) fun u' ↦ by
        rintro _ ⟨v, rfl⟩; rw [Subgroup.mem_comap]
        have hv : QuadraticMap.polar (qPlus (k + 1)) u'.1 (Multiplicative.toAdd v).1 = 0 :=
          LinearMap.mem_ker.mp (Multiplicative.toAdd v).2
        have heq : charTwoEichlerHom (qPlus (k + 1)) (hqPlus (k + 1)) u' v =
            eichlerElem u' (Multiplicative.toAdd v).1 hv := by simp [eichlerElem]
        rw [heq, liftOmega_eichlerElem]
        exact hH (embIso (k + 1) u') (eichlerElem_mem_eichlerSub _ _ _)
    rw [show g = h₁ * (h₂ * g₂) by simp [g₁, g₂]]
    exact H.mul_mem hh₁ (H.mul_mem (hH e₀ hh₂) (hg' ▸ hcomap (Subgroup.mem_top g')))

/-- The commutative Eichler root subgroups generate the entire split hyperbolic Dickson kernel
`Ω⁺(2n, 2)` for every `n : ℕ`. -/
theorem iSup_charTwoEichlerSubgroup_eq_top (n : ℕ) :
    (⨆ u : ↥(nonzeroIsotropicSubMulAction (splitHyperbolic (ZMod 2) n)),
      charTwoEichlerSubgroup (splitHyperbolic (ZMod 2) n)
        (nondegenerate_polarBilin_splitHyperbolic (ZMod 2) n) u) = ⊤ :=
  top_unique (top_le_of_eichlerSub_le n fun u ↦ le_iSup (eichlerSub n) u)

private lemma faithfulSMul_omegaPlus (n : ℕ) : FaithfulSMul ↥(omegaPlus n) (isoVec n) :=
  ⟨fun {g₁ g₂} h ↦ by
    ext x k
    have hx : x = ∑ j : Fin (2 * n), x j • unitVec (2 * n) j := by
      ext i; simp [unitVec, Pi.single_apply]
    have hbasis : ∀ j : Fin (2 * n), g₁.1.1 (unitVec (2 * n) j) = g₂.1.1 (unitVec (2 * n) j) :=
      fun j ↦ congrArg Subtype.val (h (stdIso n j))
    change g₁.1.1 x k = g₂.1.1 x k
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, hbasis]⟩

private lemma nontrivial_omegaPlus {n : ℕ} (hn : 2 ≤ n) : Nontrivial ↥(omegaPlus n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨s, -, hs⟩ := exists_eichler_smul_zero_eq_revZero (k + 1) (by omega) (H := ⊤)
    (fun _ ↦ le_top)
  refine ⟨⟨s, 1, fun h ↦ zeroIdx_ne_revZeroIdx (k + 1) ?_⟩⟩
  rw [h, one_smul] at hs
  have hv := congrFun (congrArg Subtype.val hs) (zeroIdx (k + 1))
  rw [val_stdIso, val_stdIso, unitVec_same] at hv
  by_contra hne; rw [unitVec_of_ne (Ne.symm hne)] at hv; exact (by decide : (1 : ZMod 2) ≠ 0) hv

private lemma exists_stab_smul_embIso_eq (k : ℕ) (y : isoVec (k + 3))
    (hy_ne : y ≠ stdIso (k + 3) (zeroIdx (k + 2))) (hyr : y.1 (revZeroIdx (k + 2)) = 0) :
    ∃ g : ↥(omegaPlus (k + 3)),
      g • stdIso (k + 3) (zeroIdx (k + 2)) = stdIso (k + 3) (zeroIdx (k + 2)) ∧
      g • embIso (k + 2) (stdIso (k + 2) (zeroIdx (k + 1))) = y := by
  let m := k + 2; let e₀ := stdIso (m + 1) (zeroIdx m)
  let u₁ := embIso m (stdIso m (zeroIdx (k + 1)))
  let u₁' := embIso m (stdIso m (revZeroIdx (k + 1)))
  have hproj_q : qPlus m (projLin m y.1) = 0 := by
    have hqy := y.2.2; rwa [qPlus_succ, hyr, mul_zero, zero_add] at hqy
  let y' : isoVec m := ⟨projLin m y.1, projLin_ne_zero_of_ne_zeroIdx hy_ne hyr, hproj_q⟩
  obtain ⟨g₀, -, hg₀⟩ := exists_sub_smul_zero_eq (k + 1) (by omega) (H := ⊤) (fun _ ↦ le_top) y'
  let v := y.1 (zeroIdx m) • u₁'.1
  have huv : QuadraticMap.polar (qPlus (m + 1)) e₀.1 v = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, rev_zeroIdx]
    simp [v, u₁', embIso, embLin_revZeroIdx]
  obtain ⟨t, ht_sub, ht_apply⟩ := exists_mem_eichlerSub e₀ v huv
  refine ⟨liftOmega m g₀ * t, ?_, Subtype.ext ?_⟩
  · rw [omega_mul_smul, eichlerSub_fixes_self e₀ ht_sub, liftOmega_smul_zeroIdx]
  · rw [omega_mul_smul, omega_smul_val, omega_smul_val, ht_apply]
    have hbu : (qPlus (m + 1)).polarBilin e₀.1 u₁.1 = 0 := by
      rw [val_stdIso, polar_unitVec_left, rev_zeroIdx]; exact embLin_revZeroIdx m _
    have hbv : (qPlus (m + 1)).polarBilin v u₁.1 = y.1 (zeroIdx m) := by
      change QuadraticMap.polar (qPlus (m + 1)) (y.1 (zeroIdx m) • u₁'.1) u₁.1 = _
      rw [QuadraticMap.polar_smul_left, smul_eq_mul,
        show u₁'.1 = unitVec (2 * (m + 1)) (embIdx m (revZeroIdx (k + 1))) from embLin_unitVec _ _,
        show u₁.1 = unitVec (2 * (m + 1)) (embIdx m (zeroIdx (k + 1))) from embLin_unitVec _ _,
        ← QuadraticMap.polarBilin_apply_apply, polar_unitVec_left, embIdx_rev, rev_revZeroIdx,
        unitVec_same, mul_one]
    have htu : charTwoEichlerLinearMap (qPlus (m + 1)) e₀.1 v u₁.1 =
        y.1 (zeroIdx m) • e₀.1 + u₁.1 := by
      rw [charTwoEichlerLinearMap_apply, hbu, hbv, mul_zero, add_zero, zero_smul, add_zero]
      exact add_comm (u₁.1 : Fin (2 * (m + 1)) → ZMod 2) _
    have h0 : (liftOmega m g₀).1.1 e₀.1 = e₀.1 := congrArg Subtype.val (liftOmega_smul_zeroIdx m g₀)
    rw [htu, map_add, map_smul, h0,
      show (liftOmega m g₀).1.1 u₁.1 = embLin m (projLin m y.1) by
        have h1 := congrArg Subtype.val (liftOmega_smul_embIso m g₀ (stdIso m (zeroIdx (k + 1))))
        rw [hg₀] at h1; exact h1]
    have hd := decomp_succ m y.1; rwa [hyr, zero_smul, add_zero] at hd

/-- For `3 ≤ n`, `Ω⁺(2n, 2)` acts primitively on the nonzero isotropic vectors of
`splitHyperbolic (ZMod 2) n`. -/
theorem isPreprimitive_dicksonKer_splitHyperbolic_zmod_two {n : ℕ} (hn : 3 ≤ n) :
    MulAction.IsPreprimitive
      ↥(dicksonKer (splitHyperbolic (ZMod 2) n)
        (nondegenerate_polarBilin_splitHyperbolic (ZMod 2) n))
      ↥(nonzeroIsotropicSubMulAction (splitHyperbolic (ZMod 2) n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩; let m := k + 2
  have htrans : MulAction.IsPretransitive ↥(omegaPlus (m + 1)) (isoVec (m + 1)) :=
    ⟨fun x y ↦ by
      obtain ⟨gx, -, rfl⟩ := exists_sub_smul_zero_eq m (by omega) (H := ⊤) (fun _ ↦ le_top) x
      obtain ⟨gy, -, rfl⟩ := exists_sub_smul_zero_eq m (by omega) (H := ⊤) (fun _ ↦ le_top) y
      exact ⟨gy * gx⁻¹, by rw [omega_mul_smul, omega_inv_smul_smul]⟩⟩
  let e₀ := stdIso (m + 1) (zeroIdx m); let e₀' := stdIso (m + 1) (revZeroIdx m)
  let u₁ := embIso m (stdIso m (zeroIdx (k + 1)))
  let u₁' := embIso m (stdIso m (revZeroIdx (k + 1)))
  refine MulAction.IsPreprimitive.of_isTrivialBlock_base e₀ fun {B} he₀ hB ↦
    or_iff_not_imp_left.mpr fun hnsub ↦ ?_
  have hclosed : ∀ {g : ↥(omegaPlus (m + 1))} {x y : isoVec (m + 1)},
      x ∈ B → g • x ∈ B → y ∈ B → g • y ∈ B := fun hx hgx hy ↦
    (MulAction.isBlock_iff_smul_eq_of_mem.mp hB hx hgx) ▸ Set.smul_mem_smul_set hy
  have hstab : ∀ {g : ↥(omegaPlus (m + 1))} {y : isoVec (m + 1)},
      g • e₀ = e₀ → y ∈ B → g • y ∈ B := fun hfix hy ↦ hclosed he₀ (hfix.symm ▸ he₀) hy
  have horbC : ∀ {z₀ : isoVec (m + 1)}, z₀ ∈ B → z₀.1 (revZeroIdx m) = 1 →
      ∀ z : isoVec (m + 1), z.1 (revZeroIdx m) = 1 → z ∈ B := by
    intro z₀ hz₀B hz₀1 z hz1
    obtain ⟨h₀, hh₀, hh₀z⟩ := exists_eichlerSub_smul_revZero_eq z₀ hz₀1
    obtain ⟨h, hh, hhz⟩ := exists_eichlerSub_smul_revZero_eq z hz1
    have hfix₀ : h₀⁻¹ • e₀ = e₀ := by
      nth_rw 1 [← eichlerSub_fixes_self e₀ hh₀]; exact omega_inv_smul_smul h₀ e₀
    have he₀'B : e₀' ∈ B := by have := hstab hfix₀ hz₀B; rwa [← hh₀z, omega_inv_smul_smul] at this
    exact hhz ▸ hstab (eichlerSub_fixes_self e₀ hh) he₀'B
  have horbA : ∀ {y₀ : isoVec (m + 1)}, y₀ ∈ B → y₀ ≠ e₀ → y₀.1 (revZeroIdx m) = 0 →
      ∀ y : isoVec (m + 1), y ≠ e₀ → y.1 (revZeroIdx m) = 0 → y ∈ B := by
    intro y₀ hy₀B hy₀_ne hy₀0 y hy_ne hy0
    obtain ⟨g₀, hg₀_fix, hg₀_y⟩ := exists_stab_smul_embIso_eq k y₀ hy₀_ne hy₀0
    obtain ⟨g, hg_fix, hg_y⟩ := exists_stab_smul_embIso_eq k y hy_ne hy0
    change g₀ • e₀ = e₀ at hg₀_fix
    have hfix₀ : g₀⁻¹ • e₀ = e₀ := by nth_rw 1 [← hg₀_fix]; exact omega_inv_smul_smul g₀ e₀
    have hu₁B : u₁ ∈ B := by have := hstab hfix₀ hy₀B; rwa [← hg₀_y, omega_inv_smul_smul] at this
    exact hg_y ▸ hstab hg_fix hu₁B
  have hCA : (∀ z : isoVec (m + 1), z.1 (revZeroIdx m) = 1 → z ∈ B) →
      ∀ y : isoVec (m + 1), y ≠ e₀ → y.1 (revZeroIdx m) = 0 → y ∈ B := by
    intro hC
    have hp : QuadraticMap.polar (qPlus (m + 1)) e₀'.1 u₁.1 = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, rev_revZeroIdx]
      exact embLin_zeroIdx m _
    obtain ⟨g₁, hg₁_sub, hg₁_app⟩ := exists_mem_eichlerSub e₀' u₁.1 hp
    have he₀'B : e₀' ∈ B := hC e₀' (by rw [val_stdIso, unitVec_same])
    have hg₁e₀B : g₁ • e₀ ∈ B :=
      hclosed he₀'B ((eichlerSub_fixes_self e₀' hg₁_sub).symm ▸ he₀'B) he₀
    have hg₁_val : (g₁ • e₀).1 = e₀.1 + u₁.1 := by
      rw [omega_smul_val, hg₁_app, charTwoEichlerLinearMap_apply]
      have hb1 : (qPlus (m + 1)).polarBilin e₀'.1 e₀.1 = 1 := by
        rw [val_stdIso, val_stdIso, polar_unitVec_left, rev_revZeroIdx, unitVec_same]
      have hb2 : (qPlus (m + 1)).polarBilin u₁.1 e₀.1 = 0 := by
        rw [val_stdIso, polar_unitVec_right, rev_zeroIdx]; exact embLin_revZeroIdx m _
      rw [hb1, hb2, u₁.2.2, zero_mul, add_zero, zero_smul, one_smul, add_zero]
    have hne : g₁ • e₀ ≠ e₀ := fun h ↦ by
      have hv := congrFun (hg₁_val.symm.trans (congrArg Subtype.val h))
        (embIdx m (zeroIdx (k + 1)))
      have hu1 : u₁.1 (embIdx m (zeroIdx (k + 1))) = 1 := by
        change embLin m (unitVec (2 * m) (zeroIdx (k + 1))) _ = 1; rw [embLin_unitVec, unitVec_same]
      rw [Pi.add_apply, show e₀.1 (embIdx m (zeroIdx (k + 1))) = 0 from
        unitVec_of_ne (embIdx_ne_zeroIdx m _).symm, hu1, zero_add] at hv
      exact (by decide : (1 : ZMod 2) ≠ 0) hv
    have hr0 : (g₁ • e₀).1 (revZeroIdx m) = 0 := by
      have hu1r : u₁.1 (revZeroIdx m) = 0 := embLin_revZeroIdx m _
      rw [hg₁_val, Pi.add_apply, val_stdIso, unitVec_of_ne (zeroIdx_ne_revZeroIdx m), hu1r,
        add_zero]
    exact horbA hg₁e₀B hne hr0
  have hAC : (∀ y : isoVec (m + 1), y ≠ e₀ → y.1 (revZeroIdx m) = 0 → y ∈ B) →
      ∀ z : isoVec (m + 1), z.1 (revZeroIdx m) = 1 → z ∈ B := by
    intro hA
    have hu₁B : u₁ ∈ B := hA u₁ (fun h ↦ by
      have hv : embLin m (stdIso m (zeroIdx (k + 1))).1 (zeroIdx m) = e₀.1 (zeroIdx m) :=
        congrFun (congrArg Subtype.val h) (zeroIdx m)
      rw [embLin_zeroIdx, val_stdIso, unitVec_same] at hv
      exact (by decide : (0 : ZMod 2) ≠ 1) hv) (embLin_revZeroIdx m _)
    have hu₁'B : u₁' ∈ B := hA u₁' (fun h ↦ by
      have hv : embLin m (stdIso m (revZeroIdx (k + 1))).1 (zeroIdx m) = e₀.1 (zeroIdx m) :=
        congrFun (congrArg Subtype.val h) (zeroIdx m)
      rw [embLin_zeroIdx, val_stdIso, unitVec_same] at hv
      exact (by decide : (0 : ZMod 2) ≠ 1) hv) (embLin_revZeroIdx m _)
    have hp : QuadraticMap.polar (qPlus (m + 1)) u₁'.1 e₀'.1 = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_right, rev_revZeroIdx]
      exact embLin_zeroIdx m _
    obtain ⟨g₂, hg₂_sub, hg₂_app⟩ := exists_mem_eichlerSub u₁' e₀'.1 hp
    have hg₂u₁B : g₂ • u₁ ∈ B :=
      hclosed hu₁'B ((eichlerSub_fixes_self u₁' hg₂_sub).symm ▸ hu₁'B) hu₁B
    have hr1 : (g₂ • u₁).1 (revZeroIdx m) = 1 := by
      have hb1 : (qPlus (m + 1)).polarBilin u₁'.1 u₁.1 = 1 := by
        rw [show u₁'.1 = unitVec (2 * (m + 1)) (embIdx m (revZeroIdx (k + 1))) from
            embLin_unitVec _ _,
          show u₁.1 = unitVec (2 * (m + 1)) (embIdx m (zeroIdx (k + 1))) from embLin_unitVec _ _,
          polar_unitVec_left, embIdx_rev, rev_revZeroIdx, unitVec_same]
      have hur0 : u₁.1 (revZeroIdx m) = 0 := embLin_revZeroIdx m _
      have hu'r0 : u₁'.1 (revZeroIdx m) = 0 := embLin_revZeroIdx m _
      have her0 : e₀'.1 (revZeroIdx m) = 1 := by rw [val_stdIso, unitVec_same]
      rw [omega_smul_val, congrFun (hg₂_app u₁.1) (revZeroIdx m), charTwoEichlerLinearMap_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb1, hur0, hu'r0, her0, mul_zero,
        mul_one, add_zero, zero_add]
    exact horbC hg₂u₁B hr1
  have hex : ∃ b₀ ∈ B, b₀ ≠ e₀ := by
    by_contra! hall; exact hnsub fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm
  obtain ⟨b₀, hb₀B, hb₀_ne⟩ := hex
  have hallBC : (∀ y : isoVec (m + 1), y ≠ e₀ → y.1 (revZeroIdx m) = 0 → y ∈ B) ∧
      (∀ z : isoVec (m + 1), z.1 (revZeroIdx m) = 1 → z ∈ B) := by
    rcases zmod2_cases (b₀.1 (revZeroIdx m)) with h0 | h1
    · have hA := horbA hb₀B hb₀_ne h0; exact ⟨hA, hAC hA⟩
    · have hC := horbC hb₀B h1; exact ⟨hCA hC, hC⟩
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hxe : x = e₀
  · exact hxe ▸ he₀
  · rcases zmod2_cases (x.1 (revZeroIdx m)) with h0 | h1
    · exact hallBC.1 x hxe h0
    · exact hallBC.2 x h1

private lemma mem_commutator_of_mul_mul_eq {G : Type*} [Group G] {t g h : G}
    (heq : t * h * g = g * h) : t ∈ commutator G := by
  have ht : t = (g * h * g⁻¹) * h⁻¹ := by rw [← heq]; group
  rw [ht, commutator_def, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)

private lemma exists_index_ne_and_ne_rev (k : ℕ) (j : Fin (2 * (k + 2))) :
    ∃ ℓ : Fin (2 * (k + 2)), ℓ ≠ j ∧ ℓ ≠ j.rev := by
  let i₀ : Fin (2 * (k + 2)) := ⟨0, by omega⟩; let i₁ : Fin (2 * (k + 2)) := ⟨1, by omega⟩
  let i₂ : Fin (2 * (k + 2)) := ⟨2, by omega⟩
  by_cases h0 : i₀ ≠ j ∧ i₀ ≠ j.rev
  · exact ⟨i₀, h0⟩
  · by_cases h1 : i₁ ≠ j ∧ i₁ ≠ j.rev
    · exact ⟨i₁, h1⟩
    · refine ⟨i₂, ?_, ?_⟩
      · intro h2j; simp only [not_and_or, not_ne_iff, Fin.ext_iff, i₀, i₁, i₂] at h0 h1 h2j; omega
      · intro h2jr
        simp only [not_and_or, not_ne_iff, Fin.ext_iff, i₀, i₁, i₂] at h0 h1 h2jr; omega

private lemma exists_eichler_fixes_zero_shifts (k : ℕ) (j ℓ : Fin (2 * (k + 2)))
    (hℓj : ℓ ≠ j) (hℓjr : ℓ ≠ j.rev) :
    ∃ g : ↥(omegaPlus (k + 3)),
      g.1.1 (stdIso (k + 3) (zeroIdx (k + 2))).1 = (stdIso (k + 3) (zeroIdx (k + 2))).1 ∧
      g.1.1 (unitVec (2 * (k + 3)) (embIdx (k + 2) ℓ.rev)) =
        (stdIso (k + 3) (embIdx (k + 2) j)).1 +
          unitVec (2 * (k + 3)) (embIdx (k + 2) ℓ.rev) := by
  have hne_ljr : embIdx (k + 2) ℓ ≠ embIdx (k + 2) j.rev := fun h ↦
    hℓjr (Fin.ext (by have hv := congrArg Fin.val h; rw [val_embIdx, val_embIdx] at hv; omega))
  have hne_lrjr : embIdx (k + 2) ℓ.rev ≠ embIdx (k + 2) j.rev := fun h ↦
    hℓj (Fin.ext (by
      have h1 := congrArg Fin.rev h; rw [embIdx_rev, embIdx_rev, Fin.rev_rev, Fin.rev_rev] at h1
      have hv := congrArg Fin.val h1; rw [val_embIdx, val_embIdx] at hv; omega))
  let e₀ := stdIso (k + 3) (zeroIdx (k + 2)); let u_j := stdIso (k + 3) (embIdx (k + 2) j)
  let w_ℓ := unitVec (2 * (k + 3)) (embIdx (k + 2) ℓ)
  let w_ℓ' := unitVec (2 * (k + 3)) (embIdx (k + 2) ℓ.rev)
  have hg_pol : QuadraticMap.polar (qPlus (k + 3)) u_j.1 w_ℓ = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, embIdx_rev]
    exact unitVec_of_ne hne_ljr
  obtain ⟨g, -, hg_app⟩ := exists_mem_eichlerSub u_j w_ℓ hg_pol
  refine ⟨g, ?_, ?_⟩
  · rw [hg_app, charTwoEichlerLinearMap_apply]
    have hb1 : (qPlus (k + 3)).polarBilin u_j.1 e₀.1 = 0 := by
      rw [val_stdIso, val_stdIso, polar_unitVec_right, rev_zeroIdx,
        unitVec_of_ne (embIdx_ne_revZeroIdx (k + 2) j)]
    have hb2 : (qPlus (k + 3)).polarBilin w_ℓ e₀.1 = 0 := by
      rw [val_stdIso, polar_unitVec_right, rev_zeroIdx]
      exact unitVec_of_ne (embIdx_ne_revZeroIdx (k + 2) ℓ)
    rw [hb1, hb2, mul_zero, add_zero, zero_smul, zero_smul, add_zero, add_zero]
  · rw [hg_app, charTwoEichlerLinearMap_apply]
    have hb1 : (qPlus (k + 3)).polarBilin u_j.1 w_ℓ' = 0 := by
      rw [val_stdIso, polar_unitVec_left, embIdx_rev]; exact unitVec_of_ne hne_lrjr
    have hb2 : (qPlus (k + 3)).polarBilin w_ℓ w_ℓ' = 1 := by
      change (qPlus (k + 3)).polarBilin (unitVec (2 * (k + 3)) (embIdx (k + 2) ℓ)) w_ℓ' = 1
      rw [polar_unitVec_left, embIdx_rev]; exact unitVec_same _ _
    rw [hb1, hb2, mul_zero, add_zero, one_smul, zero_smul, add_zero,
      add_comm w_ℓ' (u_j.1 : Fin (2 * (k + 3)) → ZMod 2)]

private lemma eichlerElem_embIdx_mem_commutator (k : ℕ) (j : Fin (2 * (k + 2)))
    (hmem : unitVec (2 * (k + 3)) (embIdx (k + 2) j) ∈
      LinearMap.ker ((qPlus (k + 3)).polarBilin (stdIso (k + 3) (zeroIdx (k + 2))).1)) :
    charTwoEichlerHom (qPlus (k + 3)) (hqPlus (k + 3)) (stdIso (k + 3) (zeroIdx (k + 2)))
      (Multiplicative.ofAdd ⟨unitVec (2 * (k + 3)) (embIdx (k + 2) j), hmem⟩) ∈
      commutator ↥(omegaPlus (k + 3)) := by
  let e₀ := stdIso (k + 3) (zeroIdx (k + 2)); let u_j := stdIso (k + 3) (embIdx (k + 2) j)
  have ht_pol : QuadraticMap.polar (qPlus (k + 3)) e₀.1 u_j.1 = 0 := LinearMap.mem_ker.mp hmem
  obtain ⟨t, ht_eq, ht_app⟩ : ∃ t : ↥(omegaPlus (k + 3)),
      t = charTwoEichlerHom (qPlus (k + 3)) (hqPlus (k + 3)) (stdIso (k + 3) (zeroIdx (k + 2)))
        (Multiplicative.ofAdd ⟨unitVec (2 * (k + 3)) (embIdx (k + 2) j), hmem⟩) ∧
      ∀ x, t.1.1 x = charTwoEichlerLinearMap (qPlus (k + 3)) e₀.1 u_j.1 x := ⟨_, rfl, fun _ ↦ rfl⟩
  rw [← ht_eq]
  obtain ⟨ℓ, hℓj, hℓjr⟩ := exists_index_ne_and_ne_rev k j
  obtain ⟨g, hge₀, hgw⟩ := exists_eichler_fixes_zero_shifts k j ℓ hℓj hℓjr
  let w_ℓ' := unitVec (2 * (k + 3)) (embIdx (k + 2) ℓ.rev)
  have hh_pol : QuadraticMap.polar (qPlus (k + 3)) e₀.1 w_ℓ' = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, val_stdIso, polar_unitVec_left, rev_zeroIdx]
    exact unitVec_of_ne (embIdx_ne_revZeroIdx (k + 2) ℓ.rev)
  obtain ⟨h, -, hh_app⟩ := exists_mem_eichlerSub e₀ w_ℓ' hh_pol
  refine mem_commutator_of_mul_mul_eq (g := g) (h := h)
    (Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_)))
  change (t * h * g).1.1 x = (g * h).1.1 x
  rw [omega_mul_apply, omega_mul_apply, omega_mul_apply, ht_app, hh_app, hh_app,
    charTwoEichlerLinearMap_comp ht_pol hh_pol]
  have hqw' : qPlus (k + 3) w_ℓ' = 0 := splitHyperbolic_single (k + 3) (embIdx (k + 2) ℓ.rev) 1
  have hquw : qPlus (k + 3) (u_j.1 + w_ℓ') = 0 := by
    rw [← hgw]; exact (map_app_of_mem_orthogonalGroup g.1.2 w_ℓ').trans hqw'
  have hbe0 : (qPlus (k + 3)).polarBilin e₀.1 (g.1.1 x) = (qPlus (k + 3)).polarBilin e₀.1 x := by
    change QuadraticMap.polar (qPlus (k + 3)) e₀.1 (g.1.1 x) = _; conv_lhs => rw [← hge₀]
    exact polar_apply_of_mem_orthogonalGroup g.1.2 _ _
  have hbuw : (qPlus (k + 3)).polarBilin (u_j.1 + w_ℓ') (g.1.1 x) =
      (qPlus (k + 3)).polarBilin w_ℓ' x := by
    change QuadraticMap.polar (qPlus (k + 3)) (u_j.1 + w_ℓ') (g.1.1 x) = _
    rw [← hgw]; exact polar_apply_of_mem_orthogonalGroup g.1.2 _ _
  rw [charTwoEichlerLinearMap_apply, charTwoEichlerLinearMap_apply, hquw, hqw', zero_mul,
    zero_mul, add_zero, add_zero, hbe0, hbuw, map_add, map_add, map_smul, map_smul, hge₀, hgw]

/-- For `3 ≤ n`, `Ω⁺(2n, 2)` is a perfect group (`commutator ↥(dicksonKer ...) = ⊤`). -/
theorem commutator_dicksonKer_splitHyperbolic_zmod_two {n : ℕ} (hn : 3 ≤ n) :
    commutator ↥(dicksonKer (splitHyperbolic (ZMod 2) n)
      (nondegenerate_polarBilin_splitHyperbolic (ZMod 2) n)) = ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let m := k + 2; let e₀ := stdIso (m + 1) (zeroIdx m)
  let φ := charTwoEichlerHom (qPlus (m + 1)) (hqPlus (m + 1)) e₀
  have he₀_le : eichlerSub (m + 1) e₀ ≤ commutator ↥(omegaPlus (m + 1)) := by
    rintro _ ⟨v_mul, rfl⟩; set v := Multiplicative.toAdd v_mul
    let v_vec : Fin (2 * (m + 1)) → ZMod 2 := v.1
    have hvr0 : v_vec (revZeroIdx m) = 0 := by
      have hv : (qPlus (m + 1)).polarBilin e₀.1 v_vec = 0 := LinearMap.mem_ker.mp v.2
      rwa [val_stdIso, polar_unitVec_left, rev_zeroIdx] at hv
    let C : Subgroup ↥(omegaPlus (m + 1)) := commutator ↥(omegaPlus (m + 1))
    let S : Submodule (ZMod 2) ↥(LinearMap.ker ((qPlus (m + 1)).polarBilin e₀.1)) :=
      { carrier := {w | φ (Multiplicative.ofAdd w) ∈ C}
        zero_mem' := by
          change φ (Multiplicative.ofAdd 0) ∈ C; rw [ofAdd_zero, map_one]; exact C.one_mem
        add_mem' := fun {a b} ha hb ↦ by
          change φ (Multiplicative.ofAdd (a + b)) ∈ C
          rw [ofAdd_add, map_mul]; exact C.mul_mem ha hb
        smul_mem' := fun c {a} ha ↦ by
          rcases zmod2_cases c with rfl | rfl
          · rw [zero_smul]
            change φ (Multiplicative.ofAdd 0) ∈ C; rw [ofAdd_zero, map_one]; exact C.one_mem
          · rwa [one_smul] }
    change v ∈ S
    let w0 : ↥(LinearMap.ker ((qPlus (m + 1)).polarBilin e₀.1)) :=
      ⟨e₀.1, LinearMap.mem_ker.mpr (polar_self_charTwo (qPlus (m + 1)) e₀.1)⟩
    have hw0 : w0 ∈ S := by
      have h1 : φ (Multiplicative.ofAdd w0) = 1 :=
        Subtype.ext (charTwoEichlerOrthogonal_self e₀.2.2 (polar_self_charTwo _ _))
      change φ (Multiplicative.ofAdd w0) ∈ C; rw [h1]; exact C.one_mem
    let wj : Fin (2 * m) → ↥(LinearMap.ker ((qPlus (m + 1)).polarBilin e₀.1)) := fun j ↦
      ⟨unitVec (2 * (m + 1)) (embIdx m j), by
        rw [LinearMap.mem_ker, val_stdIso, polar_unitVec_left, rev_zeroIdx,
          unitVec_of_ne (embIdx_ne_revZeroIdx m j)]⟩
    have hv_eq : v = v.1 (zeroIdx m) • w0 + ∑ j : Fin (2 * m), v.1 (embIdx m j) • wj j := by
      ext r; have hd := decomp_succ m v_vec; rw [hvr0, zero_smul, add_zero] at hd
      have hp : projLin m v_vec = ∑ j : Fin (2 * m), v_vec (embIdx m j) • unitVec (2 * m) j := by
        ext j; simp [projLin, unitVec, Pi.single_apply]
      rw [hp, map_sum, show (∑ j : Fin (2 * m), embLin m (v_vec (embIdx m j) • unitVec (2 * m) j)) =
        ∑ j : Fin (2 * m), v_vec (embIdx m j) • unitVec (2 * (m + 1)) (embIdx m j) from
        Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, embLin_unitVec]] at hd
      have he0_val : e₀.1 = unitVec (2 * (m + 1)) (zeroIdx m) := rfl
      simpa [v_vec, w0, wj, he0_val] using congrFun hd.symm r
    rw [hv_eq]
    exact S.add_mem (S.smul_mem _ hw0)
      (S.sum_mem fun j _ ↦ S.smul_mem _ (eichlerElem_embIdx_mem_commutator k j (wj j).2))
  have hnorm : (commutator ↥(omegaPlus (m + 1))).Normal := by rw [commutator_def]; infer_instance
  refine top_unique (top_le_of_eichlerSub_le (m + 1) fun u ↦ ?_)
  obtain ⟨g, -, rfl⟩ := exists_sub_smul_zero_eq m (by omega) (H := ⊤) (fun _ ↦ le_top) u
  rw [eichlerSub, charTwoEichlerSubgroup_smul, Subgroup.pointwise_smul_def]
  rintro _ ⟨t, ht, rfl⟩; exact hnorm.conj_mem t (he₀_le ht) g

/-- For `3 ≤ n`, the characteristic-two split hyperbolic Dickson kernel `Ω⁺(2n, 2)` is a simple
group. -/
theorem isSimpleGroup_dicksonKer_splitHyperbolic_zmod_two {n : ℕ} (hn : 3 ≤ n) :
    IsSimpleGroup ↥(dicksonKer (splitHyperbolic (ZMod 2) n)
      (nondegenerate_polarBilin_splitHyperbolic (ZMod 2) n)) := by
  have : Nontrivial ↥(omegaPlus n) := nontrivial_omegaPlus (by omega)
  have : MulAction.IsPreprimitive ↥(omegaPlus n) (isoVec n) :=
    isPreprimitive_dicksonKer_splitHyperbolic_zmod_two hn
  let iwa : MulAction.IwasawaStructure ↥(omegaPlus n) (isoVec n) :=
    { T := eichlerSub n, is_comm := instIsMulCommutativeCharTwoEichlerSubgroup _ _,
      is_conj := charTwoEichlerSubgroup_smul _ _,
      is_generator := iSup_charTwoEichlerSubgroup_eq_top n }
  exact iwa.isSimpleGroup (commutator_dicksonKer_splitHyperbolic_zmod_two hn)
    (faithfulSMul_omegaPlus n)

private def rulingIdx (x : Fin 4 → ZMod 2) : Fin 3 :=
  if x 2 = 0 ∧ x 3 = 0 then 0 else if x 0 = 0 ∧ x 1 = 0 then 1 else 2

private def q2Fast (x : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x 3 + x 1 * x 2

private def b2Fast (x y : Fin 4 → ZMod 2) : ZMod 2 :=
  (x 0 * y 3 + x 3 * y 0) + (x 1 * y 2 + x 2 * y 1)

private def e2Fast (u v x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  x + (b2Fast v x + q2Fast v * b2Fast u x) • u + b2Fast u x • v

private lemma qPlus_two_eq_q2Fast (x : Fin 4 → ZMod 2) : qPlus 2 x = q2Fast x := by
  rw [qPlus, splitHyperbolic_apply, Fin.sum_univ_two,
    show splitLeftIndex 2 0 = 0 from Fin.ext (by simp),
    show splitRightIndex 2 0 = 3 from Fin.ext (by simp),
    show splitLeftIndex 2 1 = 1 from Fin.ext (by simp),
    show splitRightIndex 2 1 = 2 from Fin.ext (by simp), q2Fast]

private lemma polar_two_eq_b2Fast (x y : Fin 4 → ZMod 2) :
    (qPlus 2).polarBilin x y = b2Fast x y := by
  rw [QuadraticMap.polarBilin_apply_apply, qPlus, polar_splitHyperbolic, Fin.sum_univ_two,
    show splitLeftIndex 2 0 = 0 from Fin.ext (by simp),
    show splitRightIndex 2 0 = 3 from Fin.ext (by simp),
    show splitLeftIndex 2 1 = 1 from Fin.ext (by simp),
    show splitRightIndex 2 1 = 2 from Fin.ext (by simp), b2Fast]

/-- At `n = 2`, the split hyperbolic Dickson kernel `Ω⁺(4, 2)` is not a simple group. -/
theorem not_isSimpleGroup_dicksonKer_splitHyperbolic_zmod_two_two :
    ¬ IsSimpleGroup ↥(dicksonKer (splitHyperbolic (ZMod 2) 2)
      (nondegenerate_polarBilin_splitHyperbolic (ZMod 2) 2)) := by
  have he2_eq : ∀ u v x : Fin 4 → ZMod 2,
      charTwoEichlerLinearMap (qPlus 2) u v x = e2Fast u v x := fun u v x ↦ by
    rw [charTwoEichlerLinearMap_apply, polar_two_eq_b2Fast, polar_two_eq_b2Fast,
      qPlus_two_eq_q2Fast, e2Fast]
  have he2_perm : ∀ u v : Fin 4 → ZMod 2, u ≠ 0 → q2Fast u = 0 → b2Fast u v = 0 →
      ∃ σ : Equiv.Perm (Fin 3), ∀ x : Fin 4 → ZMod 2, x ≠ 0 → q2Fast x = 0 →
        rulingIdx (e2Fast u v x) = σ (rulingIdx x) := by decide
  let Hperm : Subgroup ↥(omegaPlus 2) :=
    { carrier := {g | ∃ σ : Equiv.Perm (Fin 3), ∀ x : isoVec 2,
        rulingIdx (g • x).1 = σ (rulingIdx x.1)}
      one_mem' := ⟨1, fun x ↦ by rw [one_smul]; rfl⟩
      mul_mem' := fun {f g} ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦
        ⟨σ * τ, fun x ↦ by rw [omega_mul_smul, hσ (g • x), hτ x]; rfl⟩
      inv_mem' := fun {g} ⟨σ, hσ⟩ ↦ ⟨σ.symm, fun y ↦ by
        have h := hσ (g⁻¹ • y); rw [smul_inv_smul] at h; exact (σ.symm_apply_eq.mpr h).symm⟩ }
  have hHperm_top : (⊤ : Subgroup ↥(omegaPlus 2)) ≤ Hperm := top_le_of_eichlerSub_le 2 fun u ↦ by
    rintro _ ⟨v_mul, rfl⟩; set v := (Multiplicative.toAdd v_mul).1
    obtain ⟨σ, hσ⟩ := he2_perm u.1 v u.2.1 ((qPlus_two_eq_q2Fast u.1).symm.trans u.2.2)
      ((polar_two_eq_b2Fast u.1 v).symm.trans (LinearMap.mem_ker.mp (Multiplicative.toAdd v_mul).2))
    refine ⟨σ, fun x ↦ ?_⟩
    change rulingIdx (charTwoEichlerLinearMap (qPlus 2) u.1 v x.1) = σ (rulingIdx x.1)
    rw [he2_eq]; exact hσ x.1 x.2.1 ((qPlus_two_eq_q2Fast x.1).symm.trans x.2.2)
  let N : Subgroup ↥(omegaPlus 2) :=
    { carrier := {g | ∀ x : isoVec 2, rulingIdx (g • x).1 = rulingIdx x.1}
      one_mem' := fun x ↦ by rw [one_smul]
      mul_mem' := fun {f g} hf hg x ↦ by rw [omega_mul_smul, hf (g • x), hg x]
      inv_mem' := fun {g} hg y ↦ by have h := hg (g⁻¹ • y); rwa [smul_inv_smul, eq_comm] at h }
  have hN_norm : N.Normal := ⟨fun n hn g x ↦ by
    obtain ⟨σ, hσ⟩ := hHperm_top (Subgroup.mem_top g)
    rw [omega_mul_smul, omega_mul_smul, hσ, hn, ← hσ, smul_inv_smul]⟩
  let u₀ : isoVec 2 := stdIso 2 0
  have hp₁ : QuadraticMap.polar (qPlus 2) u₀.1 ![0, 1, 0, 0] = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, polar_two_eq_b2Fast]; decide
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ by
    have hg₁ : eichlerElem u₀ ![0, 1, 0, 0] hp₁ ∈ N := htop ▸ Subgroup.mem_top _
    have hmem := hg₁ (stdIso 2 2)
    change rulingIdx (charTwoEichlerLinearMap (qPlus 2) u₀.1 ![0, 1, 0, 0] (stdIso 2 2).1) =
      rulingIdx (stdIso 2 2).1 at hmem
    rw [he2_eq, val_stdIso, val_stdIso] at hmem
    exact (by decide :
      rulingIdx (e2Fast (unitVec 4 0) ![0, 1, 0, 0] (unitVec 4 2)) ≠ rulingIdx (unitVec 4 2)) hmem
  have hp₂ : QuadraticMap.polar (qPlus 2) u₀.1 ![0, 0, 1, 0] = 0 := by
    rw [← QuadraticMap.polarBilin_apply_apply, polar_two_eq_b2Fast]; decide
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ by
    let g₂ := eichlerElem u₀ ![0, 0, 1, 0] hp₂
    have hg₂_fix : ∀ x : Fin 4 → ZMod 2, x ≠ 0 → q2Fast x = 0 →
        rulingIdx (e2Fast (unitVec 4 0) ![0, 0, 1, 0] x) = rulingIdx x := by decide
    have hg₂N : g₂ ∈ N := fun x ↦ by
      change rulingIdx (charTwoEichlerLinearMap (qPlus 2) u₀.1 ![0, 0, 1, 0] x.1) = rulingIdx x.1
      rw [he2_eq, val_stdIso]
      exact hg₂_fix x.1 x.2.1 ((qPlus_two_eq_q2Fast x.1).symm.trans x.2.2)
    have hg₂_one : g₂ = 1 := Subgroup.mem_bot.mp (hbot ▸ hg₂N)
    have hev : (g₂ • stdIso 2 1).1 0 = ((1 : ↥(omegaPlus 2)) • stdIso 2 1).1 0 := by rw [hg₂_one]
    rw [one_smul] at hev
    change charTwoEichlerLinearMap (qPlus 2) u₀.1 ![0, 0, 1, 0] (stdIso 2 1).1 0 =
      (stdIso 2 1).1 0 at hev
    rw [he2_eq, val_stdIso, val_stdIso] at hev
    exact (by decide : e2Fast (unitVec 4 0) ![0, 0, 1, 0] (unitVec 4 1) 0 ≠ unitVec 4 1 0) hev
  intro hS; rcases hS.eq_bot_or_eq_top_of_normal N with h | h
  · exact hN_ne_bot h
  · exact hN_ne_top h

end SplitHyperbolicZModTwo

end QuadraticForm
