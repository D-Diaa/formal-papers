module

public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Cohomology

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Contravariant Functoriality and Pirashvili's Antisymmetric Degree-Shift Isomorphism

This module develops contravariant pullback along left Leibniz algebra homomorphisms and
Pirashvili's degree-shift theorem for antisymmetric Leibniz bimodules:

1. **Contravariant pullback**:
   for a left Leibniz homomorphism `φ : LeibnizHom R L₁ L₂`, we define the pullback bimodule
   `LeibnizBimodule.comap`, the degree-`n` cochain pullback `LeibnizBimodule.cochainPullback`,
   commutation with the Loday–Pirashvili coboundary (`LeibnizBimodule.coboundary_cochainPullback`),
   and contravariant functoriality on Leibniz cohomology (`LeibnizBimodule.cohomologyPullback`,
   `LeibnizBimodule.cohomologyPullback_id`, `LeibnizBimodule.cohomologyPullback_comp`).
2. **Pirashvili's antisymmetric degree-shift isomorphism**:
   for any antisymmetric Leibniz bimodule `B`, we equip `L →ₗ[R] M` with the symmetric Leibniz
   bimodule structure `LeibnizBimodule.antisymShiftBimodule`, prove right-currying compatibility
   with coboundaries (`LeibnizBimodule.cochainCurryRightEquiv_coboundary_of_isAntisymmetric`),
   identify `HL^0(L; M) ≃ₗ[R] M`, prove `HL^{n+1}(L; M) ≃ₗ[R] HL^n(L; L →ₗ[R] M)` in all degrees
   `n ≥ 0` (`LeibnizBimodule.cohomologySuccEquivAntisymShift`), and instantiate the reduction on
   the canonical antisymmetric sub-bimodule `B.symKerBimodule`.

## Main declarations

- `LeibnizBimodule.comap`, `LeibnizBimodule.cochainPullback`,
  `LeibnizBimodule.cohomologyPullback`: contravariant functoriality along `LeibnizHom`.
- `LeibnizBimodule.antisymShiftBimodule`, `LeibnizBimodule.cochainCurryRightEquiv`,
  `LeibnizBimodule.cohomologyZeroEquivOfIsAntisymmetric`,
  `LeibnizBimodule.cohomologySuccEquivAntisymShift`,
  `LeibnizBimodule.symKerCohomologySuccEquivAntisymShift`: Pirashvili's antisymmetric degree shift.

## Source correspondence

- `thm:lc_square_zero_and_cohomology`: `LeibnizBimodule.comap`,
  `LeibnizBimodule.cochainPullback`, `LeibnizBimodule.coboundary_cochainPullback`,
  `LeibnizBimodule.cohomologyPullback`, `LeibnizBimodule.cohomologyPullback_id`,
  `LeibnizBimodule.cohomologyPullback_comp`.
- `thm:lc_pirashvili_antisymmetric_shift`: `LeibnizBimodule.antisymShiftBimodule`,
  `LeibnizBimodule.isSymmetric_antisymShiftBimodule`,
  `LeibnizBimodule.cochainCurryRightEquiv`,
  `LeibnizBimodule.cochainCurryRightEquiv_coboundary_of_isAntisymmetric`,
  `LeibnizBimodule.coboundary_zero_of_isAntisymmetric`,
  `LeibnizBimodule.cohomologyZeroEquivOfIsAntisymmetric`,
  `LeibnizBimodule.cohomologySuccEquivAntisymShift`.
- `rem:lc_filtration_reduction`: `LeibnizBimodule.symKerCohomologySuccEquivAntisymShift`.
-/

@[expose] public section

namespace LeibnizBimodule

universe u v v₁ v₂ v₃ w

section Pullback

variable {R : Type u} {L₁ : Type v₁} {L₂ : Type v₂} {L₃ : Type v₃} {M : Type w}
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]

/-- Pullback Leibniz `L₁`-bimodule `φ^* B` along a left Leibniz algebra homomorphism
`φ : LeibnizHom R L₁ L₂`. -/
def comap (B : LeibnizBimodule R L₂ M) (φ : LeibnizHom R L₁ L₂) :
    LeibnizBimodule R L₁ M where
  lact := B.lact.comp φ.toLinearMap
  ract := B.ract.compl₂ φ.toLinearMap
  lact_lact x y m := by
    simp only [LinearMap.comp_apply, LeibnizHom.coe_toLinearMap, LeibnizHom.map_lie]
    exact B.lact_lact (φ x) (φ y) m
  lact_ract x y m := by
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LeibnizHom.coe_toLinearMap,
      LeibnizHom.map_lie]
    exact B.lact_ract (φ x) (φ y) m
  ract_lie x y m := by
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LeibnizHom.coe_toLinearMap,
      LeibnizHom.map_lie]
    exact B.ract_lie (φ x) (φ y) m

/-- Explicit left and right action maps of the pullback bimodule `B.comap φ`. -/
theorem comap_def (B : LeibnizBimodule R L₂ M) (φ : LeibnizHom R L₁ L₂) :
    (B.comap φ).lact = B.lact.comp φ.toLinearMap ∧
      (B.comap φ).ract = B.ract.compl₂ φ.toLinearMap := ⟨rfl, rfl⟩

@[simp]
theorem comap_lact_apply (B : LeibnizBimodule R L₂ M) (φ : LeibnizHom R L₁ L₂)
    (x : L₁) (m : M) : (B.comap φ).lact x m = B.lact (φ x) m := rfl

@[simp]
theorem comap_ract_apply (B : LeibnizBimodule R L₂ M) (φ : LeibnizHom R L₁ L₂)
    (m : M) (x : L₁) : (B.comap φ).ract m x = B.ract m (φ x) := rfl

@[simp]
theorem comap_id (B : LeibnizBimodule R L₁ M) : B.comap LeibnizHom.id = B := by
  ext <;> rfl

/-- Contravariant composition law for pullback Leibniz bimodules. -/
theorem comap_comp (B : LeibnizBimodule R L₃ M) (ψ : LeibnizHom R L₂ L₃)
    (φ : LeibnizHom R L₁ L₂) : B.comap (ψ.comp φ) = (B.comap ψ).comap φ := by
  ext <;> rfl

/-- Degree-`n` cochain pullback `φ^* : CL^n(L₂; M) →ₗ[R] CL^n(L₁; M)` by precomposition in
every slot with `φ : LeibnizHom R L₁ L₂`. -/
def cochainPullback (φ : LeibnizHom R L₁ L₂) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L₂) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L₁) M where
  toFun f := f.compLinearMap fun _ ↦ φ.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit characterization of `cochainPullback` via `MultilinearMap.compLinearMap`. -/
theorem cochainPullback_def (φ : LeibnizHom R L₁ L₂) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L₂) M) :
    cochainPullback (M := M) φ n f = f.compLinearMap fun _ ↦ φ.toLinearMap := rfl

@[simp, grind =]
theorem cochainPullback_apply (φ : LeibnizHom R L₁ L₂) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L₂) M) (v : Fin n → L₁) :
    cochainPullback (M := M) φ n f v = f (φ ∘ v) := rfl

@[simp]
theorem cochainPullback_id (n : ℕ) :
    cochainPullback (M := M) (LeibnizHom.id : LeibnizHom R L₁ L₁) n = LinearMap.id := by
  ext f v; rfl

/-- Contravariant composition law for `cochainPullback`. -/
theorem cochainPullback_comp (ψ : LeibnizHom R L₂ L₃) (φ : LeibnizHom R L₁ L₂) (n : ℕ) :
    cochainPullback (M := M) (ψ.comp φ) n =
      (cochainPullback (M := M) φ n).comp (cochainPullback (M := M) ψ n) := by
  ext f v; rfl

/-- Cochain pullback along `φ : LeibnizHom R L₁ L₂` commutes with the Loday–Pirashvili
coboundary. -/
theorem coboundary_cochainPullback (B : LeibnizBimodule R L₂ M)
    (φ : LeibnizHom R L₁ L₂) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L₂) M) :
    (B.comap φ).coboundary n (cochainPullback φ n f) =
      cochainPullback φ (n + 1) (B.coboundary n f) := by
  ext x
  simp only [coboundary_apply, cochainPullback_apply, comap_lact_apply, comap_ract_apply,
    Function.comp_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    ext k
    rcases eq_or_ne k j with rfl | hne <;> simp [Fin.removeNth_apply, *]

/-- Contravariant pullback homomorphism `φ^* : HL^n(L₂; M) →ₗ[R] HL^n(L₁; φ^* M)` on
Leibniz cohomology induced by `φ : LeibnizHom R L₁ L₂`. -/
def cohomologyPullback (B : LeibnizBimodule R L₂ M) (φ : LeibnizHom R L₁ L₂) (n : ℕ) :
    B.cohomology n →ₗ[R] (B.comap φ).cohomology n :=
  Submodule.mapQ
    ((B.coboundaries n).comap (B.cocycles n).subtype)
    (((B.comap φ).coboundaries n).comap ((B.comap φ).cocycles n).subtype)
    ((cochainPullback φ n).restrict fun f hf ↦ by
      rw [mem_cocycles_iff, B.coboundary_cochainPullback φ n f, (B.mem_cocycles_iff f).mp hf,
        map_zero])
    (fun z hz ↦ by
      simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.restrict_apply] at hz ⊢
      cases n with
      | zero =>
        rw [coboundaries_zero, Submodule.mem_bot] at hz ⊢
        rw [hz, map_zero]
      | succ n =>
        rcases (B.mem_coboundaries_succ_iff n z.1).mp hz with ⟨g, hg⟩
        exact ((B.comap φ).mem_coboundaries_succ_iff n _).mpr
          ⟨cochainPullback φ n g,
            (B.coboundary_cochainPullback φ n g).trans (congrArg _ hg)⟩)

@[simp]
theorem cohomologyPullback_mkCohomology (B : LeibnizBimodule R L₂ M) (φ : LeibnizHom R L₁ L₂)
    (n : ℕ) (z : B.cocycles n) :
    B.cohomologyPullback φ n (B.mkCohomology n z) =
      (B.comap φ).mkCohomology n ⟨cochainPullback φ n z.1, by
        rw [mem_cocycles_iff, B.coboundary_cochainPullback φ n z.1,
          (B.mem_cocycles_iff z.1).mp z.2, map_zero]⟩ :=
  rfl

/-- Contravariant identity law `id^* = id` on Leibniz cohomology. -/
@[simp]
theorem cohomologyPullback_id (B : LeibnizBimodule R L₁ M) (n : ℕ) :
    B.cohomologyPullback LeibnizHom.id n = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl

/-- Contravariant functoriality `(ψ.comp φ)^* = φ^* ∘ ψ^*` on Leibniz cohomology. -/
theorem cohomologyPullback_comp (B : LeibnizBimodule R L₃ M) (ψ : LeibnizHom R L₂ L₃)
    (φ : LeibnizHom R L₁ L₂) (n : ℕ) :
    B.cohomologyPullback (ψ.comp φ) n =
      ((B.comap ψ).cohomologyPullback φ n).comp (B.cohomologyPullback ψ n) :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ rfl

end Pullback

/-! ### Pirashvili's Antisymmetric Degree-Shift Isomorphism -/

section AntisymmetricShift

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- Pirashvili's symmetric Leibniz `L`-bimodule structure on `L →ₗ[R] M` attached to any Leibniz
`L`-bimodule `B` on `M`, with left action `(λ^♯(x) ψ)(z) = B.lact x (ψ z) - ψ ⁅x, z⁆` and
right action `ρ^♯(ψ, x) = -λ^♯(x) ψ`. -/
def antisymShiftBimodule (B : LeibnizBimodule R L M) : LeibnizBimodule R L (L →ₗ[R] M) :=
  let lactMap : L →ₗ[R] (L →ₗ[R] M) →ₗ[R] (L →ₗ[R] M) :=
    LinearMap.mk₂ R
      (fun x ψ ↦
        { toFun := fun z ↦ B.lact x (ψ z) - ψ ⁅x, z⁆
          map_add' := fun _ _ ↦ by simp only [map_add, LeftLeibnizRing.lie_add]; abel
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, LeftLeibnizAlgebra.lie_smul, RingHom.id_apply, smul_sub] })
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          LeftLeibnizRing.add_lie]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          LeftLeibnizAlgebra.smul_lie, smul_sub])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub])
  have hlact : ∀ (x y : L) (ψ : L →ₗ[R] M),
      lactMap x (lactMap y ψ) = lactMap ⁅x, y⁆ ψ + lactMap y (lactMap x ψ) := by
    intro x y ψ; ext z
    simp only [lactMap, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_sub, B.lact_lact x y (ψ z), leibniz_lie x y z, map_add]
    abel
  { lact := lactMap
    ract := (-lactMap).flip
    lact_lact := hlact
    lact_ract := fun x y ψ ↦ by
      simp only [LinearMap.flip_apply, LinearMap.neg_apply, map_neg, hlact x y ψ]
      abel
    ract_lie := fun x y ψ ↦ by
      simp only [LinearMap.flip_apply, LinearMap.neg_apply, map_neg, hlact x y ψ]
      abel }

@[simp, grind =]
theorem antisymShiftBimodule_lact_apply (B : LeibnizBimodule R L M) (x : L) (ψ : L →ₗ[R] M)
    (z : L) : B.antisymShiftBimodule.lact x ψ z = B.lact x (ψ z) - ψ ⁅x, z⁆ := rfl

@[simp, grind =]
theorem antisymShiftBimodule_ract_apply (B : LeibnizBimodule R L M) (ψ : L →ₗ[R] M) (x : L) :
    B.antisymShiftBimodule.ract ψ x = -B.antisymShiftBimodule.lact x ψ := rfl

/-- `B.antisymShiftBimodule` is always a symmetric Leibniz bimodule. -/
theorem isSymmetric_antisymShiftBimodule (B : LeibnizBimodule R L M) :
    B.antisymShiftBimodule.IsSymmetric := fun _ _ ↦ by simp

variable (R L M) in
/-- Right-currying linear equivalence `CL^{n+1}(L; M) ≃ₗ[R] CL^n(L; L →ₗ[R] M)`. -/
def cochainCurryRightEquiv (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M ≃ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) (L →ₗ[R] M) :=
  multilinearCurryRightEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M

/-- Definitional characterization of `cochainCurryRightEquiv` as `multilinearCurryRightEquiv`. -/
theorem cochainCurryRightEquiv_def (n : ℕ) :
    cochainCurryRightEquiv R L M n =
      multilinearCurryRightEquiv (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M := rfl

@[simp, grind =]
theorem cochainCurryRightEquiv_apply (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) (v : Fin n → L) (z : L) :
    cochainCurryRightEquiv R L M n f v z = f (Fin.snoc v z) := rfl

@[simp]
theorem cochainCurryRightEquiv_symm_apply (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) (L →ₗ[R] M)) (x : Fin (n + 1) → L) :
    (cochainCurryRightEquiv R L M n).symm g x = g (Fin.init x) (x (Fin.last n)) := rfl

private lemma snoc_removeNth_eq {α : Type*} {n : ℕ} (p : Fin (n + 1)) (v : Fin (n + 1) → α)
    (z : α) :
    Fin.snoc (α := fun _ ↦ α) (p.removeNth v) z =
      p.castSucc.removeNth (Fin.snoc (α := fun _ ↦ α) v z) := by
  ext k
  refine k.lastCases ?_ fun m ↦ ?_
  · simp [Fin.removeNth_apply, Fin.succAbove_ne_last_last (Fin.castSucc_lt_last p).ne]
  · simp [Fin.removeNth_apply, Fin.castSucc_succAbove_castSucc]

/-- For an antisymmetric Leibniz bimodule `B` (`B.IsAntisymmetric`), right-currying intertwines
`B.coboundary (n + 1)` with `B.antisymShiftBimodule.coboundary n` in every degree `n ≥ 0`. -/
theorem cochainCurryRightEquiv_coboundary_of_isAntisymmetric
    {B : LeibnizBimodule R L M} (hB : B.IsAntisymmetric) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    cochainCurryRightEquiv R L M (n + 1) (B.coboundary (n + 1) f) =
      B.antisymShiftBimodule.coboundary n (cochainCurryRightEquiv R L M n f) := by
  ext v z
  rw [cochainCurryRightEquiv_apply]
  rw [B.antisymShiftBimodule.coboundary_apply_of_isSymmetric B.isSymmetric_antisymShiftBimodule]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    antisymShiftBimodule_lact_apply, cochainCurryRightEquiv_apply, zsmul_sub,
    Finset.sum_sub_distrib]
  rw [B.coboundary_apply]
  set w : Fin (n + 2) → L := Fin.snoc v z
  have hract0 : B.ract (f (Fin.init w)) (w (Fin.last (n + 1))) = 0 := hB _ _
  rw [hract0, smul_zero, add_zero]
  have hL :
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • B.lact (v i) (f (Fin.snoc (i.removeNth v) z))) =
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
          B.lact (w i.castSucc) (f (i.castSucc.removeNth w)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, Fin.snoc_castSucc, snoc_removeNth_eq]
  rw [hL]
  have hSplit : (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i,
      (-1 : ℤ) ^ (i.val + 1) •
        f (Function.update (i.castSucc.removeNth w) j ⁅w i.castSucc, w j.succ⁆)) =
      (∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          f (Fin.snoc (Function.update (i.castSucc.removeNth v) j
            ⁅v i.castSucc, v j.succ⁆) z)) -
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        f (Fin.snoc (i.removeNth v) ⁅v i, z⁆) := by
    have hEach : ∀ i : Fin (n + 1),
        (∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
          f (Function.update (i.castSucc.removeNth w) j ⁅w i.castSucc, w j.succ⁆)) =
        (-((-1 : ℤ) ^ i.val • f (Fin.snoc (i.removeNth v) ⁅v i, z⁆))) +
        ∑ k : Fin n, if i ≤ k.castSucc then
          (-1 : ℤ) ^ (i.val + 1) •
            f (Fin.snoc (Function.update (i.removeNth v) k ⁅v i, v k.succ⁆) z)
        else 0 := by
      intro i
      rw [← Finset.filter_le_eq_Ici, Finset.sum_filter, Fin.sum_univ_castSucc]
      have hlast : i ≤ Fin.last n := Fin.le_last i
      have hpow : (-1 : ℤ) ^ (i.val + 1) = -((-1 : ℤ) ^ i.val) := by
        rw [pow_succ, mul_neg_one]
      have hupd_last : Function.update (i.castSucc.removeNth w) (Fin.last n)
          ⁅w i.castSucc, w (Fin.last n).succ⁆ = Fin.snoc (i.removeNth v) ⁅v i, z⁆ := by
        simp only [w, ← snoc_removeNth_eq, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
          Fin.update_snoc_last]
      rw [ite_eq_left hlast, hupd_last, hpow, neg_smul, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hik
      · simp only [w, ← snoc_removeNth_eq, Fin.snoc_castSucc, ← Fin.castSucc_succ,
          Fin.snoc_update]
      · rfl
    simp_rw [hEach, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦
      ∑ k : Fin n, if i ≤ k.castSucc then
        (-1 : ℤ) ^ (i.val + 1) •
          f (Fin.snoc (Function.update (i.removeNth v) k ⁅v i, v k.succ⁆) z)
      else 0)]
    have hlast0 : (∑ k : Fin n, if Fin.last n ≤ k.castSucc then
        (-1 : ℤ) ^ ((Fin.last n).val + 1) •
          f (Fin.snoc (Function.update ((Fin.last n).removeNth v) k
            ⁅v (Fin.last n), v k.succ⁆) z)
        else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right (Fin.not_le.mpr (Fin.castSucc_lt_last k))
    rw [hlast0, add_zero]
    have hcast : (∑ i : Fin n, ∑ k : Fin n, if i.castSucc ≤ k.castSucc then
        (-1 : ℤ) ^ (i.castSucc.val + 1) •
          f (Fin.snoc (Function.update (i.castSucc.removeNth v) k
            ⁅v i.castSucc, v k.succ⁆) z)
        else 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
          (-1 : ℤ) ^ (i.val + 1) •
            f (Fin.snoc (Function.update (i.castSucc.removeNth v) j
              ⁅v i.castSucc, v j.succ⁆) z) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.filter_le_eq_Ici, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.val_castSucc]
    rw [hcast]
    abel
  rw [hSplit]
  abel

/-- On an antisymmetric Leibniz bimodule, the degree-`0` coboundary vanishes identically. -/
theorem coboundary_zero_of_isAntisymmetric {B : LeibnizBimodule R L M} (hB : B.IsAntisymmetric) :
    B.coboundary 0 = 0 := by
  ext f x
  rw [LinearMap.zero_apply, zero_apply, coboundary_zero_apply, hB (x 0) (f 0), neg_zero]

/-- On an antisymmetric Leibniz bimodule, `BL^1(L; M) = ⊥`. -/
theorem coboundaries_one_of_isAntisymmetric {B : LeibnizBimodule R L M} (hB : B.IsAntisymmetric) :
    B.coboundaries 1 = ⊥ := by
  rw [coboundaries_succ, B.coboundary_zero_of_isAntisymmetric hB, LinearMap.range_zero]

/-- On an antisymmetric Leibniz bimodule, `HL^0(L; M) ≃ₗ[R] M`. -/
def cohomologyZeroEquivOfIsAntisymmetric {B : LeibnizBimodule R L M} (hB : B.IsAntisymmetric) :
    B.cohomology 0 ≃ₗ[R] M := by
  have hbot : (B.coboundaries 0).comap (B.cocycles 0).subtype = ⊥ := by simp
  have htop : B.cocycles 0 = ⊤ := by
    rw [cocycles_def, B.coboundary_zero_of_isAntisymmetric hB, LinearMap.ker_zero]
  exact (Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofTop (B.cocycles 0) htop).trans (cochainZeroEquiv R L M))

/-- Pirashvili's antisymmetric degree-shift isomorphism: for any antisymmetric Leibniz `L`-bimodule
`B` on `M` and every `n : ℕ`, right-currying induces a canonical `R`-linear isomorphism
`HL^{n+1}(L; M) ≃ₗ[R] HL^n(L; L →ₗ[R] M)` with symmetric coefficients
`B.antisymShiftBimodule`. -/
def cohomologySuccEquivAntisymShift {B : LeibnizBimodule R L M} (hB : B.IsAntisymmetric)
    (n : ℕ) : B.cohomology (n + 1) ≃ₗ[R] B.antisymShiftBimodule.cohomology n :=
  subquotientEquivOfIntertwine
    (cochainCurryRightEquiv R L M n)
    (cochainCurryRightEquiv R L M (n + 1))
    (B.coboundary (n + 1))
    (B.antisymShiftBimodule.coboundary n)
    (B.cochainCurryRightEquiv_coboundary_of_isAntisymmetric hB n)
    (B.coboundaries (n + 1))
    (B.antisymShiftBimodule.coboundaries n)
    (by
      cases n with
      | zero =>
        rw [B.coboundaries_one_of_isAntisymmetric hB, B.antisymShiftBimodule.coboundaries_zero,
          Submodule.map_bot]
      | succ k =>
        exact map_range_intertwine
          (cochainCurryRightEquiv R L M k)
          (cochainCurryRightEquiv R L M (k + 1))
          (B.coboundary (k + 1))
          (B.antisymShiftBimodule.coboundary k)
          (B.cochainCurryRightEquiv_coboundary_of_isAntisymmetric hB k))

/-- Instantiation of Pirashvili's degree-shift isomorphism on the canonical antisymmetric
sub-bimodule `B.symKerBimodule` of an arbitrary Leibniz bimodule `B`, replacing
`HL^{n+1}(L; M_sym)` by `HL^n(L; L →ₗ[R] M_sym)` with symmetric coefficients. -/
def symKerCohomologySuccEquivAntisymShift (B : LeibnizBimodule R L M) (n : ℕ) :
    B.symKerBimodule.cohomology (n + 1) ≃ₗ[R]
      B.symKerBimodule.antisymShiftBimodule.cohomology n :=
  B.symKerBimodule.cohomologySuccEquivAntisymShift B.isAntisymmetric_symKerBimodule n

end AntisymmetricShift

end LeibnizBimodule
