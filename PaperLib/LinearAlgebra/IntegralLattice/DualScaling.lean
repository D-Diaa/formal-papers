module

public import PaperLib.LinearAlgebra.IntegralLattice.Primitive
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Neighbor.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.LinearAlgebra.IntegralLattice.Dual.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Dual.Scaling

/-!
# Scaled Duals, `ℓ`-Modular Lattices, Fixed/Coinvariant Sublattices, and Vector Neighbors

Reusable integral-lattice theory (under standard Lean axioms) built over
`TauCeti.IntegralLattice` and `PaperLib.LinearAlgebra.IntegralLattice.Primitive`: scaled duals
`√ℓ L*`, `ℓ`-modular lattices, fixed and coinvariant sublattices with orbit averaging, Kneser
vector neighbors `L^{[β]}`, abstract `ℓ`-duality neighbor theorems, root-divisibility orthogonal
splitting, and internal non-vacuity checks.

## Main definitions

In `namespace PaperLib.LinearAlgebra.IntegralLattice`:

* `scaledDual`: the `ℓ`-scaled dual lattice `√ℓ L*`.
* `IsModular`: Quebbemann `ℓ`-modularity of an integral lattice `L`.
* `fixedSubmodule`, `coinvariantSubmodule`, `fixedLattice`, `coinvariantLattice`: fixed and
  coinvariant sublattices of a lattice self-isometry `τ`.
* `orbitAvg`: ambient orbit-averaging projection `(n : ℚ)⁻¹ • ∑ j : Fin n, τ^j`.
* `kerPairingSubmodule`, `vectorNeighborCarrier`, `vectorNeighbor`, `vectorNeighborIsometry`,
  `kerPairingSupSpanLattice`: Kneser vector neighbor lattices `L^{[β]}`, descended
  self-isometries, and `F_β + ℤ (ℓ β)`.
* `fixedLatticeVectorNeighborIsometry`, `scaledDualKerPairingSupSpanLatticeIsometry`,
  `dualityNeighborIsometry`: abstract `ℓ`-duality isometries identifying `√ℓ (F_β + ℤ (ℓ β))*`
  with fixed sublattices of vector neighbors.

## Main results

In `namespace PaperLib.LinearAlgebra.IntegralLattice`:

* `determinant_scaledDual_mul`, `discriminant_scaledDual_mul`, `isPosDef_scaledDual`,
  `isModular_iff_nonempty_isometry_scaledDual`, `IsModular.discriminant_sq_eq`,
  `IsModular.discriminant_eq_pow`, `IsModular.smul`: determinant, discriminant, definiteness, and
  scaling laws for scaled duals and `ℓ`-modular lattices.
* `isSaturated_fixedSubmodule`, `isSaturated_coinvariantSubmodule`,
  `discriminant_fixedLattice_eq_discriminant_coinvariantLattice`,
  `finrank_fixedLattice_add_finrank_coinvariantLattice`, `orbitAvg_map_self`,
  `orbitAvg_mem_ambientSpan_fixedSubmodule`: primitivity, rank/discriminant duality, and
  orbit-averaging properties of `fixedLattice` and `coinvariantLattice`.
* `isEven_vectorNeighbor`, `dualSubmodule_kerPairingSubmodule`,
  `relIndex_kerPairingSubmodule_eq_relIndex_dualCarrier_sup`, `relIndex_kerPairingSubmodule_left`,
  `relIndex_kerPairingSubmodule_right`, `isNeighbor_vectorNeighbor`, `isUnimodular_vectorNeighbor`:
  Kneser neighbor evenness, dual-index duality, and unimodularity.
* `zsmul_restrictMap_isometry_mem_carrier_iff`: neighbor order theorem on fixed sublattices under
  `ℓ`-duality.
* `root_divisibility_eq_two_and_orthogonal_split`: root-divisibility forcing `n = 2` and
  orthogonal direct-sum splitting along a norm-`2` vector.

## References

* H.-G. Quebbemann, *Modular lattices in Euclidean spaces*, J. Number Theory 54 (1995), 190–202,
  doi:10.1006/jnth.1995.1111.
* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241–250,
  doi:10.1007/bf01898782.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, doi:10.1007/978-1-4757-6568-7, ISBN 978-0-387-98585-5.
* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2012, doi:10.1007/978-3-658-00360-9.
-/

public section
open Module TensorProduct
namespace PaperLib.LinearAlgebra.IntegralLattice

open TauCeti TauCeti.IntegralLattice

universe u
variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-! ## Scaled dual and `ℓ`-modular lattices -/

section ScaledDual
variable (L : IntegralLattice V)
section ScaledDualDef
variable (ℓ : ℕ) [L.IsNondegenerate]
  (hint : ∀ x ∈ L.dualCarrier, ∀ y ∈ L.dualCarrier, ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * L.form x y)
/-- The scaled dual lattice `√ℓ L*` with carrier `L.dualCarrier` and form `(ℓ : ℚ) • L.form`. -/
noncomputable def scaledDual : IntegralLattice V :=
  ofSubmodule L.dualCarrier ((ℓ : ℚ) • L.form) (L.isSymm.smul (ℓ : ℚ)) fun x hx ↦ by
    rw [LinearMap.BilinForm.mem_dualSubmodule]; intro y hy; obtain ⟨z, hz⟩ := hint x hx y hy
    exact Submodule.mem_one.mpr
      ⟨z, by simpa only [eq_intCast, LinearMap.smul_apply, smul_eq_mul] using hz⟩

@[simp] theorem scaledDual_carrier : (scaledDual L ℓ hint).carrier = L.dualCarrier :=
  ofSubmodule_carrier ..

@[simp] theorem scaledDual_form : (scaledDual L ℓ hint).form = (ℓ : ℚ) • L.form :=
  ofSubmodule_form ..

@[simp] theorem finrank_scaledDual :
    Module.finrank ℤ (scaledDual L ℓ hint) = Module.finrank ℤ L := by
  rw [(scaledDual L ℓ hint).finrank_carrier, L.finrank_carrier]

/-- The signed determinant of `scaledDual L ℓ hint` times that of `L` equals `ℓ ^ rank L`. -/
theorem determinant_scaledDual_mul :
    (scaledDual L ℓ hint).determinant * L.determinant = (ℓ : ℤ) ^ Module.finrank ℤ L := by
  classical
  let e := LinearEquiv.ofEq _ _ (scaledDual_carrier L ℓ hint)
  let c := Module.Free.chooseBasis ℤ L.dualCarrier; let c' := c.map e.symm
  have hext : c'.extendOfIsFullLattice ℚ = c.extendOfIsFullLattice ℚ := by ext i; simp [c', e]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L.dualCarrier) = Module.finrank ℤ L :=
    by rw [← Module.finrank_eq_card_chooseBasisIndex, L.finrank_dualCarrier, L.finrank_carrier]
  have hmat :
      LinearMap.BilinForm.toMatrix (c'.extendOfIsFullLattice ℚ) (scaledDual L ℓ hint).form =
        (ℓ : ℚ) • LinearMap.BilinForm.toMatrix (c.extendOfIsFullLattice ℚ) L.form := by
    ext i j; simp [hext, LinearMap.BilinForm.toMatrix_apply, scaledDual_form]
  apply Int.cast_injective (α := ℚ); push_cast
  rw [(scaledDual L ℓ hint).determinant_eq_gramDet c',
    (scaledDual L ℓ hint).intCast_gramDet c', hmat, Matrix.det_smul, hcard,
    L.det_toMatrix_dualCarrier c, mul_assoc,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr (L.determinant_ne_zero_iff.mpr L.form_nondegenerate)),
    mul_one]

/-- The discriminant of `scaledDual L ℓ hint` times that of `L` equals `ℓ ^ rank L`. -/
theorem discriminant_scaledDual_mul :
    (scaledDual L ℓ hint).discriminant * L.discriminant = ℓ ^ Module.finrank ℤ L := by
  rw [discriminant_def, discriminant_def, ← Int.natAbs_mul, determinant_scaledDual_mul L ℓ hint,
    Int.natAbs_pow, Int.natAbs_natCast]

/-- For nonzero `ℓ`, the scaled dual of a positive definite lattice is positive definite. -/
theorem isPosDef_scaledDual {L : IntegralLattice V} (hpos : L.IsPosDef) {ℓ : ℕ}
    [L.IsNondegenerate] (hℓ : ℓ ≠ 0)
    (hint : ∀ x ∈ L.dualCarrier, ∀ y ∈ L.dualCarrier, ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * L.form x y) :
    (scaledDual L ℓ hint).IsPosDef := by
  rw [isPosDef_iff] at hpos ⊢; intro x hx
  rw [scaledDual_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)) (hpos x hx)
end ScaledDualDef

/-- `L` is `ℓ`-modular when `ℓ ≠ 0`, `L` is nondegenerate, `ℓ • L.form` is integral on
`L.dualCarrier`, and some `e : V ≃ₗ[ℚ] V` maps `L.dualCarrier` onto `L.carrier` scaling by `ℓ`. -/
def IsModular (ℓ : ℕ) : Prop :=
  ℓ ≠ 0 ∧ L.IsNondegenerate ∧
    (∀ x ∈ L.dualCarrier, ∀ y ∈ L.dualCarrier, ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * L.form x y) ∧
    ∃ e : V ≃ₗ[ℚ] V, e '' (L.dualCarrier : Set V) = (L.carrier : Set V) ∧
      ∀ x y, L.form (e x) (e y) = (ℓ : ℚ) * L.form x y

/-- Definitional characterization of `IsModular L ℓ`. -/
theorem isModular_def (ℓ : ℕ) :
    IsModular L ℓ ↔ ℓ ≠ 0 ∧ L.IsNondegenerate ∧
      (∀ x ∈ L.dualCarrier, ∀ y ∈ L.dualCarrier, ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * L.form x y) ∧
      ∃ e : V ≃ₗ[ℚ] V, e '' (L.dualCarrier : Set V) = (L.carrier : Set V) ∧
        ∀ x y, L.form (e x) (e y) = (ℓ : ℚ) * L.form x y := Iff.rfl

/-- `L` is `ℓ`-modular iff there exists a lattice isometry `scaledDual L ℓ hint ≃ L`. -/
theorem isModular_iff_nonempty_isometry_scaledDual [L.IsNondegenerate] {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hint : ∀ x ∈ L.dualCarrier, ∀ y ∈ L.dualCarrier, ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * L.form x y) :
    IsModular L ℓ ↔ Nonempty (Isometry (scaledDual L ℓ hint) L) := by
  refine ⟨fun ⟨_, _, _, e, himg, hform⟩ ↦ ⟨⟨⟨e, fun x y ↦ ?_⟩, ?_⟩⟩,
    fun ⟨e⟩ ↦ ⟨hℓ, inferInstance, hint, (e : V ≃ₗ[ℚ] V), ?_, fun x y ↦ ?_⟩⟩
  · change L.form (e x) (e y) = (scaledDual L ℓ hint).form x y
    simpa only [scaledDual_form, LinearMap.smul_apply, smul_eq_mul] using hform x y
  · rw [scaledDual_carrier]; ext v
    change v ∈ e '' (L.dualCarrier : Set V) ↔ v ∈ (L.carrier : Set V); rw [himg]
  · ext v; have hmem := SetLike.ext_iff.mp (scaledDual_carrier L ℓ hint ▸ e.map_carrier) v
    simpa only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, Set.mem_image,
      SetLike.mem_coe] using hmem
  · simpa only [Isometry.coe_toLinearEquiv, scaledDual_form, LinearMap.smul_apply,
      smul_eq_mul] using e.map_app x y

/-- The square of the discriminant of an `ℓ`-modular lattice equals `ℓ ^ rank L`. -/
theorem IsModular.discriminant_sq_eq {L : IntegralLattice V} {ℓ : ℕ} (h : IsModular L ℓ) :
    L.discriminant ^ 2 = ℓ ^ Module.finrank ℤ L := by
  have : L.IsNondegenerate := h.2.1
  obtain ⟨e⟩ := (isModular_iff_nonempty_isometry_scaledDual L h.1 h.2.2.1).mp h
  have hdisc := discriminant_scaledDual_mul L ℓ h.2.2.1; rwa [e.discriminant_eq, ← pow_two] at hdisc

/-- An `ℓ`-modular lattice of even rank `2 * m` has discriminant `ℓ ^ m`. -/
theorem IsModular.discriminant_eq_pow {L : IntegralLattice V} {ℓ m : ℕ} (h : IsModular L ℓ)
    (hr : Module.finrank ℤ L = 2 * m) : L.discriminant = ℓ ^ m :=
  (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [h.discriminant_sq_eq, hr, mul_comm, pow_mul])

/-- Scaling an `ℓ`-modular lattice by a nonzero `c : ℕ` yields a `c ^ 2 * ℓ`-modular lattice. -/
theorem IsModular.smul {L : IntegralLattice V} {ℓ c : ℕ} (h : IsModular L ℓ) (hc : c ≠ 0) :
    IsModular ((c : ℤ) • L) (c ^ 2 * ℓ) := by
  obtain ⟨hℓ, hnd, hint, e, himg, hform⟩ := h
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hnd' : ((c : ℤ) • L).IsNondegenerate :=
    ⟨((c : ℤ) • L).determinant_ne_zero_iff.mp (by
      rw [determinant_smul]; exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hc))
        (L.determinant_ne_zero_iff.mpr hnd.nondegenerate))⟩
  let s : V ≃ₗ[ℚ] V := LinearEquiv.smulOfUnit (Units.mk0 (c : ℚ) hcq)
  have hs (x : V) : s x = (c : ℚ) • x := rfl
  refine ⟨mul_ne_zero (pow_ne_zero 2 hc) hℓ, hnd', fun x hx y hy ↦ ?_, s.trans e, ?_, fun x y ↦ ?_⟩
  · rw [mem_dualCarrier_smul_iff, Int.cast_natCast] at hx hy; obtain ⟨z, hz⟩ := hint _ hx _ hy
    refine ⟨(c : ℤ) * z, ?_⟩
    simp only [smul_form, Int.cast_natCast, LinearMap.smul_apply, smul_eq_mul, Int.cast_mul,
      Nat.cast_mul, Nat.cast_pow]; rw [hz, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]; ring
  · ext w; simp only [Set.mem_image, SetLike.mem_coe, smul_carrier, ← himg,
      LinearEquiv.trans_apply, hs, mem_dualCarrier_smul_iff, Int.cast_natCast]
    exact ⟨fun ⟨x, hx, hxw⟩ ↦ ⟨(c : ℚ) • x, hx, hxw⟩,
      fun ⟨u, hu, huw⟩ ↦ ⟨(c : ℚ)⁻¹ • u, by rwa [smul_inv_smul₀ hcq], by rwa [smul_inv_smul₀ hcq]⟩⟩
  · simp only [smul_form, Int.cast_natCast, LinearMap.smul_apply, smul_eq_mul,
      LinearEquiv.trans_apply, hs, hform, map_smul, Nat.cast_mul, Nat.cast_pow]; ring
end ScaledDual

/-! ## Fixed and coinvariant sublattices of a lattice isometry -/

section FixedCoinvariant
variable (L : IntegralLattice V) (τ : Isometry L L)
/-- The fixed-point submodule `L^τ = {x ∈ L | τ x = x}` of a lattice self-isometry `τ`. -/
def fixedSubmodule : Submodule ℤ L where
  carrier := {x : L | τ (x : V) = x}; zero_mem' := map_zero τ
  add_mem' := fun {x y} hx hy ↦ by change τ ((x : V) + y) = (x : V) + y; rw [map_add, hx, hy]
  smul_mem' := fun c {x} hx ↦ by change τ (c • (x : V)) = c • (x : V); rw [map_zsmul, hx]

@[simp] theorem mem_fixedSubmodule_iff (x : L) :
    x ∈ fixedSubmodule L τ ↔ τ (x : V) = x := (Iff.rfl)

/-- The coinvariant submodule `L_τ = (L^τ)^⊥` of a lattice self-isometry `τ`. -/
noncomputable def coinvariantSubmodule : Submodule ℤ L :=
  L.integralForm.orthogonal (fixedSubmodule L τ)

/-- Definitional expansion of `coinvariantSubmodule`. -/
theorem coinvariantSubmodule_def :
    coinvariantSubmodule L τ = L.integralForm.orthogonal (fixedSubmodule L τ) := (rfl)

/-- Membership characterization of `coinvariantSubmodule`. -/
theorem mem_coinvariantSubmodule_iff (x : L) :
    x ∈ coinvariantSubmodule L τ ↔ ∀ y : L, τ (y : V) = y → L.integralForm y x = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

/-- The restricted integral lattice `L^τ` on the fixed submodule of `τ`. -/
noncomputable def fixedLattice : IntegralLattice (ℚ ⊗[ℤ] fixedSubmodule L τ) :=
  L.restrict (fixedSubmodule L τ)

/-- Definitional expansion of `fixedLattice`. -/
theorem fixedLattice_def : fixedLattice L τ = L.restrict (fixedSubmodule L τ) := (rfl)

/-- The restricted integral lattice `L_τ` on the coinvariant submodule of `τ`. -/
noncomputable def coinvariantLattice : IntegralLattice (ℚ ⊗[ℤ] coinvariantSubmodule L τ) :=
  L.restrict (coinvariantSubmodule L τ)

/-- Definitional expansion of `coinvariantLattice`. -/
theorem coinvariantLattice_def :
    coinvariantLattice L τ = L.restrict (coinvariantSubmodule L τ) := (rfl)

@[simp] theorem isSaturated_fixedSubmodule : (fixedSubmodule L τ).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]; intro c hc x hcx; rw [mem_fixedSubmodule_iff] at *
  exact smul_right_injective V (Int.cast_ne_zero.mpr hc) (by
    simpa only [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ, map_smul] using hcx)

@[simp] theorem isSaturated_coinvariantSubmodule : (coinvariantSubmodule L τ).IsSaturated :=
  L.isSaturated_orthogonal (fixedSubmodule L τ)

/-- The orthogonal complement of `fixedSubmodule L τ` in `L` is `coinvariantSubmodule L τ`. -/
theorem fixedSubmodule_orthogonal_eq_coinvariant :
    L.integralForm.orthogonal (fixedSubmodule L τ) = coinvariantSubmodule L τ := (rfl)

/-- In a nondegenerate lattice, `(L_τ)^⊥ = L^τ`. -/
theorem coinvariantSubmodule_orthogonal_eq_fixed [L.IsNondegenerate] :
    L.integralForm.orthogonal (coinvariantSubmodule L τ) = fixedSubmodule L τ := by
  rw [coinvariantSubmodule_def, L.orthogonal_orthogonal_eq_saturation,
    Submodule.isSaturated_iff_saturation_eq_self.mp (isSaturated_fixedSubmodule L τ)]

/-- Every vector in the `ℚ`-span of `fixedSubmodule L τ` is fixed by `τ`. -/
theorem apply_eq_self_of_mem_ambientSpan_fixedSubmodule {x : V}
    (hx : x ∈ L.ambientSpan (fixedSubmodule L τ)) : τ x = x := by
  rw [ambientSpan_def] at hx; induction hx using Submodule.span_induction with
  | mem _ hy => exact let ⟨_, hz, h⟩ := hy; h ▸ hz
  | zero => exact map_zero τ
  | add _ _ _ _ hu hv => rw [map_add, hu, hv]
  | smul _ _ _ hu => rw [map_smul, hu]

/-- In a unimodular lattice, `L^τ` and `L_τ` have equal discriminants for nondegenerate `L^τ`. -/
theorem discriminant_fixedLattice_eq_discriminant_coinvariantLattice (hL : L.IsUnimodular)
    [(fixedLattice L τ).IsNondegenerate] :
    (fixedLattice L τ).discriminant = (coinvariantLattice L τ).discriminant := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have : (L.restrict (fixedSubmodule L τ)).IsNondegenerate := by rwa [← fixedLattice_def]
  exact L.discriminant_restrict_eq_discriminant_orthogonal (fixedSubmodule L τ) hL
    (isSaturated_fixedSubmodule L τ)

/-- In a nondegenerate lattice, `finrank (L^τ) + finrank (L_τ) = finrank L`. -/
theorem finrank_fixedLattice_add_finrank_coinvariantLattice [L.IsNondegenerate] :
    Module.finrank ℤ (fixedLattice L τ) + Module.finrank ℤ (coinvariantLattice L τ) =
      Module.finrank ℤ L := by
  rw [fixedLattice_def, coinvariantLattice_def, coinvariantSubmodule_def,
    ← (L.restrictCarrierEquiv _).finrank_eq, ← (L.restrictCarrierEquiv _).finrank_eq]
  exact L.finrank_add_finrank_orthogonal (fixedSubmodule L τ)
end FixedCoinvariant

section OrbitAvg
/-- The ambient orbit-averaging projection `(n : ℚ)⁻¹ • ∑ j : Fin n, τ^j`. -/
def orbitAvg {L : IntegralLattice V} (τ : Isometry L L) (n : ℕ) : V →ₗ[ℚ] V :=
  (n : ℚ)⁻¹ • ∑ j : Fin n, ((τ ^ (j : ℕ) : Isometry L L) : V ≃ₗ[ℚ] V).toLinearMap

@[simp] theorem orbitAvg_apply {L : IntegralLattice V} (τ : Isometry L L) (n : ℕ) (x : V) :
    orbitAvg τ n x = (n : ℚ)⁻¹ • ∑ j : Fin n, (τ ^ (j : ℕ)) x := by
  simp [orbitAvg, LinearMap.sum_apply]

private theorem isometry_pow_apply_of_fixed {L : IntegralLattice V} {τ : Isometry L L} {x : V}
    (hx : τ x = x) : ∀ k : ℕ, (τ ^ k) x = x
  | 0 => by simp
  | k + 1 => by rw [pow_succ', Isometry.mul_apply, isometry_pow_apply_of_fixed hx k, hx]

/-- If `τ ^ n = 1`, the orbit average `orbitAvg τ n x` is fixed by `τ`. -/
theorem orbitAvg_map_self {L : IntegralLattice V} {τ : Isometry L L} {n : ℕ}
    (hord : τ ^ n = 1) (x : V) : τ (orbitAvg τ n x) = orbitAvg τ n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have : NeZero n := ⟨hpos.ne'⟩; rw [orbitAvg_apply, map_smul, map_sum]; congr 1
    by_cases hn1 : n = 1
    · subst hn1; simp at hord; simp [hord]
    · have hstep (j : Fin n) : τ ((τ ^ (j : ℕ)) x) = (τ ^ ((j + 1 : Fin n) : ℕ)) x := by
        rw [← Isometry.mul_apply, ← pow_succ', Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < n)]
        by_cases hlt : (j : ℕ) + 1 < n
        · rw [Nat.mod_eq_of_lt hlt]
        · rw [show (j : ℕ) + 1 = n by omega, Nat.mod_self, hord, pow_zero]
      simp_rw [hstep]; exact Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun _ ↦ rfl

/-- For `n ≠ 0`, `orbitAvg τ n` acts as the identity on every `τ`-fixed vector. -/
theorem orbitAvg_eq_self_of_fixed {L : IntegralLattice V} {τ : Isometry L L} {n : ℕ}
    (hn : n ≠ 0) {x : V} (hx : τ x = x) : orbitAvg τ n x = x := by
  rw [orbitAvg_apply]; simp [isometry_pow_apply_of_fixed hx, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr hn)]

/-- If `τ ^ n = 1`, then `orbitAvg τ n x` lies in `L.ambientSpan (fixedSubmodule L τ)`. -/
theorem orbitAvg_mem_ambientSpan_fixedSubmodule {L : IntegralLattice V} {τ : Isometry L L}
    {n : ℕ} (hord : τ ^ n = 1) (x : V) :
    orbitAvg τ n x ∈ L.ambientSpan (fixedSubmodule L τ) := by
  obtain ⟨c, hc, hcy⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    Submodule.IsFullLattice.span_eq_top (orbitAvg τ n x)
  have hw : (⟨c • orbitAvg τ n x, hcy⟩ : L) ∈ fixedSubmodule L τ := by
    change τ (c • orbitAvg τ n x) = c • orbitAvg τ n x; rw [map_zsmul, orbitAvg_map_self hord x]
  exact (show (c : ℚ)⁻¹ • (c • orbitAvg τ n x) = orbitAvg τ n x by
    rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.mpr hc)]) ▸
    (L.ambientSpan (fixedSubmodule L τ)).smul_mem (c : ℚ)⁻¹ (L.coe_mem_ambientSpan hw)

/-- For `n ≠ 0` and any `τ`-fixed vector `y`, `x - orbitAvg τ n x` is orthogonal to `y`. -/
theorem form_sub_orbitAvg_eq_zero_of_fixed {L : IntegralLattice V} {τ : Isometry L L} {n : ℕ}
    (hn : n ≠ 0) {y : V} (hy : τ y = y) (x : V) : L.form (x - orbitAvg τ n x) y = 0 := by
  have hterm (j : Fin n) : L.form ((τ ^ (j : ℕ)) x) y = L.form x y := by
    conv_lhs => rw [← isometry_pow_apply_of_fixed hy (j : ℕ)]
    exact (τ ^ (j : ℕ)).map_app x y
  rw [map_sub, LinearMap.sub_apply, orbitAvg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul, sub_self]
end OrbitAvg

/-! ## Vector neighbor lattices and abstract `ℓ`-duality neighbor theorems -/

section VectorNeighbor
section Core
variable (L : IntegralLattice V) (β : V)
/-- Every ambient vector `β : V` has a positive integer multiple lying in `L.carrier`. -/
theorem exists_pos_zsmul_mem_carrier : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • β ∈ L.carrier := by
  obtain ⟨c, hc, hcβ⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    Submodule.IsFullLattice.span_eq_top β
  refine ⟨c.natAbs, Int.natAbs_pos.mpr hc, ?_⟩
  rcases Int.natAbs_eq c with h | h
  · rwa [← h]
  · exact (show (c.natAbs : ℤ) • β = -(c • β) by rw [← neg_smul, ← neg_eq_iff_eq_neg.mpr h]) ▸
      neg_mem hcβ

/-- The integral-pairing sublattice `L_β = {x ∈ L | L.form x β ∈ ℤ}`. -/
def kerPairingSubmodule : Submodule ℤ V where
  carrier := {x ∈ L.carrier | ∃ z : ℤ, (z : ℚ) = L.form x β}; zero_mem' := ⟨zero_mem _, 0, by simp⟩
  add_mem' := fun ⟨hx, a, ha⟩ ⟨hy, b, hb⟩ ↦
    ⟨add_mem hx hy, a + b, by push_cast; rw [ha, hb, map_add, LinearMap.add_apply]⟩
  smul_mem' := fun c _ ⟨hx, a, ha⟩ ↦ ⟨Submodule.smul_mem _ c hx, c * a,
    by push_cast; rw [ha, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]⟩

/-- Membership characterization of `kerPairingSubmodule`. -/
theorem mem_kerPairingSubmodule_iff (x : V) :
    x ∈ kerPairingSubmodule L β ↔ x ∈ L.carrier ∧ ∃ z : ℤ, (z : ℚ) = L.form x β := (Iff.rfl)

/-- `kerPairingSubmodule L β` is a sublattice of `L.carrier`. -/
theorem kerPairingSubmodule_le_carrier : kerPairingSubmodule L β ≤ L.carrier := fun _ hx ↦ hx.1

instance instIsFullLatticeKerPairingSubmodule : (kerPairingSubmodule L β).IsFullLattice ℚ := by
  obtain ⟨n, hn_pos, hn_mem⟩ := exists_pos_zsmul_mem_carrier L β
  refine Submodule.IsFullLattice.of_nsmul_mem_of_nsmul_mem hn_pos.ne' (fun v hv ↦ ?_)
    (fun v hv ↦ nsmul_mem hv.1 n)
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (L.form_mem_one ⟨v, hv⟩ ⟨(n : ℤ) • β, hn_mem⟩)
  refine ⟨nsmul_mem hv n, z, ?_⟩; rw [eq_intCast] at hz
  rw [hz, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
    show L.form v ((n : ℤ) • β) = (n : ℚ) * L.form v β by
      rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast]]

instance instIsLatticeKerPairingSubmodule : (kerPairingSubmodule L β).IsLattice ℚ :=
  (instIsFullLatticeKerPairingSubmodule L β).toIsLattice

/-- The carrier `L_β ⊔ ℤ ∙ β` of the vector neighbor lattice `L^{[β]}`. -/
def vectorNeighborCarrier : Submodule ℤ V := kerPairingSubmodule L β ⊔ Submodule.span ℤ {β}

/-- Definitional expansion of `vectorNeighborCarrier`. -/
theorem vectorNeighborCarrier_def :
    vectorNeighborCarrier L β = kerPairingSubmodule L β ⊔ Submodule.span ℤ {β} := (rfl)

/-- Membership characterization of `vectorNeighborCarrier`. -/
theorem mem_vectorNeighborCarrier_iff (x : V) :
    x ∈ vectorNeighborCarrier L β ↔
      ∃ y ∈ kerPairingSubmodule L β, ∃ k : ℤ, y + k • β = x := by
  simp only [vectorNeighborCarrier_def, Submodule.mem_sup, Submodule.mem_span_singleton]
  exact ⟨fun ⟨y, hy, _, ⟨k, rfl⟩, h⟩ ↦ ⟨y, hy, k, h⟩,
    fun ⟨y, hy, k, h⟩ ↦ ⟨y, hy, k • β, ⟨k, rfl⟩, h⟩⟩

instance instIsFullLatticeVectorNeighborCarrier :
    (vectorNeighborCarrier L β).IsFullLattice ℚ :=
  Submodule.IsFullLattice.of_le_of_fg ℚ (M := kerPairingSubmodule L β) le_sup_left
    ((Submodule.IsLattice.fg ℚ (kerPairingSubmodule L β)).sup (Submodule.fg_span_singleton β))

instance instIsLatticeVectorNeighborCarrier : (vectorNeighborCarrier L β).IsLattice ℚ :=
  (instIsFullLatticeVectorNeighborCarrier L β).toIsLattice

private theorem kerPairing_sup_span_integral (ℓ : ℕ)
    (hnorm : ∃ m : ℤ, (m : ℚ) = (ℓ : ℚ) * L.form β β) :
    kerPairingSubmodule L β ⊔ Submodule.span ℤ {(ℓ : ℤ) • β} ≤
      L.form.dualSubmodule (kerPairingSubmodule L β ⊔ Submodule.span ℤ {(ℓ : ℤ) • β}) := by
  obtain ⟨m, hm⟩ := hnorm; intro x hx; rw [LinearMap.BilinForm.mem_dualSubmodule]; intro y hy
  obtain ⟨a, ha, _, hs, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨ka, rfl⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨b, hb, _, ht, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨kb, rfl⟩ := Submodule.mem_span_singleton.mp ht
  obtain ⟨z₀, hz₀⟩ := Submodule.mem_one.mp (L.form_mem_one ⟨a, ha.1⟩ ⟨b, hb.1⟩)
  obtain ⟨z₁, hz₁⟩ := ha.2; obtain ⟨z₂, hz₂⟩ := hb.2; rw [eq_intCast] at hz₀
  refine Submodule.mem_one.mpr
    ⟨z₀ + kb * (ℓ : ℤ) * z₁ + ka * (ℓ : ℤ) * z₂ + ka * kb * (ℓ : ℤ) * m, ?_⟩
  rw [eq_intCast]; simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    zsmul_eq_mul]; rw [L.isSymm.eq β b, ← hz₀, ← hz₁, ← hz₂]; push_cast
  linear_combination (ka : ℚ) * (kb : ℚ) * (ℓ : ℚ) * hm

/-- The vector neighbor lattice `L^{[β]}` with carrier `L_β + ℤ β` and ambient form `L.form`. -/
noncomputable def vectorNeighbor (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) : IntegralLattice V :=
  ofSubmodule (vectorNeighborCarrier L β) L.form L.isSymm <| by
    have h := kerPairing_sup_span_integral L β 1 (by simpa only [Nat.cast_one, one_mul] using hnorm)
    simpa only [vectorNeighborCarrier_def, Nat.cast_one, one_smul] using h

@[simp] theorem vectorNeighbor_carrier (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    (vectorNeighbor L β hnorm).carrier = vectorNeighborCarrier L β := ofSubmodule_carrier ..

@[simp] theorem vectorNeighbor_form (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    (vectorNeighbor L β hnorm).form = L.form := ofSubmodule_form ..
end Core

/-- If `L` is even and `L.form β β ∈ 2ℤ`, then `vectorNeighbor L β hnorm` is even. -/
theorem isEven_vectorNeighbor {L : IntegralLattice V} (heven : L.IsEven) {β : V}
    (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) (hnorm2 : ∃ m : ℤ, L.form β β = 2 * (m : ℚ)) :
    (vectorNeighbor L β hnorm).IsEven := by
  obtain ⟨m, hm⟩ := hnorm2; rw [isEven_iff_forall_norm]; rintro ⟨x, hx⟩
  rw [vectorNeighbor_carrier, mem_vectorNeighborCarrier_iff] at hx
  obtain ⟨y, hy, k, rfl⟩ := hx; obtain ⟨zy, hzy⟩ := heven.exists_norm_eq_two_mul ⟨y, hy.1⟩
  obtain ⟨zp, hzp⟩ := hy.2; refine ⟨zy + k * zp + k ^ 2 * m, ?_⟩
  rw [norm_apply, vectorNeighbor_form]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
  rw [L.isSymm.eq β y, ← norm_apply L y, hzy, ← hzp, hm]; push_cast; ring

omit [Module ℚ V] in
private theorem zsmul_mem_iff_relIndex_sup_span_dvd (M : Submodule ℤ V) (β : V) (m : ℤ) :
    m • β ∈ M ↔
      ((M.toAddSubgroup.relIndex (M ⊔ Submodule.span ℤ {β}).toAddSubgroup : ℕ) : ℤ) ∣ m := by
  set S : Submodule ℤ V := M ⊔ Submodule.span ℤ {β}
  let βS : S := ⟨β, Submodule.mem_sup_right (Submodule.mem_span_singleton_self β)⟩
  let f : ℤ →ₗ[ℤ] ↥S ⧸ M.submoduleOf S :=
    (M.submoduleOf S).mkQ.comp (LinearMap.toSpanSingleton ℤ S βS)
  have hsurj : Function.Surjective f := fun q ↦ Quotient.inductionOn' q fun x ↦ by
    obtain ⟨y, hy, _, hz, hxy⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz; refine ⟨k, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk x; rw [eq_comm, Submodule.Quotient.eq]
    change (x : V) - k • β ∈ M; rwa [← hxy, add_sub_cancel_right]
  let d : ℤ := Submodule.IsPrincipal.generator f.toAddMonoidHom.ker.toIntSubmodule
  have hd : f.toAddMonoidHom.ker = AddSubgroup.zmultiples d := by
    ext k; change k ∈ f.toAddMonoidHom.ker.toIntSubmodule ↔ k ∈ AddSubgroup.zmultiples d
    rw [← Submodule.IsPrincipal.span_singleton_generator f.toAddMonoidHom.ker.toIntSubmodule,
      Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
  have hd_eq : d.natAbs = M.toAddSubgroup.relIndex S.toAddSubgroup := by
    rw [← Int.index_zmultiples d, ← hd, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f.toAddMonoidHom hsurj).toEquiv,
      AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    exact Nat.card_congr (AddSubgroup.quotientEquivOfEq (Submodule.toAddSubgroup_submoduleOf M S))
  have hm_ker : m • β ∈ M ↔ m ∈ f.toAddMonoidHom.ker := by
    change m • β ∈ M ↔ Submodule.Quotient.mk (p := M.submoduleOf S) (m • βS) = 0
    rw [Submodule.Quotient.mk_eq_zero]; rfl
  rw [hm_ker, hd, AddSubgroup.mem_zmultiples_iff, ← hd_eq, Int.natAbs_dvd]
  simp only [smul_eq_mul, dvd_iff_exists_eq_mul_left, eq_comm]

private theorem zsmul_mem_carrier_iff_dvd_of_exact_order (L : IntegralLattice V) {β : V} {n : ℕ}
    (hn_pos : 0 < n) (hn_mem : (n : ℤ) • β ∈ L.carrier)
    (hmin : ∀ k : ℕ, 0 < k → k < n → (k : ℤ) • β ∉ L.carrier) (m : ℤ) :
    m • β ∈ L.carrier ↔ (n : ℤ) ∣ m := by
  refine ⟨fun hm ↦ ?_,
    fun ⟨q, hq⟩ ↦ by rw [hq, mul_comm, mul_smul]; exact Submodule.smul_mem _ q hn_mem⟩
  have hrem : (m % (n : ℤ)) • β ∈ L.carrier := by
    rw [show m % (n : ℤ) = m - (n : ℤ) * (m / (n : ℤ)) by linarith [Int.mul_ediv_add_emod m n],
      sub_smul, mul_comm, mul_smul]; exact sub_mem hm (Submodule.smul_mem _ _ hn_mem)
  have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn_pos.ne')
  have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn_pos)
  by_contra hndvd; have : m % (n : ℤ) ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
  exact hmin (m % (n : ℤ)).toNat (by omega) (by omega) ((Int.toNat_of_nonneg h0).symm ▸ hrem)

/-- For any nondegenerate lattice `L` and `β : V`, `(L_β)* = L* ⊔ ℤ ∙ β`. -/
theorem dualSubmodule_kerPairingSubmodule (L : IntegralLattice V) [L.IsNondegenerate] (β : V) :
    L.form.dualSubmodule (kerPairingSubmodule L β) = L.dualCarrier ⊔ Submodule.span ℤ {β} := by
  have : (L.dualCarrier ⊔ Submodule.span ℤ {β}).IsFullLattice ℚ :=
    Submodule.IsFullLattice.of_le_of_fg ℚ (M := L.dualCarrier) le_sup_left
      ((Submodule.IsLattice.fg ℚ L.dualCarrier).sup (Submodule.fg_span_singleton β))
  have : Module.Free ℤ ↥(L.dualCarrier ⊔ Submodule.span ℤ {β}) := Submodule.IsLattice.free ℚ _
  have hdual_sup : L.form.dualSubmodule (L.dualCarrier ⊔ Submodule.span ℤ {β}) =
      kerPairingSubmodule L β := by
    ext x; rw [LinearMap.BilinForm.mem_dualSubmodule, mem_kerPairingSubmodule_iff]
    refine ⟨fun hx ↦ ⟨(L.forall_form_mem_one_dualCarrier_iff x).mp fun y hy ↦
        hx y (Submodule.mem_sup_left hy), ?_⟩, fun ⟨hxL, z, hz⟩ y hy ↦ ?_⟩
    · obtain ⟨z, hz⟩ := Submodule.mem_one.mp
        (hx β (Submodule.mem_sup_right (Submodule.mem_span_singleton_self β)))
      exact ⟨z, by simpa only [eq_intCast] using hz⟩
    · obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hb; rw [map_add, map_zsmul]
      exact add_mem ((L.forall_form_mem_one_dualCarrier_iff x).mpr hxL a ha)
        (Submodule.smul_mem _ k (Submodule.mem_one.mpr ⟨z, by simpa only [eq_intCast] using hz⟩))
  have hdd := LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule L.form L.form_nondegenerate
    (L.dualCarrier ⊔ Submodule.span ℤ {β})
  rwa [L.form_flip, hdual_sup] at hdd

/-- In any nondegenerate lattice `L`, `[L : L_β] = [L* + ℤ β : L*]`. -/
theorem relIndex_kerPairingSubmodule_eq_relIndex_dualCarrier_sup (L : IntegralLattice V)
    [L.IsNondegenerate] (β : V) :
    (kerPairingSubmodule L β).toAddSubgroup.relIndex L.carrier.toAddSubgroup =
      L.dualCarrier.toAddSubgroup.relIndex
        (L.dualCarrier ⊔ Submodule.span ℤ {β}).toAddSubgroup := by
  let K := L.restrictFull (kerPairingSubmodule L β) (kerPairingSubmodule_le_carrier L β)
  set idxL := (kerPairingSubmodule L β).toAddSubgroup.relIndex L.carrier.toAddSubgroup
  have hKdisc1 : K.discriminant = L.discriminant * idxL ^ 2 := by
    have h := K.discriminant_eq_mul_relIndex_sq L (L.restrictFull_form _ _)
      (by rw [L.restrictFull_carrier]; exact kerPairingSubmodule_le_carrier L β)
    rwa [L.restrictFull_carrier] at h
  have hdisc_rel (M : IntegralLattice V) [M.IsNondegenerate] :
      M.discriminant = M.carrier.toAddSubgroup.relIndex M.dualCarrier.toAddSubgroup := by
    rw [← M.natCard_discriminantGroup, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    refine (Nat.card_congr
      (Submodule.quotEquivOfEq _ _ M.carrierInDual_eq_submoduleOf).toEquiv).trans ?_
    exact Nat.card_congr (AddSubgroup.quotientEquivOfEq
      (Submodule.toAddSubgroup_submoduleOf M.carrier M.dualCarrier))
  have hKdisc2 : K.discriminant = idxL * L.discriminant * L.dualCarrier.toAddSubgroup.relIndex
      (L.dualCarrier ⊔ Submodule.span ℤ {β}).toAddSubgroup := by
    rw [hdisc_rel K, hdisc_rel L, dualCarrier, L.restrictFull_form, L.restrictFull_carrier,
      dualSubmodule_kerPairingSubmodule L β]
    have h1 : (kerPairingSubmodule L β).toAddSubgroup ≤ L.carrier.toAddSubgroup :=
      kerPairingSubmodule_le_carrier L β
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (h1.trans L.le_dualCarrier)
        ((Submodule.toAddSubgroup_le _ _).mpr le_sup_left),
      ← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 L.le_dualCarrier]
  have hidx0 : idxL ≠ 0 := Submodule.IsFullLattice.relIndex_ne_zero
  exact mul_left_cancel₀ (mul_ne_zero (L.discriminant_pos_iff.mpr L.form_nondegenerate).ne' hidx0)
    (by linarith [hKdisc1.symm.trans hKdisc2, pow_two idxL])

/-- For a nondegenerate lattice `L`, `m • β ∈ L.dualCarrier` iff `[L : L_β] ∣ m`. -/
theorem zsmul_mem_dualCarrier_iff_relIndex_kerPairingSubmodule_dvd (L : IntegralLattice V)
    [L.IsNondegenerate] (β : V) (m : ℤ) :
    m • β ∈ L.dualCarrier ↔
      (((kerPairingSubmodule L β).toAddSubgroup.relIndex L.carrier.toAddSubgroup : ℕ) : ℤ) ∣ m := by
  rw [relIndex_kerPairingSubmodule_eq_relIndex_dualCarrier_sup L β]
  exact zsmul_mem_iff_relIndex_sup_span_dvd L.dualCarrier β m

section ExactOrder
variable {L : IntegralLattice V} {β : V} {n : ℕ}
  (hn_pos : 0 < n) (hn_mem : (n : ℤ) • β ∈ L.carrier)
  (hmin : ∀ k : ℕ, 0 < k → k < n → (k : ℤ) • β ∉ L.carrier)
include hn_pos hn_mem hmin
omit hn_pos hmin in
private theorem nsmul_mem_kerPairingSubmodule (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    (n : ℤ) • β ∈ kerPairingSubmodule L β :=
  let ⟨m, hm⟩ := hnorm; ⟨hn_mem, (n : ℤ) * m,
    by rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, ← hm]; push_cast; ring⟩

/-- The intersection of `L.carrier` and `vectorNeighborCarrier L β` is `kerPairingSubmodule L β`. -/
theorem carrier_inf_vectorNeighborCarrier (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    L.carrier ⊓ vectorNeighborCarrier L β = kerPairingSubmodule L β := by
  refine le_antisymm ?_ (le_inf (kerPairingSubmodule_le_carrier L β) le_sup_left)
  rintro x ⟨hxL, hxN⟩; obtain ⟨y, hy, k, rfl⟩ := (mem_vectorNeighborCarrier_iff L β x).mp hxN
  obtain ⟨q, rfl⟩ := (zsmul_mem_carrier_iff_dvd_of_exact_order L hn_pos hn_mem hmin k).mp
    (by simpa only [add_sub_cancel_left] using sub_mem hxL hy.1)
  rw [mul_comm, mul_smul]
  exact add_mem hy (Submodule.smul_mem _ q (nsmul_mem_kerPairingSubmodule hn_mem hnorm))

/-- If `n` is the exact order of `β` mod `L.carrier` and `L.form β β ∈ ℤ`, `[L^{[β]} : L_β] = n`. -/
theorem relIndex_kerPairingSubmodule_right (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    (kerPairingSubmodule L β).toAddSubgroup.relIndex
        (vectorNeighborCarrier L β).toAddSubgroup = n := by
  have hiff := zsmul_mem_iff_relIndex_sup_span_dvd (kerPairingSubmodule L β) β
  exact Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp ((hiff n).mp (nsmul_mem_kerPairingSubmodule hn_mem hnorm)))
    (Int.natCast_dvd_natCast.mp ((zsmul_mem_carrier_iff_dvd_of_exact_order L hn_pos hn_mem hmin
      _).mp ((hiff _).mpr dvd_rfl).1))

/-- When `L` is unimodular and `n` is the exact order of `β` modulo `L.carrier`, `[L : L_β] = n`. -/
theorem relIndex_kerPairingSubmodule_left (hL : L.IsUnimodular) :
    (kerPairingSubmodule L β).toAddSubgroup.relIndex L.carrier.toAddSubgroup = n := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hiff (m : ℤ) : m • β ∈ L.carrier ↔
      (((kerPairingSubmodule L β).toAddSubgroup.relIndex L.carrier.toAddSubgroup : ℕ) : ℤ) ∣ m :=
    (by rw [L.isUnimodular_def.mp hL] : m • β ∈ L.carrier ↔ m • β ∈ L.dualCarrier).trans
      (zsmul_mem_dualCarrier_iff_relIndex_kerPairingSubmodule_dvd L β m)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp ((hiff n).mp hn_mem))
    (Int.natCast_dvd_natCast.mp ((zsmul_mem_carrier_iff_dvd_of_exact_order L hn_pos hn_mem hmin
      _).mp ((hiff _).mpr dvd_rfl)))

/-- When `L` is unimodular, `L.form β β ∈ ℤ`, and `n` is the exact order of `β` mod `L.carrier`,
`vectorNeighbor L β hnorm` is a Kneser `n`-neighbor of `L`. -/
theorem isNeighbor_vectorNeighbor (hL : L.IsUnimodular) (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    L.IsNeighbor (vectorNeighbor L β hnorm) n where
  form_eq := (vectorNeighbor_form L β hnorm).symm
  relIndex_inf_left := by
    rw [vectorNeighbor_carrier, carrier_inf_vectorNeighborCarrier hn_pos hn_mem hmin hnorm]
    exact relIndex_kerPairingSubmodule_left hn_pos hn_mem hmin hL
  relIndex_inf_right := by
    rw [vectorNeighbor_carrier, carrier_inf_vectorNeighborCarrier hn_pos hn_mem hmin hnorm]
    exact relIndex_kerPairingSubmodule_right hn_pos hn_mem hmin hnorm

/-- The Kneser vector neighbor of a unimodular lattice is unimodular. -/
theorem isUnimodular_vectorNeighbor (hL : L.IsUnimodular)
    (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) : (vectorNeighbor L β hnorm).IsUnimodular :=
  (isNeighbor_vectorNeighbor hn_pos hn_mem hmin hL hnorm).isUnimodular hL
end ExactOrder

/-- Any self-isometry `τ` of `L` fixing `β` descends to a self-isometry of `vectorNeighbor L β`. -/
noncomputable def vectorNeighborIsometry (L : IntegralLattice V) (τ : Isometry L L) {β : V}
    (hβ : τ β = β) (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) :
    Isometry (vectorNeighbor L β hnorm) (vectorNeighbor L β hnorm) where
  toIsometryEquiv :=
    { toLinearEquiv := (τ : V ≃ₗ[ℚ] V)
      map_app' := fun x y ↦ by rw [vectorNeighbor_form]; exact τ.map_app x y }
  map_carrier := by
    have hβ' : τ.symm β = β := by conv_lhs => rw [← hβ]; exact τ.symm_apply_apply β
    have hker : (kerPairingSubmodule L β).map (τ.toLinearEquiv.restrictScalars ℤ).toLinearMap =
        kerPairingSubmodule L β := by
      ext x; simp only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv,
        mem_kerPairingSubmodule_iff]
      exact ⟨fun ⟨y, ⟨hyL, z, hz⟩, hyx⟩ ↦ hyx ▸ ⟨(τ.apply_mem_carrier_iff y).mpr hyL, z,
          by rw [hz, ← τ.map_app y β, hβ]⟩,
        fun ⟨hxL, z, hz⟩ ↦ ⟨τ.symm x, ⟨(τ.symm.apply_mem_carrier_iff x).mpr hxL, z,
          by rw [hz, ← τ.symm.map_app x β, hβ']⟩, τ.apply_symm_apply x⟩⟩
    rw [vectorNeighbor_carrier, vectorNeighborCarrier_def, Submodule.map_sup, hker,
      Submodule.map_span, Set.image_singleton]; simp [hβ]

@[simp] theorem vectorNeighborIsometry_apply (L : IntegralLattice V) (τ : Isometry L L) {β : V}
    (hβ : τ β = β) (hnorm : ∃ m : ℤ, (m : ℚ) = L.form β β) (x : V) :
    vectorNeighborIsometry L τ hβ hnorm x = τ x := (rfl)

section KerPairingSupSpan
variable (F : IntegralLattice V) (β : V) (ℓ : ℕ)
  (hnorm : ∃ m : ℤ, (m : ℚ) = (ℓ : ℚ) * F.form β β)
instance instIsFullLatticeKerPairingSupSpan :
    (kerPairingSubmodule F β ⊔ Submodule.span ℤ {(ℓ : ℤ) • β}).IsFullLattice ℚ :=
  Submodule.IsFullLattice.of_le_of_fg ℚ (M := kerPairingSubmodule F β) le_sup_left
    ((Submodule.IsLattice.fg ℚ (kerPairingSubmodule F β)).sup
      (Submodule.fg_span_singleton _))

instance instIsLatticeKerPairingSupSpan :
    (kerPairingSubmodule F β ⊔ Submodule.span ℤ {(ℓ : ℤ) • β}).IsLattice ℚ :=
  (instIsFullLatticeKerPairingSupSpan F β ℓ).toIsLattice

/-- The integral lattice `F_β + ℤ (ℓ β)` inside `(V, F.form)` when `ℓ * F.form β β ∈ ℤ`. -/
noncomputable def kerPairingSupSpanLattice : IntegralLattice V :=
  ofSubmodule (kerPairingSubmodule F β ⊔ Submodule.span ℤ {(ℓ : ℤ) • β}) F.form F.isSymm
    (kerPairing_sup_span_integral F β ℓ hnorm)

@[simp] theorem kerPairingSupSpanLattice_carrier :
    (kerPairingSupSpanLattice F β ℓ hnorm).carrier =
      kerPairingSubmodule F β ⊔ Submodule.span ℤ {(ℓ : ℤ) • β} := ofSubmodule_carrier ..

@[simp] theorem kerPairingSupSpanLattice_form :
    (kerPairingSupSpanLattice F β ℓ hnorm).form = F.form := ofSubmodule_form ..

instance instIsNondegenerateKerPairingSupSpanLattice [F.IsNondegenerate] :
    (kerPairingSupSpanLattice F β ℓ hnorm).IsNondegenerate :=
  ⟨by rw [kerPairingSupSpanLattice_form]; exact F.form_nondegenerate⟩

/-- Exact description of the dual carrier of `kerPairingSupSpanLattice F β ℓ hnorm`. -/
theorem dualCarrier_kerPairingSupSpanLattice [F.IsNondegenerate] :
    (kerPairingSupSpanLattice F β ℓ hnorm).dualCarrier =
      (F.dualCarrier ⊓ F.form.dualSubmodule (Submodule.span ℤ {(ℓ : ℤ) • β})) ⊔
        Submodule.span ℤ {β} := by
  have h1 : (kerPairingSupSpanLattice F β ℓ hnorm).dualCarrier =
      F.form.dualSubmodule (kerPairingSubmodule F β) ⊓
        F.form.dualSubmodule (Submodule.span ℤ {(ℓ : ℤ) • β}) := by
    ext u; simp only [dualCarrier, kerPairingSupSpanLattice_form, kerPairingSupSpanLattice_carrier,
      Submodule.mem_inf, LinearMap.BilinForm.mem_dualSubmodule]
    refine ⟨fun hu ↦ ⟨fun v hv ↦ hu v (Submodule.mem_sup_left hv),
        fun v hv ↦ hu v (Submodule.mem_sup_right hv)⟩, fun ⟨hL, hR⟩ v hv ↦ ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]; exact add_mem (hL a ha) (hR b hb)
  have hβ : Submodule.span ℤ {β} ≤ F.form.dualSubmodule (Submodule.span ℤ {(ℓ : ℤ) • β}) := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      LinearMap.BilinForm.mem_dualSubmodule]
    intro v hv; obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hv; obtain ⟨m, hm⟩ := hnorm
    exact Submodule.mem_one.mpr ⟨k * m, by
      rw [eq_intCast, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; rw [← hm]⟩
  rw [h1, dualSubmodule_kerPairingSubmodule F β, sup_comm, sup_comm _ (Submodule.span ℤ {β})]
  exact sup_inf_assoc_of_le F.dualCarrier hβ
end KerPairingSupSpan

/-- Every vector in the image of `L.restrictMap (fixedSubmodule L τ)` is fixed by `τ`. -/
theorem apply_restrictMap_fixedSubmodule (L : IntegralLattice V) (τ : Isometry L L)
    (β' : ℚ ⊗[ℤ] fixedSubmodule L τ) :
    τ (L.restrictMap (fixedSubmodule L τ) β') = L.restrictMap (fixedSubmodule L τ) β' :=
  apply_eq_self_of_mem_ambientSpan_fixedSubmodule L τ
    (L.range_restrictMap_eq_ambientSpan (fixedSubmodule L τ) ▸ LinearMap.mem_range_self _ β')

/-- Integrality of the squared norm transfers from `fixedLattice L τ` to `L` along `restrictMap`. -/
theorem exists_int_form_restrictMap (L : IntegralLattice V) (τ : Isometry L L)
    (β' : ℚ ⊗[ℤ] fixedSubmodule L τ) (h : ∃ m : ℤ, (m : ℚ) = (fixedLattice L τ).form β' β') :
    ∃ m : ℤ, (m : ℚ) = L.form (L.restrictMap (fixedSubmodule L τ) β')
      (L.restrictMap (fixedSubmodule L τ) β') := by
  rwa [L.form_restrictMap (fixedSubmodule L τ), ← fixedLattice_def]

private noncomputable def fixedLatticeVectorNeighborIsometryAux (L : IntegralLattice V)
    (τ : Isometry L L) (β' : ℚ ⊗[ℤ] fixedSubmodule L τ)
    (M : IntegralLattice (ℚ ⊗[ℤ] fixedSubmodule L τ)) (N : IntegralLattice V) (τ' : Isometry N N)
    (hMc : M.carrier = vectorNeighborCarrier (fixedLattice L τ) β')
    (hMf : M.form = (fixedLattice L τ).form)
    (hNc : N.carrier = vectorNeighborCarrier L (L.restrictMap (fixedSubmodule L τ) β'))
    (hNf : N.form = L.form) (hτ' : ∀ x, τ' x = τ x) :
    Isometry M (N.restrict (fixedSubmodule N τ')) :=
  let βv := L.restrictMap (fixedSubmodule L τ) β'
  let e1Hom : M →ₗ[ℤ] fixedSubmodule N τ' :=
    { toFun := fun z ↦ ⟨⟨L.restrictMap (fixedSubmodule L τ) z.1, by
        rw [hNc]; obtain ⟨u, hu, k, huz⟩ :=
          (mem_vectorNeighborCarrier_iff (fixedLattice L τ) β' z.1).mp (hMc ▸ z.2)
        obtain ⟨s, hs⟩ := (L.mem_restrict_carrier_iff _ _).mp hu.1; obtain ⟨m, hm⟩ := hu.2
        exact (mem_vectorNeighborCarrier_iff L βv _).mpr ⟨L.restrictMap _ u,
          ⟨by rw [← hs, restrictMap_tmul, one_smul]; exact s.1.2,
            ⟨m, by rw [hm]; exact (L.form_restrictMap _ u β').symm⟩⟩, k,
          by rw [← huz, map_add, map_zsmul]⟩⟩,
        by rw [mem_fixedSubmodule_iff, hτ']; exact apply_restrictMap_fixedSubmodule L τ z.1⟩
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add _ a.1 b.1))
      map_smul' := fun c a ↦ Subtype.ext (Subtype.ext (map_zsmul _ c a.1)) }
  let e1 := LinearEquiv.ofBijective e1Hom
    ⟨fun _ _ h ↦ Subtype.ext (L.restrictMap_injective _ (congrArg (fun w ↦ (w.1 : V)) h)),
      fun w ↦ by
        obtain ⟨y, hy, k, hyk⟩ := (mem_vectorNeighborCarrier_iff L βv _).mp
          (show (w.1 : V) ∈ vectorNeighborCarrier L βv by rw [← hNc]; exact w.1.2)
        let yS : fixedSubmodule L τ := ⟨⟨y, hy.1⟩, by
          change τ y = y; rw [show y = (w.1 : V) - k • βv by rw [← hyk, add_sub_cancel_right],
            map_sub, map_zsmul, (hτ' (w.1 : V)).symm.trans w.2,
            apply_restrictMap_fixedSubmodule L τ β']⟩
        have hy_eq : L.restrictMap _ (1 ⊗ₜ[ℤ] yS) = y := by rw [restrictMap_tmul, one_smul]
        refine ⟨⟨1 ⊗ₜ[ℤ] yS + k • β', ?_⟩, Subtype.ext (Subtype.ext <| by
          change L.restrictMap _ _ = _; rw [map_add, map_zsmul, hy_eq, hyk])⟩
        rw [hMc, mem_vectorNeighborCarrier_iff]; obtain ⟨m, hm⟩ := hy.2
        exact ⟨1 ⊗ₜ[ℤ] yS, ⟨(L.mem_restrict_carrier_iff _ _).mpr ⟨yS, rfl⟩,
          ⟨m, by rw [hm, ← hy_eq]; exact L.form_restrictMap _ _ β'⟩⟩, k, rfl⟩⟩
  Isometry.ofCarrierEquiv (e1.trans (N.restrictCarrierEquiv (fixedSubmodule N τ'))) fun a b ↦ by
    apply Int.cast_injective (α := ℚ)
    rw [(N.restrict (fixedSubmodule N τ')).integralForm_cast, M.integralForm_cast]
    change (N.restrict _).form (N.restrictCarrierEquiv _ (e1 a)).1
      (N.restrictCarrierEquiv _ (e1 b)).1 = M.form a.1 b.1
    rw [← N.form_restrictMap (fixedSubmodule N τ'), hMf, hNf]
    simp only [coe_restrictCarrierEquiv_apply, restrictMap_tmul, one_smul]
    exact L.form_restrictMap (fixedSubmodule L τ) a.1 b.1

/-- The fixed sublattice of `vectorNeighbor L (L.restrictMap _ β')` is isometric to
`vectorNeighbor (fixedLattice L τ) β' hnorm_F`. -/
noncomputable def fixedLatticeVectorNeighborIsometry (L : IntegralLattice V) (τ : Isometry L L)
    (β' : ℚ ⊗[ℤ] fixedSubmodule L τ)
    (hnorm_F : ∃ m : ℤ, (m : ℚ) = (fixedLattice L τ).form β' β') :
    Isometry (vectorNeighbor (fixedLattice L τ) β' hnorm_F)
      (fixedLattice
        (vectorNeighbor L (L.restrictMap (fixedSubmodule L τ) β')
          (exists_int_form_restrictMap L τ β' hnorm_F))
        (vectorNeighborIsometry L τ (apply_restrictMap_fixedSubmodule L τ β')
          (exists_int_form_restrictMap L τ β' hnorm_F))) :=
  fixedLatticeVectorNeighborIsometryAux L τ β' _ _ _ (vectorNeighbor_carrier _ _ _)
    (vectorNeighbor_form _ _ _) (vectorNeighbor_carrier _ _ _) (vectorNeighbor_form _ _ _)
    (vectorNeighborIsometry_apply L τ _ _)

section ScaledDualDuality
variable (F : IntegralLattice V) [F.IsNondegenerate] {ℓ : ℕ}
  {hint : ∀ x ∈ F.dualCarrier, ∀ y ∈ F.dualCarrier, ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * F.form x y}
  (φ : Isometry (scaledDual F ℓ hint) F) (β : V)
  (hnorm : ∃ m : ℤ, (m : ℚ) = (ℓ : ℚ) * F.form β β)
include hnorm in
/-- An isometry `φ : scaledDual F ℓ hint ≃ F` transfers `ℓ`-scaled norm integrality of `β` to
norm integrality of `φ β` in `F`. -/
theorem exists_int_form_isometry_scaledDual : ∃ m : ℤ, (m : ℚ) = F.form (φ β) (φ β) := by
  simpa only [φ.map_app, scaledDual_form, LinearMap.smul_apply, smul_eq_mul] using hnorm

/-- `φ : scaledDual F ℓ hint ≃ F` maps `(F_β + ℤ (ℓ β))*` onto
`vectorNeighborCarrier F (φ β)`. -/
theorem map_dualCarrier_kerPairingSupSpanLattice :
    (kerPairingSupSpanLattice F β ℓ hnorm).dualCarrier.map
        (φ.toLinearEquiv.restrictScalars ℤ).toLinearMap =
      vectorNeighborCarrier F (φ β) := by
  rw [dualCarrier_kerPairingSupSpanLattice F β ℓ hnorm, Submodule.map_sup,
    vectorNeighborCarrier_def]; congr 1
  · ext w; simp only [Submodule.mem_map, Submodule.mem_inf, LinearEquiv.restrictScalars_toLinearMap,
      LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv,
      mem_kerPairingSubmodule_iff]
    refine ⟨fun ⟨a, ⟨ha_d, ha_p⟩, haw⟩ ↦ haw ▸ ⟨(φ.apply_mem_carrier_iff a).mpr
      (by rwa [scaledDual_carrier]), ?_⟩,
      fun ⟨hwF, z, hz⟩ ↦ ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩⟩
    · rw [LinearMap.BilinForm.mem_dualSubmodule] at ha_p
      obtain ⟨z, hz⟩ := Submodule.mem_one.mp
        (ha_p ((ℓ : ℤ) • β) (Submodule.mem_span_singleton_self _))
      rw [eq_intCast, map_zsmul, zsmul_eq_mul, Int.cast_natCast] at hz
      exact ⟨z, by rw [hz, φ.map_app, scaledDual_form, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul]⟩
    · have h := (φ.symm.apply_mem_carrier_iff w).mpr hwF; rwa [scaledDual_carrier] at h
    · rw [LinearMap.BilinForm.mem_dualSubmodule]; intro v hv
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hpair : (ℓ : ℚ) * F.form (φ.symm w) β = F.form w (φ β) := by
        simpa only [φ.apply_symm_apply, scaledDual_form, LinearMap.smul_apply,
          smul_eq_mul] using (φ.map_app (φ.symm w) β).symm
      exact Submodule.mem_one.mpr ⟨k * z, by
        rw [eq_intCast, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; push_cast
        rw [hz, ← hpair]⟩
  · rw [Submodule.map_span, Set.image_singleton]; rfl

include φ in
/-- The `ℓ`-scaled form on `(F_β + ℤ (ℓ β))*` is integer-valued whenever `scaledDual F ℓ ≃ F`. -/
theorem scaledDual_kerPairingSupSpanLattice_integral :
    ∀ x ∈ (kerPairingSupSpanLattice F β ℓ hnorm).dualCarrier,
      ∀ y ∈ (kerPairingSupSpanLattice F β ℓ hnorm).dualCarrier,
        ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * (kerPairingSupSpanLattice F β ℓ hnorm).form x y := by
  intro x hx y hy
  have hmem (u : V) (hu : u ∈ (kerPairingSupSpanLattice F β ℓ hnorm).dualCarrier) :
      φ u ∈ (vectorNeighbor F (φ β) (exists_int_form_isometry_scaledDual F φ β hnorm)).carrier :=
    by rw [vectorNeighbor_carrier, ← map_dualCarrier_kerPairingSupSpanLattice F φ β hnorm]
       exact ⟨u, hu, rfl⟩
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp
    ((vectorNeighbor F (φ β) _).form_mem_one ⟨φ x, hmem x hx⟩ ⟨φ y, hmem y hy⟩)
  rw [eq_intCast] at hz; refine ⟨z, ?_⟩; rw [kerPairingSupSpanLattice_form]
  simpa only [vectorNeighbor_form, φ.map_app, scaledDual_form, LinearMap.smul_apply,
    smul_eq_mul] using hz

/-- **Abstract `ℓ`-duality isometry on the fixed space**: `φ` induces an isometry from
`scaledDual (kerPairingSupSpanLattice F β ℓ hnorm) ℓ _` onto `vectorNeighbor F (φ β) _`. -/
noncomputable def scaledDualKerPairingSupSpanLatticeIsometry :
    Isometry (scaledDual (kerPairingSupSpanLattice F β ℓ hnorm) ℓ
        (scaledDual_kerPairingSupSpanLattice_integral F φ β hnorm))
      (vectorNeighbor F (φ β) (exists_int_form_isometry_scaledDual F φ β hnorm)) where
  toIsometryEquiv :=
    { toLinearEquiv := (φ : V ≃ₗ[ℚ] V)
      map_app' := fun x y ↦ by
        have h := φ.map_app x y; rw [scaledDual_form] at h
        rw [vectorNeighbor_form, scaledDual_form (kerPairingSupSpanLattice F β ℓ hnorm),
          kerPairingSupSpanLattice_form]; exact h }
  map_carrier := by
    rw [scaledDual_carrier, vectorNeighbor_carrier]
    exact map_dualCarrier_kerPairingSupSpanLattice F φ β hnorm
end ScaledDualDuality

section FixedDuality
variable (L : IntegralLattice V) (τ : Isometry L L) [(fixedLattice L τ).IsNondegenerate] {ℓ : ℕ}
  {hint : ∀ x ∈ (fixedLattice L τ).dualCarrier, ∀ y ∈ (fixedLattice L τ).dualCarrier,
    ∃ z : ℤ, (z : ℚ) = (ℓ : ℚ) * (fixedLattice L τ).form x y}
  (φ : Isometry (scaledDual (fixedLattice L τ) ℓ hint) (fixedLattice L τ))
  (β : ℚ ⊗[ℤ] fixedSubmodule L τ)
/-- **Abstract neighbor order theorem under `ℓ`-duality**: for `F := fixedLattice L τ` with
`φ : scaledDual F ℓ hint ≃ F`, `m • L.restrictMap _ (φ β) ∈ L` iff `[F : F_β] ∣ m`. -/
theorem zsmul_restrictMap_isometry_mem_carrier_iff (m : ℤ) :
    m • L.restrictMap (fixedSubmodule L τ) (φ β) ∈ L.carrier ↔
      (((kerPairingSubmodule (fixedLattice L τ) β).toAddSubgroup.relIndex
        (fixedLattice L τ).carrier.toAddSubgroup : ℕ) : ℤ) ∣ m := by
  have hmem_F : m • L.restrictMap (fixedSubmodule L τ) (φ β) ∈ L.carrier ↔
      m • φ β ∈ (fixedLattice L τ).carrier := by
    rw [← map_zsmul]; refine ⟨fun h ↦ (L.mem_restrict_carrier_iff _ _).mpr ⟨⟨⟨_, h⟩,
        apply_restrictMap_fixedSubmodule L τ _⟩,
      L.restrictMap_injective _ (by rw [restrictMap_tmul, one_smul])⟩, fun h ↦ ?_⟩
    obtain ⟨s, hs⟩ := (L.mem_restrict_carrier_iff _ _).mp h
    rw [← hs, restrictMap_tmul, one_smul]; exact s.1.2
  rw [hmem_F, ← map_zsmul, φ.apply_mem_carrier_iff, scaledDual_carrier]
  exact zsmul_mem_dualCarrier_iff_relIndex_kerPairingSubmodule_dvd (fixedLattice L τ) β m

/-- **Abstract `ℓ`-duality neighbor theorem**: identifies `√ℓ (F_β + ℤ (ℓ β))*` isometrically
with the fixed sublattice of the vector neighbor along
`L.restrictMap (fixedSubmodule L τ) (φ β)`. -/
noncomputable def dualityNeighborIsometry
    (hnorm : ∃ m : ℤ, (m : ℚ) = (ℓ : ℚ) * (fixedLattice L τ).form β β) :
    Isometry (scaledDual (kerPairingSupSpanLattice (fixedLattice L τ) β ℓ hnorm) ℓ
        (scaledDual_kerPairingSupSpanLattice_integral (fixedLattice L τ) φ β hnorm))
      (fixedLattice
        (vectorNeighbor L (L.restrictMap (fixedSubmodule L τ) (φ β))
          (exists_int_form_restrictMap L τ (φ β)
            (exists_int_form_isometry_scaledDual (fixedLattice L τ) φ β hnorm)))
        (vectorNeighborIsometry L τ (apply_restrictMap_fixedSubmodule L τ (φ β))
          (exists_int_form_restrictMap L τ (φ β)
            (exists_int_form_isometry_scaledDual (fixedLattice L τ) φ β hnorm)))) :=
  (scaledDualKerPairingSupSpanLatticeIsometry (fixedLattice L τ) φ β hnorm).trans
    (fixedLatticeVectorNeighborIsometry L τ (φ β)
      (exists_int_form_isometry_scaledDual (fixedLattice L τ) φ β hnorm))
end FixedDuality
end VectorNeighbor

/-! ## Root divisibility and orthogonal splitting -/

section RootDivisibility
/-- If `v ∈ K.carrier` has `K.form v v = 2`, `2 ≤ n`, and `(n : ℚ)⁻¹ • v ∈ K.dualCarrier`, then
`n = 2`, every `x ∈ K.carrier` decomposes uniquely as `k • v + w` (`k : ℤ`, `w ∈ K.carrier`,
`K.form w v = 0`), and `K.carrier` splits orthogonally as `ℤ ∙ v ⊥ (v^⊥ ∩ K)`. -/
theorem root_divisibility_eq_two_and_orthogonal_split (K : IntegralLattice V) {v : V}
    (hv_mem : v ∈ K.carrier) (hv : K.form v v = 2) {n : ℕ} (hn : 2 ≤ n)
    (hdiv : ((n : ℚ)⁻¹ • v) ∈ K.dualCarrier) :
    n = 2 ∧
      (∀ x ∈ K.carrier, ∃! p : ℤ × V, p.2 ∈ K.carrier ∧ K.form p.2 v = 0 ∧ x = p.1 • v + p.2) ∧
      Submodule.span ℤ {v} ⊔ (K.integralForm.orthogonal (Submodule.span ℤ {(⟨v, hv_mem⟩ : K)})).map
          K.carrier.subtype = K.carrier ∧
      Submodule.span ℤ {v} ⊓ (K.integralForm.orthogonal (Submodule.span ℤ {(⟨v, hv_mem⟩ : K)})).map
          K.carrier.subtype = ⊥ := by
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (hdiv v hv_mem)
  rw [eq_intCast, map_smul, LinearMap.smul_apply, smul_eq_mul, hv] at hz
  have hzn : (n : ℤ) * z = 2 := Int.cast_injective (α := ℚ)
    (by push_cast; rw [hz]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)])
  have hz0 : 0 < z := by nlinarith
  have hn_eq : n = 2 := Nat.le_antisymm (by nlinarith) hn; subst hn_eq
  have huniq : ∀ x ∈ K.carrier,
      ∃! p : ℤ × V, p.2 ∈ K.carrier ∧ K.form p.2 v = 0 ∧ x = p.1 • v + p.2 := by
    intro x hx; obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hdiv x hx)
    rw [eq_intCast, map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hk
    have hkvx : K.form v x = 2 * (k : ℚ) := by linarith
    refine ⟨(k, x - k • v), ⟨sub_mem hx (Submodule.smul_mem _ k hv_mem), by
      rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
        K.isSymm.eq x v, hkvx, hv]; ring, (add_sub_cancel (k • v) x).symm⟩, ?_⟩
    rintro ⟨k', w'⟩ ⟨_, hw'v, hxeq⟩
    have hk_eq : k' = k := Int.cast_injective (α := ℚ) <| by
      have h := congrArg (K.form · v) hxeq
      simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hv,
        hw'v, add_zero, K.isSymm.eq x v, hkvx] at h; linarith
    subst hk_eq; exact Prod.ext rfl (eq_sub_of_add_eq' hxeq.symm)
  refine ⟨rfl, huniq, le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      hv_mem)) (Submodule.map_subtype_le K.carrier _)) fun x hx ↦ ?_, ?_⟩
  · obtain ⟨⟨k, w⟩, ⟨hwK, hwv, rfl⟩, -⟩ := huniq x hx
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨k, rfl⟩))
      (Submodule.mem_sup_right ⟨⟨w, hwK⟩, ?_, rfl⟩)
    change ⟨w, hwK⟩ ∈ K.integralForm.orthogonal (Submodule.span ℤ {(⟨v, hv_mem⟩ : K)})
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; apply Int.cast_injective (α := ℚ)
    rw [K.integralForm_cast, Int.cast_zero, Submodule.coe_smul_of_tower, map_zsmul,
      LinearMap.smul_apply, zsmul_eq_mul, K.isSymm.eq v w, hwv, mul_zero]
  · rw [eq_bot_iff]; rintro x ⟨hxS, hxT⟩; obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hxS
    obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hxT
    have h0q : K.form v (k • v) = 0 := by
      have hc := K.integralForm_cast ⟨v, hv_mem⟩ w
      have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hw ⟨v, hv_mem⟩
        (Submodule.mem_span_singleton_self _)
      rw [h0, Int.cast_zero, show (w : V) = k • v from hw_eq] at hc; exact hc.symm
    rw [map_zsmul, zsmul_eq_mul, hv] at h0q
    simp [show k = 0 from Int.cast_injective (α := ℚ) (by push_cast; linarith)]
end RootDivisibility

/-! ## Internal non-vacuity checks -/

section Witnesses
private theorem isModular_unitLattice_fin_two_one : IsModular (unitLattice (Fin 2)) 1 := by
  have hu := (unitLattice (Fin 2)).isUnimodular_def.mp (isUnimodular_unitLattice (Fin 2))
  refine ⟨by decide, inferInstance, fun x hx y hy ↦ ?_, LinearEquiv.refl ℚ (Fin 2 → ℚ),
    by ext v; simp [hu], fun _ _ ↦ by simp⟩
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp
    ((unitLattice (Fin 2)).form_mem_one ⟨x, hu ▸ hx⟩ ⟨y, hu ▸ hy⟩)
  exact ⟨z, by simpa only [Nat.cast_one, one_mul, eq_intCast] using hz⟩

private theorem not_isModular_unitLattice_fin_two_two : ¬ IsModular (unitLattice (Fin 2)) 2 :=
  fun h ↦ by
    have hsq := h.discriminant_sq_eq; simp at hsq

private theorem isModular_two_smul_unitLattice_fin_two :
    IsModular ((2 : ℤ) • unitLattice (Fin 2)) 4 :=
  isModular_unitLattice_fin_two_one.smul (by decide : (2 : ℕ) ≠ 0)

private noncomputable def unitLatticeFinTwoSwap :
    Isometry (unitLattice (Fin 2)) (unitLattice (Fin 2)) where
  toIsometryEquiv :=
    { toFun := fun x i ↦ x (Equiv.swap (0 : Fin 2) 1 i)
      invFun := fun x i ↦ x (Equiv.swap (0 : Fin 2) 1 i)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ by ext i; simp
      right_inv := fun _ ↦ by ext i; simp
      map_app' := fun x y ↦ by
        simp only [unitLattice_form_apply, Fin.sum_univ_two, Equiv.swap_apply_left,
          Equiv.swap_apply_right]; ring }
  map_carrier := by
    ext x; simp only [Submodule.mem_map, LinearEquiv.restrictScalars_toLinearMap,
      LinearMap.restrictScalars_apply, mem_unitLattice_carrier_iff]
    exact ⟨fun ⟨_, hy, h⟩ i ↦ h ▸ hy (Equiv.swap 0 1 i),
      fun hx ↦ ⟨fun i ↦ x (Equiv.swap 0 1 i), fun i ↦ hx (Equiv.swap 0 1 i), by ext i; simp⟩⟩

private theorem unitLatticeFinTwoSwap_apply (x : Fin 2 → ℚ) (i : Fin 2) :
    unitLatticeFinTwoSwap x i = x (Equiv.swap (0 : Fin 2) 1 i) := (rfl)

private theorem finrank_fixedLattice_unitLatticeFinTwoSwap :
    Module.finrank ℤ (fixedLattice (unitLattice (Fin 2)) unitLatticeFinTwoSwap) = 1 := by
  set L := unitLattice (Fin 2); set S := fixedSubmodule L unitLatticeFinTwoSwap
  rw [fixedLattice_def, ← (L.restrictCarrierEquiv S).finrank_eq]
  let d : S := ⟨unitLatticeBasis (Fin 2) 0 + unitLatticeBasis (Fin 2) 1, by
    rw [mem_fixedSubmodule_iff]; ext i; rw [unitLatticeFinTwoSwap_apply]; fin_cases i <;> simp⟩
  have hspan : Submodule.span ℤ ({d} : Set S) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ -
    have hx01 : (x : Fin 2 → ℚ) 0 = (x : Fin 2 → ℚ) 1 := by
      have h0 := congrFun hx 0; rw [unitLatticeFinTwoSwap_apply, Equiv.swap_apply_left] at h0
      exact h0.symm
    obtain ⟨k, hk⟩ := (mem_unitLattice_carrier_iff (Fin 2) (x : Fin 2 → ℚ)).mp x.2 0
    refine Submodule.mem_span_singleton.mpr ⟨k, Subtype.ext <| Subtype.ext ?_⟩
    ext i; fin_cases i <;> simp [d, hk, ← hx01]
  let b : Basis Unit ℤ S := Basis.mk ((linearIndependent_unique_iff (v := fun (_ : Unit) ↦ d)).mpr
    fun h0 ↦ by have h := congrFun (congrArg (fun u : S ↦ (u.1 : Fin 2 → ℚ)) h0) 0; simp [d] at h)
    (by simpa only [Set.range_const] using hspan.ge)
  rw [Module.finrank_eq_card_basis b, Fintype.card_unit]

private theorem finrank_coinvariantLattice_unitLatticeFinTwoSwap :
    Module.finrank ℤ (coinvariantLattice (unitLattice (Fin 2)) unitLatticeFinTwoSwap) = 1 := by
  have h := finrank_fixedLattice_add_finrank_coinvariantLattice
    (unitLattice (Fin 2)) unitLatticeFinTwoSwap
  rw [finrank_fixedLattice_unitLatticeFinTwoSwap, finrank_unitLattice, Fintype.card_fin] at h; omega

private theorem root_divisibility_witness_two_smul_unitLattice_fin_one :
    let K := (2 : ℤ) • unitLattice (Fin 1); let v : Fin 1 → ℚ := Pi.basisFun ℚ (Fin 1) 0
    ∀ x ∈ K.carrier, ∃! p : ℤ × (Fin 1 → ℚ),
      p.2 ∈ K.carrier ∧ K.form p.2 v = 0 ∧ x = p.1 • v + p.2 := by
  intro K v
  have hv_mem : v ∈ K.carrier :=
    (mem_unitLattice_carrier_iff (Fin 1) v).mpr fun i ↦ ⟨1, by fin_cases i; simp [v]⟩
  have hdiv : ((2 : ℕ) : ℚ)⁻¹ • v ∈ K.dualCarrier := by
    rw [mem_dualCarrier_smul_iff, Int.cast_ofNat, Nat.cast_ofNat, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul,
      ← (unitLattice (Fin 1)).isUnimodular_def.mp (isUnimodular_unitLattice _)]; exact hv_mem
  exact (root_divisibility_eq_two_and_orthogonal_split K hv_mem (by simp [K, v, smul_form])
    le_rfl hdiv).2.1
end Witnesses

end PaperLib.LinearAlgebra.IntegralLattice
