/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.TameBoundaryLocalization

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.Determinant.Basic

/-!
# Stable Affine `R_v`-Lattice Building and Augmented Acyclicity

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the stabilized affine lattice building `ℬ̃_∞` at a height-one prime `v` of a number field `F₀`
together with its augmented acyclicity:

1. **Stabilized `GL(F₀)` Action and Elementary Determinant**: defines the faithful stabilized
   linear action `stableGLToAut : StableGeneralLinearGroup F₀ →* ((ℕ →₀ F₀) ≃ₗ[F₀] (ℕ →₀ F₀))`,
   diagonal matrices `diagFinGL`, and elementary determinant vanishing
   `det_eq_one_of_mem_stableElem`.
2. **Local Uniformizer, `R_v`-Lattices, Valuation Degree, and Join Closure**: defines `Rv F₀ v`,
   `kv F₀ v`, uniformizer `unif`, residue map `rvResidue`, the `GL(F₀)`-orbit poset
   `RvLattice F₀ v`, valuation degree `latVal`, PID join closure `supLat`, and canonical lattices
   `canonLat m d`.
3. **Affine Lattice Building and Augmented Acyclicity**: builds `buildingComplex` as a `SimpGSet`,
   establishes low-degree prism homotopies `prismHom_zero_eq`, `prismHom_one_eq`, and
   `prismHom_two_eq` on monotone chains, and proves augmented acyclicity of `ℬ̃_∞` in degrees `0`
   and `1` (`building_acyclic`) via box-lattice truncations.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open PaperLib.Algebra.KTheory (StableGeneralLinearGroup.det StableGeneralLinearGroup.det_of)
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding

/-! ### 1. Stabilized `GL(F₀)` Action and Elementary Determinant -/

section StableAction

variable (F₀ : Type) [Field F₀]

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ F₀)) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
  map_sum (Finsupp.lapply (R := F₀) k) f s

private def finMatToLin (n : ℕ) (M : Matrix (Fin n) (Fin n) F₀) :
    (ℕ →₀ F₀) →ₗ[F₀] (ℕ →₀ F₀) :=
  Finsupp.lsum F₀ fun j ↦
    if hj : j < n then
      LinearMap.toSpanSingleton F₀ (ℕ →₀ F₀)
        (∑ i : Fin n, Finsupp.single (i : ℕ) (M i ⟨j, hj⟩))
    else LinearMap.toSpanSingleton F₀ (ℕ →₀ F₀) (Finsupp.single j 1)

private lemma finMatToLin_single_lt (n : ℕ) (M : Matrix (Fin n) (Fin n) F₀)
    {j : ℕ} (hj : j < n) (c : F₀) :
    finMatToLin F₀ n M (Finsupp.single j c) =
      c • ∑ i : Fin n, Finsupp.single (i : ℕ) (M i ⟨j, hj⟩) := by
  simp [finMatToLin, hj]

private lemma finMatToLin_single_ge (n : ℕ) (M : Matrix (Fin n) (Fin n) F₀)
    {j : ℕ} (hj : n ≤ j) (c : F₀) :
    finMatToLin F₀ n M (Finsupp.single j c) = Finsupp.single j c := by
  have hlt : ¬ j < n := not_lt_of_ge hj
  simp [finMatToLin, hlt, Finsupp.smul_single]

private lemma finMatToLin_apply_lt (n : ℕ) (M : Matrix (Fin n) (Fin n) F₀)
    (w : ℕ →₀ F₀) {k : ℕ} (hk : k < n) :
    finMatToLin F₀ n M w k = ∑ j : Fin n, M ⟨k, hk⟩ j * w j := by
  refine Finsupp.induction_linear w ?_ ?_ ?_
  · simp
  · intro w₁ w₂ h₁ h₂
    simp only [map_add, Finsupp.add_apply, h₁, h₂, mul_add, Finset.sum_add_distrib]
  · intro j c
    by_cases hj : j < n
    · rw [finMatToLin_single_lt F₀ n M hj c, Finsupp.smul_apply, smul_eq_mul,
        finsupp_sum_apply, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · rw [Finsupp.single_eq_same, Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
        · rw [Finsupp.single_eq_same, mul_comm]
        · intro j' _ hj'
          rw [Finsupp.single_eq_of_ne (fun h ↦ hj' (Fin.ext h)), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro i _ hi; exact Finsupp.single_eq_of_ne (fun h ↦ hi (Fin.ext h.symm))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [finMatToLin_single_ge F₀ n M (not_lt.mp hj) c,
        Finsupp.single_eq_of_ne (by omega : k ≠ j)]
      symm
      exact Finset.sum_eq_zero fun j' _ ↦ by
        rw [Finsupp.single_eq_of_ne (by omega : (j' : ℕ) ≠ j), mul_zero]

private lemma finMatToLin_apply_ge (n : ℕ) (M : Matrix (Fin n) (Fin n) F₀)
    (w : ℕ →₀ F₀) {k : ℕ} (hk : n ≤ k) :
    finMatToLin F₀ n M w k = w k := by
  refine Finsupp.induction_linear w ?_ ?_ ?_
  · simp
  · intro w₁ w₂ h₁ h₂; simp only [map_add, Finsupp.add_apply, h₁, h₂]
  · intro j c
    by_cases hj : j < n
    · rw [finMatToLin_single_lt F₀ n M hj c, Finsupp.smul_apply, smul_eq_mul,
        finsupp_sum_apply, Finsupp.single_eq_of_ne (by omega : k ≠ j)]
      have h0 : (∑ i : Fin n, (Finsupp.single (i : ℕ) (M i ⟨j, hj⟩)) k) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by omega : k ≠ (i : ℕ))
      rw [h0, mul_zero]
    · rw [finMatToLin_single_ge F₀ n M (not_lt.mp hj) c]

private lemma finMatToLin_one (n : ℕ) :
    finMatToLin F₀ n (1 : Matrix (Fin n) (Fin n) F₀) = LinearMap.id := by
  refine LinearMap.ext fun w ↦ Finsupp.ext fun k ↦ ?_
  by_cases hk : k < n
  · rw [finMatToLin_apply_lt F₀ n 1 w hk, LinearMap.id_apply, Finset.sum_eq_single ⟨k, hk⟩]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro j _ hj; rw [Matrix.one_apply_ne (Ne.symm hj), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [finMatToLin_apply_ge F₀ n 1 w (not_lt.mp hk), LinearMap.id_apply]

private lemma finMatToLin_mul (n : ℕ) (M₁ M₂ : Matrix (Fin n) (Fin n) F₀) :
    finMatToLin F₀ n (M₁ * M₂) = (finMatToLin F₀ n M₁).comp (finMatToLin F₀ n M₂) := by
  refine LinearMap.ext fun w ↦ Finsupp.ext fun k ↦ ?_
  rw [LinearMap.comp_apply]
  by_cases hk : k < n
  · rw [finMatToLin_apply_lt F₀ n (M₁ * M₂) w hk, finMatToLin_apply_lt F₀ n M₁ _ hk]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finMatToLin_apply_lt F₀ n M₂ w j.isLt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
  · rw [finMatToLin_apply_ge F₀ n (M₁ * M₂) w (not_lt.mp hk),
      finMatToLin_apply_ge F₀ n M₁ _ (not_lt.mp hk),
      finMatToLin_apply_ge F₀ n M₂ w (not_lt.mp hk)]

private def finGLToAut (n : ℕ) : GL (Fin n) F₀ →* ((ℕ →₀ F₀) ≃ₗ[F₀] (ℕ →₀ F₀)) where
  toFun u :=
    { toLinearMap := finMatToLin F₀ n u.1, invFun := finMatToLin F₀ n u⁻¹.1
      left_inv := fun w ↦ by
        change ((finMatToLin F₀ n u⁻¹.1).comp (finMatToLin F₀ n u.1)) w = w
        rw [← finMatToLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, finMatToLin_one]; rfl
      right_inv := fun w ↦ by
        change ((finMatToLin F₀ n u.1).comp (finMatToLin F₀ n u⁻¹.1)) w = w
        rw [← finMatToLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, finMatToLin_one]
        rfl }
  map_one' := LinearEquiv.ext fun w ↦ by change finMatToLin F₀ n 1 w = w; rw [finMatToLin_one]; rfl
  map_mul' u₁ u₂ := LinearEquiv.ext fun w ↦ by
    change finMatToLin F₀ n (u₁.1 * u₂.1) w = finMatToLin F₀ n u₁.1 (finMatToLin F₀ n u₂.1 w)
    rw [finMatToLin_mul]; rfl

private lemma finGLToAut_stabilizeGL {m n : ℕ} (h : m ≤ n) (u : GL (Fin m) F₀) :
    finGLToAut F₀ n (TauCeti.stabilizeGL F₀ h u) = finGLToAut F₀ m u := by
  refine LinearEquiv.ext fun w ↦ Finsupp.ext fun k ↦ ?_
  change finMatToLin F₀ n (TauCeti.stabilizeGL F₀ h u).1 w k = finMatToLin F₀ m u.1 w k
  by_cases hkn : k < n
  · rw [finMatToLin_apply_lt F₀ n _ w hkn]
    by_cases hkm : k < m
    · rw [finMatToLin_apply_lt F₀ m _ w hkm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))]
      · rw [Finset.sum_image (fun _ _ _ _ heq ↦ Fin.castLE_injective h heq)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TauCeti.coe_stabilizeGL_apply, dite_eq_left ⟨hkm, j.isLt⟩]; rfl
      · intro j _ hjnot
        have hjge : ¬ (j : ℕ) < m := fun hlt ↦
          hjnot (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right (fun h' ↦ hjge h'.2),
          Matrix.one_apply_ne (fun heq ↦ hjge (by rw [← congrArg Fin.val heq]; exact hkm)),
          zero_mul]
    · rw [finMatToLin_apply_ge F₀ m _ w (not_lt.mp hkm), Finset.sum_eq_single ⟨k, hkn⟩]
      · rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right (fun h' ↦ hkm h'.1),
          Matrix.one_apply_eq, one_mul]
      · intro j _ hj
        rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right (fun h' ↦ hkm h'.1),
          Matrix.one_apply_ne (Ne.symm hj), zero_mul]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
  · rw [finMatToLin_apply_ge F₀ n _ w (not_lt.mp hkn),
      finMatToLin_apply_ge F₀ m _ w (h.trans (not_lt.mp hkn))]

/-- Stabilized linear action `GL(F₀) →* Aut_{F₀}(ℕ →₀ F₀)` (`\label{def:gqk2-tlb-lattice}`). -/
def stableGLToAut :
    TauCeti.StableGeneralLinearGroup F₀ →* ((ℕ →₀ F₀) ≃ₗ[F₀] (ℕ →₀ F₀)) :=
  TauCeti.StableGeneralLinearGroup.lift (finGLToAut F₀)
    (fun _ _ h u ↦ finGLToAut_stabilizeGL F₀ h u)

lemma stableGLToAut_of_apply_lt (n : ℕ) (u : GL (Fin n) F₀) (w : ℕ →₀ F₀) {k : ℕ} (hk : k < n) :
    stableGLToAut F₀ (StableGeneralLinearGroup.of F₀ n u) w k =
      ∑ j : Fin n, u.1 ⟨k, hk⟩ j * w j := by
  rw [stableGLToAut, StableGeneralLinearGroup.lift_of]; exact finMatToLin_apply_lt F₀ n u.1 w hk

lemma stableGLToAut_of_apply_ge (n : ℕ) (u : GL (Fin n) F₀) (w : ℕ →₀ F₀) {k : ℕ} (hk : n ≤ k) :
    stableGLToAut F₀ (StableGeneralLinearGroup.of F₀ n u) w k = w k := by
  rw [stableGLToAut, StableGeneralLinearGroup.lift_of]; exact finMatToLin_apply_ge F₀ n u.1 w hk

lemma stableGLToAut_transvectionUnit (n : ℕ) {a b : Fin n} (hab : a ≠ b) (s : F₀)
    (w : ℕ →₀ F₀) (k : ℕ) :
    stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ n
      (TauCeti.transvectionUnit hab s)) w k =
      if k = a.1 then w a.1 + s * w b.1 else w k := by
  by_cases hk : k < n
  · rw [stableGLToAut_of_apply_lt F₀ n _ w hk]
    simp only [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
    have h1 : (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) F₀) ⟨k, hk⟩ j * w j) = w k := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    have h2 : (∑ j : Fin n, Matrix.single a b s ⟨k, hk⟩ j * w j) =
        if k = a.1 then s * w b.1 else 0 := by
      by_cases hka : k = a.1
      · rw [ite_eq_left hka, Finset.sum_eq_single b]
        · simp [show (⟨k, hk⟩ : Fin n) = a from Fin.ext hka]
        · intro j _ hj; simp [hj.symm]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
      · rw [ite_eq_right hka]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [show a ≠ ⟨k, hk⟩ from fun h ↦ hka (congrArg Fin.val h).symm]
    rw [h1, h2]; split_ifs with hka <;> simp [hka]
  · rw [stableGLToAut_of_apply_ge F₀ n _ w (not_lt.mp hk), ite_eq_right (by omega)]

lemma stableGLToAut_injective : Function.Injective (stableGLToAut F₀) := by
  intro g₁ g₂ h
  obtain ⟨n, u₁, u₂, rfl, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ g₁ g₂
  congr 1; apply Units.ext; apply Matrix.ext; intro i j
  have hev := congrArg (fun f : (ℕ →₀ F₀) ≃ₗ[F₀] (ℕ →₀ F₀) ↦
    f (Finsupp.single (j : ℕ) 1) (i : ℕ)) h
  rw [stableGLToAut_of_apply_lt F₀ n u₁ _ i.isLt,
    stableGLToAut_of_apply_lt F₀ n u₂ _ i.isLt] at hev
  have hsum : ∀ M : Matrix (Fin n) (Fin n) F₀,
      (∑ l : Fin n, M i l * (Finsupp.single (j : ℕ) (1 : F₀)) l) = M i j := fun M ↦ by
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, mul_one]
    · intro l _ hl; rw [Finsupp.single_eq_of_ne (fun heq ↦ hl (Fin.ext heq)), mul_zero]
    · intro h'; exact False.elim (h' (Finset.mem_univ _))
  simpa only [hsum] using hev

/-- Diagonal invertible `n × n` matrix over `F₀`. -/
@[expose]
def diagFinGL (n : ℕ) (d : Fin n → F₀ˣ) : GL (Fin n) F₀ where
  val := Matrix.diagonal fun i ↦ (d i : F₀)
  inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : F₀ˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

lemma det_eq_one_of_mem_stableElem {R : Type} [CommRing R]
    {g : TauCeti.StableGeneralLinearGroup R}
    (hg : g ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :
    StableGeneralLinearGroup.det R g = 1 := by
  obtain ⟨n, u, hu, rfl⟩ := TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.mp hg
  rw [StableGeneralLinearGroup.det_of]
  have hle : TauCeti.elementarySubgroup (Fin n) R ≤
      (Matrix.GeneralLinearGroup.det (R := R) (n := Fin n)).ker :=
    TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦ by
      rw [MonoidHom.mem_ker]; apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one,
        TauCeti.coe_transvectionUnit_eq_one_add_single]
      exact Matrix.det_transvection_of_ne i j hij r
  exact MonoidHom.mem_ker.mp (hle hu)

end StableAction

/-! ### 2. Local Uniformizer, `R_v`-Lattices, Valuation Degree, and Join Closure -/

section LocalSetup

variable (F₀ : Type) [Field F₀] [NumberField F₀] (v : HeightOneSpectrum (𝓞 F₀))

/-- Valuation subring `R_v` of `F₀` at a height-one prime `v` of `𝓞 F₀`. -/
abbrev Rv := v.valuationSubringAtPrime F₀

/-- Finite residue field `k_v = 𝓞 F₀ / 𝔭_v` at a height-one prime `v`. -/
abbrev kv := 𝓞 F₀ ⧸ v.asIdeal

/-- Scoped localization instance for `Rv F₀ v`. -/
scoped instance instIsLocRv : IsLocalization.AtPrime (Rv F₀ v) v.asIdeal :=
  isLocalizationAtPrimeValSubring (𝓞 F₀) F₀ v

/-- Scoped DVR instance for `Rv F₀ v`. -/
scoped instance instIsDVRRv : IsDiscreteValuationRing (Rv F₀ v) := isDVRValSubring (𝓞 F₀) F₀ v

/-- Scoped field instance for `kv F₀ v`. -/
scoped instance instFieldKv : Field (kv F₀ v) := Ideal.Quotient.field v.asIdeal

/-- Scoped finiteness instance for `kv F₀ v`. -/
scoped instance instFiniteKv : Finite (kv F₀ v) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

lemma mem_rv_iff {x : F₀} : x ∈ Rv F₀ v ↔ v.valuation F₀ x ≤ 1 := by
  rw [Rv, v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff]

/-- Chosen integral uniformizer `ϖ ∈ 𝔭_v \ 𝔭_v²` (`\label{def:gqk2-tlb-local}`). -/
def unif : 𝓞 F₀ := (exists_elem_exact_val F₀ v 1).choose

lemma unif_mem : unif F₀ v ∈ v.asIdeal :=
  pow_one v.asIdeal ▸ (exists_elem_exact_val F₀ v 1).choose_spec.1

lemma unif_notMem_sq : unif F₀ v ∉ v.asIdeal ^ 2 := (exists_elem_exact_val F₀ v 1).choose_spec.2

lemma unif_ne_zero : unif F₀ v ≠ 0 := fun h ↦ unif_notMem_sq F₀ v (h ▸ (v.asIdeal ^ 2).zero_mem)

/-- Uniformizer embedded in `F₀`. -/
abbrev unifF : F₀ := algebraMap (𝓞 F₀) F₀ (unif F₀ v)

lemma unifF_ne_zero : unifF F₀ v ≠ 0 :=
  (map_ne_zero_iff (algebraMap (𝓞 F₀) F₀) (IsFractionRing.injective (𝓞 F₀) F₀)).mpr
    (unif_ne_zero F₀ v)

/-- Uniformizer viewed as a unit in `F₀ˣ`. -/
abbrev unifU : F₀ˣ := Units.mk0 (unifF F₀ v) (unifF_ne_zero F₀ v)

@[simp]
lemma val_unifF : v.valuation F₀ (unifF F₀ v) = WithZero.exp (-1 : ℤ) := by
  rw [unifF, v.valuation_of_algebraMap]
  have hle : v.intValuation (unif F₀ v) ≤ WithZero.exp (-1 : ℤ) :=
    (v.intValuation_le_pow_iff_mem (unif F₀ v) 1).mpr (by rw [pow_one]; exact unif_mem F₀ v)
  have hgt : WithZero.exp (-2 : ℤ) < v.intValuation (unif F₀ v) :=
    lt_of_not_ge fun h ↦ unif_notMem_sq F₀ v ((v.intValuation_le_pow_iff_mem _ 2).mp h)
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp
    (HeightOneSpectrum.intValuation_ne_zero v _ (unif_ne_zero F₀ v))
  have hexp : v.intValuation (unif F₀ v) = WithZero.exp (Multiplicative.toAdd u) := hu.symm
  rw [hexp] at hle hgt ⊢
  rw [WithZero.exp_le_exp] at hle; rw [WithZero.exp_lt_exp] at hgt
  exact congrArg WithZero.exp (by omega)

lemma val_unifF_zpow (m : ℤ) :
    v.valuation F₀ ((unifF F₀ v) ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, val_unifF F₀ v, ← WithZero.exp_zsmul]
  congr 1; simp

lemma val_unifU_zpow (m : ℤ) :
    v.valuation F₀ ((unifU F₀ v ^ m : F₀ˣ) : F₀) = WithZero.exp (-m) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, val_unifF_zpow F₀ v m]

/-- Canonical residue ring homomorphism `Rv F₀ v →+* kv F₀ v` (`\label{def:gqk2-tlb-local}`). -/
def rvResidue : Rv F₀ v →+* kv F₀ v :=
  (placeResidueEquiv (𝓞 F₀) F₀ v).symm.toRingHom.comp (IsLocalRing.residue (Rv F₀ v))

lemma rvResidue_surjective : Function.Surjective (rvResidue F₀ v) :=
  (placeResidueEquiv (𝓞 F₀) F₀ v).symm.surjective.comp IsLocalRing.residue_surjective

lemma isUnit_rv_iff (x : Rv F₀ v) : IsUnit x ↔ v.valuation F₀ (x : F₀) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : v.valuation F₀ ((u : Rv F₀ v) : F₀) *
        v.valuation F₀ ((↑u⁻¹ : Rv F₀ v) : F₀) = 1 := by
      rw [← map_mul]
      have h1 : ((u : Rv F₀ v) : F₀) * ((↑u⁻¹ : Rv F₀ v) : F₀) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [h1, map_one]
    exact le_antisymm ((mem_rv_iff F₀ v).mp u.1.2)
      (hmul ▸ (mul_le_mul' le_rfl ((mem_rv_iff F₀ v).mp (u⁻¹).1.2)).trans_eq (mul_one _))
  · intro hv
    have hx0 : (x : F₀) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv; exact zero_ne_one hv
    have hinv_mem : (x : F₀)⁻¹ ∈ Rv F₀ v := by
      rw [mem_rv_iff, map_inv₀, hv, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : F₀)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

lemma rvResidue_eq_zero_iff (x : Rv F₀ v) :
    rvResidue F₀ v x = 0 ↔ v.valuation F₀ (x : F₀) < 1 := by
  change (placeResidueEquiv (𝓞 F₀) F₀ v).symm (IsLocalRing.residue (Rv F₀ v) x) = 0 ↔ _
  rw [map_eq_zero_iff _ (placeResidueEquiv (𝓞 F₀) F₀ v).symm.injective,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_rv_iff F₀ v]
  exact ⟨fun h ↦ lt_of_le_of_ne ((mem_rv_iff F₀ v).mp x.2) h, fun h ↦ ne_of_lt h⟩

lemma rvResidue_eq_zero_iff_le (x : Rv F₀ v) :
    rvResidue F₀ v x = 0 ↔ v.valuation F₀ (x : F₀) ≤ WithZero.exp (-1 : ℤ) := by
  rw [rvResidue_eq_zero_iff F₀ v x]
  by_cases hx : v.valuation F₀ (x : F₀) = 0
  · simp [hx]
  · obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hx
    have hexp : v.valuation F₀ (x : F₀) = WithZero.exp (Multiplicative.toAdd u) := hu.symm
    rw [hexp, show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (0 : ℤ) from rfl,
      WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

lemma val_unif_mul_mem_rv {x : F₀} {m : ℤ} :
    v.valuation F₀ x ≤ WithZero.exp m ↔ (unifF F₀ v) ^ m * x ∈ Rv F₀ v := by
  rw [mem_rv_iff, map_mul, val_unifF_zpow F₀ v m]
  constructor
  · intro h
    calc WithZero.exp (-m) * v.valuation F₀ x ≤ WithZero.exp (-m) * WithZero.exp m :=
          mul_le_mul' le_rfl h
      _ = WithZero.exp (-m + m) := (WithZero.exp_add (-m) m).symm
      _ = 1 := by rw [neg_add_cancel]; rfl
  · intro h
    calc v.valuation F₀ x = WithZero.exp m * (WithZero.exp (-m) * v.valuation F₀ x) := by
          rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel]; exact (one_mul _).symm
      _ ≤ WithZero.exp m * 1 := mul_le_mul' le_rfl h
      _ = WithZero.exp m := mul_one _

lemma exists_val_eq_exp (x : F₀) (hx : x ≠ 0) : ∃ m : ℤ, v.valuation F₀ x = WithZero.exp m :=
  let ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff _).mpr hx)
  ⟨Multiplicative.toAdd u, hu.symm⟩

lemma exists_val_le_exp (x : F₀) : ∃ m : ℤ, v.valuation F₀ x ≤ WithZero.exp m := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · obtain ⟨m, hm⟩ := exists_val_eq_exp F₀ v x hx; exact ⟨m, hm.le⟩

/-- Standard `R_v`-lattice `ℕ →₀ R_v` inside `ℕ →₀ F₀`. -/
def stdLat : Submodule (Rv F₀ v) (ℕ →₀ F₀) where
  carrier := {w | ∀ k : ℕ, w k ∈ Rv F₀ v}
  add_mem' ha hb k := add_mem (ha k) (hb k)
  zero_mem' _ := zero_mem _
  smul_mem' r _ ha k := mul_mem r.2 (ha k)

/-- Pushforward of an `R_v`-submodule along `stableGLToAut F₀ g`. -/
def mapLat (g : TauCeti.StableGeneralLinearGroup F₀)
    (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) : Submodule (Rv F₀ v) (ℕ →₀ F₀) :=
  L.map ((stableGLToAut F₀ g).toLinearMap.restrictScalars (Rv F₀ v))

@[simp]
lemma mapLat_one (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) : mapLat F₀ v 1 L = L := by
  ext w; simp [mapLat]

lemma mapLat_mul (g₁ g₂ : TauCeti.StableGeneralLinearGroup F₀)
    (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) :
    mapLat F₀ v (g₁ * g₂) L = mapLat F₀ v g₁ (mapLat F₀ v g₂ L) := by
  ext w
  simp only [mapLat, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    map_mul]
  exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, heq⟩, fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ ⟨x, hx, heq⟩⟩

lemma mapLat_mono (g : TauCeti.StableGeneralLinearGroup F₀)
    {L₁ L₂ : Submodule (Rv F₀ v) (ℕ →₀ F₀)} (h : L₁ ≤ L₂) :
    mapLat F₀ v g L₁ ≤ mapLat F₀ v g L₂ := Submodule.map_mono h

lemma mem_mapLat_iff (g : TauCeti.StableGeneralLinearGroup F₀)
    (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) (w : ℕ →₀ F₀) :
    w ∈ mapLat F₀ v g L ↔ stableGLToAut F₀ g⁻¹ w ∈ L := by
  simp only [mapLat, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, map_inv]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ by simpa using hx, fun hx ↦ ⟨(stableGLToAut F₀ g)⁻¹ w, hx, by simp⟩⟩

/-- Orbit of `stdLat F₀ v` under `StableGeneralLinearGroup F₀` (`\label{def:gqk2-tlb-lattice}`). -/
abbrev RvLattice :=
  {L : Submodule (Rv F₀ v) (ℕ →₀ F₀) //
    ∃ g : TauCeti.StableGeneralLinearGroup F₀, L = mapLat F₀ v g (stdLat F₀ v)}

/-- Left action of `StableGeneralLinearGroup F₀` on `RvLattice F₀ v`. -/
scoped instance instMulActionGLRvLattice :
    MulAction (TauCeti.StableGeneralLinearGroup F₀) (RvLattice F₀ v) where
  smul g L := ⟨mapLat F₀ v g L.1, let ⟨g₀, hg₀⟩ := L.2; ⟨g * g₀, by rw [hg₀, mapLat_mul]⟩⟩
  one_smul L := Subtype.ext (mapLat_one F₀ v L.1)
  mul_smul g₁ g₂ L := Subtype.ext (mapLat_mul F₀ v g₁ g₂ L.1)

lemma smul_rvLattice_val (g : TauCeti.StableGeneralLinearGroup F₀) (L : RvLattice F₀ v) :
    (g • L).1 = mapLat F₀ v g L.1 := rfl

/-- The standard lattice `stdLat F₀ v` as an element of `RvLattice F₀ v`. -/
def stdLatObj : RvLattice F₀ v := ⟨stdLat F₀ v, ⟨1, (mapLat_one F₀ v _).symm⟩⟩

lemma mapLat_of_stdLat_le_iff (n : ℕ) (u : GL (Fin n) F₀) :
    mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n u) (stdLat F₀ v) ≤ stdLat F₀ v ↔
      ∀ i j : Fin n, u.1 i j ∈ Rv F₀ v := by
  constructor
  · intro h i j
    have hmem : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ n u)
        (Finsupp.single (j : ℕ) 1) ∈ stdLat F₀ v := by
      refine h ⟨Finsupp.single (j : ℕ) 1, fun k ↦ ?_, rfl⟩
      by_cases hk : k = (j : ℕ)
      · subst hk; rw [Finsupp.single_eq_same]; exact one_mem _
      · rw [Finsupp.single_eq_of_ne hk]; exact zero_mem _
    have hi := hmem i.1
    rw [stableGLToAut_of_apply_lt F₀ n u _ i.isLt] at hi
    have hsum : (∑ l : Fin n, u.1 i l * (Finsupp.single (j : ℕ) (1 : F₀)) l) = u.1 i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finsupp.single_eq_same, mul_one]
      · intro l _ hl; rw [Finsupp.single_eq_of_ne (fun heq ↦ hl (Fin.ext heq)), mul_zero]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    rwa [hsum] at hi
  · intro h w hw
    obtain ⟨x, hx, rfl⟩ := hw
    intro k
    by_cases hk : k < n
    · change stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ n u) x k ∈ Rv F₀ v
      rw [stableGLToAut_of_apply_lt F₀ n u x hk]
      exact sum_mem fun j _ ↦ mul_mem (h ⟨k, hk⟩ j) (hx j.1)
    · change stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ n u) x k ∈ Rv F₀ v
      rw [stableGLToAut_of_apply_ge F₀ n u x (not_lt.mp hk)]
      exact hx k

private lemma det_le_one_of_mapLat_le {g : TauCeti.StableGeneralLinearGroup F₀}
    (h : mapLat F₀ v g (stdLat F₀ v) ≤ stdLat F₀ v) :
    v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g : F₀ˣ) : F₀) ≤ 1 := by
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of g
  rw [StableGeneralLinearGroup.det_of, Matrix.GeneralLinearGroup.val_det_apply]
  have hmat := (mapLat_of_stdLat_le_iff F₀ v n u).mp h
  let M : Matrix (Fin n) (Fin n) (Rv F₀ v) := fun i j ↦ ⟨u.1 i j, hmat i j⟩
  have hdet : u.1.det = (M.det : F₀) := by
    have hmap : ((Rv F₀ v).subtype.mapMatrix (m := Fin n)) M = u.1 := Matrix.ext fun _ _ ↦ rfl
    rw [← hmap, ← RingHom.map_det]; rfl
  rw [hdet]; exact (mem_rv_iff F₀ v).mp M.det.2

lemma mapLat_eq_of_le_of_det_eq {g : TauCeti.StableGeneralLinearGroup F₀}
    (h : mapLat F₀ v g (stdLat F₀ v) ≤ stdLat F₀ v)
    (hdet : v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g : F₀ˣ) : F₀) = 1) :
    mapLat F₀ v g (stdLat F₀ v) = stdLat F₀ v := by
  obtain ⟨n, u, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of g
  refine le_antisymm h ?_
  have hmat := (mapLat_of_stdLat_le_iff F₀ v n u).mp h
  let M : Matrix (Fin n) (Fin n) (Rv F₀ v) := fun i j ↦ ⟨u.1 i j, hmat i j⟩
  have hmap : ((Rv F₀ v).subtype.mapMatrix (m := Fin n)) M = u.1 := Matrix.ext fun _ _ ↦ rfl
  have hdetM : u.1.det = (M.det : F₀) := by rw [← hmap, ← RingHom.map_det]; rfl
  rw [StableGeneralLinearGroup.det_of, Matrix.GeneralLinearGroup.val_det_apply,
    hdetM] at hdet
  have hdet_ne : u.1.det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det u).ne_zero
  have hinv_mem : ∀ i j : Fin n, (u⁻¹).1 i j ∈ Rv F₀ v := fun i j ↦ by
    have hinv_eq : (u⁻¹).1 = (u.1.det)⁻¹ • u.1.adjugate := by
      have h1 : u.1 * ((u.1.det)⁻¹ • u.1.adjugate) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
      have h2 := congrArg (fun X ↦ (u⁻¹).1 * X) h1
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
        mul_one] at h2
      exact h2.symm
    have hadj : u.1.adjugate i j = (M.adjugate i j : F₀) := by
      have h := RingHom.map_adjugate (Rv F₀ v).subtype M
      rw [hmap] at h
      exact congrArg (fun A : Matrix (Fin n) (Fin n) F₀ ↦ A i j) h.symm
    rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, hadj, hdetM]
    exact mul_mem (by rw [mem_rv_iff, map_inv₀, hdet, inv_one]) (M.adjugate i j).2
  have hinv_le := (mapLat_of_stdLat_le_iff F₀ v n u⁻¹).mpr hinv_mem
  intro w hw; rw [mem_mapLat_iff, ← map_inv]; exact hinv_le ⟨w, hw, rfl⟩

/-- Valuation degree `latVal L : ℤ` characterized by `v(det g) = exp(latVal L)` for `L = g • stdLat`
(`\label{def:gqk2-tlb-lattice}`). -/
def latVal (L : RvLattice F₀ v) : ℤ :=
  (exists_val_eq_exp F₀ v _ (StableGeneralLinearGroup.det F₀ L.2.choose).ne_zero).choose

lemma exp_latVal_of_eq {L : RvLattice F₀ v} {g : TauCeti.StableGeneralLinearGroup F₀}
    (hg : L.1 = mapLat F₀ v g (stdLat F₀ v)) :
    WithZero.exp (latVal F₀ v L) =
      v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g : F₀ˣ) : F₀) := by
  let g₀ := L.2.choose
  have hg₀ : L.1 = mapLat F₀ v g₀ (stdLat F₀ v) := L.2.choose_spec
  have h1 : WithZero.exp (latVal F₀ v L) =
      v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g₀ : F₀ˣ) : F₀) := by
    dsimp only [latVal]
    exact (exists_val_eq_exp F₀ v _
      (StableGeneralLinearGroup.det F₀ g₀).ne_zero).choose_spec.symm
  rw [h1]
  have hstab : ∀ a b : TauCeti.StableGeneralLinearGroup F₀,
      mapLat F₀ v a (stdLat F₀ v) ≤ mapLat F₀ v b (stdLat F₀ v) →
      v.valuation F₀ ((StableGeneralLinearGroup.det F₀ a : F₀ˣ) : F₀) ≤
        v.valuation F₀ ((StableGeneralLinearGroup.det F₀ b : F₀ˣ) : F₀) := by
    intro a b hab
    have hle : mapLat F₀ v (b⁻¹ * a) (stdLat F₀ v) ≤ stdLat F₀ v := by
      rw [mapLat_mul]
      rintro w ⟨x, hx, hwx⟩; rw [← hwx]; exact (mem_mapLat_iff F₀ v b _ x).mp (hab hx)
    have hd := det_le_one_of_mapLat_le F₀ v hle
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀] at hd
    have h0 : v.valuation F₀ ((StableGeneralLinearGroup.det F₀ b : F₀ˣ) : F₀) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (StableGeneralLinearGroup.det F₀ b).ne_zero
    calc v.valuation F₀ ((StableGeneralLinearGroup.det F₀ a : F₀ˣ) : F₀)
        = v.valuation F₀ ((StableGeneralLinearGroup.det F₀ b : F₀ˣ) : F₀) *
          ((v.valuation F₀ ((StableGeneralLinearGroup.det F₀ b : F₀ˣ) : F₀))⁻¹ *
            v.valuation F₀ ((StableGeneralLinearGroup.det F₀ a : F₀ˣ) : F₀)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ ≤ _ * 1 := mul_le_mul' le_rfl hd
      _ = _ := mul_one _
  exact le_antisymm (hstab g₀ g (by rw [← hg₀, hg])) (hstab g g₀ (by rw [← hg, hg₀]))

lemma latVal_mono {L₁ L₂ : RvLattice F₀ v} (h : L₁ ≤ L₂) :
    latVal F₀ v L₁ ≤ latVal F₀ v L₂ := by
  obtain ⟨g₁, hg₁⟩ := L₁.2; obtain ⟨g₂, hg₂⟩ := L₂.2
  rw [← WithZero.exp_le_exp, exp_latVal_of_eq F₀ v hg₁, exp_latVal_of_eq F₀ v hg₂]
  have hle : mapLat F₀ v (g₂⁻¹ * g₁) (stdLat F₀ v) ≤ stdLat F₀ v := by
    rw [mapLat_mul, ← hg₁]
    rintro w ⟨x, hx, hwx⟩; rw [← hwx]; exact (mem_mapLat_iff F₀ v g₂ _ x).mp (hg₂ ▸ h hx)
  have hd := det_le_one_of_mapLat_le F₀ v hle
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀] at hd
  have h0 : v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g₂ : F₀ˣ) : F₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (StableGeneralLinearGroup.det F₀ g₂).ne_zero
  calc v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g₁ : F₀ˣ) : F₀)
      = v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g₂ : F₀ˣ) : F₀) *
        ((v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g₂ : F₀ˣ) : F₀))⁻¹ *
          v.valuation F₀ ((StableGeneralLinearGroup.det F₀ g₁ : F₀ˣ) : F₀)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    _ ≤ _ * 1 := mul_le_mul' le_rfl hd
    _ = _ := mul_one _

lemma eq_of_le_of_latVal_eq {L₁ L₂ : RvLattice F₀ v} (h : L₁ ≤ L₂)
    (heq : latVal F₀ v L₁ = latVal F₀ v L₂) : L₁ = L₂ := by
  obtain ⟨g₁, hg₁⟩ := L₁.2; obtain ⟨g₂, hg₂⟩ := L₂.2
  have hle : mapLat F₀ v (g₂⁻¹ * g₁) (stdLat F₀ v) ≤ stdLat F₀ v := by
    rw [mapLat_mul, ← hg₁]
    rintro w ⟨x, hx, hwx⟩; rw [← hwx]; exact (mem_mapLat_iff F₀ v g₂ _ x).mp (hg₂ ▸ h hx)
  have hdet : v.valuation F₀ ((StableGeneralLinearGroup.det F₀ (g₂⁻¹ * g₁) : F₀ˣ) : F₀) =
      1 := by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      ← exp_latVal_of_eq F₀ v hg₁, ← exp_latVal_of_eq F₀ v hg₂, heq,
      inv_mul_cancel₀ WithZero.exp_ne_zero]
  have heq_std := mapLat_eq_of_le_of_det_eq F₀ v hle hdet
  apply Subtype.ext; rw [hg₁, hg₂]
  have hmul := congrArg (mapLat F₀ v g₂) heq_std
  rwa [← mapLat_mul, mul_inv_cancel_left] at hmul

lemma latVal_smul_of_det_eq_one {g : TauCeti.StableGeneralLinearGroup F₀}
    (hg : StableGeneralLinearGroup.det F₀ g = 1) (L : RvLattice F₀ v) :
    latVal F₀ v (g • L) = latVal F₀ v L := by
  obtain ⟨g₀, hg₀⟩ := L.2
  have hg' : (g • L).1 = mapLat F₀ v (g * g₀) (stdLat F₀ v) := by
    change mapLat F₀ v g L.1 = _; rw [hg₀, mapLat_mul]
  apply WithZero.exp_injective
  rw [exp_latVal_of_eq F₀ v hg', exp_latVal_of_eq F₀ v hg₀, map_mul, hg, one_mul]

/-- Scaling an `R_v`-submodule by `ϖ⁻¹`. -/
def unifInvSmul (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) : Submodule (Rv F₀ v) (ℕ →₀ F₀) :=
  L.map ((LinearMap.lsmul F₀ (ℕ →₀ F₀) (unifF F₀ v)⁻¹).restrictScalars (Rv F₀ v))

lemma mem_unifInvSmul_iff (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) (w : ℕ →₀ F₀) :
    w ∈ unifInvSmul F₀ v L ↔ unifF F₀ v • w ∈ L := by
  simp only [unifInvSmul, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ (unifF_ne_zero F₀ v), one_smul]
  · intro hx; exact ⟨unifF F₀ v • w, hx, by
      rw [smul_smul, inv_mul_cancel₀ (unifF_ne_zero F₀ v), one_smul]⟩

lemma unifInvSmul_mono {L₁ L₂ : Submodule (Rv F₀ v) (ℕ →₀ F₀)} (h : L₁ ≤ L₂) :
    unifInvSmul F₀ v L₁ ≤ unifInvSmul F₀ v L₂ := Submodule.map_mono h

lemma unifInvSmul_sup (L₁ L₂ : Submodule (Rv F₀ v) (ℕ →₀ F₀)) :
    unifInvSmul F₀ v (L₁ ⊔ L₂) = unifInvSmul F₀ v L₁ ⊔ unifInvSmul F₀ v L₂ :=
  Submodule.map_sup _ _ _

lemma le_unifInvSmul_self (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) : L ≤ unifInvSmul F₀ v L :=
  fun _ hw ↦ (mem_unifInvSmul_iff F₀ v L _).mpr <| L.smul_mem
    ⟨unifF F₀ v, (mem_rv_iff F₀ v).mpr
      ((val_unifF F₀ v).trans_le (WithZero.exp_le_exp.mpr (by omega)))⟩ hw

lemma unifInvSmul_mapLat (g : TauCeti.StableGeneralLinearGroup F₀)
    (L : Submodule (Rv F₀ v) (ℕ →₀ F₀)) :
    unifInvSmul F₀ v (mapLat F₀ v g L) = mapLat F₀ v g (unifInvSmul F₀ v L) := by
  ext w
  rw [mem_unifInvSmul_iff, mem_mapLat_iff, mem_mapLat_iff, mem_unifInvSmul_iff, map_smul]

lemma mem_mapLat_diagFinGL_iff (n : ℕ) (d : Fin n → F₀ˣ) (w : ℕ →₀ F₀) :
    w ∈ mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ n (diagFinGL F₀ n d)) (stdLat F₀ v) ↔
      (∀ i : Fin n, ((d i)⁻¹ : F₀ˣ) * w i ∈ Rv F₀ v) ∧ ∀ k : ℕ, n ≤ k → w k ∈ Rv F₀ v := by
  rw [mem_mapLat_iff, ← map_inv]
  have hsum : ∀ i : Fin n,
      (∑ j : Fin n, ((diagFinGL F₀ n d)⁻¹).1 i j * w j) = ((d i)⁻¹ : F₀ˣ) * w i := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp [diagFinGL]
    · intro j _ hj; simp [diagFinGL, Matrix.diagonal_apply_ne _ hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  constructor
  · intro hw
    refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
    · have hi := hw i.1
      rw [stableGLToAut_of_apply_lt F₀ n (diagFinGL F₀ n d)⁻¹ w i.isLt, hsum i] at hi; exact hi
    · have hk' := hw k; rwa [stableGLToAut_of_apply_ge F₀ n (diagFinGL F₀ n d)⁻¹ w hk] at hk'
  · rintro ⟨hlt, hge⟩ k
    by_cases hk : k < n
    · rw [stableGLToAut_of_apply_lt F₀ n (diagFinGL F₀ n d)⁻¹ w hk, hsum ⟨k, hk⟩]; exact hlt ⟨k, hk⟩
    · rw [stableGLToAut_of_apply_ge F₀ n (diagFinGL F₀ n d)⁻¹ w (not_lt.mp hk)]
      exact hge k (not_lt.mp hk)

private def boxLat (N : ℕ) (k : ℤ) : RvLattice F₀ v :=
  TauCeti.StableGeneralLinearGroup.of F₀ N (diagFinGL F₀ N fun _ ↦ unifU F₀ v ^ (-k)) •
    stdLatObj F₀ v

private lemma mem_boxLat_iff (N : ℕ) (k : ℤ) (w : ℕ →₀ F₀) :
    w ∈ (boxLat F₀ v N k).1 ↔
      (∀ i < N, v.valuation F₀ (w i) ≤ WithZero.exp k) ∧ ∀ i ≥ N, w i ∈ Rv F₀ v := by
  change w ∈ mapLat F₀ v _ (stdLat F₀ v) ↔ _
  rw [mem_mapLat_diagFinGL_iff]
  have hinv : (((unifU F₀ v ^ (-k))⁻¹ : F₀ˣ) : F₀) = (unifF F₀ v) ^ k := by
    rw [_root_.zpow_neg, inv_inv, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi ↦ (val_unif_mul_mem_rv F₀ v).mpr (by simpa only [hinv] using h1 ⟨i, hi⟩), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by simpa only [hinv] using (val_unif_mul_mem_rv F₀ v).mp (h1 i.1 i.isLt), h2⟩

private lemma boxLat_mono (N : ℕ) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    boxLat F₀ v N k₁ ≤ boxLat F₀ v N k₂ := fun w hw ↦ by
  rw [mem_boxLat_iff] at hw ⊢
  exact ⟨fun i hi ↦ (hw.1 i hi).trans (WithZero.exp_le_exp.mpr h), hw.2⟩

private lemma boxLat_succ_le_unifInvSmul (N : ℕ) (k : ℤ) :
    (boxLat F₀ v N (k + 1)).1 ≤ unifInvSmul F₀ v (boxLat F₀ v N k).1 := fun w hw ↦ by
  rw [mem_unifInvSmul_iff, mem_boxLat_iff]
  rw [mem_boxLat_iff] at hw
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul, map_mul, val_unifF F₀ v]
    calc WithZero.exp (-1 : ℤ) * v.valuation F₀ (w i)
        ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (k + 1) := mul_le_mul' le_rfl (hw.1 i hi)
      _ = WithZero.exp (-1 + (k + 1)) := (WithZero.exp_add _ _).symm
      _ = WithZero.exp k := by congr 1; omega
  · rw [Finsupp.smul_apply, smul_eq_mul]
    have hu : unifF F₀ v ∈ Rv F₀ v := by
      rw [mem_rv_iff, val_unifF F₀ v]; exact WithZero.exp_le_exp.mpr (by omega)
    exact mul_mem hu (hw.2 i hi)

private lemma exists_boxLat_bounds_of_finGL (N : ℕ) (u : GL (Fin N) F₀) :
    ∃ r s : ℕ, boxLat F₀ v N (-(r : ℤ)) ≤
        (TauCeti.StableGeneralLinearGroup.of F₀ N u • stdLatObj F₀ v) ∧
      (TauCeti.StableGeneralLinearGroup.of F₀ N u • stdLatObj F₀ v) ≤ boxLat F₀ v N (s : ℤ) := by
  classical
  let boundMat : Matrix (Fin N) (Fin N) F₀ → ℕ := fun M ↦
    (Finset.univ : Finset (Fin N × Fin N)).sup fun p ↦
      ((exists_val_le_exp F₀ v (M p.1 p.2)).choose).toNat
  have hbound : ∀ (M : Matrix (Fin N) (Fin N) F₀) (i j : Fin N),
      v.valuation F₀ (M i j) ≤ WithZero.exp (boundMat M : ℤ) := fun M i j ↦
    (exists_val_le_exp F₀ v (M i j)).choose_spec.trans (WithZero.exp_le_exp.mpr
      ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr
        (Finset.le_sup (f := fun p : Fin N × Fin N ↦
          ((exists_val_le_exp F₀ v (M p.1 p.2)).choose).toNat) (Finset.mem_univ (i, j))))))
  refine ⟨boundMat u⁻¹.1, boundMat u.1, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [mem_boxLat_iff] at hw
    change w ∈ mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ N u) (stdLat F₀ v)
    rw [mem_mapLat_iff, ← map_inv]
    intro k
    by_cases hk : k < N
    · rw [stableGLToAut_of_apply_lt F₀ N u⁻¹ w hk, mem_rv_iff]
      refine Valuation.map_sum_le (v.valuation F₀) fun j _ ↦ ?_
      rw [map_mul]
      calc v.valuation F₀ (u⁻¹.1 ⟨k, hk⟩ j) * v.valuation F₀ (w j)
          ≤ WithZero.exp (boundMat u⁻¹.1 : ℤ) * WithZero.exp (-(boundMat u⁻¹.1 : ℤ)) :=
            mul_le_mul' (hbound u⁻¹.1 ⟨k, hk⟩ j) (hw.1 j.1 j.isLt)
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel]; rfl
    · rw [stableGLToAut_of_apply_ge F₀ N u⁻¹ w (not_lt.mp hk)]; exact hw.2 k (not_lt.mp hk)
  · obtain ⟨x, hx, rfl⟩ := hw
    rw [mem_boxLat_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · change v.valuation F₀ (stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N u) x i) ≤ _
      rw [stableGLToAut_of_apply_lt F₀ N u x hi]
      refine Valuation.map_sum_le (v.valuation F₀) fun j _ ↦ ?_
      rw [map_mul]
      exact (mul_le_mul' (hbound u.1 ⟨i, hi⟩ j) ((mem_rv_iff F₀ v).mp (hx j.1))).trans_eq
        (mul_one _)
    · change stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N u) x i ∈ Rv F₀ v
      rw [stableGLToAut_of_apply_ge F₀ N u x hi]; exact hx i

private lemma exists_sup_rvLattice (L₁ L₂ : RvLattice F₀ v) :
    ∃ g : TauCeti.StableGeneralLinearGroup F₀, L₁.1 ⊔ L₂.1 = mapLat F₀ v g (stdLat F₀ v) := by
  obtain ⟨g₁, hg₁⟩ := L₁.2; obtain ⟨g₂, hg₂⟩ := L₂.2
  obtain ⟨N, u₁, u₂, rfl, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ g₁ g₂
  obtain ⟨r₁, s₁, hr₁, hs₁⟩ := exists_boxLat_bounds_of_finGL F₀ v N u₁
  obtain ⟨r₂, s₂, hr₂, hs₂⟩ := exists_boxLat_bounds_of_finGL F₀ v N u₂
  let r : ℕ := max r₁ r₂; let s : ℕ := max s₁ s₂
  let M : Submodule (Rv F₀ v) (ℕ →₀ F₀) := L₁.1 ⊔ L₂.1
  have hL₁_eq : (TauCeti.StableGeneralLinearGroup.of F₀ N u₁ • stdLatObj F₀ v).1 = L₁.1 := hg₁.symm
  have hL₂_eq : (TauCeti.StableGeneralLinearGroup.of F₀ N u₂ • stdLatObj F₀ v).1 = L₂.1 := hg₂.symm
  have hM_lo : (boxLat F₀ v N (-(r : ℤ))).1 ≤ M := by
    have h1 : (boxLat F₀ v N (-(r : ℤ))).1 ≤ (boxLat F₀ v N (-(r₁ : ℤ))).1 :=
      boxLat_mono F₀ v N (by omega)
    have h2 : (boxLat F₀ v N (-(r₁ : ℤ))).1 ≤ L₁.1 := hr₁.trans hL₁_eq.le
    exact (h1.trans h2).trans le_sup_left
  have hM_hi : M ≤ (boxLat F₀ v N (s : ℤ)).1 := by
    have h1 : L₁.1 ≤ (boxLat F₀ v N (s : ℤ)).1 :=
      (hL₁_eq.symm.le.trans hs₁).trans (boxLat_mono F₀ v N (by omega))
    have h2 : L₂.1 ≤ (boxLat F₀ v N (s : ℤ)).1 :=
      (hL₂_eq.symm.le.trans hs₂).trans (boxLat_mono F₀ v N (by omega))
    exact sup_le h1 h2
  let emb : (Fin N → F₀) →ₗ[Rv F₀ v] (ℕ →₀ F₀) :=
    { toFun := fun x ↦ ∑ i : Fin N, Finsupp.single (i : ℕ) (x i)
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, Finsupp.smul_single, Finset.smul_sum] }
  have hemb_lt : ∀ (x : Fin N → F₀) (i : Fin N), emb x i = x i := fun x i ↦ by
    change (∑ j : Fin N, Finsupp.single (j : ℕ) (x j)) (i : ℕ) = x i
    rw [finsupp_sum_apply, Finset.sum_eq_single i]
    · exact Finsupp.single_eq_same
    · intro j _ hj; exact Finsupp.single_eq_of_ne (fun h ↦ hj (Fin.ext h.symm))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hemb_ge : ∀ (x : Fin N → F₀) {k : ℕ}, N ≤ k → emb x k = 0 := fun x k hk ↦ by
    change (∑ j : Fin N, Finsupp.single (j : ℕ) (x j)) k = 0
    rw [finsupp_sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (by omega : k ≠ (j : ℕ))
  let toF : (Fin N → Rv F₀ v) →ₗ[Rv F₀ v] (ℕ →₀ F₀) :=
    { toFun := fun x ↦ (unifF F₀ v)⁻¹ ^ s • emb fun i ↦ (x i : F₀)
      map_add' := fun x y ↦ by
        change (unifF F₀ v)⁻¹ ^ s • emb ((fun i ↦ (x i : F₀)) + fun i ↦ (y i : F₀)) = _
        rw [map_add, smul_add]
      map_smul' := fun c x ↦ by
        change (unifF F₀ v)⁻¹ ^ s • emb (c • fun i ↦ (x i : F₀)) = _
        rw [map_smul, smul_comm]; rfl }
  let U : Submodule (Rv F₀ v) (Fin N → Rv F₀ v) := M.comap toF
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun (Rv F₀ v) (Fin N)) U
  let bF : Fin k → (Fin N → F₀) := fun j i ↦ (unifF F₀ v)⁻¹ ^ s * ((b j).1 i : F₀)
  have hcancel : (unifF F₀ v) ^ s * (unifF F₀ v)⁻¹ ^ s = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (unifF_ne_zero F₀ v), one_pow]
  have hbF_lin : LinearIndependent F₀ bF := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    classical
    let t : ℕ := (Finset.univ : Finset (Fin k)).sup fun j ↦
      ((exists_val_le_exp F₀ v (c j)).choose).toNat
    have hc_mem : ∀ j : Fin k, (unifF F₀ v) ^ t * c j ∈ Rv F₀ v := fun j ↦ by
      rw [mem_rv_iff, map_mul, map_pow, val_unifF F₀ v, ← WithZero.exp_nsmul, nsmul_eq_mul]
      have h2 : (exists_val_le_exp F₀ v (c j)).choose ≤ (t : ℤ) :=
        (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
          (Finset.le_sup (f := fun l : Fin k ↦
            ((exists_val_le_exp F₀ v (c l)).choose).toNat) (Finset.mem_univ j)))
      calc WithZero.exp ((t : ℤ) * (-1)) * v.valuation F₀ (c j)
          ≤ WithZero.exp (-(t : ℤ)) * WithZero.exp (t : ℤ) := by
            rw [mul_neg, mul_one]
            exact mul_le_mul' le_rfl
              ((exists_val_le_exp F₀ v (c j)).choose_spec.trans (WithZero.exp_le_exp.mpr h2))
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel]; rfl
    let cRv : Fin k → Rv F₀ v := fun j ↦ ⟨(unifF F₀ v) ^ t * c j, hc_mem j⟩
    let evalF : Fin N → U →+ F₀ := fun i ↦
      (Rv F₀ v).subtype.toAddMonoidHom.comp
        ((Pi.evalAddMonoidHom _ i).comp U.subtype.toAddMonoidHom)
    have hsum0 : ∑ j : Fin k, cRv j • b j = 0 := by
      apply Subtype.ext; funext i; apply Subtype.ext
      change evalF i (∑ j : Fin k, cRv j • b j) = 0
      rw [map_sum]
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, bF] at hci
      have hmul : (unifF F₀ v) ^ t * (unifF F₀ v) ^ s *
          (∑ j : Fin k, c j * ((unifF F₀ v)⁻¹ ^ s * ((b j).1 i : F₀))) = 0 := by rw [hci, mul_zero]
      rw [Finset.mul_sum] at hmul
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmul
      change ((unifF F₀ v) ^ t * c j) * ((b j).1 i : F₀) = _
      calc ((unifF F₀ v) ^ t * c j) * ((b j).1 i : F₀)
          = ((unifF F₀ v) ^ t * c j) * ((unifF F₀ v) ^ s * (unifF F₀ v)⁻¹ ^ s) *
              ((b j).1 i : F₀) := by rw [hcancel, mul_one]
        _ = _ := by ring
    intro j
    exact (mul_eq_zero.mp (congrArg Subtype.val
      (Fintype.linearIndependent_iff.mp b.linearIndependent cRv hsum0 j))).resolve_left
      (pow_ne_zero t (unifF_ne_zero F₀ v))
  have hbF_span : Submodule.span F₀ (Set.range bF) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have he : ∀ i : Fin N, Pi.single i (1 : F₀) ∈ Submodule.span F₀ (Set.range bF) := fun i ↦ by
      have hu_mem : (unifF F₀ v) ^ (r + s) ∈ Rv F₀ v := by
        rw [mem_rv_iff, map_pow, val_unifF F₀ v, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact WithZero.exp_le_exp.mpr (by omega)
      let y : Fin N → Rv F₀ v := Pi.single i ⟨(unifF F₀ v) ^ (r + s), hu_mem⟩
      have hyU : y ∈ U := by
        refine hM_lo ?_; rw [mem_boxLat_iff]
        refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
        · change v.valuation F₀ (((unifF F₀ v)⁻¹ ^ s • emb fun m ↦ (y m : F₀)) l) ≤ _
          rw [Finsupp.smul_apply, smul_eq_mul, hemb_lt _ ⟨l, hl⟩]
          by_cases hli : ⟨l, hl⟩ = i
          · subst hli
            simp only [y, Pi.single_eq_same, pow_add, map_mul, map_pow, map_inv₀, val_unifF F₀ v,
              ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_neg, ← WithZero.exp_add]
            exact WithZero.exp_le_exp.mpr (by omega)
          · simp [y, Pi.single_eq_of_ne hli]
        · change ((unifF F₀ v)⁻¹ ^ s • emb fun m ↦ (y m : F₀)) l ∈ Rv F₀ v
          rw [Finsupp.smul_apply, smul_eq_mul, hemb_ge _ hl, mul_zero]; exact zero_mem _
      have hpi : Pi.single i (1 : F₀) =
          ∑ j : Fin k, ((unifF F₀ v)⁻¹ ^ r * (b.repr ⟨y, hyU⟩ j : F₀)) • bF j := by
        funext l
        let evalL : U →+ F₀ :=
          (Rv F₀ v).subtype.toAddMonoidHom.comp
            ((Pi.evalAddMonoidHom _ l).comp U.subtype.toAddMonoidHom)
        have hval : (y l : F₀) = ∑ j : Fin k, (b.repr ⟨y, hyU⟩ j : F₀) * ((b j).1 l : F₀) := by
          have h1 := congrArg evalL (b.sum_repr ⟨y, hyU⟩).symm
          rw [map_sum] at h1; exact h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bF]
        have hcalc : (∑ j : Fin k, (unifF F₀ v)⁻¹ ^ r * (b.repr ⟨y, hyU⟩ j : F₀) *
            ((unifF F₀ v)⁻¹ ^ s * ((b j).1 l : F₀))) =
            (unifF F₀ v)⁻¹ ^ (r + s) * (y l : F₀) := by
          rw [hval, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
        rw [hcalc]
        by_cases hli : l = i
        · subst hli
          simp only [y, Pi.single_eq_same, ← mul_pow, inv_mul_cancel₀ (unifF_ne_zero F₀ v), one_pow]
        · simp [y, Pi.single_eq_of_ne hli]
      rw [hpi]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [show x = ∑ i : Fin N, x i • Pi.single i (1 : F₀) by
      funext l; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he i)
  let basisF : Module.Basis (Fin k) F₀ (Fin N → F₀) := Module.Basis.mk hbF_lin hbF_span.ge
  have hkN : k = N := by
    have h1 := Module.finrank_eq_card_basis basisF
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h1; exact h1.symm
  let e : Fin N ≃ Fin k := finCongr hkN.symm
  let Mmat : Matrix (Fin N) (Fin N) F₀ := fun i j ↦ bF (e j) i
  have hMdet : Mmat.det ≠ 0 := by
    let basisN : Module.Basis (Fin N) F₀ (Fin N → F₀) := basisF.reindex e.symm
    let Nmat : Matrix (Fin N) (Fin N) F₀ := fun i j ↦ basisN.repr (Pi.single j (1 : F₀)) i
    have hMN : Mmat * Nmat = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsr := congrFun (basisN.sum_repr (Pi.single j (1 : F₀))) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsr
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hsr
      have hbN : basisN l i = Mmat i l := by simp [basisN, basisF, Mmat]
      rw [hbN, mul_comm]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
  let u : GL (Fin N) F₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero Mmat hMdet
  have hu_val : u.1 = Mmat := rfl
  refine ⟨TauCeti.StableGeneralLinearGroup.of F₀ N u, le_antisymm ?_ ?_⟩
  · intro w hw
    have hw_hi := hM_hi hw; rw [mem_boxLat_iff] at hw_hi
    let w_ge : ℕ →₀ F₀ := w - emb fun i ↦ w i
    have hw_ge_mem : w_ge ∈ M := hM_lo <| by
      rw [mem_boxLat_iff]
      exact ⟨fun i hi ↦ by simp [w_ge, hemb_lt _ ⟨i, hi⟩],
        fun i hi ↦ by simp [w_ge, hemb_ge _ hi, hw_hi.2 i hi]⟩
    have hw_fin : emb (fun i ↦ w i) ∈ M := by simpa [w_ge] using M.sub_mem hw hw_ge_mem
    let y : Fin N → Rv F₀ v := fun i ↦ ⟨(unifF F₀ v) ^ s * w i, by
      simpa only [zpow_natCast] using (val_unif_mul_mem_rv F₀ v).mp (hw_hi.1 i.1 i.isLt)⟩
    have hyU : y ∈ U := by
      change (unifF F₀ v)⁻¹ ^ s • emb (fun i ↦ (unifF F₀ v) ^ s * w i) ∈ M
      have heq : (unifF F₀ v)⁻¹ ^ s • emb (fun i ↦ (unifF F₀ v) ^ s * w i) = emb fun i ↦ w i := by
        ext l; by_cases hl : l < N
        · rw [Finsupp.smul_apply, smul_eq_mul, hemb_lt _ ⟨l, hl⟩, hemb_lt _ ⟨l, hl⟩,
            ← mul_assoc, mul_comm ((unifF F₀ v)⁻¹ ^ s), hcancel, one_mul]
        · rw [Finsupp.smul_apply, smul_eq_mul, hemb_ge _ (not_lt.mp hl), hemb_ge _ (not_lt.mp hl),
            mul_zero]
      rwa [heq]
    let x : ℕ →₀ F₀ := (emb fun j : Fin N ↦ (b.repr ⟨y, hyU⟩ (e j) : F₀)) + w_ge
    refine ⟨x, fun l ↦ ?_, ?_⟩
    · by_cases hl : l < N
      · rw [Finsupp.add_apply, hemb_lt _ ⟨l, hl⟩]
        simp only [w_ge, Finsupp.sub_apply, hemb_lt _ ⟨l, hl⟩, sub_self, add_zero]
        exact (b.repr ⟨y, hyU⟩ (e ⟨l, hl⟩)).2
      · rw [Finsupp.add_apply, hemb_ge _ (not_lt.mp hl), zero_add]
        simp only [w_ge, Finsupp.sub_apply, hemb_ge _ (not_lt.mp hl), sub_zero]
        exact hw_hi.2 l (not_lt.mp hl)
    · ext l
      change stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N u) x l = w l
      by_cases hl : l < N
      · rw [stableGLToAut_of_apply_lt F₀ N u x hl]
        have hx_lt : ∀ j : Fin N, x j = (b.repr ⟨y, hyU⟩ (e j) : F₀) := fun j ↦ by
          simp [x, w_ge, hemb_lt]
        simp only [hx_lt, hu_val, Mmat, bF]
        let evalL : U →+ F₀ :=
          (Rv F₀ v).subtype.toAddMonoidHom.comp
            ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).comp U.subtype.toAddMonoidHom)
        have heq_y : (y ⟨l, hl⟩ : F₀) = ∑ j : Fin N, (b.repr ⟨y, hyU⟩ (e j) : F₀) *
            ((b (e j)).1 ⟨l, hl⟩ : F₀) := by
          have h1 := congrArg evalL (b.sum_repr ⟨y, hyU⟩).symm
          rw [map_sum, ← Equiv.sum_comp e] at h1; exact h1
        have hcalc : (∑ j : Fin N, (unifF F₀ v)⁻¹ ^ s * ((b (e j)).1 ⟨l, hl⟩ : F₀) *
            (b.repr ⟨y, hyU⟩ (e j) : F₀)) = (unifF F₀ v)⁻¹ ^ s * (y ⟨l, hl⟩ : F₀) := by
          rw [heq_y, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hcalc]
        change (unifF F₀ v)⁻¹ ^ s * ((unifF F₀ v) ^ s * w l) = w l
        rw [← mul_assoc, mul_comm ((unifF F₀ v)⁻¹ ^ s), hcancel, one_mul]
      · rw [stableGLToAut_of_apply_ge F₀ N u x (not_lt.mp hl)]
        simp [x, w_ge, hemb_ge _ (not_lt.mp hl)]
  · rintro w ⟨x, hx, rfl⟩
    have hx_split : x = emb (fun j ↦ x j) + (x - emb fun j ↦ x j) := (add_sub_cancel _ _).symm
    have hge_mem : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N u)
        (x - emb fun j ↦ x j) ∈ M := hM_lo <| by
      rw [mem_boxLat_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [stableGLToAut_of_apply_lt F₀ N u _ hi]
        have h0 : (∑ j : Fin N, u.1 ⟨i, hi⟩ j * (x - emb fun m ↦ x m) j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hemb_lt]
        rw [h0, map_zero]; exact zero_le
      · rw [stableGLToAut_of_apply_ge F₀ N u _ hi]; simp [hemb_ge _ hi, hx i]
    have hlt_mem : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N u)
        (emb fun j ↦ x j) ∈ M := by
      have heq : stableGLToAut F₀ (TauCeti.StableGeneralLinearGroup.of F₀ N u)
          (emb fun j ↦ x j) = ∑ j : Fin N, (⟨x j, hx j.1⟩ : Rv F₀ v) • toF (b (e j)).1 := by
        ext l; rw [finsupp_sum_apply]
        by_cases hl : l < N
        · rw [stableGLToAut_of_apply_lt F₀ N u _ hl]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hemb_lt _ j]
          have hrhs : ((⟨x j, hx j.1⟩ : Rv F₀ v) • toF (b (e j)).1) l =
              x j * ((unifF F₀ v)⁻¹ ^ s * ((b (e j)).1 ⟨l, hl⟩ : F₀)) := by
            change x j * ((unifF F₀ v)⁻¹ ^ s * (emb fun m ↦ ((b (e j)).1 m : F₀)) l) = _
            rw [hemb_lt _ ⟨l, hl⟩]
          rw [hrhs, hu_val]; simp only [Mmat, bF]; ring
        · rw [stableGLToAut_of_apply_ge F₀ N u _ (not_lt.mp hl), hemb_ge _ (not_lt.mp hl)]
          symm; exact Finset.sum_eq_zero fun j _ ↦ by
            change x j * ((unifF F₀ v)⁻¹ ^ s * (emb fun m ↦ ((b (e j)).1 m : F₀)) l) = 0
            rw [hemb_ge _ (not_lt.mp hl), mul_zero, mul_zero]
      rw [heq]; exact M.sum_mem fun j _ ↦ M.smul_mem _ (b (e j)).2
    have hsum := M.add_mem hlt_mem hge_mem
    rwa [← map_add, ← hx_split] at hsum

/-- Join of two `R_v`-lattices in `RvLattice F₀ v` (`\label{prop:gqk2-tlb-acyc}`). -/
def supLat (L₁ L₂ : RvLattice F₀ v) : RvLattice F₀ v :=
  ⟨L₁.1 ⊔ L₂.1, exists_sup_rvLattice F₀ v L₁ L₂⟩

private lemma supLat_mono {L₁ L₂ L₃ L₄ : RvLattice F₀ v} (h₁ : L₁ ≤ L₂) (h₂ : L₃ ≤ L₄) :
    supLat F₀ v L₁ L₃ ≤ supLat F₀ v L₂ L₄ :=
  Subtype.mk_le_mk.mpr (sup_le_sup h₁ h₂)

/-- Diagonal representative `diag(ϖ^{-m}, ϖ^{-1}, …, ϖ^{-1})` for `canonLat m d`. -/
@[expose]
def canonDiag (m : ℤ) (d : ℕ) : GL (Fin (d + 1)) F₀ :=
  diagFinGL F₀ (d + 1) fun i ↦ if i.1 = 0 then unifU F₀ v ^ (-m) else (unifU F₀ v)⁻¹
/-- Canonical `R_v`-lattice `L'^{(m, d)}` scaling coordinate `0` by `ϖ^{-m}` and `1..d` by `ϖ⁻¹`
(`\label{def:gqk2-tlb-building}`). -/
def canonLat (m : ℤ) (d : ℕ) : RvLattice F₀ v :=
  TauCeti.StableGeneralLinearGroup.of F₀ (d + 1) (canonDiag F₀ v m d) • stdLatObj F₀ v
lemma mem_canonLat_iff (m : ℤ) (d : ℕ) (w : ℕ →₀ F₀) :
    w ∈ (canonLat F₀ v m d).1 ↔
      v.valuation F₀ (w 0) ≤ WithZero.exp m ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → v.valuation F₀ (w i) ≤ WithZero.exp (1 : ℤ)) ∧
      (∀ i : ℕ, d < i → v.valuation F₀ (w i) ≤ 1) := by
  change w ∈ mapLat F₀ v (TauCeti.StableGeneralLinearGroup.of F₀ (d + 1)
    (diagFinGL F₀ (d + 1) _)) (stdLat F₀ v) ↔ _
  rw [mem_mapLat_diagFinGL_iff]
  have hm_inv : (((unifU F₀ v ^ (-m))⁻¹ : F₀ˣ) : F₀) = (unifF F₀ v) ^ m := by
    rw [_root_.zpow_neg, inv_inv, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have h1_inv : ((((unifU F₀ v)⁻¹)⁻¹ : F₀ˣ) : F₀) = (unifF F₀ v) ^ (1 : ℤ) := by
    rw [inv_inv, zpow_one, Units.val_mk0]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(val_unif_mul_mem_rv F₀ v).mpr ?_, fun i hi1 hid ↦ (val_unif_mul_mem_rv F₀ v).mpr ?_,
      fun i hi ↦ (mem_rv_iff F₀ v).mp (h2 i hi)⟩
    · simpa only [↓reduceIte, hm_inv] using h1 ⟨0, Nat.zero_lt_succ d⟩
    · have hi0 : i ≠ 0 := by omega
      simpa only [hi0, ↓reduceIte, h1_inv] using h1 ⟨i, Nat.lt_succ_of_le hid⟩
  · rintro ⟨h0, hmid, hhi⟩
    refine ⟨fun i ↦ ?_, fun k hk ↦ (mem_rv_iff F₀ v).mpr (hhi k hk)⟩
    by_cases hi0 : i.1 = 0
    · simpa only [hi0, ↓reduceIte, hm_inv] using (val_unif_mul_mem_rv F₀ v).mp (hi0 ▸ h0)
    · simpa only [hi0, ↓reduceIte, h1_inv] using
        (val_unif_mul_mem_rv F₀ v).mp (hmid i.1 (by omega) (by omega))
@[simp]
lemma latVal_canonLat (m : ℤ) (d : ℕ) : latVal F₀ v (canonLat F₀ v m d) = m + d := by
  apply WithZero.exp_injective
  rw [exp_latVal_of_eq F₀ v (g := TauCeti.StableGeneralLinearGroup.of F₀ (d + 1)
    (canonDiag F₀ v m d)) rfl, StableGeneralLinearGroup.det_of,
    Matrix.GeneralLinearGroup.val_det_apply]
  change v.valuation F₀ (Matrix.diagonal _).det = _
  rw [Matrix.det_diagonal, map_prod, Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, val_unifU_zpow F₀ v (-m), neg_neg]
  have hterm : ∀ i : Fin d, v.valuation F₀ ((if (i.succ : ℕ) = 0 then
      unifU F₀ v ^ (-m) else (unifU F₀ v)⁻¹ : F₀ˣ) : F₀) = WithZero.exp (1 : ℤ) :=
    fun i ↦ by
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Units.val_inv_eq_inv_val, map_inv₀,
        Units.val_mk0, val_unifF F₀ v, ← WithZero.exp_neg, neg_neg]
  have hprod : (∏ i : Fin d, v.valuation F₀ ((if (i.succ : ℕ) = 0 then
      unifU F₀ v ^ (-m) else (unifU F₀ v)⁻¹ : F₀ˣ) : F₀)) =
      WithZero.exp (d : ℤ) := by
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  rw [hprod, ← WithZero.exp_add]
lemma canonLat_mono (m : ℤ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    canonLat F₀ v m d₁ ≤ canonLat F₀ v m d₂ := fun w hw ↦ by
  rw [mem_canonLat_iff] at hw ⊢
  refine ⟨hw.1, fun i hi1 hid ↦ ?_, fun i hi ↦ hw.2.2 i (lt_of_le_of_lt h hi)⟩
  by_cases h1 : i ≤ d₁
  · exact hw.2.1 i hi1 h1
  · exact (hw.2.2 i (by omega)).trans (WithZero.exp_le_exp.mpr (by omega))
lemma canonLat_le_unifInvSmul_zero (m : ℤ) (d : ℕ) :
    (canonLat F₀ v m d).1 ≤ unifInvSmul F₀ v (canonLat F₀ v m 0).1 := fun w hw ↦ by
  rw [mem_unifInvSmul_iff, mem_canonLat_iff]; rw [mem_canonLat_iff] at hw
  refine ⟨?_, fun _ h1 h0 ↦ by omega, fun i hi ↦ ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul, map_mul, val_unifF F₀ v]
    exact (mul_le_mul' (WithZero.exp_le_exp.mpr (by omega : (-1 : ℤ) ≤ 0)) hw.1).trans_eq
      (one_mul _)
  · rw [Finsupp.smul_apply, smul_eq_mul, map_mul, val_unifF F₀ v]
    by_cases hid : i ≤ d
    · calc WithZero.exp (-1 : ℤ) * v.valuation F₀ (w i)
          ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul' le_rfl (hw.2.1 i hi hid)
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel]; rfl
    · exact (mul_le_mul' (WithZero.exp_le_exp.mpr (by omega : (-1 : ℤ) ≤ 0))
        (hw.2.2 i (by omega))).trans_eq (one_mul _)

/-! ### 3. Affine Lattice Building `SimpGSet`, Prism Homotopies, and Augmented Acyclicity -/

/-- `p`-simplices of the stabilized affine `R_v`-lattice building `ℬ̃_∞`
(`\label{def:gqk2-tlb-building}`). -/
abbrev BuildingSimplex (p : ℕ) :=
  {σ : Fin (p + 1) →o RvLattice F₀ v // (σ (Fin.last p)).1 ≤ unifInvSmul F₀ v (σ 0).1}

/-- Simplicial face map on `BuildingSimplex F₀ v`. -/
@[expose]
def buildingFace (p : ℕ) (i : Fin (p + 2)) (σ : BuildingSimplex F₀ v (p + 1)) :
    BuildingSimplex F₀ v p :=
  ⟨σ.1.comp i.succAboveOrderEmb.toOrderHom, by
    have h0 : (σ.1 0).1 ≤ (σ.1 (i.succAbove 0)).1 := σ.1.monotone (Fin.zero_le _)
    have hlast : (σ.1 (i.succAbove (Fin.last p))).1 ≤ (σ.1 (Fin.last (p + 1))).1 :=
      σ.1.monotone (Fin.le_last _)
    exact hlast.trans (σ.2.trans (unifInvSmul_mono F₀ v h0))⟩

@[simp]
lemma buildingFace_apply (p : ℕ) (i : Fin (p + 2)) (σ : BuildingSimplex F₀ v (p + 1))
    (j : Fin (p + 1)) :
    (buildingFace F₀ v p i σ).1 j = σ.1 (i.succAbove j) := rfl

/-- Semi-simplicial `G`-set structure on `ℬ̃_∞` along any `ιG : G →* GL(F₀)`
(`\label{def:gqk2-tlb-building}`). -/
@[expose]
def buildingComplex {G : Type} [Group G]
    (ιG : G →* TauCeti.StableGeneralLinearGroup F₀) : SimpGSet G where
  X := BuildingSimplex F₀ v
  instAct p :=
    let act (g : G) (σ : BuildingSimplex F₀ v p) : BuildingSimplex F₀ v p :=
      ⟨⟨fun i ↦ ιG g • σ.1 i, fun _ _ h ↦ (smul_rvLattice_val F₀ v _ _).trans_le
        ((mapLat_mono F₀ v _ (σ.1.monotone h)).trans_eq (smul_rvLattice_val F₀ v _ _).symm)⟩,
        (smul_rvLattice_val F₀ v _ _).trans_le ((mapLat_mono F₀ v _ σ.2).trans_eq
          ((unifInvSmul_mapLat F₀ v _ _).symm.trans
            (congrArg (unifInvSmul F₀ v) (smul_rvLattice_val F₀ v _ _).symm)))⟩
    let _ : SMul G (BuildingSimplex F₀ v p) := ⟨act⟩
    { one_smul := fun σ ↦ Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by
        change ιG 1 • σ.1 i = σ.1 i; rw [map_one, one_smul]))
      mul_smul := fun g₁ g₂ σ ↦ Subtype.ext (OrderHom.ext _ _ (funext fun i ↦ by
        change ιG (g₁ * g₂) • σ.1 i = ιG g₁ • (ιG g₂ • σ.1 i); rw [map_mul, mul_smul])) }
  face := buildingFace F₀ v
  face_smul _ _ _ _ := Subtype.ext (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  face_comp _ a b hab σ := Subtype.ext (OrderHom.ext _ _ (funext fun j ↦
    congrArg σ.1 (by
      change a.castSucc.succAbove (b.succAbove j) = b.succ.succAbove (a.succAbove j)
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      have hab' : a.1 ≤ b.1 := hab; split_ifs <;> simp_all <;> omega)))

/-- Monotone valuation type `i ↦ latVal (σ i)` of a simplex in `ℬ̃_∞`. -/
@[expose]
def simplexType {p : ℕ} (σ : BuildingSimplex F₀ v p) : Fin (p + 1) →o ℤ :=
  ⟨fun i ↦ latVal F₀ v (σ.1 i), fun _ _ h ↦ latVal_mono F₀ v (σ.1.monotone h)⟩

/-- Canonical simplex representative of a monotone integer tuple `m : Fin (p + 1) →o ℤ`. -/
@[expose]
def canonSimplex {p : ℕ} (m : Fin (p + 1) →o ℤ) : BuildingSimplex F₀ v p :=
  ⟨⟨fun i ↦ canonLat F₀ v (m 0) (m i - m 0).toNat, fun _ _ hij ↦
      canonLat_mono F₀ v (m 0) (Int.toNat_le_toNat (sub_le_sub_right (m.monotone hij) _))⟩,
    by
      change (canonLat F₀ v (m 0) (m (Fin.last p) - m 0).toNat).1 ≤
        unifInvSmul F₀ v (canonLat F₀ v (m 0) (m 0 - m 0).toNat).1
      rw [show (m 0 - m 0).toNat = 0 by simp]
      exact canonLat_le_unifInvSmul_zero F₀ v (m 0) (m (Fin.last p) - m 0).toNat⟩

@[simp]
lemma canonSimplex_apply {p : ℕ} (m : Fin (p + 1) →o ℤ) (i : Fin (p + 1)) :
    (canonSimplex F₀ v m).1 i = canonLat F₀ v (m 0) (m i - m 0).toNat := rfl

@[simp]
lemma simplexType_canonSimplex {p : ℕ} (m : Fin (p + 1) →o ℤ) :
    simplexType F₀ v (canonSimplex F₀ v m) = m := by
  ext i
  change latVal F₀ v (canonLat F₀ v (m 0) (m i - m 0).toNat) = m i
  rw [latVal_canonLat, Int.toNat_of_nonneg (sub_nonneg.mpr (m.monotone (Fin.zero_le i)))]
  omega

@[simp]
lemma simplexType_face {p : ℕ} (i : Fin (p + 2)) (σ : BuildingSimplex F₀ v (p + 1)) :
    simplexType F₀ v (buildingFace F₀ v p i σ) =
      (simplexType F₀ v σ).comp i.succAboveOrderEmb.toOrderHom := rfl

end LocalSetup

section PrismHomotopy

/-- Face map on monotone `(p + 1)`-chains `Fin (p + 2) →o α`. -/
@[expose]
def orderFace {α : Type*} [Preorder α] (p : ℕ) (i : Fin (p + 2))
    (σ : Fin (p + 2) →o α) : Fin (p + 1) →o α :=
  σ.comp i.succAboveOrderEmb.toOrderHom

/-- Alternating face boundary differential on free `ℤ`-chains of monotone tuples. -/
def orderBdry {α : Type*} [Preorder α] (p : ℕ) :
    ((Fin (p + 2) →o α) →₀ ℤ) →ₗ[ℤ] ((Fin (p + 1) →o α) →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ ↦
    ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lsingle (orderFace p i σ)

@[simp]
lemma orderBdry_single {α : Type*} [Preorder α] (p : ℕ) (σ : Fin (p + 2) →o α) (n : ℤ) :
    orderBdry p (Finsupp.single σ n) =
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (orderFace p i σ) n := by
  simp only [orderBdry, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply]

/-- `j`-th prism simplex interpolating between order homomorphisms `f ≤ g`. -/
@[expose]
def prismSimp {α : Type*} [Preorder α] {f g : α →o α} (hfg : ∀ x, f x ≤ g x)
    {p : ℕ} (j : Fin (p + 1)) (σ : Fin (p + 1) →o α) : Fin (p + 2) →o α :=
  ⟨fun k ↦ if k ≤ j.castSucc then f (σ (j.predAbove k)) else g (σ (j.predAbove k)),
    fun k₁ k₂ hk ↦ by
      dsimp only
      have hp : j.predAbove k₁ ≤ j.predAbove k₂ := Fin.predAbove_right_monotone j hk
      split_ifs with h1 h2 h2
      · exact f.monotone (σ.monotone hp)
      · exact (hfg _).trans (g.monotone (σ.monotone hp))
      · exact False.elim (h1 (hk.trans h2))
      · exact g.monotone (σ.monotone hp)⟩

/-- Chain homotopy operator `prismHom hfg p` interpolating between `f` and `g`. -/
def prismHom {α : Type*} [Preorder α] {f g : α →o α} (hfg : ∀ x, f x ≤ g x)
    (p : ℕ) : ((Fin (p + 1) →o α) →₀ ℤ) →ₗ[ℤ] ((Fin (p + 2) →o α) →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ ↦
    ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.lsingle (prismSimp hfg j σ)

@[simp]
lemma prismHom_single {α : Type*} [Preorder α] {f g : α →o α} (hfg : ∀ x, f x ≤ g x)
    (p : ℕ) (σ : Fin (p + 1) →o α) (n : ℤ) :
    prismHom hfg p (Finsupp.single σ n) =
      ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j : ℕ)) • Finsupp.single (prismSimp hfg j σ) n := by
  simp only [prismHom, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply]

lemma prismHom_zero_eq {α : Type*} [Preorder α] {f g : α →o α} (hfg : ∀ x, f x ≤ g x)
    (c : (Fin 1 →o α) →₀ ℤ) :
    orderBdry 0 (prismHom hfg 0 c) =
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 1 →o α ↦ g.comp σ) c -
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 1 →o α ↦ f.comp σ) c := by
  have hc : (orderBdry 0).comp (prismHom hfg 0) =
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 1 →o α ↦ g.comp σ) -
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 1 →o α ↦ f.comp σ) :=
    Finsupp.lhom_ext fun σ n ↦ by
      simp only [LinearMap.coe_comp, LinearMap.sub_apply, Function.comp_apply, prismHom_single,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, zero_add, pow_zero,
        pow_one, one_smul, neg_one_smul, add_zero, orderBdry_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      have h0 : orderFace 0 0 (prismSimp hfg 0 σ) = g.comp σ := by ext k; fin_cases k; rfl
      have h1 : orderFace 0 (0 : Fin 1).succ (prismSimp hfg 0 σ) = f.comp σ := by
        ext k; fin_cases k; rfl
      rw [h0, h1]; abel
  exact DFunLike.congr_fun hc c

lemma prismHom_one_eq {α : Type*} [Preorder α] {f g : α →o α} (hfg : ∀ x, f x ≤ g x)
    (c : (Fin 2 →o α) →₀ ℤ) :
    orderBdry 1 (prismHom hfg 1 c) + prismHom hfg 0 (orderBdry 0 c) =
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 2 →o α ↦ g.comp σ) c -
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 2 →o α ↦ f.comp σ) c := by
  have hc : (orderBdry 1).comp (prismHom hfg 1) + (prismHom hfg 0).comp (orderBdry 0) =
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 2 →o α ↦ g.comp σ) -
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 2 →o α ↦ f.comp σ) :=
    Finsupp.lhom_ext fun σ n ↦ by
      simp only [LinearMap.coe_comp, LinearMap.add_apply, LinearMap.sub_apply, Function.comp_apply,
        prismHom_single, orderBdry_single, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
        Fin.val_succ, zero_add, pow_zero, pow_one, one_smul, neg_one_smul, add_zero,
        show (-1 : ℤ) ^ (1 + 1) = 1 by decide, map_add, map_neg, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      have e1 : orderFace 1 0 (prismSimp hfg 0 σ) = g.comp σ := by ext k; fin_cases k <;> rfl
      have e2 : orderFace 1 (0 : Fin 2).succ (prismSimp hfg 0 σ) =
          orderFace 1 (0 : Fin 2).succ (prismSimp hfg (0 : Fin 1).succ σ) := by
        ext k; fin_cases k <;> rfl
      have e3 : orderFace 1 ((0 : Fin 1).succ.succ) (prismSimp hfg 0 σ) =
          prismSimp hfg 0 (orderFace 0 (0 : Fin 1).succ σ) := by ext k; fin_cases k <;> rfl
      have e4 : orderFace 1 0 (prismSimp hfg (0 : Fin 1).succ σ) =
          prismSimp hfg 0 (orderFace 0 0 σ) := by ext k; fin_cases k <;> rfl
      have e5 : orderFace 1 ((0 : Fin 1).succ.succ) (prismSimp hfg (0 : Fin 1).succ σ) =
          f.comp σ := by ext k; fin_cases k <;> rfl
      rw [e1, e2, e3, e4, e5]; abel
  exact DFunLike.congr_fun hc c

lemma prismHom_two_eq {α : Type*} [Preorder α] {f g : α →o α} (hfg : ∀ x, f x ≤ g x)
    (c : (Fin 3 →o α) →₀ ℤ) :
    orderBdry 2 (prismHom hfg 2 c) + prismHom hfg 1 (orderBdry 1 c) =
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o α ↦ g.comp σ) c -
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o α ↦ f.comp σ) c := by
  have hc : (orderBdry 2).comp (prismHom hfg 2) + (prismHom hfg 1).comp (orderBdry 1) =
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o α ↦ g.comp σ) -
      Finsupp.lmapDomain ℤ ℤ (fun σ : Fin 3 →o α ↦ f.comp σ) :=
    Finsupp.lhom_ext fun σ n ↦ by
      simp only [LinearMap.coe_comp, LinearMap.add_apply, LinearMap.sub_apply, Function.comp_apply,
        prismHom_single, orderBdry_single, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
        Fin.val_succ, zero_add, pow_zero, pow_one, one_smul, neg_one_smul, add_zero,
        show (-1 : ℤ) ^ (1 + 1) = 1 by decide, show (-1 : ℤ) ^ (1 + 1 + 1) = -1 by decide,
        map_add, map_neg, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have a0 : orderFace 2 0 (prismSimp hfg 0 σ) = g.comp σ := by ext k; fin_cases k <;> rfl
      have a1 : orderFace 2 (0 : Fin 3).succ (prismSimp hfg 0 σ) =
          orderFace 2 (0 : Fin 3).succ (prismSimp hfg (0 : Fin 2).succ σ) := by
        ext k; fin_cases k <;> rfl
      have a2 : orderFace 2 (0 : Fin 2).succ.succ (prismSimp hfg 0 σ) =
          prismSimp hfg 0 (orderFace 1 (0 : Fin 2).succ σ) := by ext k; fin_cases k <;> rfl
      have a3 : orderFace 2 (0 : Fin 1).succ.succ.succ (prismSimp hfg 0 σ) =
          prismSimp hfg 0 (orderFace 1 (0 : Fin 1).succ.succ σ) := by ext k; fin_cases k <;> rfl
      have b0 : orderFace 2 0 (prismSimp hfg (0 : Fin 2).succ σ) =
          prismSimp hfg 0 (orderFace 1 0 σ) := by ext k; fin_cases k <;> rfl
      have b2 : orderFace 2 (0 : Fin 2).succ.succ (prismSimp hfg (0 : Fin 2).succ σ) =
          orderFace 2 (0 : Fin 2).succ.succ (prismSimp hfg (0 : Fin 1).succ.succ σ) := by
        ext k; fin_cases k <;> rfl
      have b3 : orderFace 2 (0 : Fin 1).succ.succ.succ (prismSimp hfg (0 : Fin 2).succ σ) =
          prismSimp hfg (0 : Fin 1).succ (orderFace 1 (0 : Fin 1).succ.succ σ) := by
        ext k; fin_cases k <;> rfl
      have c0 : orderFace 2 0 (prismSimp hfg (0 : Fin 1).succ.succ σ) =
          prismSimp hfg (0 : Fin 1).succ (orderFace 1 0 σ) := by ext k; fin_cases k <;> rfl
      have c1 : orderFace 2 (0 : Fin 3).succ (prismSimp hfg (0 : Fin 1).succ.succ σ) =
          prismSimp hfg (0 : Fin 1).succ (orderFace 1 (0 : Fin 2).succ σ) := by
        ext k; fin_cases k <;> rfl
      have c3 : orderFace 2 (0 : Fin 1).succ.succ.succ (prismSimp hfg (0 : Fin 1).succ.succ σ) =
          f.comp σ := by ext k; fin_cases k <;> rfl
      rw [a0, a1, a2, a3, b0, b2, b3, c0, c1, c3]; abel
  exact DFunLike.congr_fun hc c

end PrismHomotopy

section Acyclicity

variable (F₀ : Type) [Field F₀] [NumberField F₀] (v : HeightOneSpectrum (𝓞 F₀))

/-- Augmented acyclicity of `ℬ̃_∞` in degrees `0` and `1` via prism homotopies on box truncations
(`\label{prop:gqk2-tlb-acyc}`). -/
theorem building_acyclic {G : Type} [Group G]
    (ιG : G →* TauCeti.StableGeneralLinearGroup F₀) :
    (∀ y : (buildingComplex F₀ v ιG).X 0 →₀ ℤ,
      (Finsupp.lsum ℤ fun _ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) y = 0 →
      y ∈ LinearMap.range (hFace0 (buildingComplex F₀ v ιG) 0)) ∧
    (∀ u : (buildingComplex F₀ v ιG).X 1 →₀ ℤ,
      hFace0 (buildingComplex F₀ v ιG) 0 u = 0 →
      u ∈ LinearMap.range (hFace0 (buildingComplex F₀ v ιG) 1)) := by
  classical
  let K := buildingComplex F₀ v ιG
  let inc : ∀ p, (K.X p →₀ ℤ) →ₗ[ℤ] ((Fin (p + 1) →o RvLattice F₀ v) →₀ ℤ) :=
    fun _ ↦ Finsupp.lmapDomain ℤ ℤ Subtype.val
  have hinc_inj : ∀ p, Function.Injective (inc p) := fun _ ↦
    Finsupp.mapDomain_injective Subtype.val_injective
  have hinc_face : ∀ p c, inc p (hFace0 K p c) = orderBdry p (inc (p + 1) c) := fun p c ↦
    DFunLike.congr_fun (show (inc p).comp (hFace0 K p) = (orderBdry p).comp (inc (p + 1)) from
      Finsupp.lhom_ext fun σ n ↦ by
      change inc p (hFace0 K p (Finsupp.single σ n)) =
        orderBdry p (inc (p + 1) (Finsupp.single σ n))
      rw [hFace0_single, map_sum,
        show inc (p + 1) (Finsupp.single σ n) = Finsupp.single σ.1 n from Finsupp.mapDomain_single,
        orderBdry_single]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_zsmul]; congr 1; exact Finsupp.mapDomain_single) c
  let truncHom : ℕ → ℤ → RvLattice F₀ v →o RvLattice F₀ v := fun N k ↦
    ⟨fun L ↦ supLat F₀ v L (boxLat F₀ v N k), fun _ _ h ↦ supLat_mono F₀ v h le_rfl⟩
  have htrunc_le : ∀ N k L, truncHom N k L ≤ truncHom N (k + 1) L := fun N k L ↦
    supLat_mono F₀ v le_rfl (boxLat_mono F₀ v N (by omega))
  have hstep1 : ∀ N k p (σ : BuildingSimplex F₀ v p),
      ((truncHom N k).comp σ.1 (Fin.last p)).1 ≤
        unifInvSmul F₀ v ((truncHom N k).comp σ.1 0).1 := fun N k p σ ↦ by
    change (σ.1 (Fin.last p)).1 ⊔ (boxLat F₀ v N k).1 ≤
      unifInvSmul F₀ v ((σ.1 0).1 ⊔ (boxLat F₀ v N k).1)
    rw [unifInvSmul_sup]; exact sup_le_sup σ.2 (le_unifInvSmul_self F₀ v _)
  have hstep2 : ∀ N k p (j : Fin (p + 1)) (σ : BuildingSimplex F₀ v p),
      (prismSimp (htrunc_le N k) j σ.1 (Fin.last (p + 1))).1 ≤
        unifInvSmul F₀ v (prismSimp (htrunc_le N k) j σ.1 0).1 := fun N k p j σ ↦ by
    have h0 : prismSimp (htrunc_le N k) j σ.1 0 = truncHom N k (σ.1 0) := by
      change (if (0 : Fin (p + 2)) ≤ j.castSucc then truncHom N k (σ.1 (j.predAbove 0))
        else truncHom N (k + 1) (σ.1 (j.predAbove 0))) = _
      rw [ite_eq_left (Fin.zero_le _)]; congr 2
    have hl : prismSimp (htrunc_le N k) j σ.1 (Fin.last (p + 1)) =
        truncHom N (k + 1) (σ.1 (Fin.last p)) := by
      let lp := Fin.last (p + 1)
      have hnot : ¬ (lp ≤ j.castSucc) := not_le_of_gt (Fin.castSucc_lt_last j)
      change (if lp ≤ j.castSucc then truncHom N k (σ.1 (j.predAbove lp))
        else truncHom N (k + 1) (σ.1 (j.predAbove lp))) = _
      rw [ite_eq_right hnot]; congr 2; ext
      rw [Fin.predAbove_of_castSucc_lt j lp (Fin.castSucc_lt_last j)]; simp [lp]
    rw [h0, hl]
    change (σ.1 (Fin.last p)).1 ⊔ (boxLat F₀ v N (k + 1)).1 ≤
      unifInvSmul F₀ v ((σ.1 0).1 ⊔ (boxLat F₀ v N k).1)
    rw [unifInvSmul_sup]; exact sup_le_sup σ.2 (boxLat_succ_le_unifInvSmul F₀ v N k)
  let mapK : ∀ (N : ℕ) (k : ℤ) (p : ℕ), (K.X p →₀ ℤ) →ₗ[ℤ] (K.X p →₀ ℤ) :=
    fun N k p ↦ Finsupp.lmapDomain ℤ ℤ fun σ ↦ ⟨(truncHom N k).comp σ.1, hstep1 N k p σ⟩
  let homK : ∀ (N : ℕ) (k : ℤ) (p : ℕ), (K.X p →₀ ℤ) →ₗ[ℤ] (K.X (p + 1) →₀ ℤ) :=
    fun N k p ↦ Finsupp.lsum ℤ fun σ ↦
      ∑ j : Fin (p + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        Finsupp.lsingle (R := ℤ) ⟨prismSimp (htrunc_le N k) j σ.1, hstep2 N k p j σ⟩
  have hcomp_hom : ∀ N k p z,
      inc (p + 1) (homK N k p z) = prismHom (htrunc_le N k) p (inc p z) := fun N k p z ↦
    DFunLike.congr_fun (show (inc (p + 1)).comp (homK N k p) =
        (prismHom (htrunc_le N k) p).comp (inc p) from
      Finsupp.lhom_ext fun σ n ↦ by
        change inc (p + 1) (homK N k p (Finsupp.single σ n)) =
          prismHom (htrunc_le N k) p (inc p (Finsupp.single σ n))
        rw [show inc p (Finsupp.single σ n) = Finsupp.single σ.1 n from Finsupp.mapDomain_single,
          prismHom_single]
        simp only [homK, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
          map_sum, map_zsmul]
        exact Finset.sum_congr rfl fun j _ ↦ by congr 1; exact Finsupp.mapDomain_single) z
  have hcomp_map : ∀ N m p z,
      inc p (mapK N m p z) =
        Finsupp.lmapDomain ℤ ℤ (fun σ : Fin (p + 1) →o RvLattice F₀ v ↦ (truncHom N m).comp σ)
          (inc p z) := fun N m p z ↦
    DFunLike.congr_fun (show (inc p).comp (mapK N m p) =
        (Finsupp.lmapDomain ℤ ℤ fun σ ↦ (truncHom N m).comp σ).comp (inc p) from
      Finsupp.lhom_ext fun σ n ↦ by
      change inc p (mapK N m p (Finsupp.single σ n)) =
        Finsupp.lmapDomain ℤ ℤ _ (inc p (Finsupp.single σ n))
      rw [show mapK N m p (Finsupp.single σ n) =
          Finsupp.single ⟨(truncHom N m).comp σ.1, hstep1 N m p σ⟩ n from Finsupp.mapDomain_single,
        show inc p (Finsupp.single σ n) = Finsupp.single σ.1 n from Finsupp.mapDomain_single]
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; exact Finsupp.mapDomain_single) z
  have hhom0 : ∀ N k c, hFace0 K 0 (homK N k 0 c) = mapK N (k + 1) 0 c - mapK N k 0 c :=
    fun N k c ↦ hinc_inj 0 <| by
      rw [hinc_face 0, map_sub, hcomp_hom, hcomp_map, hcomp_map]
      exact prismHom_zero_eq (htrunc_le N k) (inc 0 c)
  have hhom1 : ∀ N k c, hFace0 K 1 (homK N k 1 c) + homK N k 0 (hFace0 K 0 c) =
      mapK N (k + 1) 1 c - mapK N k 1 c := fun N k c ↦ hinc_inj 1 <| by
    rw [map_add, hinc_face 1, map_sub, hcomp_hom, hcomp_hom, hinc_face 0, hcomp_map, hcomp_map]
    exact prismHom_one_eq (htrunc_le N k) (inc 1 c)
  have hfin_box : ∀ (S : Finset (RvLattice F₀ v)),
      ∃ (N r s : ℕ), ∀ L ∈ S, boxLat F₀ v N (-(r : ℤ)) ≤ L ∧ L ≤ boxLat F₀ v N (s : ℤ) := by
    intro S
    choose g_of hg_of using fun L : RvLattice F₀ v ↦ L.2
    choose n_of u_of hu_of using fun L : RvLattice F₀ v ↦
      TauCeti.StableGeneralLinearGroup.exists_of (g_of L)
    let N : ℕ := S.sup n_of
    have hstab : ∀ L ∈ S, ∃ u : GL (Fin N) F₀,
        L = TauCeti.StableGeneralLinearGroup.of F₀ N u • stdLatObj F₀ v := fun L hL ↦ by
      refine ⟨TauCeti.stabilizeGL F₀ (Finset.le_sup hL) (u_of L), Subtype.ext ?_⟩
      change L.1 = mapLat F₀ v _ (stdLat F₀ v)
      rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hu_of L, hg_of L]
    choose r_of s_of hrs_of using fun (L : S) ↦
      exists_boxLat_bounds_of_finGL F₀ v N (hstab L.1 L.2).choose
    refine ⟨N, Finset.univ.sup r_of, Finset.univ.sup s_of, fun L hL ↦ ?_⟩
    have hr : r_of ⟨L, hL⟩ ≤ Finset.univ.sup r_of := Finset.le_sup (Finset.mem_univ _)
    have hs : s_of ⟨L, hL⟩ ≤ Finset.univ.sup s_of := Finset.le_sup (Finset.mem_univ _)
    rw [(hstab L hL).choose_spec]
    exact ⟨(boxLat_mono F₀ v N (by omega)).trans (hrs_of ⟨L, hL⟩).1,
      (hrs_of ⟨L, hL⟩).2.trans (boxLat_mono F₀ v N (by omega))⟩
  refine ⟨fun y hy ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨N, r, s, hS⟩ := hfin_box (y.support.image fun σ ↦ σ.1 0)
    let c0 : K.X 0 := ⟨⟨fun _ ↦ boxLat F₀ v N (s : ℤ), fun _ _ _ ↦ le_rfl⟩,
      le_unifInvSmul_self F₀ v _⟩
    have hmap_lo : mapK N (-(r : ℤ)) 0 y = y := by
      conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single y, Finsupp.sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [show mapK N (-(r : ℤ)) 0 (Finsupp.single σ (y σ)) =
        Finsupp.single ⟨(truncHom N (-(r : ℤ))).comp σ.1, _⟩ (y σ) from Finsupp.mapDomain_single]
      congr 1; apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
      apply Subtype.ext; exact sup_eq_left.mpr (hS (σ.1 0) (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)).1
    have hmap_hi : mapK N (s : ℤ) 0 y = 0 := by
      have hconst : mapK N (s : ℤ) 0 y =
          ((Finsupp.lsum ℤ fun _ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) y) • Finsupp.single c0 1 := by
        rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rw [show mapK N (s : ℤ) 0 (Finsupp.single σ (y σ)) =
            Finsupp.single ⟨(truncHom N (s : ℤ)).comp σ.1, _⟩ (y σ) from Finsupp.mapDomain_single,
          Finsupp.lsum_single, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
        congr 1; apply Subtype.ext; apply OrderHom.ext; funext i; fin_cases i
        apply Subtype.ext; exact sup_eq_right.mpr (hS (σ.1 0) (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)).2
      rw [hconst, hy, zero_smul]
    refine ⟨-(∑ t ∈ Finset.range (r + s), homK N (-(r : ℤ) + (t : ℤ)) 0 y), ?_⟩
    have htel : hFace0 K 0 (∑ t ∈ Finset.range (r + s), homK N (-(r : ℤ) + (t : ℤ)) 0 y) =
        mapK N (s : ℤ) 0 y - mapK N (-(r : ℤ)) 0 y := by
      rw [map_sum]
      have hterm : ∀ t : ℕ, hFace0 K 0 (homK N (-(r : ℤ) + (t : ℤ)) 0 y) =
          mapK N (-(r : ℤ) + ((t + 1 : ℕ) : ℤ)) 0 y - mapK N (-(r : ℤ) + (t : ℤ)) 0 y := fun t ↦ by
        rw [hhom0, show -(r : ℤ) + (t : ℤ) + 1 = -(r : ℤ) + ((t + 1 : ℕ) : ℤ) by push_cast; ring]
      simp only [hterm]
      have hs := Finset.sum_range_sub (fun t : ℕ ↦ mapK N (-(r : ℤ) + (t : ℤ)) 0 y) (r + s)
      rwa [show -(r : ℤ) + ((r + s : ℕ) : ℤ) = (s : ℤ) by push_cast; ring,
        show -(r : ℤ) + ((0 : ℕ) : ℤ) = -(r : ℤ) by push_cast; ring] at hs
    rw [map_neg, htel, hmap_hi, hmap_lo, zero_sub, neg_neg]
  · obtain ⟨N, r, s, hS⟩ := hfin_box
      (u.support.biUnion fun σ ↦ Finset.univ.image fun i : Fin 2 ↦ σ.1 i)
    let bN := boxLat F₀ v N (s : ℤ)
    let c1 : K.X 1 := ⟨⟨fun _ ↦ bN, fun _ _ _ ↦ le_rfl⟩, le_unifInvSmul_self F₀ v _⟩
    let c2 : K.X 2 := ⟨⟨fun _ ↦ bN, fun _ _ _ ↦ le_rfl⟩, le_unifInvSmul_self F₀ v _⟩
    have hc2_face : hFace0 K 1 (Finsupp.single c2 1) = Finsupp.single c1 1 := by
      rw [hFace0_single, Fin.sum_univ_three]
      have hf : ∀ i : Fin 3, K.face 1 i c2 = c1 := fun _ ↦ Subtype.ext (OrderHom.ext _ _ rfl)
      simp only [hf, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
        neg_one_smul, show (-1 : ℤ) ^ 2 = 1 by decide]; abel
    have hmap_lo : mapK N (-(r : ℤ)) 1 u = u := by
      conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
      conv_rhs => rw [← Finsupp.sum_single u, Finsupp.sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [show mapK N (-(r : ℤ)) 1 (Finsupp.single σ (u σ)) =
        Finsupp.single ⟨(truncHom N (-(r : ℤ))).comp σ.1, _⟩ (u σ) from Finsupp.mapDomain_single]
      congr 1; apply Subtype.ext; apply OrderHom.ext; funext i; apply Subtype.ext
      exact sup_eq_left.mpr (hS (σ.1 i)
        (Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)).1
    have hmap_hi : mapK N (s : ℤ) 1 u =
        ((Finsupp.lsum ℤ fun _ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) u) • Finsupp.single c1 1 := by
      rw [← Finsupp.sum_single u, Finsupp.sum, map_sum, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [show mapK N (s : ℤ) 1 (Finsupp.single σ (u σ)) =
          Finsupp.single ⟨(truncHom N (s : ℤ)).comp σ.1, _⟩ (u σ) from Finsupp.mapDomain_single,
        Finsupp.lsum_single, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1; apply Subtype.ext; apply OrderHom.ext; funext i; apply Subtype.ext
      exact sup_eq_right.mpr (hS (σ.1 i)
        (Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)).2
    refine ⟨((Finsupp.lsum ℤ fun _ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) u) • Finsupp.single c2 1 -
      ∑ t ∈ Finset.range (r + s), homK N (-(r : ℤ) + (t : ℤ)) 1 u, ?_⟩
    have htel : hFace0 K 1 (∑ t ∈ Finset.range (r + s), homK N (-(r : ℤ) + (t : ℤ)) 1 u) =
        mapK N (s : ℤ) 1 u - mapK N (-(r : ℤ)) 1 u := by
      rw [map_sum]
      have hterm : ∀ t : ℕ, hFace0 K 1 (homK N (-(r : ℤ) + (t : ℤ)) 1 u) =
          mapK N (-(r : ℤ) + ((t + 1 : ℕ) : ℤ)) 1 u - mapK N (-(r : ℤ) + (t : ℤ)) 1 u := fun t ↦ by
        have hh := hhom1 N (-(r : ℤ) + (t : ℤ)) u; rw [hu, map_zero, add_zero] at hh
        rw [hh, show -(r : ℤ) + (t : ℤ) + 1 = -(r : ℤ) + ((t + 1 : ℕ) : ℤ) by push_cast; ring]
      simp only [hterm]
      have hs := Finset.sum_range_sub (fun t : ℕ ↦ mapK N (-(r : ℤ) + (t : ℤ)) 1 u) (r + s)
      rwa [show -(r : ℤ) + ((r + s : ℕ) : ℤ) = (s : ℤ) by push_cast; ring,
        show -(r : ℤ) + ((0 : ℕ) : ℤ) = -(r : ℤ) by push_cast; ring] at hs
    rw [map_sub, map_zsmul, hc2_face, htel, hmap_hi, hmap_lo]; abel

/-- Ground witness exercising `canonLat`, `latVal_canonLat`, and `simplexType_canonSimplex` over `ℚ`
(`\label{prop:gqk2-tlb-ground}`). -/
theorem ground_tame_lattice_building (v : HeightOneSpectrum (𝓞 ℚ)) :
    let m : Fin 2 →o ℤ := ⟨fun i ↦ (i : ℤ), fun _ _ h ↦ Int.ofNat_le.mpr h⟩
    latVal ℚ v (canonLat ℚ v 2 3) = 5 ∧ simplexType ℚ v (canonSimplex ℚ v m) = m :=
  ⟨by rw [latVal_canonLat]; norm_num, simplexType_canonSimplex ℚ v _⟩

end Acyclicity

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameLatticeBuilding
