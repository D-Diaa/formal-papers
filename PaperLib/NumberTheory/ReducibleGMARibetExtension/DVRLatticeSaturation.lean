module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Module.Lattice

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Length

/-!
# DVR Lattice Saturation, Quotient Lengths, and Lattice Representations

This module develops discrete valuation ring (DVR) lattice tools and basic representation
constructions on stable submodules and quotients, proved under standard Lean axioms:

* `GaloisDeformation.dvrSaturatedSubmodule`: DVR saturation `Λ ∩ W` of a `K`-subspace `W ≤ V`
  inside an `R`-lattice `Λ`, with torsion-free and free quotient over any PID.
* `GaloisDeformation.length_quotient_pow_maximalIdeal_of_free` and
  `GaloisDeformation.isFiniteLength_lattice_quotient`: exact length formula `n * finrank R L`
  for `L ⧸ (𝔪^n • ⊤)` and finite length for arbitrary DVR lattice quotients.
* `GaloisDeformation.latticeSubmoduleRep`, `GaloisDeformation.latticeQuotientRep`,
  `GaloisDeformation.pow_maximalIdeal_smul_stable`, `GaloisDeformation.ideal_pow_smul_le_self`:
  induced `R[G]`-representations on `G`-stable submodules and quotients, and `𝔪^m`-stability.

## Main declarations

* `GaloisDeformation.dvrSaturatedSubmodule`, `GaloisDeformation.dvrSaturatedSubmodule_def`,
  `GaloisDeformation.mem_dvrSaturatedSubmodule_iff`,
  `GaloisDeformation.dvrSaturatedSubmodule_isTorsionFree_quotient`,
  `GaloisDeformation.free_quotient_dvrSaturatedSubmodule`,
  `GaloisDeformation.isLattice_dvrSaturatedSubmodule`,
  `GaloisDeformation.isFullLattice_dvrSaturatedSubmodule`.
* `GaloisDeformation.isFiniteLength_quotient_pow_maximalIdeal_of_free`,
  `GaloisDeformation.length_quotient_pow_maximalIdeal_of_free`,
  `GaloisDeformation.isFiniteLength_lattice_quotient`.
* `GaloisDeformation.latticeSubmoduleRep`, `GaloisDeformation.latticeSubmoduleRep_apply`,
  `GaloisDeformation.latticeQuotientRep`, `GaloisDeformation.latticeQuotientRep_apply_mk`,
  `GaloisDeformation.pow_maximalIdeal_smul_stable`, `GaloisDeformation.ideal_pow_smul_le_self`.
-/

public section

open IsLocalRing
open scoped Pointwise

namespace GaloisDeformation

universe uR uK uG uV

section DVRSaturation

section DVRSaturationBasic

variable {R : Type uR} {K : Type uK} {V : Type uV} [CommRing R] [Ring K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- Saturation `Λ ∩ W` of a `K`-subspace `W ≤ V` inside an `R`-submodule `Λ ≤ V`, viewed as an
`R`-submodule of `Λ`. -/
@[expose] def dvrSaturatedSubmodule (Λ : Submodule R V) (W : Submodule K V) : Submodule R Λ :=
  (W.restrictScalars R).comap Λ.subtype

/-- Definitional equation for `dvrSaturatedSubmodule`. -/
theorem dvrSaturatedSubmodule_def (Λ : Submodule R V) (W : Submodule K V) :
    dvrSaturatedSubmodule Λ W = (W.restrictScalars R).comap Λ.subtype := rfl

/-- Membership characterization for `dvrSaturatedSubmodule`. -/
@[simp, grind =]
theorem mem_dvrSaturatedSubmodule_iff {Λ : Submodule R V} {W : Submodule K V} {x : Λ} :
    x ∈ dvrSaturatedSubmodule Λ W ↔ (x : V) ∈ W := Iff.rfl

end DVRSaturationBasic

section DVRSaturationField

variable {R : Type uR} {K : Type uK} {V : Type uV} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The quotient `Λ ⧸ dvrSaturatedSubmodule Λ W` is torsion-free over any domain `R` injecting
into a field `K`. -/
theorem dvrSaturatedSubmodule_isTorsionFree_quotient [IsDomain R]
    (hinj : Function.Injective (algebraMap R K)) (Λ : Submodule R V) (W : Submodule K V) :
    Module.IsTorsionFree R (Λ ⧸ dvrSaturatedSubmodule Λ W) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r q hrq ↦ (em (r = 0)).imp_right fun hr ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrq
    rw [Submodule.Quotient.mk_eq_zero]
    have halg : algebraMap R K r ≠ 0 := fun h0 ↦ hr (hinj (h0.trans (map_zero _).symm))
    have hxW : algebraMap R K r • (x : V) ∈ W := by rw [algebraMap_smul K r (x : V)]; exact hrq
    have hinv := W.smul_mem (algebraMap R K r)⁻¹ hxW; rwa [inv_smul_smul₀ halg] at hinv

/-- Over a principal ideal domain `R` injecting into a field `K`, the saturated quotient
`Λ ⧸ dvrSaturatedSubmodule Λ W` of a finitely generated `R`-submodule `Λ` is free. -/
theorem free_quotient_dvrSaturatedSubmodule [IsDomain R] [IsPrincipalIdealRing R]
    (hinj : Function.Injective (algebraMap R K)) (Λ : Submodule R V) [Module.Finite R Λ]
    (W : Submodule K V) : Module.Free R (Λ ⧸ dvrSaturatedSubmodule Λ W) :=
  have := dvrSaturatedSubmodule_isTorsionFree_quotient hinj Λ W
  Module.Free.of_basis (Module.basisOfFiniteTypeTorsionFree' (R := R)).2

private theorem fg_dvrSaturatedSubmodule [IsNoetherianRing R]
    (Λ : Submodule R V) [Λ.IsLattice K] (W : Submodule K V) :
    ((Λ ⊓ W.restrictScalars R).comap (W.subtype.restrictScalars R)).FG := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite (A := K) (M := Λ)
  have heq : (dvrSaturatedSubmodule Λ W).map Λ.subtype = Λ ⊓ W.restrictScalars R := by
    ext x; simp only [Submodule.mem_map, Submodule.coe_subtype, mem_dvrSaturatedSubmodule_iff,
      Submodule.mem_inf, Submodule.restrictScalars_mem]
    exact ⟨fun ⟨y, hyW, hyx⟩ ↦ hyx ▸ ⟨y.2, hyW⟩, fun ⟨hxΛ, hxW⟩ ↦ ⟨⟨x, hxΛ⟩, hxW, rfl⟩⟩
  let e : ((Λ ⊓ W.restrictScalars R).comap (W.subtype.restrictScalars R) : Submodule R W) ≃ₗ[R]
      (Λ ⊓ W.restrictScalars R : Submodule R V) :=
    { toFun x := ⟨(x.1 : V), x.2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      invFun y := ⟨⟨y.1, y.2.2⟩, y.2⟩, left_inv _ := rfl, right_inv _ := rfl }
  have hfg := heq ▸ (IsNoetherian.noetherian (dvrSaturatedSubmodule Λ W)).map Λ.subtype
  exact Module.Finite.iff_fg.mp
    (@Module.Finite.equiv R _ _ _ _ _ _ _ (Module.Finite.iff_fg.mpr hfg) e.symm)

/-- Over a Noetherian domain `R` with fraction field `K`, the saturation `Λ ∩ W` inside a lattice
`Λ` is an `R`-lattice in `W`. -/
theorem isLattice_dvrSaturatedSubmodule [IsNoetherianRing R] [IsFractionRing R K]
    (Λ : Submodule R V) [Λ.IsLattice K] (W : Submodule K V) :
    ((Λ ⊓ W.restrictScalars R).comap (W.subtype.restrictScalars R)).IsLattice K :=
  Submodule.IsLattice.of_fg K (fg_dvrSaturatedSubmodule Λ W)

/-- Over a Noetherian domain `R` with fraction field `K`, the saturation `Λ ∩ W` inside a full
lattice `Λ` is a full `R`-lattice in `W`. -/
theorem isFullLattice_dvrSaturatedSubmodule [IsNoetherianRing R] [IsFractionRing R K]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (W : Submodule K V) :
    ((Λ ⊓ W.restrictScalars R).comap (W.subtype.restrictScalars R)).IsFullLattice K := by
  refine { toIsLattice := isLattice_dvrSaturatedSubmodule Λ W, span_eq_top := eq_top_iff.mpr ?_ }
  rintro w _; obtain ⟨r, hr0, hrw⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K Λ
    (Submodule.IsFullLattice.span_eq_top (A := K) (M := Λ)) (w : V)
  have hK0 : algebraMap R K r ≠ 0 :=
    fun h0 ↦ hr0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hrwW : r • w ∈ (Λ ⊓ W.restrictScalars R).comap (W.subtype.restrictScalars R) :=
    ⟨hrw, by change r • (w : V) ∈ W; rw [← algebraMap_smul K r]; exact W.smul_mem _ w.2⟩
  rw [← inv_smul_smul₀ hK0 w]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by rw [algebraMap_smul]; exact hrwW))

end DVRSaturationField

end DVRSaturation

section LatticeLengths

variable {R : Type uR} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Over a DVR `R`, `L ⧸ (maximalIdeal R ^ n • ⊤)` has finite length for any finitely generated
`R`-module `L`. -/
theorem isFiniteLength_quotient_pow_maximalIdeal_of_free
    {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L] (n : ℕ) :
    IsFiniteLength R (L ⧸ (maximalIdeal R ^ n • (⊤ : Submodule R L))) := by
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact @IsFiniteLength.of_subsingleton R _ _ _ _ (Submodule.Quotient.subsingleton_iff.mpr rfl)
  | succ k =>
    have hrad : (maximalIdeal R ^ (k + 1)).radical.IsMaximal := by
      rw [Ideal.radical_pow _ (Nat.succ_ne_zero k),
        Ideal.IsPrime.radical (maximalIdeal.isMaximal R).isPrime]
      exact maximalIdeal.isMaximal R
    exact Ideal.isFiniteLength_quotient_smul_top_of_isMaximal_radical _ hrad L

private noncomputable def quotientPowSMulEquivPi
    {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L] (n : ℕ) :
    (L ⧸ (maximalIdeal R ^ n • (⊤ : Submodule R L))) ≃ₗ[R]
      (Module.Free.ChooseBasisIndex R L → R ⧸ maximalIdeal R ^ n) :=
  let b := Module.Free.chooseBasis R L; let I := maximalIdeal R ^ n
  let φ : L →ₗ[R] (Module.Free.ChooseBasisIndex R L → R ⧸ I) :=
    { toFun x i := Ideal.Quotient.mk I (b.repr x i), map_add' _ _ := by ext i; simp [map_add]
      map_smul' _ _ := by ext i; simp [RingHom.id_apply]; rfl }
  have hbi : ∀ c i, φ (b c) i = if c = i then 1 else 0 := fun c i ↦ by
    change Ideal.Quotient.mk I (b.repr (b c) i) = _; rw [Module.Basis.repr_self_apply]
    split_ifs <;> simp
  have hsurj : Function.Surjective φ := fun y ↦ ⟨∑ c, (Quotient.out (y c)) • b c, by
    ext i; simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hbi, smul_ite, smul_zero]
    rw [Finset.sum_eq_single i (fun _ _ hci ↦ by simp [hci]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [Algebra.smul_def]⟩
  have hker : LinearMap.ker φ = I • (⊤ : Submodule R L) := le_antisymm
    (fun x hx ↦ by
      rw [← b.sum_repr x]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul ?_
        Submodule.mem_top
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hx) i))
    (Submodule.smul_le.mpr fun r hr x _ ↦ by
      rw [LinearMap.mem_ker]; ext i; simp only [φ, map_smul, Pi.smul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.zero_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]; exact I.mul_mem_right _ hr)
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Exact length formula `Module.length R (L ⧸ (maximalIdeal R ^ n • ⊤)) = n * finrank R L` for a
finitely generated free module `L` over a DVR `R`. -/
theorem length_quotient_pow_maximalIdeal_of_free
    {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L] (n : ℕ) :
    Module.length R (L ⧸ (maximalIdeal R ^ n • (⊤ : Submodule R L))) =
      (n : ℕ∞) * Module.finrank R L := by
  let b := Module.Free.chooseBasis R L
  rw [(quotientPowSMulEquivPi (R := R) (L := L) n).length_eq, Module.length_pi_of_fintype,
    Finset.sum_congr rfl (fun _ _ ↦ IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R n),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Module.finrank_eq_card_basis b]; ring

/-- Over a DVR `R` with fraction field `K`, for any `R`-lattice `Λ` and full `R`-lattice `Λ'`
in `V`, the quotient `Λ ⧸ Λ'.comap Λ.subtype` has finite `R`-length. -/
theorem isFiniteLength_lattice_quotient {K : Type uK} {V : Type uV} [Field K] [Algebra R K]
    [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {Λ Λ' : Submodule R V} [Λ.IsLattice K] [Λ'.IsFullLattice K] :
    IsFiniteLength R (Λ ⧸ Λ'.comap Λ.subtype) := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite (A := K) (M := Λ)
  obtain ⟨n, hn⟩ := Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le (R := R) (K := K)
    Λ' (Submodule.IsLattice.fg (A := K) (M := Λ))
  exact IsFiniteLength.of_surjective (isFiniteLength_quotient_pow_maximalIdeal_of_free (L := Λ) n)
    (Submodule.factor_surjective
      (Submodule.smul_le.mpr fun r hr ⟨_, hx⟩ _ ↦ hn (Submodule.smul_mem_smul hr hx)))

end LatticeLengths

section LatticeRepresentations

/-- `R[G]`-representation on a `G`-stable `R`-submodule `M ≤ V`. -/
@[expose] noncomputable def latticeSubmoduleRep
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) {M : Submodule R V} (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    Representation R G M where
  toFun g :=
    { toFun x := ⟨ρ g x.1, hM g x.1 x.2⟩, map_add' x y := Subtype.ext (map_add (ρ g) x.1 y.1)
      map_smul' r x := Subtype.ext (by
        change ρ g (r • (x : V)) = r • ρ g (x : V)
        rw [← algebraMap_smul K r (x : V), ← algebraMap_smul K r (ρ g (x : V)), map_smul]) }
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [map_mul]

/-- Evaluating `latticeSubmoduleRep` on `x : M` coerces to `ρ g x`. -/
@[simp, grind =]
theorem latticeSubmoduleRep_apply
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) {M : Submodule R V} (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M)
    (g : G) (x : M) :
    ((latticeSubmoduleRep ρ hM g x) : V) = ρ g x := rfl

/-- `R[G]`-representation on a quotient `M ⧸ N.comap M.subtype` of `G`-stable `R`-submodules
`N ≤ M ≤ V`. -/
@[expose] noncomputable def latticeQuotientRep
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) {M N : Submodule R V} (_hNM : N ≤ M)
    (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) (hN : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) :
    Representation R G (M ⧸ N.comap M.subtype) where
  toFun g := Submodule.mapQ (N.comap M.subtype) (N.comap M.subtype)
    (latticeSubmoduleRep ρ hM g) fun x hx ↦ hN g x.1 hx
  map_one' := by ext x; simp
  map_mul' g h := by
    ext x; change Submodule.Quotient.mk (latticeSubmoduleRep ρ hM (g * h) x) =
      Submodule.Quotient.mk (latticeSubmoduleRep ρ hM g (latticeSubmoduleRep ρ hM h x))
    rw [map_mul]; rfl

/-- Evaluating `latticeQuotientRep` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem latticeQuotientRep_apply_mk
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) {M N : Submodule R V} (hNM : N ≤ M)
    (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) (hN : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N)
    (g : G) (x : M) :
    latticeQuotientRep ρ hNM hM hN g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ρ g x.1, hM g x.1 x.2⟩ := rfl

/-- Any power of the maximal ideal preserves `G`-stability of an `R`-submodule `M ≤ V`. -/
theorem pow_maximalIdeal_smul_stable
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) {M : Submodule R V}
    (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) (m : ℕ) :
    ∀ g : G, ∀ x ∈ maximalIdeal R ^ m • M, ρ g x ∈ maximalIdeal R ^ m • M := fun g x hx ↦
  Submodule.smul_induction_on hx
    (fun r hr y hy ↦ by
      change ρ g (r • y) ∈ maximalIdeal R ^ m • M
      rw [← algebraMap_smul K r y, map_smul, algebraMap_smul K r (ρ g y)]
      exact Submodule.smul_mem_smul hr (hM g y hy))
    (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)

/-- Multiplying an `R`-submodule `M` on the left by an ideal `I` stays inside `M`. -/
theorem ideal_pow_smul_le_self {R : Type uR} {V : Type uV} [CommRing R] [AddCommGroup V]
    [Module R V] (I : Ideal R) (M : Submodule R V) : I • M ≤ M :=
  Submodule.smul_le.mpr fun r _ _ hx ↦ M.smul_mem r hx

end LatticeRepresentations

end GaloisDeformation
