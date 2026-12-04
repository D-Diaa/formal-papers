module

public import PaperLib.NumberTheory.IwasawaTateTwistFitting.AlgebraStructure
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.CoinvariantDiscrepancy
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.CoinvariantEuler
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.FittingCharacteristic
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.PseudoNullFree
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.SpecializationFitting
public import PaperLib.NumberTheory.IwasawaTateTwistFitting.TateTwistAction
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.PseudoNull

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Unified Iwasawa Algebra Structure, Fitting Ideals, and Tate-Twist Coinvariants

Primary unifying entry module for `PaperLib/NumberTheory/IwasawaTateTwistFitting/`. Building on
`AlgebraStructure`, `PseudoNullFree`, `FittingCharacteristic`, `TateTwistAction`,
`SpecializationFitting`, `CoinvariantEuler`, and `CoinvariantDiscrepancy` (under standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound` only), this module provides:

1. **Algebra-equivalence scalar pullback (`AlgEquivPullback`)**:
   functorial pullback of a module `M` along any `O`-algebra equivalence `φ : A ≃ₐ[O] B` (in
   particular `procyclicCompletedGroupAlgebraEquiv : O⟦X⟧ ≃ₐ[O] completedGroupAlgebra O Γ`), with
   full `@[ext]` / `@[simp, grind =]` API, diamond-free base `O`-tower over `O⟦X⟧`, and exact
   transport of `Module.Finite`, `Module.IsTorsion`, `IsPseudoNull`, `PseudoNullFree`,
   `fittingIdeal`, and `charIdeal`.
2. **End-to-end synthesis theorems**:
   - `iwasawaModule_procyclic_twist_fitting_synthesis` and
     `iwasawaModule_procyclic_fitting_specialization`, uniting the completed group-algebra
     coordinate `O⟦X⟧ ≃ₐ[O] O⟦Γ⟧`, Serre–Iwasawa torsion decomposition, Cornut–Vatsal
     factorization, cofinite finiteness of twisted invariants/coinvariants, Herbrand ratio, and
     Fitting specialization;
   - `iwasawaModule_no_finite_submodule_twist_synthesis` and
     `iwasawaModule_no_finite_submodule_fitting_specialization`, linking the absence of nontrivial
     finite submodules to `pd_Λ ≤ 1`, `Fitt_0^Λ = char_Λ`, trivial invariants `M(j)^Γ = 0`, and
     exact coinvariant cardinality and Fitting specialization;
   - `iwasawaModule_level_twist_fitting_euler_synthesis`, uniting level-`n` (`Γ_n`, `ω_{p,n}`)
     Fitting specialization, finiteness criteria, pseudo-null boundary ratios, and pseudo-null-free
     collapse.
3. **Master `[Nontrivial]` witness (`padicInt_iwasawaModuleTwistFitting_master_witness`)**:
   simultaneously verifying the topological coordinate `ℤ_[p]⟦X⟧ ≃A[ℤ_[p]] ℤ_[p]⟦ℤ_[p]⟧`, the
   projective-dimension separation `Λ / (p, X)` (`pd = 2`) vs. `Λ / (X^2 + p)` (`pd ≤ 1`), and the
   explicit coinvariant discrepancy on `Λ / (X - (u^2 - 1)) × Λ / (p, X)` (`u = 1 + p`).
-/

public section

noncomputable section

open CategoryTheory IsLocalRing PowerSeries Submodule
open Iwasawa (omegaSeries)
open scoped Pointwise Polynomial PowerSeries

namespace NumberTheory.IwasawaTateTwistFitting

universe u v w

/-! ### 1. Algebra-Equivalence Scalar Pullback Functor and Invariant Transport -/

section AlgEquivPullback

/-- Pullback of a `B`-module `M` along an `O`-algebra equivalence `φ : A ≃ₐ[O] B`. -/
@[ext] structure AlgEquivPullback {O A B : Type*} [CommRing O] [CommRing A] [CommRing B]
    [Algebra O A] [Algebra O B] (φ : A ≃ₐ[O] B) (M : Type*) where
  /-- The underlying element of `M`. -/
  ofPullback : M

section PullbackAPI

variable {O A B : Type*} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B]
  (φ : A ≃ₐ[O] B)

/-- Underlying ring homomorphism `A →+* B` attached to `φ : A ≃ₐ[O] B` for pullback
semilinearity. -/
def AlgEquivPullback.ringHom : A →+* B := (φ : A →+* B)

/-- Inverse ring homomorphism `B →+* A` attached to `φ : A ≃ₐ[O] B` for pullback
semilinearity. -/
def AlgEquivPullback.symmRingHom : B →+* A := (φ.symm : B →+* A)

/-- `RingHomInvPair` for `AlgEquivPullback.ringHom φ` and `AlgEquivPullback.symmRingHom φ`. -/
instance instRingHomInvPairAlgEquivPullback :
    RingHomInvPair (AlgEquivPullback.ringHom φ) (AlgEquivPullback.symmRingHom φ) :=
  ⟨RingHom.ext fun _ ↦ φ.symm_apply_apply _, RingHom.ext fun _ ↦ φ.apply_symm_apply _⟩

/-- `RingHomInvPair` for `AlgEquivPullback.symmRingHom φ` and `AlgEquivPullback.ringHom φ`. -/
instance instRingHomInvPairAlgEquivPullbackSymm :
    RingHomInvPair (AlgEquivPullback.symmRingHom φ) (AlgEquivPullback.ringHom φ) :=
  ⟨RingHom.ext fun _ ↦ φ.apply_symm_apply _, RingHom.ext fun _ ↦ φ.symm_apply_apply _⟩

/-- Definitional expansion of `AlgEquivPullback.ringHom`. -/
@[simp, grind =] theorem AlgEquivPullback.ringHom_apply (a : A) :
    AlgEquivPullback.ringHom φ a = φ a := (rfl)

/-- Definitional expansion of `AlgEquivPullback.symmRingHom`. -/
@[simp, grind =] theorem AlgEquivPullback.symmRingHom_apply (b : B) :
    AlgEquivPullback.symmRingHom φ b = φ.symm b := (rfl)

variable (M : Type*)

instance instInhabitedAlgEquivPullback [Inhabited M] :
    Inhabited (AlgEquivPullback φ M) :=
  ⟨⟨default⟩⟩

instance instSubsingletonAlgEquivPullback [Subsingleton M] :
    Subsingleton (AlgEquivPullback φ M) :=
  ⟨fun _ _ ↦ AlgEquivPullback.ext (Subsingleton.elim _ _)⟩

instance instNontrivialAlgEquivPullback [Nontrivial M] :
    Nontrivial (AlgEquivPullback φ M) :=
  let ⟨a, b, hab⟩ := exists_pair_ne M
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg AlgEquivPullback.ofPullback h)⟩⟩

instance instAddCommMonoidAlgEquivPullback [AddCommMonoid M] :
    AddCommMonoid (AlgEquivPullback φ M) :=
  { add x y := ⟨x.ofPullback + y.ofPullback⟩
    add_assoc _ _ _ := AlgEquivPullback.ext (add_assoc _ _ _)
    zero := ⟨0⟩
    zero_add _ := AlgEquivPullback.ext (zero_add _)
    add_zero _ := AlgEquivPullback.ext (add_zero _)
    nsmul n x := ⟨n • x.ofPullback⟩
    nsmul_zero _ := AlgEquivPullback.ext (zero_nsmul _)
    nsmul_succ n _ := AlgEquivPullback.ext (succ_nsmul _ n)
    add_comm _ _ := AlgEquivPullback.ext (add_comm _ _) }

instance instAddCommGroupAlgEquivPullback [AddCommGroup M] :
    AddCommGroup (AlgEquivPullback φ M) :=
  { instAddCommMonoidAlgEquivPullback φ M with
    neg x := ⟨-x.ofPullback⟩
    zsmul n x := ⟨n • x.ofPullback⟩
    zsmul_zero' _ := AlgEquivPullback.ext (zero_zsmul _)
    neg_add_cancel _ := AlgEquivPullback.ext (neg_add_cancel _)
    zsmul_succ' n _ := AlgEquivPullback.ext (SubNegMonoid.zsmul_succ' n _)
    zsmul_neg' n _ := AlgEquivPullback.ext (SubNegMonoid.zsmul_neg' n _) }

variable {φ M}

/-- Definitional `ofPullback` of zero. -/
@[simp, grind =] theorem ofPullback_zero [AddCommMonoid M] :
    (0 : AlgEquivPullback φ M).ofPullback = 0 := (rfl)

/-- Definitional `ofPullback` of addition. -/
@[simp, grind =] theorem ofPullback_add [AddCommMonoid M] (x y : AlgEquivPullback φ M) :
    (x + y).ofPullback = x.ofPullback + y.ofPullback := (rfl)

/-- Definitional `ofPullback` of negation. -/
@[simp, grind =] theorem ofPullback_neg [AddCommGroup M] (x : AlgEquivPullback φ M) :
    (-x).ofPullback = -x.ofPullback := (rfl)

variable (φ M)

/-- The canonical additive equivalence `M ≃+ AlgEquivPullback φ M`. -/
def toPullback [AddCommMonoid M] : M ≃+ AlgEquivPullback φ M :=
  { toFun m := ⟨m⟩, invFun x := x.ofPullback, left_inv _ := rfl, right_inv _ := rfl,
    map_add' _ _ := rfl }

variable {φ M}

/-- Definitional expansion of `toPullback`. -/
theorem toPullback_def [AddCommMonoid M] (m : M) : toPullback φ M m = ⟨m⟩ := (rfl)

/-- Applying `ofPullback` after `toPullback` returns the original element of `M`. -/
@[simp, grind =] theorem ofPullback_toPullback [AddCommMonoid M] (m : M) :
    (toPullback φ M m).ofPullback = m := (rfl)

/-- Applying `toPullback` after `ofPullback` returns the original element of
`AlgEquivPullback φ M`. -/
@[simp, grind =] theorem toPullback_ofPullback [AddCommMonoid M] (x : AlgEquivPullback φ M) :
    toPullback φ M x.ofPullback = x := (rfl)

/-- Applying `(toPullback φ M).symm` returns `x.ofPullback`. -/
@[simp, grind =] theorem toPullback_symm_apply [AddCommMonoid M] (x : AlgEquivPullback φ M) :
    (toPullback φ M).symm x = x.ofPullback := (rfl)

variable (φ M)

noncomputable instance instSMulAlgEquivPullback [AddCommGroup M] [Module B M] :
    SMul A (AlgEquivPullback φ M) :=
  ⟨fun a x ↦ ⟨φ a • x.ofPullback⟩⟩

noncomputable instance instModuleAlgEquivPullback [AddCommGroup M] [Module B M] :
    Module A (AlgEquivPullback φ M) :=
  { one_smul x := AlgEquivPullback.ext (by change φ 1 • _ = _; simp)
    smul_zero a := AlgEquivPullback.ext (by change φ a • (0 : M) = 0; simp)
    zero_smul x := AlgEquivPullback.ext (by change φ 0 • _ = 0; simp)
    smul_add a x y := AlgEquivPullback.ext (smul_add _ x.ofPullback y.ofPullback)
    mul_smul a₁ a₂ x := AlgEquivPullback.ext (by change _ • _ = _; rw [map_mul, mul_smul]; rfl)
    add_smul a₁ a₂ x := AlgEquivPullback.ext (by change _ • _ = _; rw [map_add, add_smul]; rfl) }

variable {φ M}

/-- `a • toPullback φ M m = toPullback φ M (φ a • m)`. -/
@[simp, grind =] theorem smul_toPullback [AddCommGroup M] [Module B M] (a : A) (m : M) :
    a • toPullback φ M m = toPullback φ M (φ a • m) := (rfl)

/-- `(a • x).ofPullback = φ a • x.ofPullback`. -/
@[simp, grind =] theorem ofPullback_smul [AddCommGroup M] [Module B M] (a : A)
    (x : AlgEquivPullback φ M) :
    (a • x).ofPullback = φ a • x.ofPullback := (rfl)

section PowerSeriesBase

variable {O' B' : Type*} [CommRing O'] [CommRing B'] [Algebra O' B']
  (ψ : O'⟦X⟧ ≃ₐ[O'] B') (N : Type*)

instance instModuleBasePowerSeriesAlgEquivPullback [AddCommMonoid N] [Module O' N] :
    Module O' (AlgEquivPullback ψ N) :=
  { smul r x := ⟨r • x.ofPullback⟩
    one_smul _ := AlgEquivPullback.ext (one_smul O' _)
    mul_smul _ _ _ := AlgEquivPullback.ext (mul_smul _ _ _)
    smul_zero _ := AlgEquivPullback.ext (smul_zero _)
    smul_add _ _ _ := AlgEquivPullback.ext (smul_add _ _ _)
    add_smul _ _ _ := AlgEquivPullback.ext (add_smul _ _ _)
    zero_smul _ := AlgEquivPullback.ext (zero_smul O' _) }

/-- Over `A = O⟦X⟧`, the base `O`-scalar action on `AlgEquivPullback ψ N` agrees with the
`O`-action on `N`. -/
@[simp, grind =] theorem base_smul_toPullback [AddCommMonoid N] [Module O' N] (r : O') (m : N) :
    r • toPullback ψ N m = toPullback ψ N (r • m) := (rfl)

/-- Over `A = O⟦X⟧`, the base `O`-scalar action commutes with `ofPullback`. -/
@[simp, grind =] theorem ofPullback_base_smul [AddCommMonoid N] [Module O' N] (r : O')
    (x : AlgEquivPullback ψ N) : (r • x).ofPullback = r • x.ofPullback := (rfl)

instance instIsScalarTowerPowerSeriesAlgEquivPullback [AddCommGroup N] [Module O' N]
    [Module B' N] [IsScalarTower O' B' N] :
    IsScalarTower O' O'⟦X⟧ (AlgEquivPullback ψ N) :=
  ⟨fun r a x ↦ AlgEquivPullback.ext <| by
    rw [ofPullback_smul, ofPullback_base_smul, ofPullback_smul, Algebra.smul_def, map_mul,
      AlgEquiv.commutes, ← Algebra.smul_def, smul_assoc]⟩

end PowerSeriesBase

variable (φ M)

/-- Canonical `φ`-semilinear equivalence
`AlgEquivPullback φ M ≃ₛₗ[AlgEquivPullback.ringHom φ] M`. -/
def ofPullbackSemilinearEquiv [AddCommGroup M] [Module B M] :
    AlgEquivPullback φ M ≃ₛₗ[AlgEquivPullback.ringHom φ] M :=
  { toFun x := x.ofPullback, invFun m := toPullback φ M m, left_inv _ := rfl,
    right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Applying `ofPullbackSemilinearEquiv` returns `x.ofPullback`. -/
@[simp, grind =] theorem ofPullbackSemilinearEquiv_apply [AddCommGroup M] [Module B M]
    (x : AlgEquivPullback φ M) :
    ofPullbackSemilinearEquiv φ M x = x.ofPullback := (rfl)

/-- Applying `(ofPullbackSemilinearEquiv φ M).symm` returns `toPullback φ M m`. -/
@[simp, grind =] theorem ofPullbackSemilinearEquiv_symm_apply [AddCommGroup M] [Module B M]
    (m : M) :
    (ofPullbackSemilinearEquiv φ M).symm m = toPullback φ M m := (rfl)

private lemma algEquivPullback_fin_fg [AddCommGroup M] [Module B M] [hM : Module.Finite B M] :
    Module.Finite A (AlgEquivPullback φ M) := by
  classical
  obtain ⟨s, hs⟩ := hM.fg_top
  refine ⟨⟨s.image (toPullback φ M), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  rw [Finset.coe_image, ← toPullback_ofPullback (φ := φ) x]
  refine Submodule.span_induction
    (p := fun m _ ↦ toPullback φ M m ∈ Submodule.span A
      ((toPullback φ M : M → AlgEquivPullback φ M) '' (s : Set M)))
    (fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun b m _ hm ↦ by
      rw [show toPullback φ M (b • m) = φ.symm b • toPullback φ M m by
        simp [smul_toPullback, AlgEquiv.apply_symm_apply]]
      exact Submodule.smul_mem _ _ hm)
    (hs ▸ Submodule.mem_top)

/-- If `M` is finitely generated over `B`, then `AlgEquivPullback φ M` is finitely generated over
`A`. -/
instance instModuleFiniteAlgEquivPullback [AddCommGroup M] [Module B M] [Module.Finite B M] :
    Module.Finite A (AlgEquivPullback φ M) :=
  algEquivPullback_fin_fg φ M

/-- `AlgEquivPullback φ M` is finitely generated over `A` if and only if `M` is over `B`. -/
@[simp, grind =] theorem moduleFinite_algEquivPullback_iff [AddCommGroup M] [Module B M] :
    Module.Finite A (AlgEquivPullback φ M) ↔ Module.Finite B M := by
  refine ⟨fun hA ↦ ?_, fun _ ↦ algEquivPullback_fin_fg φ M⟩
  classical
  obtain ⟨s, hs⟩ := hA.fg_top
  refine ⟨⟨s.image AlgEquivPullback.ofPullback, eq_top_iff.mpr fun m _ ↦ ?_⟩⟩
  rw [Finset.coe_image, ← ofPullback_toPullback (φ := φ) m]
  refine Submodule.span_induction
    (p := fun x _ ↦ x.ofPullback ∈ Submodule.span B
      ((AlgEquivPullback.ofPullback : AlgEquivPullback φ M → M) '' (s : Set _)))
    (fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩)
    (by rw [ofPullback_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [ofPullback_add]; exact Submodule.add_mem _ ha hb)
    (fun a x _ hx ↦ by
      rw [ofPullback_smul]
      exact Submodule.smul_mem _ _ hx)
    (hs ▸ Submodule.mem_top)

/-- `AlgEquivPullback φ M` is torsion over `A` if and only if `M` is torsion over `B`. -/
theorem isTorsion_algEquivPullback_iff [AddCommGroup M] [Module B M] :
    Module.IsTorsion A (AlgEquivPullback φ M) ↔ Module.IsTorsion B M := by
  have hmem (a : A) : a ∈ nonZeroDivisors A ↔ φ a ∈ nonZeroDivisors B := by
    simp only [mem_nonZeroDivisors_iff]
    refine ⟨fun ha ↦ ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun hb ↦ ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩⟩
    · have h0 : φ.symm b = 0 := ha.1 (φ.symm b) (φ.injective (by simpa [map_mul] using hb))
      exact (φ.symm_apply_eq.mp h0).trans (map_zero φ)
    · have h0 : φ.symm b = 0 := ha.2 (φ.symm b) (φ.injective (by simpa [map_mul] using hb))
      exact (φ.symm_apply_eq.mp h0).trans (map_zero φ)
    · exact φ.injective (by rw [map_zero]; exact hb.1 (φ c) (by simpa [← map_mul] using hc))
    · exact φ.injective (by rw [map_zero]; exact hb.2 (φ c) (by simpa [← map_mul] using hc))
  refine ⟨fun h m ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, hax⟩ := @h (toPullback φ M m)
    exact ⟨⟨φ a, (hmem a).mp ha⟩, by
      simpa [Submonoid.smul_def] using congrArg AlgEquivPullback.ofPullback hax⟩
  · obtain ⟨⟨b, hb⟩, hbm⟩ := @h x.ofPullback
    refine ⟨⟨φ.symm b, (hmem (φ.symm b)).mpr (by simpa using hb)⟩, AlgEquivPullback.ext ?_⟩
    simpa [Submonoid.smul_def] using hbm

/-- `AlgEquivPullback φ M` is pseudo-null over `A` if and only if `M` is pseudo-null over `B`. -/
@[simp, grind =] theorem isPseudoNull_algEquivPullback_iff [AddCommGroup M] [Module B M] :
    TauCeti.Iwasawa.IsPseudoNull A (AlgEquivPullback φ M) ↔ TauCeti.Iwasawa.IsPseudoNull B M := by
  let σ : A →+* B := (φ : A →+* B)
  let σ' : B →+* A := (φ.symm : B →+* A)
  have hiff_ann (P : PrimeSpectrum A) :
      Module.annihilator A (AlgEquivPullback φ M) ≤ P.asIdeal ↔
        Module.annihilator B M ≤ P.asIdeal.map σ := by
    refine ⟨fun h b hb ↦ ?_, fun h a ha ↦ ?_⟩
    · have ha' : φ.symm b ∈ Module.annihilator A (AlgEquivPullback φ M) := by
        rw [Module.mem_annihilator]; intro x
        exact AlgEquivPullback.ext (by
          simpa using Module.mem_annihilator.mp hb x.ofPullback)
      simpa [σ] using Ideal.mem_map_of_mem σ (h ha')
    · have hb' : φ a ∈ Module.annihilator B M := by
        rw [Module.mem_annihilator]; intro m
        simpa using congrArg AlgEquivPullback.ofPullback
          (Module.mem_annihilator.mp ha (toPullback φ M m))
      have hmem := h hb'
      rw [Ideal.mem_map_iff_of_surjective σ φ.surjective] at hmem
      obtain ⟨a', ha', heq⟩ := hmem
      exact (φ.injective heq) ▸ ha'
  constructor
  · intro hA
    have _ : Module.Finite A (AlgEquivPullback φ M) := hA.finite
    have _ : Module.Finite B M := (moduleFinite_algEquivPullback_iff φ M).mp ‹_›
    rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hA ⊢
    intro Q hQ
    let P : PrimeSpectrum A := ⟨Q.asIdeal.comap σ, Ideal.IsPrime.comap σ⟩
    have hmap : P.asIdeal.map σ = Q.asIdeal := Ideal.map_comap_of_surjective σ φ.surjective _
    have hP : Module.annihilator A (AlgEquivPullback φ M) ≤ P.asIdeal :=
      (hiff_ann P).mpr (hmap ▸ hQ)
    have hht : P.asIdeal.height = Q.asIdeal.height :=
      (φ.toRingEquiv).height_comap Q.asIdeal
    exact hht ▸ hA P hP
  · intro hB
    have _ : Module.Finite B M := hB.finite
    have _ : Module.Finite A (AlgEquivPullback φ M) := algEquivPullback_fin_fg φ M
    rw [TauCeti.Iwasawa.isPseudoNull_iff_annihilator] at hB ⊢
    intro P hP
    let Q : PrimeSpectrum B := ⟨P.asIdeal.comap σ', Ideal.IsPrime.comap σ'⟩
    have hmap : P.asIdeal.map σ = Q.asIdeal := by
      ext b
      rw [Ideal.mem_map_iff_of_surjective σ φ.surjective]
      refine ⟨fun ⟨a, ha, hab⟩ ↦ ?_, fun hb ↦ ⟨φ.symm b, hb, φ.apply_symm_apply b⟩⟩
      change σ' b ∈ P.asIdeal
      rw [← hab]
      simpa [σ, σ'] using ha
    have hQ : Module.annihilator B M ≤ Q.asIdeal := hmap ▸ (hiff_ann P).mp hP
    have hht : Q.asIdeal.height = P.asIdeal.height :=
      (φ.symm.toRingEquiv).height_comap P.asIdeal
    exact hht ▸ hB Q hQ

/-- `AlgEquivPullback φ M` is pseudo-null-free over `A` iff `M` is over `B`. -/
@[simp, grind =] theorem pseudoNullFree_algEquivPullback_iff [AddCommGroup M] [Module B M] :
    PseudoNullFree A (AlgEquivPullback φ M) ↔ PseudoNullFree B M := by
  let e : AlgEquivPullback φ M ≃ₛₗ[AlgEquivPullback.ringHom φ] M :=
    ofPullbackSemilinearEquiv φ M
  have himg_pn (P : Submodule A (AlgEquivPullback φ M)) :
      TauCeti.Iwasawa.IsPseudoNull A P ↔
        TauCeti.Iwasawa.IsPseudoNull B (P.map e.toLinearMap) := by
    let ePull : AlgEquivPullback φ (P.map e.toLinearMap) ≃ₗ[A] P :=
      { toFun x := ⟨e.symm x.ofPullback.1, by
          obtain ⟨y, hy, hyx⟩ := x.ofPullback.2
          simpa [← hyx, e] using hy⟩
        invFun p := toPullback φ _ ⟨e p.1, Submodule.mem_map_of_mem p.2⟩
        left_inv x := AlgEquivPullback.ext (Subtype.ext (e.apply_symm_apply _))
        right_inv p := Subtype.ext (e.symm_apply_apply _)
        map_add' _ _ := Subtype.ext (map_add _ _ _)
        map_smul' a x := Subtype.ext <| by
          change e.symm (φ a • x.ofPullback.1) = a • e.symm x.ofPullback.1
          rw [← AlgEquivPullback.ringHom_apply φ a, e.symm.map_smulₛₗ]
          exact congrArg (· • _) (φ.symm_apply_apply a) }
    refine ⟨fun h ↦ (isPseudoNull_algEquivPullback_iff φ _).mp
      (h.of_surjective ePull.symm.toLinearMap ePull.symm.surjective), fun h ↦
      ((isPseudoNull_algEquivPullback_iff φ _).mpr h).of_surjective
        ePull.toLinearMap ePull.surjective⟩
  constructor
  · intro hA
    refine ⟨fun Q hQ ↦ ?_⟩
    let P : Submodule A (AlgEquivPullback φ M) := Q.comap e.toLinearMap
    have hmap : P.map e.toLinearMap = Q := by
      ext y; simp only [P, Submodule.mem_map, Submodule.mem_comap]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa using hy,
        e.apply_symm_apply y⟩⟩
    have hP_pn : TauCeti.Iwasawa.IsPseudoNull A P := (himg_pn P).mpr (hmap ▸ hQ)
    have hP_bot : P = ⊥ := PseudoNullFree.eq_bot_of_isPseudoNull P hP_pn
    rw [← hmap, hP_bot, Submodule.map_bot]
  · intro hB
    refine ⟨fun P hP ↦ ?_⟩
    have hQ_bot : P.map e.toLinearMap = ⊥ :=
      PseudoNullFree.eq_bot_of_isPseudoNull _ ((himg_pn P).mp hP)
    rw [eq_bot_iff]
    intro x hx
    have hx' : e x ∈ (⊥ : Submodule B M) := hQ_bot ▸ Submodule.mem_map_of_mem hx
    exact e.injective (by simpa using hx')

/-- Fitting ideals of `AlgEquivPullback φ M` are the comap of `TauCeti.fittingIdeal B M k`
along `φ`. -/
theorem fittingIdeal_algEquivPullback [AddCommGroup M] [Module B M] [Module.Finite B M] (k : ℕ) :
    TauCeti.fittingIdeal A (AlgEquivPullback φ M) k =
      (TauCeti.fittingIdeal B M k).comap (φ : A →+* B) := by
  exact fittingIdeal_eq_comap_of_semilinearEquiv (ofPullbackSemilinearEquiv φ M) k

/-- Characteristic ideals of `AlgEquivPullback φ M` are the comap of
`TauCeti.Iwasawa.charIdeal B M` along `φ`. -/
theorem charIdeal_algEquivPullback [AddCommGroup M] [Module B M] :
    TauCeti.Iwasawa.charIdeal A (AlgEquivPullback φ M) =
      (TauCeti.Iwasawa.charIdeal B M).comap (φ : A →+* B) := by
  exact (ofPullbackSemilinearEquiv φ M).charIdeal_eq_comap

end PullbackAPI

end AlgEquivPullback

/-! ### 2. End-to-End Unified Structure–Fitting–Twist Synthesis Theorems -/

section SynthesisTheorems

/-- **End-to-end synthesis over `O⟦Γ⟧`**: for a prime `p`, commutative compact procyclic pro-`p`
group `Γ` with infinite-order topological generator `γ`, complete DVR `O` with finite residue
field, `(p : O) ∈ maximalIdeal O` and uniformizer `ϖ`, infinite-order principal unit `u : Oˣ`,
and finitely generated torsion `O⟦Γ⟧`-module `M`, pulling back along
`φ := procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin : O⟦X⟧ ≃ₐ[O] O⟦Γ⟧` to
`M_Λ := AlgEquivPullback φ M` yields:
1. Torsion and elementary pseudo-isomorphism decomposition of `M_Λ` with
   `charIdeal O⟦X⟧ M_Λ = (ϖ ^ μ(M_Λ) · F_{M_Λ}(X))` and
   `charIdeal O⟦Γ⟧ M = (charIdeal O⟦X⟧ M_Λ).map φ`;
2. Cornut–Vatsal factorization `Fitt_0^Λ(M_Λ) = Fitt_0^Λ((M_Λ)_pn) · charIdeal O⟦X⟧ M_Λ`,
   `Fitt_0^{O⟦Γ⟧}(M) = (Fitt_0^Λ(M_Λ)).map φ`, and `Fitt_0^Λ(M_Λ) = char_Λ(M_Λ) ↔ PseudoNullFree`;
3. Finiteness of `M_Λ(j)_Γ` and `M_Λ(j)^Γ` for all but finitely many `j : ℤ`;
4. Exact invariant/coinvariant orders and Herbrand ratio for every `j : ℤ` with
   `(σ_{-j} f)(0) ≠ 0`, collapsing to `M_Λ(j)^Γ = 0` and
   `#M_Λ(j)_Γ = #(O / ((σ_{-j} f)(0)))` when `M` has no nontrivial pseudo-null submodule. -/
theorem iwasawaModule_procyclic_twist_fitting_synthesis
    {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [IsMulCommutative Γ]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (hp : (p : O) ∈ maximalIdeal O) {ϖ : O} (hϖ : Irreducible ϖ)
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (hfin : ¬ IsOfFinOrder γ)
    (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (hu_inf : ∀ n : ℕ, 0 < n → u ^ n ≠ 1)
    {M : Type*} [AddCommGroup M] [Module (TauCeti.completedGroupAlgebra O Γ) M]
    [Module.Finite (TauCeti.completedGroupAlgebra O Γ) M]
    (hM : Module.IsTorsion (TauCeti.completedGroupAlgebra O Γ) M) :
    let φ := procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin
    let M_Λ := AlgEquivPullback φ M
    let f : O⟦X⟧ := PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M_Λ) *
      (TauCeti.Iwasawa.charPoly O M_Λ : O⟦X⟧)
    Module.IsTorsion O⟦X⟧ M_Λ ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M_Λ = Ideal.span {f} ∧
      TauCeti.Iwasawa.charIdeal (TauCeti.completedGroupAlgebra O Γ) M =
        (Ideal.span {f}).map (φ : O⟦X⟧ →+* TauCeti.completedGroupAlgebra O Γ) ∧
      (∃ (a b : ℕ) (m : Fin a → ℕ) (F : Fin b → O[X]) (n : Fin b → ℕ),
        (∀ i, m i ≠ 0) ∧
        (∀ k, (F k).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F k) ∧ n k ≠ 0) ∧
        (∃ ψ : M_Λ →ₗ[O⟦X⟧]
            (∀ i : Fin a, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
              (∀ k : Fin b, O⟦X⟧ ⧸ Ideal.span {((F k ^ n k : O[X]) : O⟦X⟧)}),
          TauCeti.Iwasawa.IsPseudoIsomorphism ψ) ∧
        TauCeti.Iwasawa.muInvariant O M_Λ = ∑ i, m i ∧
        TauCeti.Iwasawa.lambdaInvariant O M_Λ = ∑ k, n k * (F k).natDegree ∧
        TauCeti.Iwasawa.charPoly O M_Λ = ∏ k, F k ^ n k) ∧
      TauCeti.fittingIdeal O⟦X⟧ M_Λ 0 =
        TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M_Λ) 0 * Ideal.span {f} ∧
      TauCeti.fittingIdeal (TauCeti.completedGroupAlgebra O Γ) M 0 =
        (TauCeti.fittingIdeal O⟦X⟧ M_Λ 0).map
          (φ : O⟦X⟧ →+* TauCeti.completedGroupAlgebra O Γ) ∧
      (TauCeti.fittingIdeal O⟦X⟧ M_Λ 0 = Ideal.span {f} ↔ PseudoNullFree O⟦X⟧ M_Λ) ∧
      Set.Finite {j : ℤ |
        ¬ Finite (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) ∨
        ¬ Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M_Λ) (PowerSeries.X : O⟦X⟧))} ∧
      (∀ j : ℤ, PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0 →
        let cj := PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)
        let Ipn := (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M_Λ) 0).map
          (evalTwistHom O u hu j)
        Finite (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) ∧
          Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M_Λ) (PowerSeries.X : O⟦X⟧)) ∧
          Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M_Λ) (PowerSeries.X : O⟦X⟧)) =
            Nat.card (O ⧸ Ipn) ∧
          Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) =
            Nat.card (O ⧸ Ipn) * Nat.card (O ⧸ Ideal.span {cj}) ∧
          (Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) : ℚ) /
              Nat.card (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M_Λ)
                (PowerSeries.X : O⟦X⟧)) =
            Nat.card (O ⧸ Ideal.span {cj}) ∧
          (PseudoNullFree (TauCeti.completedGroupAlgebra O Γ) M →
            Subsingleton (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M_Λ)
              (PowerSeries.X : O⟦X⟧)) ∧
            Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) =
              Nat.card (O ⧸ Ideal.span {cj}))) := by
  intro φ M_Λ f
  have hM_tor : Module.IsTorsion O⟦X⟧ M_Λ :=
    (isTorsion_algEquivPullback_iff φ M).mpr hM
  have hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M_Λ = Ideal.span {f} :=
    TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM_tor
  have hchar_map : TauCeti.Iwasawa.charIdeal (TauCeti.completedGroupAlgebra O Γ) M =
      (Ideal.span {f}).map (φ : O⟦X⟧ →+* TauCeti.completedGroupAlgebra O Γ) := by
    rw [← hchar, charIdeal_algEquivPullback,
      Ideal.map_comap_of_surjective (φ : O⟦X⟧ →+* TauCeti.completedGroupAlgebra O Γ) φ.surjective]
  have hfitt_map : TauCeti.fittingIdeal (TauCeti.completedGroupAlgebra O Γ) M 0 =
      (TauCeti.fittingIdeal O⟦X⟧ M_Λ 0).map
        (φ : O⟦X⟧ →+* TauCeti.completedGroupAlgebra O Γ) := by
    rw [fittingIdeal_algEquivPullback,
      Ideal.map_comap_of_surjective (φ : O⟦X⟧ →+* TauCeti.completedGroupAlgebra O Γ) φ.surjective]
  obtain ⟨a, b, m, F, n, hm, hF, ⟨ψ, hψ⟩, hμ, hlam, hcp, -⟩ :=
    structure_isPseudoIsomorphism_elementary_torsion hϖ hM_tor
  refine ⟨hM_tor, hchar, hchar_map, ⟨a, b, m, F, n, hm, hF, ⟨ψ, hψ⟩, hμ, hlam, hcp⟩,
    cornutVatsal_factorization hϖ hM_tor, hfitt_map,
    fittZero_eq_charIdeal_powerSeries_iff hϖ hM_tor,
    cofinite_finite_coinvariant_tateTwist u hu hu_inf hM_tor, fun j hfj ↦ ?_⟩
  have hfin := finite_coinvariant_and_invariant_tateTwist u hu j hM_tor hchar hfj
  refine ⟨hfin.1, hfin.2.1, natCard_torsionBy_X_tateTwist_eq u hu j hM_tor hchar hfj,
    natCard_quotSMulTop_tateTwist_eq_mul_natCard_quotient u hu j hM_tor hchar hfj,
    herbrandRatio_tateTwist_eq u hu j hM_tor hchar hfj, fun hPNF_Γ ↦ ?_⟩
  have : PseudoNullFree O⟦X⟧ M_Λ := (pseudoNullFree_algEquivPullback_iff φ M).mpr hPNF_Γ
  exact ⟨hfin.2.2 this,
    natCard_quotSMulTop_tateTwist_eq_of_pseudoNullFree u hu j hM_tor hchar hfj⟩

/-- Companion `O`-tower Fitting specialization for
`iwasawaModule_procyclic_twist_fitting_synthesis`: under a compatible `O`-scalar tower
`[Module O M] [IsScalarTower O (completedGroupAlgebra O Γ) M]`,
`Fitt_0^O(M_Λ(j)_Γ) = I_pn * Ideal.span {constantCoeff (σ_{-j} f)}` and
`Nat.card (M_Λ(j)_Γ) = Nat.card (O ⧸ Fitt_0^O(M_Λ(j)_Γ))` whenever `(σ_{-j} f)(0) ≠ 0`. -/
theorem iwasawaModule_procyclic_fitting_specialization
    {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [IsMulCommutative Γ]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (hp : (p : O) ∈ maximalIdeal O)
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (hfin : ¬ IsOfFinOrder γ)
    (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module O M] [Module (TauCeti.completedGroupAlgebra O Γ) M]
    [IsScalarTower O (TauCeti.completedGroupAlgebra O Γ) M]
    [Module.Finite (TauCeti.completedGroupAlgebra O Γ) M]
    (hM : Module.IsTorsion (TauCeti.completedGroupAlgebra O Γ) M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧
      (AlgEquivPullback (procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin) M) =
        Ideal.span {f})
    (hfj : PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0) :
    let φ := procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin
    let M_Λ := AlgEquivPullback φ M
    @TauCeti.fittingIdeal O
        (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) _ _ _
        (moduleFinite_quotSMulTop_X O) 0 =
      (TauCeti.fittingIdeal O⟦X⟧ (pseudoNullSubmodule O⟦X⟧ M_Λ) 0).map (evalTwistHom O u hu j) *
        Ideal.span {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)} ∧
      Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) =
        Nat.card (O ⧸ @TauCeti.fittingIdeal O
          (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M_Λ)) _ _ _
          (moduleFinite_quotSMulTop_X O) 0) := by
  intro φ M_Λ
  have hM_tor : Module.IsTorsion O⟦X⟧ M_Λ := (isTorsion_algEquivPullback_iff φ M).mpr hM
  refine ⟨?_, natCard_quotSMulTop_tateTwist_eq_natCard_quotient_fittingIdeal
    u hu j hM_tor hchar hfj⟩
  rw [fittingIdeal_zero_coinvariant_tateTwist_eq u hu j hM_tor, hchar, Ideal.map_span,
    Set.image_singleton, evalTwistHom_apply]

/-- **Trivial-finite-submodule synthesis**: over a complete DVR `O` with finite residue field, any
finitely generated torsion `O⟦X⟧`-module `M` with no nontrivial finite `O⟦X⟧`-submodule has
`HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1`, `Fitt_0^Λ(M) = char_Λ(M) = (f)`, trivial
twisted invariants `M(j)^Γ = 0`, and exact coinvariant cardinality
`#M(j)_Γ = #(O / ((σ_{-j} f)(0)))` for every `j : ℤ` with `(σ_{-j} f)(0) ≠ 0`. -/
theorem iwasawaModule_no_finite_submodule_twist_synthesis
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O)
    {M : Type v} [AddCommGroup M] [Module O⟦X⟧ M] [Small.{v} O] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) (hfin : ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M) 1 ∧
      TauCeti.fittingIdeal O⟦X⟧ M 0 = Ideal.span {f} ∧
      (∀ j : ℤ, PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f) ≠ 0 →
        Finite (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) ∧
          Subsingleton (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (PowerSeries.X : O⟦X⟧)) ∧
          Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) =
            Nat.card (O ⧸ Ideal.span
              {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)})) := by
  have : PseudoNullFree O⟦X⟧ M :=
    pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mpr hfin
  obtain ⟨hpd, hfit⟩ :=
    hasProjectiveDimensionLE_one_and_fitt_eq_char_of_no_nontrivial_finite_submodule hM hfin
  refine ⟨hpd, hfit.trans hchar, fun j hfj ↦ ?_⟩
  have hfin_j := finite_coinvariant_and_invariant_tateTwist u hu j hM hchar hfj
  exact ⟨hfin_j.1, hfin_j.2.2 this,
    natCard_quotSMulTop_tateTwist_eq_of_pseudoNullFree u hu j hM hchar hfj⟩

/-- Compatible `O`-tower Fitting specialization corollary for
`iwasawaModule_no_finite_submodule_twist_synthesis`: when `M` has no nontrivial finite
`O⟦X⟧`-submodule and admits a compatible `O`-action,
`Fitt_0^O(M(j)_Γ) = Ideal.span {constantCoeff (σ_{-j} f)}`. -/
theorem iwasawaModule_no_finite_submodule_fitting_specialization
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hfin : ∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    @TauCeti.fittingIdeal O
        (QuotSMulTop (PowerSeries.X : O⟦X⟧) (TateTwist O u hu j M)) _ _ _
        (moduleFinite_quotSMulTop_X O) 0 =
      Ideal.span {PowerSeries.constantCoeff (tateTwistAlgEquiv O u hu (-j) f)} := by
  have hPNF : PseudoNullFree O⟦X⟧ M :=
    pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mpr hfin
  have hfit : TauCeti.fittingIdeal O⟦X⟧ M 0 = Ideal.span {f} :=
    ((fittingIdeal_zero_eq_charIdeal_iff_pseudoNullFree_powerSeries hM).mpr hPNF).trans hchar
  rw [specializationFitting_eq u hu j 0, hfit, Ideal.map_span, Set.image_singleton,
    evalTwistHom_apply]

/-- **Finite-level (`Γ_n`, `ω_{p,n}`) unified synthesis**: combines level-`n` group-algebra
Fitting specialization along `levelQuotEquiv`, finiteness of `M(j)[ω_{p,n}]` and
`M(j) / ω_{p,n} M(j)`, the pseudo-null boundary ratio formula, and pseudo-null-free collapse. -/
theorem iwasawaModule_level_twist_fitting_euler_synthesis
    (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O) [Finite (ResidueField O)]
    (u : Oˣ) (hu : (u : O) - 1 ∈ maximalIdeal O) (j : ℤ) (n : ℕ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    let Δ := Algebra.norm O (TauCeti.Iwasawa.levelCoordinate hp n (tateTwistAlgEquiv O u hu (-j) f))
    (∀ k : ℕ,
      (@TauCeti.fittingIdeal (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
          (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) _ _ _
          (Module.Finite.of_restrictScalars_finite O⟦X⟧
            (O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n})
            (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M))) k).map
          (levelQuotEquiv hp n :
            O⟦X⟧ ⧸ Ideal.span {omegaSeries p O n} →+*
              MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))) =
        ((TauCeti.fittingIdeal O⟦X⟧ M k).map
          (tateTwistAlgEquiv O u hu (-j) : O⟦X⟧ →+* O⟦X⟧)).map
            (TauCeti.Iwasawa.levelCoordinate hp n :
              O⟦X⟧ →+* MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))) ∧
      (Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) ↔ Δ ≠ 0) ∧
      (Finite (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) ↔ Δ ≠ 0) ∧
      (Δ ≠ 0 →
        Nat.card (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) =
          Nat.card (Submodule.torsionBy O⟦X⟧
            (TateTwist O u hu j (pseudoNullSubmodule O⟦X⟧ M)) (omegaSeries p O n)) *
          Nat.card (O ⧸ Ideal.span {Δ}) ∧
        ((∀ N : Submodule O⟦X⟧ M, Finite N → N = ⊥) →
          Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n) = ⊥ ∧
          Nat.card (QuotSMulTop (omegaSeries p O n) (TateTwist O u hu j M)) =
            Nat.card (O ⧸ Ideal.span {Δ}))) := by
  intro Δ
  have hiff := finite_coinvariant_and_invariant_tateTwist_level_iff u hu j p hp hM hchar n
  refine ⟨fun k ↦ specializationFitting_level_eq hp u hu j n k, hiff.1, hiff.2, fun hΔ ↦ ?_⟩
  have hfin : Finite (Submodule.torsionBy O⟦X⟧ (TateTwist O u hu j M) (omegaSeries p O n)) :=
    hiff.1.mpr hΔ
  refine ⟨natCard_quotSMulTop_tateTwist_level_eq_boundary_mul u hu j p hp hM hchar n hfin,
    fun hno_fin ↦ ?_⟩
  have : PseudoNullFree O⟦X⟧ M :=
    pseudoNullFree_iff_forall_submodule_finite_eq_bot_powerSeries.mpr hno_fin
  exact ⟨torsionBy_omegaSeries_tateTwist_eq_bot_of_pseudoNullFree u hu j p hp hM hchar n hΔ,
    natCard_quotSMulTop_tateTwist_level_eq_of_pseudoNullFree u hu j p hp hM hchar n hΔ⟩

end SynthesisTheorems

/-! ### 3. Master `[Nontrivial]` `ℤ_[p]` Witness Combining All Four Pillars -/

section MasterWitness

/-- **Master non-vacuity and sanity witness over `ℤ_[p]⟦X⟧`**: for every prime `p` and
`u = 1 + p ∈ ℤ_[p]ˣ`:
1. `ℤ_[p]⟦X⟧ ≃A[ℤ_[p]] completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p])` with `1 + X ↦ [1]`;
2. Finite pseudo-null `M_fin = Λ / (p, X)` satisfies `pd_Λ = 2`, `¬ pd_Λ ≤ 1`, and
   `Fitt_0^Λ(M_fin) = (p, X) < ⊤ = char_Λ(M_fin)`;
3. Eisenstein `M_eis = Λ / (X^2 + p)` has no nontrivial finite submodule, `pd_Λ ≤ 1`,
   `Fitt_0^Λ(M_eis) = char_Λ(M_eis) = (X^2 + p)`, `Fitt_0^{ℤ_p}(M_eis(j)_Γ) = ((u^{-j} - 1)^2 + p)`,
   `M_eis(j)^Γ = 0`, and `#M_eis(j)_Γ = p`;
4. Mixed `M_mix = Λ / (X - (u^2 - 1)) × Λ / (p, X)` satisfies finiteness iff `j ≠ -2`, exact
   discrepancy `#M_mix(j)^Γ = p` and `#M_mix(j)_Γ = p · ‖u^{j+2} - 1‖⁻¹ = #(ℤ_p / Fitt_0)`, and
   exact Herbrand cancellation `#M_mix(j)_Γ / #M_mix(j)^Γ = ‖u^{j+2} - 1‖⁻¹`. -/
theorem padicInt_iwasawaModuleTwistFitting_master_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let u : ℤ_[p]ˣ := (TauCeti.unitsPrincipalMk (f := 1) (v := 1 + (p : ℤ_[p]))
      (by decide) ⟨1, by simp⟩ : ℤ_[p]ˣ)
    let hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] :=
      (padicInt_one_add_p_infinite_order p).1
    let M_fin : Type := Λ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
    let P_eis : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
    let M_eis : Type := Λ ⧸ Ideal.span {(P_eis : Λ)}
    let P_mix : ℤ_[p][X] := Polynomial.X - Polynomial.C ((u : ℤ_[p]) ^ 2 - 1)
    let M_mix : Type := (Λ ⧸ Ideal.span {(P_mix : Λ)}) × M_fin
    (Nontrivial Λ ∧
      continuousPadicIwasawaEquiv p (1 + PowerSeries.X) =
        TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1)) ∧
    (Nontrivial M_fin ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of Λ M_fin) 1 ∧
      projectiveDimension (ModuleCat.of Λ M_fin) = (2 : ℕ) ∧
      TauCeti.fittingIdeal Λ M_fin 0 = Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X} ∧
      TauCeti.Iwasawa.charIdeal Λ M_fin = ⊤ ∧
      TauCeti.fittingIdeal Λ M_fin 0 < TauCeti.Iwasawa.charIdeal Λ M_fin) ∧
    (Nontrivial M_eis ∧
      (∀ N : Submodule Λ M_eis, Finite N → N = ⊥) ∧
      HasProjectiveDimensionLE (ModuleCat.of Λ M_eis) 1 ∧
      TauCeti.fittingIdeal Λ M_eis 0 = Ideal.span {(P_eis : Λ)} ∧
      TauCeti.Iwasawa.charIdeal Λ M_eis = Ideal.span {(P_eis : Λ)} ∧
      (∀ j : ℤ,
        @TauCeti.fittingIdeal ℤ_[p]
          (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_eis)) _ _ _
          (moduleFinite_quotSMulTop_X ℤ_[p]) 0 =
          Ideal.span {(((u ^ (-j) : ℤ_[p]ˣ) : ℤ_[p]) - 1) ^ 2 + (p : ℤ_[p])} ∧
        Subsingleton (Submodule.torsionBy Λ (TateTwist ℤ_[p] u hu j M_eis)
          (PowerSeries.X : Λ)) ∧
        Nat.card (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_eis)) = p)) ∧
    (Nontrivial M_mix ∧
      (∀ j : ℤ,
        (Finite (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_mix)) ↔ j ≠ -2) ∧
        (Finite (Submodule.torsionBy Λ (TateTwist ℤ_[p] u hu j M_mix)
          (PowerSeries.X : Λ)) ↔ j ≠ -2)) ∧
      (∀ j : ℤ, j ≠ -2 →
        Nat.card (Submodule.torsionBy Λ (TateTwist ℤ_[p] u hu j M_mix)
          (PowerSeries.X : Λ)) = p ∧
        (Nat.card (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_mix)) : ℝ) =
          (p : ℝ) * ‖((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖⁻¹ ∧
        Nat.card (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_mix)) =
          Nat.card (ℤ_[p] ⧸ @TauCeti.fittingIdeal ℤ_[p]
            (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_mix)) _ _ _
            (moduleFinite_quotSMulTop_X ℤ_[p]) 0) ∧
        (Nat.card (QuotSMulTop (PowerSeries.X : Λ) (TateTwist ℤ_[p] u hu j M_mix)) : ℝ) /
            Nat.card (Submodule.torsionBy Λ (TateTwist ℤ_[p] u hu j M_mix)
              (PowerSeries.X : Λ)) =
          ‖((u ^ (j + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖⁻¹)) := by
  intro Λ u hu M_fin P_eis M_eis P_mix M_mix
  have h1 := padicInt_iwasawaAlgebra_structure_witness p
  have h2 := padicPowerSeries_pseudoNull_fittingCharacteristic_witness p
  have h3a := padicPowerSeries_eisenstein_fittingCharacteristic_witness p
  have h3b := padicInt_eisenstein_tateTwist_specializationFitting_witness p
  have h4 := padicInt_coinvariantDiscrepancy_witness p
  refine ⟨⟨h1.1, h1.2.1⟩,
    ⟨h2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h3a.1, h3a.2.2.2.1, h3a.2.2.2.2.1, h3a.2.2.2.2.2.1.trans h3a.2.2.2.2.2.2.1,
      h3a.2.2.2.2.2.2.1, fun j ↦ ⟨h3b.2.2.2.2.1 j, h3b.2.2.2.2.2.1 j, h3b.2.2.2.2.2.2 j⟩⟩,
    ⟨h4.1, fun j ↦ ⟨h4.2.2.2.2.2.1 j, h4.2.2.2.2.2.2.1 j⟩, h4.2.2.2.2.2.2.2.2⟩⟩

end MasterWitness

end NumberTheory.IwasawaTateTwistFitting
