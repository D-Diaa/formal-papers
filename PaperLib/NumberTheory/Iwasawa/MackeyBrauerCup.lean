module

public import PaperLib.NumberTheory.Iwasawa.UnramifiedCohomologicalDimension
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.InternalHom
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.OpenSubgroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Mackey.Pullback
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeTwo
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Cartier Duality and Mackey–Brauer Cup-Product Localization

For a number field $F$, a prime $\ell$, and $S \supseteq S_\ell$, this module constructs the
finite-level Cartier duality isomorphism
$(\mathbb{Z} / \ell^n \mathbb{Z})(i) \xrightarrow{\sim}
\mathrm{Hom}((\mathbb{Z} / \ell^n \mathbb{Z})(1 - i), \mu_{\ell^n}(F_S))$ and proves the weighted
Mackey cup-product localization formula identifying local Brauer invariants of coinduced pairings
over $F$ with weighted local Brauer invariants over primes above $S$ in a finite Galois $S$-ramified
layer $L / F$.

## Main declarations

* `Iwasawa.modTateToInternalHom`, `Iwasawa.modTateToInternalHom_bijective`: finite-level Cartier
  duality isomorphism on $S$-ramified Tate twists.
* `Iwasawa.cup20_shapiro_eq_weighted_mackey`: weighted Mackey decomposition of the $(2, 0)$ cup
  product of a Shapiro-coinduced class with an $R_v$-invariant coinduced element.
* `Iwasawa.finite_primesAbovePullback`, `Iwasawa.local_place_doubleCoset_data`: finiteness of
  pulled-back prime sets and local invariant identification across double cosets and primes above
  $v$.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped AdicCompletionExtension NumberField Pointwise Topology

namespace PaperLib.NumberTheory.Iwasawa

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-! ### 1. Finite-Level Cartier Duality and Mackey Cup-Product Decomposition -/
section CartierAndMackey
/-- Equivariant finite-level Cartier duality homomorphism
$(\mathbb{Z} / \ell^n \mathbb{Z})(i) \to
\mathrm{Hom}((\mathbb{Z} / \ell^n \mathbb{Z})(1 - i), \mu_{\ell^n}(F_S))$. -/
@[expose]
def modTateToInternalHom {ℓ : ℕ} [Fact ℓ.Prime] (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) :
    ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i →+[
      unramifiedOutsideGaloisGroup F S]
      InternalHom (unramifiedOutsideGaloisGroup F S)
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))
        (SClosureRootsAdd F S (ℓ ^ n)) where
  toFun y := InternalHom.of (unramifiedOutsideGaloisGroup F S)
    ((modPadicTateTwistEquivSClosureRoots F S hSℓ n).toAddMonoidHom.comp
      { toFun := fun a ↦ ⟨y.val * a.val⟩
        map_zero' := ModPadicTateTwist.ext (mul_zero y.val)
        map_add' := fun a₁ a₂ ↦ ModPadicTateTwist.ext (mul_add y.val a₁.val a₂.val) })
  map_zero' := InternalHom.ext <| AddMonoidHom.ext fun a ↦ by
    change modPadicTateTwistEquivSClosureRoots F S hSℓ n ⟨0 * a.val⟩ = 0
    rw [zero_mul]
    exact (modPadicTateTwistEquivSClosureRoots F S hSℓ n).map_zero
  map_add' y₁ y₂ := InternalHom.ext <| AddMonoidHom.ext fun a ↦ by
    change modPadicTateTwistEquivSClosureRoots F S hSℓ n ⟨(y₁ + y₂).val * a.val⟩ =
      modPadicTateTwistEquivSClosureRoots F S hSℓ n ⟨y₁.val * a.val⟩ +
        modPadicTateTwistEquivSClosureRoots F S hSℓ n ⟨y₂.val * a.val⟩
    rw [ModPadicTateTwist.val_add, add_mul]
    exact (modPadicTateTwistEquivSClosureRoots F S hSℓ n).map_add ⟨y₁.val * a.val⟩ ⟨y₂.val * a.val⟩
  map_smul' g y := InternalHom.ext <| AddMonoidHom.ext fun a ↦ by
    let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
    rw [MonoidHom.id_apply, InternalHom.toAddMonoidHom_smul, homAction_apply]
    change modPadicTateTwistEquivSClosureRoots F S hSℓ n ⟨(g • y).val * a.val⟩ =
      g • modPadicTateTwistEquivSClosureRoots F S hSℓ n ⟨y.val * (g⁻¹ • a).val⟩
    rw [← modPadicTateTwistEquivSClosureRoots_smul F S hSℓ n g]
    refine congrArg (modPadicTateTwistEquivSClosureRoots F S hSℓ n) (ModPadicTateTwist.ext ?_)
    have hact : (g⁻¹ • a).val = (((χ g⁻¹ ^ (1 - i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * a.val := rfl
    have hinv_pow : ((χ g⁻¹ ^ (1 - i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n =
        (((χ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * (((χ g⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) := by
      rw [map_inv, inv_zpow', neg_sub, zpow_sub (χ g) i 1, zpow_one, Units.val_mul, map_mul,
        ← map_inv χ g]
    have hcancel : (((χ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
        (((χ g⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1 := by
      rw [map_inv, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [ModPadicTateTwist.val_smul χ n i g y,
      ModPadicTateTwist.val_smul χ n 1 g ⟨y.val * (g⁻¹ • a).val⟩]
    dsimp only [χ] at hact hinv_pow hcancel
    rw [hact, hinv_pow, zpow_one]
    calc (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
            y.val * a.val
        = ((((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
            (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n)) *
            ((((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
              y.val * a.val) := by
          rw [hcancel, one_mul]
      _ = (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
            (y.val * ((((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g ^ i : ℤ_[ℓ]ˣ) :
              ℤ_[ℓ]).toZModPow n) *
              (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ g⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) *
                a.val)) := by
          ring

/-- Bijectivity of `modTateToInternalHom`. -/
theorem modTateToInternalHom_bijective {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) :
    Function.Bijective (modTateToInternalHom F S hSℓ n i) := by
  have h_inst1 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let e₁ := modPadicTateTwistEquivSClosureRoots F S hSℓ n
  refine ⟨fun y₁ y₂ h ↦ ?_, fun φ ↦ ?_⟩
  · have h1 := congrArg (fun ψ : InternalHom _ _ _ ↦ e₁.symm (ψ.toAddMonoidHom ⟨1⟩)) h
    have hl : e₁.symm (((modTateToInternalHom F S hSℓ n i) y₁).toAddMonoidHom ⟨1⟩) =
        ⟨y₁.val * 1⟩ := e₁.symm_apply_apply ⟨y₁.val * 1⟩
    have hr : e₁.symm (((modTateToInternalHom F S hSℓ n i) y₂).toAddMonoidHom ⟨1⟩) =
        ⟨y₂.val * 1⟩ := e₁.symm_apply_apply ⟨y₂.val * 1⟩
    have h2 : (⟨y₁.val * 1⟩ : ModPadicTateTwist _ n 1) = ⟨y₂.val * 1⟩ :=
      hl.symm.trans (h1.trans hr)
    exact ModPadicTateTwist.ext (by simpa using congrArg ModPadicTateTwist.val h2)
  · let y₀ : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i :=
      ⟨(e₁.symm (φ.toAddMonoidHom ⟨1⟩)).val⟩
    refine ⟨y₀, InternalHom.ext <| AddMonoidHom.ext fun a ↦ ?_⟩
    have ha : a = a.val.val • (⟨1⟩ : ModPadicTateTwist _ n (1 - i)) :=
      ModPadicTateTwist.ext (by simp [nsmul_eq_mul])
    have hmul : (⟨y₀.val * a.val⟩ : ModPadicTateTwist _ n 1) =
        a.val.val • e₁.symm (φ.toAddMonoidHom ⟨1⟩) :=
      ModPadicTateTwist.ext <| by
        simp only [ModPadicTateTwist.val_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, y₀]
        exact mul_comm _ _
    change e₁ ⟨y₀.val * a.val⟩ = φ.toAddMonoidHom a
    rw [hmul, map_nsmul, e₁.apply_symm_apply, ← map_nsmul φ.toAddMonoidHom, ← ha]

/-- Existence of an algebraic-closure embedding intertwining `Field.absoluteGaloisGroup.map`. -/
theorem exists_algClosure_lift_map {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ j : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ k : K, j (algebraMap K (AlgebraicClosure K) k) = algebraMap L (AlgebraicClosure L) (f k)) ∧
      ∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        j ((galAut (Field.absoluteGaloisGroup.map f g)) x) = (galAut g) (j x) := by
  let x_inst2 : Algebra K L := f.toAlgebra
  let jAlg : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let x_inst3 : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := jAlg.toAlgebra
  have h_inst4 : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (jAlg.commutes x).symm
  exact ⟨jAlg.toRingHom, fun k ↦ jAlg.commutes k, fun g x ↦
    absoluteGaloisGroup_mapOfAlgebra_commutes K L g x⟩

private def rightCosetFacOfTransversal {G : Type*} [Group G]
    {W : Subgroup G} (t : G ⧸ W → G) (ht : ∀ q : G ⧸ W, (t q : G ⧸ W) = q) (g : G) : W :=
  ⟨g * t (QuotientGroup.mk g⁻¹), by
    have hq := W.inv_mem (QuotientGroup.eq.mp (ht (QuotientGroup.mk g⁻¹)))
    rwa [mul_inv_rev, inv_inv, inv_inv] at hq⟩

private theorem continuous_rightCosetFacOfTransversal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Subgroup G} (hW : IsOpen (W : Set G))
    (t : G ⧸ W → G) (ht : ∀ q : G ⧸ W, (t q : G ⧸ W) = q) :
    Continuous (rightCosetFacOfTransversal t ht) := by
  have h_inst5 : DiscreteTopology (G ⧸ W) := QuotientGroup.discreteTopology hW
  exact (continuous_id.mul ((continuous_of_discreteTopology (f := t)).comp
    ((QuotientGroup.continuous_mk (G := G) (N := W)).comp continuous_inv))).subtype_mk _

private theorem rightCosetFacOfTransversal_mul {G : Type*} [Group G]
    {W : Subgroup G} (t : G ⧸ W → G) (ht : ∀ q : G ⧸ W, (t q : G ⧸ W) = q) (u : W) (g : G) :
    rightCosetFacOfTransversal t ht ((u : G) * g) = u * rightCosetFacOfTransversal t ht g := by
  have hmk : (QuotientGroup.mk (((u : G) * g)⁻¹) : G ⧸ W) = QuotientGroup.mk g⁻¹ := by
    rw [mul_inv_rev, QuotientGroup.eq]
    simp [mul_assoc]
  apply Subtype.ext
  change (u : G) * g * t (QuotientGroup.mk (((u : G) * g)⁻¹)) =
    (u : G) * (g * t (QuotientGroup.mk g⁻¹))
  rw [hmk, mul_assoc]

private theorem rightCosetFacOfTransversal_inv {G : Type*} [Group G]
    {W : Subgroup G} (t : G ⧸ W → G) (ht : ∀ q : G ⧸ W, (t q : G ⧸ W) = q) (q : G ⧸ W) :
    rightCosetFacOfTransversal t ht (t q)⁻¹ = 1 :=
  Subtype.ext (by simp [rightCosetFacOfTransversal, ht q])

private theorem rightCosetFacOfTransversal_inv_mul {G : Type*} [Group G]
    {W : Subgroup G} (t : G ⧸ W → G) (ht : ∀ q : G ⧸ W, (t q : G ⧸ W) = q) (q : G ⧸ W) (g : G) :
    rightCosetFacOfTransversal t ht ((t q)⁻¹ * g) = ⟨lWord W t q g, lWord_mem W t ht q g⟩ := by
  apply Subtype.ext
  have hmk : (QuotientGroup.mk (((t q)⁻¹ * g)⁻¹) : G ⧸ W) = g⁻¹ • q := by
    rw [mul_inv_rev, inv_inv]
    exact congrArg (g⁻¹ • ·) (ht q)
  dsimp only [rightCosetFacOfTransversal]
  rw [hmk, ← lWord_def W t q g]

/-- Equivariant scalar-action embedding $N \to \mathrm{Hom}_W(A, N)$ when $W$ acts trivially on $A$
and $k$ annihilates $N$. -/
@[expose]
def trivActionMultHom {G : Type*} [Group G] {W : Subgroup G} {k : ℕ}
    {A N : Type*} [AddCommGroup A] [DistribMulAction W A] [AddCommGroup N] [DistribMulAction G N]
    (valNat : A → ℕ) (hval_zero : valNat 0 = 0)
    (hval_add : ∀ a₁ a₂ : A, ∃ q : ℕ, valNat a₁ + valNat a₂ = valNat (a₁ + a₂) + k * q)
    (hN_tors : ∀ ζ : N, k • ζ = 0) (hW_triv : ∀ (w : W) (a : A), w • a = a) :
    N →+[W] InternalHom W A N where
  toFun ζ := InternalHom.of W
    { toFun := fun a ↦ valNat a • ζ
      map_zero' := by rw [hval_zero, zero_nsmul]
      map_add' := fun a₁ a₂ ↦ by
        obtain ⟨q, hq⟩ := hval_add a₁ a₂
        have h1 : (valNat a₁ + valNat a₂) • ζ = valNat (a₁ + a₂) • ζ := by
          rw [hq, add_nsmul, mul_comm k q, mul_nsmul', hN_tors ζ, smul_zero, add_zero]
        rw [← add_nsmul, h1] }
  map_zero' := InternalHom.ext <| AddMonoidHom.ext fun a ↦ by
    change valNat a • (0 : N) = 0
    exact smul_zero _
  map_add' ζ₁ ζ₂ := InternalHom.ext <| AddMonoidHom.ext fun a ↦ by
    change valNat a • (ζ₁ + ζ₂) = valNat a • ζ₁ + valNat a • ζ₂
    exact smul_add _ _ _
  map_smul' w ζ := InternalHom.ext <| AddMonoidHom.ext fun a ↦ by
    rw [MonoidHom.id_apply, InternalHom.toAddMonoidHom_smul, homAction_apply]
    change valNat a • ((w : G) • ζ) = (w : G) • (valNat (w⁻¹ • a) • ζ)
    rw [hW_triv w⁻¹ a]
    exact (smul_comm (w : G) (valNat a) ζ).symm

/-- Weighted Mackey decomposition of the $(2, 0)$ cup product of a Shapiro-coinduced class with an
$R$-invariant coinduced element. -/
theorem cup20_shapiro_eq_weighted_mackey {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {W : Subgroup G} [W.FiniteIndex] (hW : IsOpen (W : Set G)) (R : Subgroup G)
    [Fintype (DoubleCoset.Quotient (R : Set G) (W : Set G))]
    {k : ℕ} {A N : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N] (valNat : A → ℕ) (hval_zero : valNat 0 = 0)
    (hval_add : ∀ a₁ a₂ : A, ∃ q : ℕ, valNat a₁ + valNat a₂ = valNat (a₁ + a₂) + k * q)
    (hN_tors : ∀ ζ : N, k • ζ = 0) (hW_triv : ∀ (w : W) (a : A), (w : G) • a = a)
    (r : DoubleCoset.Quotient (R : Set G) (W : Set G) → G) (hr : ∀ D, DoubleCoset.mk R W (r D) = D)
    (ξ : H2 W N) (b : H0 R (DiscreteCoind G W A)) :
    explicitCup20 R (InternalHom G (DiscreteCoind G W A) N) (DiscreteCoind G W A) N
        (InternalHom.evalPairing G) continuous_of_discreteTopology
        (fun u φ f ↦ InternalHom.evalPairing_equivariant (u : G) φ f)
        (explicitRes2 G (InternalHom G (DiscreteCoind G W A) N) R
          (explicitCoeff2 G (DiscreteCoind G W (InternalHom W A N))
            (DiscreteCoind.toInternalHom W A N) continuous_of_discreteTopology
            ((explicitShapiro2 G W (InternalHom W A N) (W.isClosed_of_isOpen hW)).symm
              (explicitCoeff2 W N (trivActionMultHom valNat hval_zero hval_add hN_tors hW_triv)
                continuous_of_discreteTopology ξ)))) b =
      ∑ D : DoubleCoset.Quotient (R : Set G) (W : Set G),
        valNat (b.1 (r D)⁻¹) • explicitMackeyTerm2 G N W R hW (r D) ξ := by
  let t := W.mackeyTransversal R r hr
  have ht := W.mk_mackeyTransversal R r hr
  let w := rightCosetFacOfTransversal t ht
  have hw_cont := continuous_rightCosetFacOfTransversal hW t ht
  have hw_mul := rightCosetFacOfTransversal_mul t ht
  let μ := trivActionMultHom valNat hval_zero hval_add hN_tors hW_triv
  induction ξ using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff2_mk, explicitShapiro2_symm_apply G W (InternalHom W A N)
      (W.isClosed_of_isOpen hW) hw_cont hw_mul, explicitCoeff2_mk, explicitRes2_mk,
      explicitCup20_mk]
    simp only [explicitMackeyTerm2_mk, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_sum]
    congr 1
    refine Subtype.ext (funext fun ⟨r₁, r₂⟩ ↦ ?_)
    have hb_fix : (r₁ * r₂) • b.1 = b.1 :=
      (FixedPoints.mem_addSubgroup R (DiscreteCoind G W A) b.1).mp b.2 (r₁ * r₂)
    change InternalHom.evalPairing G _ ((r₁ * r₂) • b.1) = _
    let c_μ := cocyclesMap2 W N W (InternalHom W A N) (ContinuousMonoidHom.id W)
      μ continuous_of_discreteTopology (fun g m ↦ μ.map_smul g m) c
    let z_coind := coindCocycle2 w (c_μ : W × W → InternalHom W A N) hw_cont hw_mul
      (mem_Z2_iff.mp c_μ.2).1 (mem_Z2_iff.mp c_μ.2).2
    let z_hom := cocyclesMap2 G (DiscreteCoind G W (InternalHom W A N)) G
      (InternalHom G (DiscreteCoind G W A) N) (ContinuousMonoidHom.id G)
      (DiscreteCoind.toInternalHom W A N) continuous_of_discreteTopology
      (fun g m ↦ (DiscreteCoind.toInternalHom W A N).map_smul g m) z_coind
    have hmap_res := cocyclesMap2_apply G (InternalHom G (DiscreteCoind G W A) N) R
      (InternalHom G (DiscreteCoind G W A) N) (ContinuousMonoidHom.subgroupSubtype R)
      (AddMonoidHom.id _) continuous_id (ContinuousMonoidHom.id_subgroupSubtype_smul _ R)
      z_hom r₁ r₂
    have hmap_outer := cocyclesMap2_apply G (DiscreteCoind G W (InternalHom W A N)) G
      (InternalHom G (DiscreteCoind G W A) N) (ContinuousMonoidHom.id G)
      (DiscreteCoind.toInternalHom W A N) continuous_of_discreteTopology
      (fun g m ↦ (DiscreteCoind.toInternalHom W A N).map_smul g m) z_coind r₁.1 r₂.1
    rw [InternalHom.evalPairing_apply, hb_fix, hmap_res, AddMonoidHom.id_apply,
      ContinuousMonoidHom.subgroupSubtype_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      hmap_outer]
    have hcoind_val := congrFun (coe_coindCocycle2 w (c_μ : W × W → InternalHom W A N) hw_cont
      hw_mul (mem_Z2_iff.mp c_μ.2).1 (mem_Z2_iff.mp c_μ.2).2) (r₁.1, r₂.1)
    change ((DiscreteCoind.toInternalHom W A N) (z_coind.1 (r₁.1, r₂.1))).toAddMonoidHom b.1 = _
    rw [show z_coind.1 (r₁.1, r₂.1) = _ from hcoind_val,
      DiscreteCoind.toAddMonoidHom_toInternalHom_apply,
      DiscreteCoind.trace_eq_sum_transversal _ ht, sum_mackeyQuotientEquiv W R r hr,
      AddSubgroup.val_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [show ((valNat (b.1 (r D)⁻¹) • _) : Z2 R N).1 = valNat (b.1 (r D)⁻¹) • (_ : Z2 R N).1 from
        (AddSubgroup.subtype (Z2 R N)).map_nsmul _ _,
      Pi.smul_apply, coe_cocyclesCor2, cochainsCor2_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let q := mackeyQuotientEquiv W R r hr ⟨D, y⟩
    have htq : t q = (y.out : G) * r D := W.mackeyTransversal_mackeyQuotientEquiv R r hr ⟨D, y⟩
    have hb_const : b.1 (t q)⁻¹ = b.1 (r D)⁻¹ := by
      rw [htq, mul_inv_rev]
      have hy_fix : y.out⁻¹ • b.1 = b.1 :=
        (FixedPoints.mem_addSubgroup R (DiscreteCoind G W A) b.1).mp b.2 y.out⁻¹
      exact DFunLike.congr_fun hy_fix (r D)⁻¹
    have hword : (⟨lWord W t q (r₁.1 * r₂.1), lWord_mem W t ht q (r₁.1 * r₂.1)⟩ : W) =
        ⟨lWord W t q r₁.1, lWord_mem W t ht q r₁.1⟩ *
          ⟨lWord W t (r₁.1⁻¹ • q) r₂.1, lWord_mem W t ht (r₁.1⁻¹ • q) r₂.1⟩ :=
      Subtype.ext (lWord_mul_lWord W t q r₁.1 r₂.1).symm
    let w₁ : W := ⟨lWord W t q r₁.1, lWord_mem W t ht q r₁.1⟩
    let w₂ : W := ⟨lWord W t (r₁.1⁻¹ • q) r₂.1, lWord_mem W t ht (r₁.1⁻¹ • q) r₂.1⟩
    have hmap_inner := cocyclesMap2_apply W N W (InternalHom W A N) (ContinuousMonoidHom.id W)
      μ continuous_of_discreteTopology (fun g m ↦ μ.map_smul g m) c w₁ w₂
    have hw0 : w (t q)⁻¹ = 1 := rightCosetFacOfTransversal_inv t ht q
    have hw1 : w ((t q)⁻¹ * r₁.1) = w₁ := rightCosetFacOfTransversal_inv_mul t ht q r₁.1
    have hw2 : w ((t q)⁻¹ * r₁.1 * r₂.1) = w₁ * w₂ := by
      dsimp only [w]
      rw [mul_assoc ((t q)⁻¹) r₁.1 r₂.1, rightCosetFacOfTransversal_inv_mul t ht q (r₁.1 * r₂.1)]
      exact hword
    rw [DiscreteCoind.pointwisePairing_apply, InternalHom.evalPairing_apply]
    change (t q) • ((coindCochain2 w (c_μ : W × W → InternalHom W A N) hw_cont hw_mul
      (mem_Z2_iff.mp c_μ.2).1 (r₁.1, r₂.1) (t q)⁻¹).toAddMonoidHom (b.1 (t q)⁻¹)) = _
    rw [coindCochain2_apply, hw0, hw1, hw2, homogeneous2_one_left, inv_mul_cancel_left, hb_const]
    dsimp only [c_μ]
    have hidW : ∀ x : W, ContinuousMonoidHom.id W x = x := fun _ ↦ rfl
    rw [hmap_inner, hidW, hidW]
    have hμ_lhs : t q • (μ (c.1 (w₁, w₂))).toAddMonoidHom (b.1 (r D)⁻¹) =
        valNat (b.1 (r D)⁻¹) • (t q • c.1 (w₁, w₂)) := by
      change t q • (valNat (b.1 (r D)⁻¹) • c.1 (w₁, w₂)) = _
      exact smul_comm (t q) (valNat (b.1 (r D)⁻¹)) (c.1 (w₁, w₂))
    refine hμ_lhs.trans ?_
    rw [cocyclesMap2_apply, Subgroup.continuousMackeyToH_apply,
      DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, ← mul_smul, htq]
    refine congrArg (valNat (b.1 (r D)⁻¹) • ·) (congrArg (((y.out : G) * r D) • ·)
      (congrArg c.1 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))))
    · dsimp only [w₁]
      rw [coe_mackeyToH_apply]
      exact W.lWord_mackeyTransversal R r hr D y r₁
    · dsimp only [w₂]
      have hr₁q : r₁.1⁻¹ • q = mackeyQuotientEquiv W R r hr ⟨D, r₁⁻¹ • y⟩ := by
        dsimp only [q]
        rw [← smul_mackeyQuotientEquiv, Subgroup.coe_inv]
      rw [hr₁q, Subgroup.continuousMackeyToH_apply, coe_mackeyToH_apply]
      exact W.lWord_mackeyTransversal R r hr D (r₁⁻¹ • y) r₂

private theorem explicitMap2_explicitMackeyTerm2_pullback {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [ContinuousMul H]
    {W : Subgroup G} [W.FiniteIndex] (hW : IsOpen (W : Set G))
    {M N : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction H N] [ContinuousSMul H N]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f) (hequiv : ∀ h m, f (φ h • m) = h • f m)
    (hequiv_range : ∀ h m, f (({ toMonoidHom := (φ : H →* G).rangeRestrict
                                 continuous_toFun := φ.continuous.subtype_mk fun g ↦ ⟨g, rfl⟩ } :
                                   H →ₜ* (φ : H →* G).range) h • m) = h • f m)
    (s : G) (ψ : H →ₜ* G) (hψ : ∀ h, ψ h = s⁻¹ * φ h * s) (x : H2 W M) :
    explicitMap2 (φ : H →* G).range M H N
        { toMonoidHom := (φ : H →* G).rangeRestrict
          continuous_toFun := φ.continuous.subtype_mk fun g ↦ ⟨g, rfl⟩ }
        f hf hequiv_range
        (explicitMackeyTerm2 G M W (φ : H →* G).range hW s x) =
      explicitCor2 H N (W.comap (ψ : H →* G)) (hW.preimage ψ.continuous)
        (explicitMap2 W M (W.comap (ψ : H →* G)) N (ψ.subgroupComap W)
          (f.comp (DistribSMul.toAddMonoidHom M s))
          (hf.comp ((continuous_const_smul s).congr fun _ ↦ rfl))
          (comp_toAddMonoidHom_subgroupComap_smul φ f hequiv W s ψ hψ) x) := by
  let R := (φ : H →* G).range
  let φ' : H →ₜ* R :=
    { toMonoidHom := (φ : H →* G).rangeRestrict
      continuous_toFun := φ.continuous.subtype_mk fun g ↦ ⟨g, rfl⟩ }
  let Rs := (mackeySubgroup s W R).subgroupOf R
  have hRs : IsOpen (Rs : Set R) := W.isOpen_mackeySubgroup_subgroupOf R hW s
  have hker : (φ' : H →* R).ker ≤ Rs.comap (φ' : H →* R) := fun h hh ↦ by
    rw [Subgroup.mem_comap, (φ' : H →* R).mem_ker.1 hh]
    exact Rs.one_mem
  let e : H ⧸ Rs.comap (φ' : H →* R) ≃ R ⧸ Rs :=
    QuotientGroup.congrOfSurjectiveOfKerLe (φ' : H →* R) (φ : H →* G).rangeRestrict_surjective
      hker (Subgroup.map_comap_eq_self_of_surjective (φ : H →* G).rangeRestrict_surjective Rs)
  rw [explicitMackeyTerm2_apply,
    explicitCor2_pullback Rs (Rs.comap (φ' : H →* R)) φ' (φ'.subgroupComap Rs)
      (φ'.subgroupComap_apply_coe Rs) e
      (fun h ↦ QuotientGroup.congrOfSurjectiveOfKerLe_mk _ (φ : H →* G).rangeRestrict_surjective
        hker _ h) f hf (fun h m ↦ hequiv h m) hRs (hRs.preimage φ'.continuous),
    ← AddMonoidHom.comp_apply (explicitMap2 Rs M _ N _ f hf _),
    ← explicitMap2_comp (↥W) M _ M (W.continuousMackeyToH R s) _ _ _ _ N (φ'.subgroupComap Rs) f hf]
  have hW_eq : Rs.comap (φ' : H →* R) = W.comap (ψ : H →* G) := by
    ext h
    simp only [Rs, Subgroup.mem_comap, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff,
      MonoidHom.coe_ofClass, hψ]
    exact and_iff_right (φ' h).2
  let κ₁ := (W.continuousMackeyToH R s).comp (φ'.subgroupComap Rs)
  let κ₂ := ψ.subgroupComap W
  have hκ : ∀ y : Rs.comap (φ' : H →* R), (κ₁ y : G) = κ₂ ⟨y, hW_eq ▸ y.2⟩ := fun y ↦ by
    have h1 : (κ₁ y : G) = ((W.continuousMackeyToH R s) (φ'.subgroupComap Rs y) : G) := rfl
    have h2 : (κ₂ ⟨y, hW_eq ▸ y.2⟩ : G) = ψ y.1 :=
      ContinuousMonoidHom.subgroupComap_apply_coe ψ W ⟨y, hW_eq ▸ y.2⟩
    have h3 : ((φ'.subgroupComap Rs y : R) : G) = φ y.1 :=
      congrArg (Subtype.val : R → G) (ContinuousMonoidHom.subgroupComap_apply_coe φ' Rs y)
    rw [h1, h2, Subgroup.continuousMackeyToH_apply, coe_mackeyToH_apply, h3, hψ y.1]
  revert x
  suffices ∀ (W₁ W₂ : Subgroup H) [W₁.FiniteIndex] [W₂.FiniteIndex] (heq : W₁ = W₂)
      (h₁ : IsOpen (W₁ : Set H)) (h₂ : IsOpen (W₂ : Set H)) (c₁ : W₁ →ₜ* W) (c₂ : W₂ →ₜ* W)
      (_ : ∀ y : W₁, (c₁ y : G) = c₂ ⟨y, heq ▸ y.2⟩)
      (g₁ : ∀ y m, (f.comp (DistribSMul.toAddMonoidHom M s)) (c₁ y • m) =
        y • (f.comp (DistribSMul.toAddMonoidHom M s)) m)
      (g₂ : ∀ y m, (f.comp (DistribSMul.toAddMonoidHom M s)) (c₂ y • m) =
        y • (f.comp (DistribSMul.toAddMonoidHom M s)) m) (x : H2 W M),
      explicitCor2 H N W₁ h₁ (explicitMap2 W M W₁ N c₁ (f.comp (DistribSMul.toAddMonoidHom M s))
        (hf.comp ((continuous_const_smul s).congr fun _ ↦ rfl)) g₁ x) =
      explicitCor2 H N W₂ h₂ (explicitMap2 W M W₂ N c₂ (f.comp (DistribSMul.toAddMonoidHom M s))
        (hf.comp ((continuous_const_smul s).congr fun _ ↦ rfl)) g₂ x) from
    this _ _ hW_eq _ _ κ₁ κ₂ hκ _ _
  intro W₁ W₂ _ _ heq h₁ h₂ c₁ c₂ hc g₁ g₂ x
  subst heq
  obtain rfl : c₁ = c₂ := ContinuousMonoidHom.ext fun y ↦ Subtype.ext (hc y)
  rfl
end CartierAndMackey

/-! ### 2. Double-Coset Bijection with Primes Above $v$ and Local Invariant Compatibility -/
section DoubleCosetPlaces
/-- Finiteness of `primesAbovePullback` for any finite set of primes $S$ in a number-field
extension $L / F$. -/
theorem finite_primesAbovePullback {F L : Type*} [Field F]
    [Field L] [NumberField L] [Algebra F L] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) :
    (primesAbovePullback (E := L) S).Finite := by
  classical
  have hsub : primesAbovePullback (E := L) S ⊆
      ⋃ v ∈ hS.toFinset, {u : HeightOneSpectrum (𝓞 L) |
        v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≤ u.asIdeal} := by
    intro u hu
    rw [Set.mem_iUnion₂]
    refine ⟨u.under (𝓞 F), hS.mem_toFinset.mpr hu, Ideal.map_le_iff_le_comap.mpr le_rfl⟩
  refine (hS.toFinset.finite_toSet.biUnion fun v _ ↦ ?_).subset hsub
  have hmap_ne : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hbot
    have hx_mem : algebraMap (𝓞 F) (𝓞 L) x ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ Ideal.mem_map_of_mem _ hxv
    have hx_inj : Function.Injective (algebraMap (𝓞 F) (𝓞 L)) := fun a b hab ↦
      RingOfIntegers.ext ((algebraMap F L).injective (congrArg (Subtype.val : 𝓞 L → L) hab))
    exact hx0 (hx_inj ((Ideal.mem_bot.mp hx_mem).trans (map_zero _).symm))
  exact (Ideal.finite_factors hmap_ne).subset fun u hu ↦ Ideal.dvd_iff_le.mpr hu

private def smulHeightOne {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 L) where
  asIdeal := σ • w.asIdeal
  isPrime := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (L ≃ₐ[F] L) (𝓞 L) σ)
  ne_bot := by
    rw [Ideal.pointwise_smul_def]
    intro hbot
    apply w.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have hm : (MulSemiringAction.toRingEquiv (L ≃ₐ[F] L) (𝓞 L) σ) x ∈ (⊥ : Ideal (𝓞 L)) :=
      hbot ▸ Ideal.mem_map_of_mem _ hx
    exact (MulSemiringAction.toRingEquiv (L ≃ₐ[F] L) (𝓞 L) σ).injective
      ((Ideal.mem_bot.mp hm).trans (map_zero _).symm)

private theorem liesOver_smulHeightOne {F L : Type*} [Field F] [Field L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L))
    [hw : w.asIdeal.LiesOver v.asIdeal] :
    (smulHeightOne σ w).asIdeal.LiesOver v.asIdeal := by
  refine ⟨?_⟩
  rw [hw.over]
  ext r
  simp only [smulHeightOne, Ideal.mem_comap, Ideal.pointwise_smul_def]
  let eσ := MulSemiringAction.toRingEquiv (L ≃ₐ[F] L) (𝓞 L) σ
  have hcomm : eσ (algebraMap (𝓞 F) (𝓞 L) r) = algebraMap (𝓞 F) (𝓞 L) r := by
    apply RingOfIntegers.ext
    exact σ.commutes (r : F)
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [← hcomm]
    exact Ideal.mem_map_of_mem _ hm
  · rw [← hcomm] at hm
    obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ eσ.surjective).mp hm
    exact (eσ.injective hxe) ▸ hx

private theorem openSubfield_galois_quotient {F L : Type} [Field F]
    [Field L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y) :
    ∃ qGal : unramifiedOutsideGaloisGroup F S →* (L ≃ₐ[F] L),
      (∀ (g : unramifiedOutsideGaloisGroup F S) (y : L), jL (qGal g y) = g (jL y)) ∧
      qGal.ker = W ∧
      Function.Surjective qGal := by
  have h_inst6 : Normal F jL.fieldRange := Normal.of_algEquiv jL.equivFieldRange
  let qGal : unramifiedOutsideGaloisGroup F S →* (L ≃ₐ[F] L) :=
    { toFun := fun g ↦
        jL.equivFieldRange.trans ((AlgEquiv.restrictNormalHom jL.fieldRange g).trans
          jL.equivFieldRange.symm)
      map_one' := AlgEquiv.ext fun y ↦ by
        change jL.equivFieldRange.symm ((AlgEquiv.restrictNormalHom jL.fieldRange 1)
          (jL.equivFieldRange y)) = y
        rw [map_one, AlgEquiv.one_apply, jL.equivFieldRange.symm_apply_apply]
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun y ↦ by
        change jL.equivFieldRange.symm ((AlgEquiv.restrictNormalHom jL.fieldRange (g₁ * g₂))
          (jL.equivFieldRange y)) =
          jL.equivFieldRange.symm ((AlgEquiv.restrictNormalHom jL.fieldRange g₁)
            (jL.equivFieldRange (jL.equivFieldRange.symm
              ((AlgEquiv.restrictNormalHom jL.fieldRange g₂) (jL.equivFieldRange y)))))
        rw [map_mul, jL.equivFieldRange.apply_symm_apply]
        rfl }
  have hqGal_apply : ∀ (g : unramifiedOutsideGaloisGroup F S) (y : L),
      jL (qGal g y) = g (jL y) := fun g y ↦ by
    have h1 := AlgEquiv.restrictNormal_commutes g jL.fieldRange (jL.equivFieldRange y)
    have h2 : jL (qGal g y) = ((jL.equivFieldRange (jL.equivFieldRange.symm
          (AlgEquiv.restrictNormalHom jL.fieldRange g (jL.equivFieldRange y)))) :
          ↥(unramifiedOutsideMaximalField F S)) := rfl
    rw [h2, jL.equivFieldRange.apply_symm_apply]
    exact h1
  have hqGal_ker : qGal.ker = W := by
    ext g
    rw [MonoidHom.mem_ker, hL_fix]
    refine ⟨fun hg y ↦ by rw [← hqGal_apply, hg, AlgEquiv.one_apply], fun hg ↦ AlgEquiv.ext
      fun y ↦ jL.injective ((hqGal_apply g y).trans (hg y))⟩
  have hqGal_surj : Function.Surjective qGal := fun σ ↦ by
    let σRange : jL.fieldRange ≃ₐ[F] jL.fieldRange :=
      jL.equivFieldRange.symm.trans (σ.trans jL.equivFieldRange)
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (↥(unramifiedOutsideMaximalField F S))
        σRange
    refine ⟨g, AlgEquiv.ext fun y ↦ ?_⟩
    change jL.equivFieldRange.symm (AlgEquiv.restrictNormalHom jL.fieldRange g
      (jL.equivFieldRange y)) = σ y
    rw [hg]
    change jL.equivFieldRange.symm (jL.equivFieldRange (σ (jL.equivFieldRange.symm
      (jL.equivFieldRange y)))) = σ y
    rw [jL.equivFieldRange.symm_apply_apply, jL.equivFieldRange.symm_apply_apply]
  exact ⟨qGal, hqGal_apply, hqGal_ker, hqGal_surj⟩

private theorem exists_std_completion_place {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {S : Set (HeightOneSpectrum (𝓞 F))}
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (qGal : unramifiedOutsideGaloisGroup F S →* (L ≃ₐ[F] L))
    (hqGal_apply : ∀ (g : unramifiedOutsideGaloisGroup F S) (y : L), jL (qGal g y) = g (jL y))
    (v : HeightOneSpectrum (𝓞 F))
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    ∃ (u₀ : {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.asIdeal})
      (κ_u₀ : u₀.1.adicCompletion L →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F)),
      (∀ y : L, τ_std ((sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
          _)) =
        κ_u₀ (algebraMap L (u₀.1.adicCompletion L) y)) ∧
      Subgroup.map qGal
        (((absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_std) :
          AbsoluteGaloisGroup (v.adicCompletion F) →*
            unramifiedOutsideGaloisGroup F S).range) =
        MulAction.stabilizer (L ≃ₐ[F] L) u₀.1.asIdeal := by
  let ψ_v : AbsoluteGaloisGroup (v.adicCompletion F) →ₜ* unramifiedOutsideGaloisGroup F S :=
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_std)
  let R_v := (ψ_v : AbsoluteGaloisGroup (v.adicCompletion F) →*
    unramifiedOutsideGaloisGroup F S).range
  let jL_sep : L →ₐ[F] SeparableClosure F :=
    { toRingHom := (sepEquivAlgClosure F).symm.toRingHom.comp
        ((unramifiedOutsideMaximalField F S).val.toRingHom.comp jL.toRingHom)
      commutes' := fun c ↦ Subtype.ext <| by
        change ((jL (algebraMap F L c) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) =
          algebraMap F (AlgebraicClosure F) c
        rw [jL.commutes c]
        rfl }
  have hqGal_abs : ∀ (γ : AbsoluteGaloisGroup F) (y : L),
      γ (jL_sep y) = jL_sep (qGal (absToOutsideHom F S γ) y) := fun γ y ↦ by
    apply Subtype.ext
    let σF : Field.absoluteGaloisGroup F := (absoluteGaloisGroupRestrictEquiv F).symm γ
    have hact : ((absToOutsideHom F S γ) (jL y) : AlgebraicClosure F) =
        (galAut σF) ((jL y : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      change ((unramifiedOutsideMk F S σF) (jL y) : AlgebraicClosure F) = _
      rw [unramifiedOutsideMk_apply]
      exact (galAut σF).restrictNormal_commutes (unramifiedOutsideMaximalField F S) (jL y)
    exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe F γ (jL_sep y)).symm.trans
      (hact.symm.trans (congrArg Subtype.val (hqGal_apply (absToOutsideHom F S γ) y).symm))
  obtain ⟨w₀, hw₀_under⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) v
  have h_inst7 : w₀.asIdeal.LiesOver v.asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal hw₀_under.symm⟩
  have h_inst8 : Algebra.IsSeparable (v.adicCompletion F) (w₀.adicCompletion L) := by
    let hchar : CharZero (v.adicCompletion F) := v.adicCompletion_charZero
    exact ⟨fun y ↦ @_root_.Irreducible.separable _ inferInstance hchar _
      (minpoly.irreducible (IsIntegral.of_finite _ y))⟩
  let κ₀ : w₀.adicCompletion L →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F) :=
    IsSepClosed.lift
  let j₀ : L →ₐ[F] SeparableClosure (v.adicCompletion F) :=
    { toRingHom := κ₀.toRingHom.comp (algebraMap L (w₀.adicCompletion L))
      commutes' := fun c ↦ by
        change κ₀ (algebraMap L (w₀.adicCompletion L) (algebraMap F L c)) =
          algebraMap F (SeparableClosure (v.adicCompletion F)) c
        rw [← IsScalarTower.algebraMap_apply F L (w₀.adicCompletion L),
          IsScalarTower.algebraMap_apply F (v.adicCompletion F) (w₀.adicCompletion L),
          κ₀.commutes, ← IsScalarTower.algebraMap_apply F (v.adicCompletion F) _] }
  obtain ⟨τ₀, hτ₀⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := F) jL_sep.fieldRange
    (E := SeparableClosure F) (M := SeparableClosure (v.adicCompletion F))
    (j₀.comp (jL_sep.equivFieldRange.symm : jL_sep.fieldRange →ₐ[F] L))
  have hτ₀_jL : ∀ y : L, τ₀ (jL_sep y) = κ₀ (algebraMap L (w₀.adicCompletion L) y) := fun y ↦
    (congrArg (fun φ : jL_sep.fieldRange →ₐ[F] _ ↦ φ (jL_sep.equivFieldRange y)) hτ₀).trans
      (congrArg j₀ (jL_sep.equivFieldRange.symm_apply_apply y))
  obtain ⟨γ_v, hγ_v⟩ := AlgHom.exists_comp_eq_of_normal τ₀ τ_std
  let u₀ : HeightOneSpectrum (𝓞 L) := smulHeightOne (qGal (absToOutsideHom F S γ_v))⁻¹ w₀
  have hu₀_lies : u₀.asIdeal.LiesOver v.asIdeal :=
    liesOver_smulHeightOne v (qGal (absToOutsideHom F S γ_v))⁻¹ w₀
  have h_inst9 : u₀.asIdeal.LiesOver v.asIdeal := hu₀_lies
  have hu₀_eq : w₀.asIdeal = qGal (absToOutsideHom F S γ_v) • u₀.asIdeal := by
    change w₀.asIdeal = qGal (absToOutsideHom F S γ_v) •
      ((qGal (absToOutsideHom F S γ_v))⁻¹ • w₀.asIdeal)
    rw [smul_inv_smul]
  let κ_u₀ : u₀.adicCompletion L →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F) :=
    κ₀.comp (HeightOneSpectrum.completionCongr v (qGal (absToOutsideHom F S γ_v)) hu₀_eq).toAlgHom
  have hτ_std_jL : ∀ y : L, τ_std (jL_sep y) = κ_u₀ (algebraMap L (u₀.adicCompletion L) y) :=
    fun y ↦ by
      rw [← hγ_v, AlgHom.comp_apply]
      change τ₀ (γ_v (jL_sep y)) = _
      rw [hqGal_abs γ_v y, hτ₀_jL]
      exact (congrArg κ₀ (HeightOneSpectrum.completionCongr_algebraMap
        (qGal (absToOutsideHom F S γ_v)) hu₀_eq y)).symm
  refine ⟨⟨u₀, hu₀_lies⟩, κ_u₀, hτ_std_jL, ?_⟩
  have h_inst10 : IsGalois (v.adicCompletion F) (u₀.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v u₀
  have h_inst11 : Normal (v.adicCompletion F) κ_u₀.fieldRange :=
      Normal.of_algEquiv κ_u₀.equivFieldRange
  apply le_antisymm
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    let gRange := AlgEquiv.restrictNormalHom κ_u₀.fieldRange g
    let gLoc := κ_u₀.equivFieldRange.trans (gRange.trans κ_u₀.equivFieldRange.symm)
    obtain ⟨⟨σ₀, hσ₀⟩, hgLoc⟩ := HeightOneSpectrum.decompositionHom_surjective v u₀ gLoc
    have hq_eq : qGal (ψ_v g) = σ₀ := AlgEquiv.ext fun y ↦ (τ_std.comp jL_sep).injective <| by
      change τ_std (jL_sep (qGal (absToOutsideHom F S (absoluteGaloisGroupMap τ_std g)) y)) =
        τ_std (jL_sep (σ₀ y))
      have h1 : τ_std (jL_sep (qGal (absToOutsideHom F S (absoluteGaloisGroupMap τ_std g)) y)) =
          g (τ_std (jL_sep y)) := by
        rw [← hqGal_abs (absoluteGaloisGroupMap τ_std g) y, absoluteGaloisGroupMap_commutes]
      have h2 : g (κ_u₀ (algebraMap L (u₀.adicCompletion L) y)) =
          κ_u₀ (gLoc (algebraMap L (u₀.adicCompletion L) y)) := by
        have h3 := (AlgEquiv.restrictNormal_commutes g κ_u₀.fieldRange
          (κ_u₀.equivFieldRange (algebraMap L (u₀.adicCompletion L) y))).symm
        have h4 : κ_u₀ (gLoc (algebraMap L (u₀.adicCompletion L) y)) =
            ((κ_u₀.equivFieldRange (κ_u₀.equivFieldRange.symm
              (gRange (κ_u₀.equivFieldRange (algebraMap L (u₀.adicCompletion L) y))))) : _) := rfl
        rw [h4, κ_u₀.equivFieldRange.apply_symm_apply]
        exact h3
      rw [h1, hτ_std_jL y, hτ_std_jL (σ₀ y), h2, ← hgLoc,
        HeightOneSpectrum.decompositionHom_algebraMap]
    exact (hq_eq : qGal ((ψ_v : _ →* _) g) = σ₀).symm ▸ hσ₀
  · intro σ hσ
    let x_inst12 : Algebra (u₀.adicCompletion L) (SeparableClosure (v.adicCompletion F)) :=
      κ_u₀.toRingHom.toAlgebra
    have h_inst13 : IsScalarTower (v.adicCompletion F) (u₀.adicCompletion L)
        (SeparableClosure (v.adicCompletion F)) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (κ_u₀.commutes x).symm
    let g₀ : SeparableClosure (v.adicCompletion F) ≃ₐ[v.adicCompletion F]
        SeparableClosure (v.adicCompletion F) :=
      ((HeightOneSpectrum.decompositionHom v u₀ ⟨σ, hσ⟩).liftNormal
        (SeparableClosure (v.adicCompletion F))).restrictScalars (v.adicCompletion F)
    refine ⟨ψ_v g₀, ⟨g₀, rfl⟩, AlgEquiv.ext fun y ↦ (τ_std.comp jL_sep).injective ?_⟩
    change τ_std (jL_sep (qGal (absToOutsideHom F S (absoluteGaloisGroupMap τ_std g₀)) y)) =
      τ_std (jL_sep (σ y))
    rw [← hqGal_abs (absoluteGaloisGroupMap τ_std g₀) y, absoluteGaloisGroupMap_commutes,
      hτ_std_jL y, hτ_std_jL (σ y)]
    change g₀ (algebraMap (u₀.adicCompletion L) (SeparableClosure (v.adicCompletion F))
      (algebraMap L (u₀.adicCompletion L) y)) = _
    exact (AlgEquiv.liftNormal_commutes _ _ _).trans
      (congrArg κ_u₀ (HeightOneSpectrum.decompositionHom_algebraMap (v := v) ⟨σ, hσ⟩ y))

/-- Equivariance of the composite map sending $m$-th roots of unity in the $T$-ramified closure of
$E$ to separable-closure units over an extension $M / E$. -/
theorem unitsCoeffBaseChange_sClosureRoots_smul {E M : Type} [Field E] [NumberField E]
    [Field M] [Algebra E M] (T : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m)
    (θ : SeparableClosure E →ₐ[E] SeparableClosure M) (h : AbsoluteGaloisGroup M)
    (ζ : SClosureRootsAdd E T m) : ((unitsCoeffBaseChange θ).comp ((sClosureUnitsCoeffHom E T).comp
      ((sClosureUnitsInclHom E T).toAddMonoidHom.comp
        (sClosureRootsInclHom E T hm).toAddMonoidHom)))
      (((absToOutsideHom E T).comp (absoluteGaloisGroupMap θ)) h • ζ) =
      h • ((unitsCoeffBaseChange θ).comp ((sClosureUnitsCoeffHom E T).comp
        ((sClosureUnitsInclHom E T).toAddMonoidHom.comp
          (sClosureRootsInclHom E T hm).toAddMonoidHom))) ζ := by
  let gE := absToOutsideHom E T (absoluteGaloisGroupMap θ h)
  change unitsCoeffBaseChange θ (sClosureUnitsCoeffHom E T
    (sClosureUnitsInclHom E T (sClosureRootsInclHom E T hm (gE • ζ)))) =
    h • unitsCoeffBaseChange θ (sClosureUnitsCoeffHom E T
      (sClosureUnitsInclHom E T (sClosureRootsInclHom E T hm ζ)))
  rw [map_smul, map_smul, sClosureUnitsCoeffHom_smul, unitsCoeffBaseChange_smul]

/-- Canonical continuous homomorphism $\mathrm{Gal}(M^{\mathrm{s}} / M) \to G_{E, T}$ induced by a
separable-closure embedding $\theta : E^{\mathrm{s}} \to_E M^{\mathrm{s}}$. -/
@[expose]
def localOutsideHom {E M : Type} [Field E] [Field M] [Algebra E M]
    (T : Set (HeightOneSpectrum (𝓞 E))) (θ : SeparableClosure E →ₐ[E] SeparableClosure M) :
    AbsoluteGaloisGroup M →ₜ* unramifiedOutsideGaloisGroup E T :=
  (absToOutsideHom E T).comp (absoluteGaloisGroupMap θ)

/-- Decomposition image subgroup of `localOutsideHom T θ` in $G_{E, T}$. -/
@[expose]
def localOutsideRange {E M : Type} [Field E] [Field M] [Algebra E M]
    (T : Set (HeightOneSpectrum (𝓞 E))) (θ : SeparableClosure E →ₐ[E] SeparableClosure M) :
    Subgroup (unramifiedOutsideGaloisGroup E T) :=
  (localOutsideHom T θ : AbsoluteGaloisGroup M →* unramifiedOutsideGaloisGroup E T).range

/-- Range-restricted continuous surjection $\mathrm{Gal}(M^{\mathrm{s}} / M) \to R_\theta$. -/
@[expose]
def localOutsideRangeRestrict {E M : Type} [Field E] [Field M] [Algebra E M]
    (T : Set (HeightOneSpectrum (𝓞 E))) (θ : SeparableClosure E →ₐ[E] SeparableClosure M) :
    AbsoluteGaloisGroup M →ₜ* localOutsideRange T θ where
  toMonoidHom :=
    (localOutsideHom T θ : AbsoluteGaloisGroup M →* unramifiedOutsideGaloisGroup E T).rangeRestrict
  continuous_toFun := (localOutsideHom T θ).continuous.subtype_mk fun g ↦ ⟨g, rfl⟩

/-- Canonical additive homomorphism $\mu_m(E_T) \to (M^{\mathrm{s}})^\times$ along $\theta$. -/
@[expose]
def localRootsToUnitsHom {E M : Type} [Field E] [NumberField E] [Field M] [Algebra E M]
    (T : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m)
    (θ : SeparableClosure E →ₐ[E] SeparableClosure M) :
    SClosureRootsAdd E T m →+ UnitsCoeff M :=
  (unitsCoeffBaseChange θ).comp ((sClosureUnitsCoeffHom E T).comp
    ((sClosureUnitsInclHom E T).toAddMonoidHom.comp
      (sClosureRootsInclHom E T hm).toAddMonoidHom))

/-- Range-restricted equivariance of `unitsCoeffBaseChange` on $m$-th roots of unity in $E_T$. -/
theorem unitsCoeffBaseChange_sClosureRoots_range_smul {E M : Type} [Field E] [NumberField E]
    [Field M] [Algebra E M] (T : Set (HeightOneSpectrum (𝓞 E))) {m : ℕ} (hm : 0 < m)
    (θ : SeparableClosure E →ₐ[E] SeparableClosure M) (h : AbsoluteGaloisGroup M)
    (ζ : SClosureRootsAdd E T m) :
    localRootsToUnitsHom T hm θ (localOutsideRangeRestrict T θ h • ζ) =
      h • localRootsToUnitsHom T hm θ ζ := by
  rw [Subgroup.smul_def]
  exact unitsCoeffBaseChange_sClosureRoots_smul T hm θ h ζ

private theorem sRamifiedMuToBr_baseChange_abstract {L K_u : Type} [Field L] [NumberField L]
    [Field K_u] [Algebra L K_u] (T : Set (HeightOneSpectrum (𝓞 L))) {m : ℕ} (hm : 0 < m)
    (θ : SeparableClosure L →ₐ[L] SeparableClosure K_u)
    (ξ_L : H2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m)) :
    (unitsRepH2Equiv K_u).symm (brBaseChange L K_u (sRamifiedMuToBr L T hm ξ_L)) =
      explicitMap2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m)
        (AbsoluteGaloisGroup K_u) (UnitsCoeff K_u)
        ((absToOutsideHom L T).comp (absoluteGaloisGroupMap θ))
        ((unitsCoeffBaseChange θ).comp ((sClosureUnitsCoeffHom L T).comp
          ((sClosureUnitsInclHom L T).toAddMonoidHom.comp
            (sClosureRootsInclHom L T hm).toAddMonoidHom)))
        continuous_of_discreteTopology (unitsCoeffBaseChange_sClosureRoots_smul T hm θ) ξ_L := by
  rw [brBaseChange_apply L K_u θ, AddEquiv.symm_apply_apply, sRamifiedMuToBr_apply,
    sClosureToBr_apply, AddEquiv.symm_apply_apply]
  induction ξ_L using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    congr 1
    refine Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_)
    let γ₁ := absToOutsideHom L T (absoluteGaloisGroupMap θ g₁)
    let γ₂ := absToOutsideHom L T (absoluteGaloisGroupMap θ g₂)
    let c₁ := cocyclesMap2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m)
      (unramifiedOutsideGaloisGroup L T) (SClosureUnitsAdd L T) (ContinuousMonoidHom.id _)
      (sClosureRootsInclHom L T hm) continuous_of_discreteTopology
      (fun g z ↦ (sClosureRootsInclHom L T hm).map_smul g z) c
    let c₂ := cocyclesMap2 (unramifiedOutsideGaloisGroup L T) (SClosureUnitsAdd L T)
      (unramifiedOutsideGaloisGroup L T) (SClosureFieldUnitsAdd L T) (ContinuousMonoidHom.id _)
      (sClosureUnitsInclHom L T) continuous_of_discreteTopology
      (fun g m ↦ (sClosureUnitsInclHom L T).map_smul g m) c₁
    have hm1 := cocyclesMap2_apply (unramifiedOutsideGaloisGroup L T) (SClosureUnitsAdd L T)
      (unramifiedOutsideGaloisGroup L T) (SClosureFieldUnitsAdd L T) (ContinuousMonoidHom.id _)
      (sClosureUnitsInclHom L T) continuous_of_discreteTopology
      (fun g m ↦ (sClosureUnitsInclHom L T).map_smul g m) c₁ γ₁ γ₂
    have hm2 := cocyclesMap2_apply (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m)
      (unramifiedOutsideGaloisGroup L T) (SClosureUnitsAdd L T) (ContinuousMonoidHom.id _)
      (sClosureRootsInclHom L T hm) continuous_of_discreteTopology
      (fun g z ↦ (sClosureRootsInclHom L T hm).map_smul g z) c γ₁ γ₂
    simp only [cocyclesMap2_apply, AddMonoidHom.comp_apply, ContinuousMonoidHom.coe_comp,
      Function.comp_apply]
    have hid : ∀ x : unramifiedOutsideGaloisGroup L T, ContinuousMonoidHom.id _ x = x :=
      fun _ ↦ rfl
    change unitsCoeffBaseChange θ (sClosureUnitsCoeffHom L T ((c₂ : _ → _) (γ₁, γ₂))) = _
    rw [hm1, hid, hid, hm2, hid, hid]
    rfl

/-- Additive transport of $m$-th roots of unity along a ring isomorphism of $S$-closures. -/
@[expose]
def sClosureRootsMapOfEquiv {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T : Set (HeightOneSpectrum (𝓞 L))}
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S)) (m :
        ℕ) :
    SClosureRootsAdd L T m →+ SClosureRootsAdd F S m where
  toFun r := ⟨⟨Units.map eClos.toRingHom.toMonoidHom r.toMul.1, (mem_rootsOfUnity m _).mpr (by
        rw [← map_pow, (mem_rootsOfUnity m r.toMul.1).mp r.toMul.2, map_one])⟩⟩
  map_zero' := SClosureRootsAdd.ext <| rootsOfUnity.coe_injective (eClos.map_one)
  map_add' r₁ r₂ := SClosureRootsAdd.ext <| rootsOfUnity.coe_injective <|
    eClos.map_mul ((r₁.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) : _) ((r₂.toMul :
        (↥(unramifiedOutsideMaximalField L T))ˣ) : _)

/-- Underlying field element of `sClosureRootsMapOfEquiv`. -/
@[scoped simp]
theorem coe_toMul_sClosureRootsMapOfEquiv {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] {S : Set (HeightOneSpectrum (𝓞 F))}
    {T : Set (HeightOneSpectrum (𝓞 L))}
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S)) (m :
        ℕ) (r : SClosureRootsAdd L T m) :
    (((sClosureRootsMapOfEquiv eClos m r).toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) =
      eClos ((r.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
          ↥(unramifiedOutsideMaximalField L T)) := rfl

/-- Equivariance of `sClosureRootsMapOfEquiv` along a compatible Galois-group equivalence. -/
theorem sClosureRootsMapOfEquiv_smul {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] {S : Set (HeightOneSpectrum (𝓞 F))}
    {T : Set (HeightOneSpectrum (𝓞 L))} {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S))
    (eGrp : unramifiedOutsideGaloisGroup L T ≃ₜ* W)
    (heGrp_comm : ∀ (g : unramifiedOutsideGaloisGroup L T) (z :
        ↥(unramifiedOutsideMaximalField L T)),
      (eGrp g).1 (eClos z) = eClos (g z))
    (m : ℕ) (w : W) (ζ : SClosureRootsAdd L T m) :
    sClosureRootsMapOfEquiv eClos m (eGrp.symm w • ζ) = w • sClosureRootsMapOfEquiv eClos m ζ := by
  refine SClosureRootsAdd.ext (Subtype.ext (Units.ext ?_))
  change eClos ((eGrp.symm w) ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
      ↥(unramifiedOutsideMaximalField L T))) =
    w.1 (eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
        ↥(unramifiedOutsideMaximalField L T)))
  exact (heGrp_comm (eGrp.symm w) _).symm.trans
    (congrArg (fun w' : W ↦ w'.1 _) (eGrp.apply_symm_apply w))

/-- Cohomological pullback $H^2_{\mathrm{cont}}(G_{L, T}, \mu_m(L_T)) \to
H^2_{\mathrm{cont}}(W, \mu_m(F_S))$ along compatible field and Galois equivalences. -/
@[expose]
def sClosureRootsPullbackH2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T : Set (HeightOneSpectrum (𝓞 L))}
    {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S))
    (eGrp : unramifiedOutsideGaloisGroup L T ≃ₜ* W)
    (heGrp_comm : ∀ (g : unramifiedOutsideGaloisGroup L T)
      (z : ↥(unramifiedOutsideMaximalField L T)), (eGrp g).1 (eClos z) = eClos (g z))
    (m : ℕ) :
    H2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m) →+
      H2 W (SClosureRootsAdd F S m) :=
  explicitMap2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m) W
    (SClosureRootsAdd F S m) (ContinuousMonoidHom.toContinuousMonoidHom eGrp.symm)
    (sClosureRootsMapOfEquiv eClos m) continuous_of_discreteTopology
    (fun w ζ ↦ sClosureRootsMapOfEquiv_smul eClos eGrp heGrp_comm m w ζ)

private theorem comap_fixingSubgroup_eq_of_completion {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (qGal : unramifiedOutsideGaloisGroup F S →* (L ≃ₐ[F] L))
    (hqGal_apply : ∀ (g : unramifiedOutsideGaloisGroup F S) (y : L), jL (qGal g y) = g (jL y))
    (jL_sep : L →ₐ[F] SeparableClosure F) (hjL_sep : ∀ y : L, jL_sep y =
      (sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F))
    (hqGal_abs : ∀ (γ : AbsoluteGaloisGroup F) (y : L),
      γ (jL_sep y) = jL_sep (qGal (absToOutsideHom F S γ) y))
    (v : HeightOneSpectrum (𝓞 F)) (u : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver v.asIdeal]
    (τ_s : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (κ_s : u.adicCompletion L →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (hτ_s_jL : ∀ y : L, τ_s (jL_sep y) = κ_s (algebraMap L (u.adicCompletion L) y)) :
    W.comap (((absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_s) :
        AbsoluteGaloisGroup (v.adicCompletion F) →ₜ* _) :
      AbsoluteGaloisGroup (v.adicCompletion F) →* _) =
      κ_s.fieldRange.fixingSubgroup := by
  have h_inst14 : IsGalois (v.adicCompletion F) (u.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v u
  have h_inst15 : Normal (v.adicCompletion F) κ_s.fieldRange :=
      Normal.of_algEquiv κ_s.equivFieldRange
  let ψ_s : AbsoluteGaloisGroup (v.adicCompletion F) →ₜ* unramifiedOutsideGaloisGroup F S :=
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_s)
  ext g
  rw [Subgroup.mem_comap, hL_fix]
  refine ⟨fun hg ⟨_, ⟨z, rfl⟩⟩ ↦ ?_, fun hg y ↦ ?_⟩
  · let gRange := AlgEquiv.restrictNormalHom κ_s.fieldRange g
    let gLoc := κ_s.equivFieldRange.trans (gRange.trans κ_s.equivFieldRange.symm)
    obtain ⟨⟨σ₀, hσ₀⟩, hgLoc⟩ := HeightOneSpectrum.decompositionHom_surjective v u gLoc
    have hσ_one : σ₀ = 1 := AlgEquiv.ext fun y ↦ (τ_s.comp jL_sep).injective <| by
      have h1 : g (κ_s (algebraMap L (u.adicCompletion L) y)) = τ_s (jL_sep y) := by
        rw [← hτ_s_jL y, ← absoluteGaloisGroupMap_commutes τ_s g, hqGal_abs]
        have hval : jL_sep (qGal (absToOutsideHom F S (absoluteGaloisGroupMap τ_s g)) y) =
            (sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
                AlgebraicClosure F) := by
          rw [hjL_sep]
          exact congrArg (fun x : ↥(unramifiedOutsideMaximalField F S) ↦
            (sepEquivAlgClosure F).symm (x : AlgebraicClosure F))
            ((hqGal_apply (ψ_s g) y).trans (hg y))
        rw [hval, ← hjL_sep]
      have h2 : g (κ_s (algebraMap L (u.adicCompletion L) y)) =
          κ_s (gLoc (algebraMap L (u.adicCompletion L) y)) := by
        have h3 := (AlgEquiv.restrictNormal_commutes g κ_s.fieldRange
          (κ_s.equivFieldRange (algebraMap L (u.adicCompletion L) y))).symm
        have h4 : κ_s (gLoc (algebraMap L (u.adicCompletion L) y)) =
            ((κ_s.equivFieldRange (κ_s.equivFieldRange.symm
              (gRange (κ_s.equivFieldRange (algebraMap L (u.adicCompletion L) y))))) : _) := rfl
        rw [h4, κ_s.equivFieldRange.apply_symm_apply]
        exact h3
      rw [h2, ← hgLoc, HeightOneSpectrum.decompositionHom_algebraMap, ← hτ_s_jL] at h1
      exact h1.trans (congrArg (τ_s ∘ jL_sep) (AlgEquiv.one_apply y)).symm
    have hsub_one : (⟨σ₀, hσ₀⟩ : MulAction.stabilizer (L ≃ₐ[F] L) u.asIdeal) = 1 :=
      Subtype.ext hσ_one
    have hgLoc_one : gLoc = 1 := by rw [← hgLoc, hsub_one, map_one]
    change g (κ_s z) = κ_s z
    have h3 : g (κ_s z) = κ_s (gLoc z) := by
      have h4 := (AlgEquiv.restrictNormal_commutes g κ_s.fieldRange
        (κ_s.equivFieldRange z)).symm
      have h5 : κ_s (gLoc z) = ((κ_s.equivFieldRange (κ_s.equivFieldRange.symm
            (gRange (κ_s.equivFieldRange z)))) : _) := rfl
      rw [h5, κ_s.equivFieldRange.apply_symm_apply]
      exact h4
    rw [h3, hgLoc_one, AlgEquiv.one_apply]
  · apply Subtype.ext
    apply (sepEquivAlgClosure F).symm.injective
    have h1 : τ_s ((sepEquivAlgClosure F).symm (((ψ_s g) (jL y) :
        ↥(unramifiedOutsideMaximalField F S)) : _)) =
        τ_s (jL_sep (qGal (absToOutsideHom F S (absoluteGaloisGroupMap τ_s g)) y)) := by
      rw [hjL_sep]
      exact congrArg (fun x : ↥(unramifiedOutsideMaximalField F S) ↦
        τ_s ((sepEquivAlgClosure F).symm (x : AlgebraicClosure F)))
        (hqGal_apply (ψ_s g) y).symm
    have h2 : τ_s ((sepEquivAlgClosure F).symm (((ψ_s g) (jL y) :
        ↥(unramifiedOutsideMaximalField F S)) : _)) =
        τ_s ((sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) : _)) := by
      rw [← hjL_sep y, h1, ← hqGal_abs, absoluteGaloisGroupMap_commutes, hτ_s_jL]
      exact hg ⟨κ_s (algebraMap L (u.adicCompletion L) y), ⟨_, rfl⟩⟩
    exact τ_s.injective h2

private theorem subgroupInvMap_congr_explicitMap2 {K G₀ M₀ : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Group G₀] [TopologicalSpace G₀]
    [ContinuousMul G₀] [AddCommGroup M₀] [TopologicalSpace M₀] [IsTopologicalAddGroup M₀]
    [DistribMulAction G₀ M₀] [ContinuousSMul G₀ M₀]
    {U₁ U₂ : Subgroup (AbsoluteGaloisGroup K)} [U₁.FiniteIndex] [U₂.FiniteIndex]
    (heq : U₁ = U₂) (h₁ : IsOpen (U₁ : Set (AbsoluteGaloisGroup K)))
    (h₂ : IsOpen (U₂ : Set (AbsoluteGaloisGroup K)))
    (φ₁ : U₁ →ₜ* G₀) (φ₂ : U₂ →ₜ* G₀) (hφ : ∀ g : U₁, φ₁ g = φ₂ ⟨g.1, heq ▸ g.2⟩)
    (f₁ f₂ : M₀ →+ UnitsCoeff K) (hf : f₁ = f₂) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsmul₁ : ∀ g m, f₁ (φ₁ g • m) = g • f₁ m) (hsmul₂ : ∀ g m, f₂ (φ₂ g • m) = g • f₂ m)
    (x : H2 G₀ M₀) :
    subgroupInvMap K U₁ h₁ (explicitMap2 G₀ M₀ U₁ (UnitsCoeff K) φ₁ f₁ hf₁ hsmul₁ x) =
      subgroupInvMap K U₂ h₂ (explicitMap2 G₀ M₀ U₂ (UnitsCoeff K) φ₂ f₂ hf₂ hsmul₂ x) := by
  subst heq
  subst hf
  obtain rfl : φ₁ = φ₂ := ContinuousMonoidHom.ext hφ
  rfl

private theorem exists_doubleCosetPlaceEquiv {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    {R_v : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (qGal : unramifiedOutsideGaloisGroup F S →* (L ≃ₐ[F] L)) (hqGal_ker : qGal.ker = W)
    (hqGal_surj : Function.Surjective qGal) (v : HeightOneSpectrum (𝓞 F))
    (u₀ : HeightOneSpectrum (𝓞 L)) [u₀.asIdeal.LiesOver v.asIdeal]
    (hR_range : Subgroup.map qGal R_v = MulAction.stabilizer (L ≃ₐ[F] L) u₀.asIdeal) :
    ∃ ePlace : DoubleCoset.Quotient (R_v : Set (unramifiedOutsideGaloisGroup F S)) (W : Set _) ≃
        {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.asIdeal},
      ∀ s : unramifiedOutsideGaloisGroup F S,
        (ePlace (DoubleCoset.mk R_v W s)).1 = smulHeightOne (qGal s)⁻¹ u₀ := by
  let G := unramifiedOutsideGaloisGroup F S
  let toPlace (s : G) : {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.asIdeal} :=
    ⟨smulHeightOne (qGal s)⁻¹ u₀, liesOver_smulHeightOne v (qGal s)⁻¹ u₀⟩
  have htoPlace_eq_iff : ∀ s₁ s₂ : G,
      toPlace s₁ = toPlace s₂ ↔ DoubleCoset.mk R_v W s₁ = DoubleCoset.mk R_v W s₂ := fun s₁ s₂ ↦ by
    rw [Subtype.ext_iff, HeightOneSpectrum.ext_iff, DoubleCoset.eq]
    change (qGal s₁)⁻¹ • u₀.asIdeal = (qGal s₂)⁻¹ • u₀.asIdeal ↔ _
    refine ⟨fun heq ↦ ?_, fun ⟨r, hr_mem, w, hw_mem, hs₂⟩ ↦ ?_⟩
    · have hstab : qGal s₂ * (qGal s₁)⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[F] L) u₀.asIdeal := by
        change (qGal s₂ * (qGal s₁)⁻¹) • u₀.asIdeal = u₀.asIdeal
        rw [mul_smul, heq, smul_inv_smul]
      rw [← hR_range] at hstab
      obtain ⟨r, hr_mem, hr_eq⟩ := hstab
      have hw_ker : (r * s₁)⁻¹ * s₂ ∈ qGal.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, mul_inv_rev, hr_eq]
        group
      rw [hqGal_ker] at hw_ker
      exact ⟨r, hr_mem, (r * s₁)⁻¹ * s₂, hw_ker, by group⟩
    · have hw1 : qGal w = 1 := MonoidHom.mem_ker.mp (hqGal_ker.symm ▸ hw_mem)
      have hr_stab : qGal r ∈ MulAction.stabilizer (L ≃ₐ[F] L) u₀.asIdeal :=
        hR_range ▸ ⟨r, hr_mem, rfl⟩
      rw [hs₂, map_mul, map_mul, hw1, mul_one, mul_inv_rev, mul_smul]
      exact congrArg ((qGal s₁)⁻¹ • ·) (inv_smul_eq_iff.mpr hr_stab.symm).symm
  let descPlace : DoubleCoset.Quotient (R_v : Set G) (W : Set G) →
      {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.asIdeal} :=
    Quotient.lift toPlace fun s₁ s₂ hrel ↦ (htoPlace_eq_iff s₁ s₂).mpr (Quotient.sound hrel)
  have hdesc_inj : Function.Injective descPlace := fun D₁ D₂ hD ↦ by
    induction D₁ using Quotient.inductionOn' with | h s₁ =>
    induction D₂ using Quotient.inductionOn' with | h s₂ =>
    exact (htoPlace_eq_iff s₁ s₂).mp hD
  have hdesc_surj : Function.Surjective descPlace := fun ⟨u, hu⟩ ↦ by
    have h_inst16 : u.asIdeal.LiesOver v.asIdeal := hu
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal u₀.asIdeal u.asIdeal
      (L ≃ₐ[F] L)
    obtain ⟨s, hs⟩ := hqGal_surj σ⁻¹
    refine ⟨DoubleCoset.mk R_v W s, Subtype.ext (HeightOneSpectrum.ext ?_)⟩
    change (qGal s)⁻¹ • u₀.asIdeal = u.asIdeal
    rw [hs, inv_inv, hσ]
  exact ⟨Equiv.ofBijective descPlace ⟨hdesc_inj, hdesc_surj⟩, fun _ ↦ rfl⟩

private theorem exists_local_baseChange_embedding {F L K E_loc : Type}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [Field K] [Field E_loc] [Algebra F K] [Algebra L E_loc] [Algebra K E_loc]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T : Set (HeightOneSpectrum (𝓞 L))}
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S))
    (heClos_alg : ∀ y : L, eClos (algebraMap L (↥(unramifiedOutsideMaximalField L T)) y) = jL y)
    (τ_s : SeparableClosure F →ₐ[F] SeparableClosure K) (κ_s : E_loc →ₐ[K] SeparableClosure K)
    (hτ_s_jL : ∀ y : L,
      τ_s ((sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F)) =
        κ_s (algebraMap L E_loc y)) :
    ∃ θ : SeparableClosure L →ₐ[L] SeparableClosure E_loc,
      ∀ z : ↥(unramifiedOutsideMaximalField L T), separableClosureRingEquiv K E_loc κ_s
          (θ ((sepEquivAlgClosure L).symm ((z : ↥(unramifiedOutsideMaximalField L T)) :
              AlgebraicClosure L))) =
          τ_s ((sepEquivAlgClosure F).symm
            ((eClos z : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) := by
  let eSep := separableClosureRingEquiv K E_loc κ_s
  let ι_L : ↥(unramifiedOutsideMaximalField L T) →ₐ[L] SeparableClosure E_loc :=
    { toRingHom := eSep.symm.toRingHom.comp (τ_s.toRingHom.comp
        ((sepEquivAlgClosure F).symm.toRingHom.comp
          ((unramifiedOutsideMaximalField F S).val.toRingHom.comp eClos.toRingHom)))
      commutes' := fun y ↦ eSep.injective <| by
        change eSep (eSep.symm (τ_s ((sepEquivAlgClosure F).symm
          (((eClos (algebraMap L (↥(unramifiedOutsideMaximalField L T)) y)) :
              ↥(unramifiedOutsideMaximalField F S)) : _)))) =
          eSep (algebraMap L (SeparableClosure E_loc) y)
        rw [eSep.apply_symm_apply, heClos_alg y, hτ_s_jL y,
          IsScalarTower.algebraMap_apply L E_loc (SeparableClosure E_loc)]
        exact (separableClosureRingEquiv_algebraMap K E_loc κ_s (algebraMap L E_loc y)).symm }
  let jClos_sep : ↥(unramifiedOutsideMaximalField L T) →ₐ[L] SeparableClosure L :=
    { toRingHom := (sepEquivAlgClosure L).symm.toRingHom.comp
        (unramifiedOutsideMaximalField L T).val.toRingHom
      commutes' := fun _ ↦ Subtype.ext rfl }
  obtain ⟨θ, hθ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := L) jClos_sep.fieldRange
    (E := SeparableClosure L) (M := SeparableClosure E_loc)
    (ι_L.comp (jClos_sep.equivFieldRange.symm : jClos_sep.fieldRange →ₐ[L]
        ↥(unramifiedOutsideMaximalField L T)))
  refine ⟨θ, fun z ↦ ?_⟩
  have h1 : θ (jClos_sep z) = ι_L z :=
    (congrArg (fun φ : jClos_sep.fieldRange →ₐ[L] _ ↦ φ (jClos_sep.equivFieldRange z)) hθ).trans
      (congrArg ι_L (jClos_sep.equivFieldRange.symm_apply_apply z))
  change eSep (θ (jClos_sep z)) = _
  rw [h1]
  exact eSep.apply_symm_apply _

private theorem local_baseChange_group_eq {F L K E_loc : Type}
    [Field F] [NumberField F] [Field L] [NumberField L]
    [Field K] [Field E_loc] [Algebra F K] [Algebra L E_loc] [Algebra K E_loc]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T : Set (HeightOneSpectrum (𝓞 L))}
    {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S))
    (eGrp : unramifiedOutsideGaloisGroup L T ≃ₜ* W)
    (heGrp_comm : ∀ (g : unramifiedOutsideGaloisGroup L T) (z :
        ↥(unramifiedOutsideMaximalField L T)),
      (eGrp g).1 (eClos z) = eClos (g z))
    (τ_s : SeparableClosure F →ₐ[F] SeparableClosure K)
    (ψ_s : AbsoluteGaloisGroup K →ₜ* unramifiedOutsideGaloisGroup F S)
    (hψ_s_def : ψ_s = (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_s))
    (κ_s : E_loc →ₐ[K] SeparableClosure K)
    (hU_eq : W.comap (ψ_s : AbsoluteGaloisGroup K →* _) = κ_s.fieldRange.fixingSubgroup)
    (θ : SeparableClosure L →ₐ[L] SeparableClosure E_loc)
    (hθ_clos : ∀ z : ↥(unramifiedOutsideMaximalField L T), separableClosureRingEquiv K E_loc κ_s
        (θ ((sepEquivAlgClosure L).symm ((z : ↥(unramifiedOutsideMaximalField L T)) :
            AlgebraicClosure L))) =
        τ_s ((sepEquivAlgClosure F).symm ((eClos z : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F)))
    (g : W.comap (ψ_s : AbsoluteGaloisGroup K →* _)) :
    eGrp.symm (ψ_s.subgroupComap W g) = ((absToOutsideHom L T).comp (absoluteGaloisGroupMap θ))
        (((absoluteGaloisGroupEquivFixingSubgroup K E_loc κ_s).symm :
          κ_s.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E_loc) ⟨g.1, hU_eq ▸ g.2⟩) := by
  apply eGrp.injective
  rw [eGrp.apply_symm_apply]
  refine Subtype.ext (AlgEquiv.ext fun w_z ↦ ?_)
  obtain ⟨z, rfl⟩ := eClos.surjective w_z
  rw [heGrp_comm, ContinuousMonoidHom.subgroupComap_apply_coe, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]
  apply Subtype.ext
  apply (sepEquivAlgClosure F).symm.injective
  apply τ_s.injective
  have hlhs : τ_s ((sepEquivAlgClosure F).symm
      ((((ψ_s g.1) (eClos z)) : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) =
      g.1 (τ_s ((sepEquivAlgClosure F).symm ((eClos z : ↥(unramifiedOutsideMaximalField F S)) :
          _))) := by
    let σ_loc : Field.absoluteGaloisGroup F :=
      (absoluteGaloisGroupRestrictEquiv F).symm (absoluteGaloisGroupMap τ_s g.1)
    have h1 : (((ψ_s g.1) (eClos z) : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) =
        (galAut σ_loc) ((eClos z : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      have hψ_app : ψ_s g.1 = ((absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_s)) g.1 :=
        congrArg (fun f : AbsoluteGaloisGroup K →ₜ* _ ↦ f g.1) hψ_s_def
      rw [hψ_app, ContinuousMonoidHom.coe_comp, Function.comp_apply, absToOutsideHom_apply,
        unramifiedOutsideMk_apply]
      exact (galAut σ_loc).restrictNormal_commutes (unramifiedOutsideMaximalField F S) (eClos z)
    have h2 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F
      (absoluteGaloisGroupMap τ_s g.1)
      ((sepEquivAlgClosure F).symm ((eClos z : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F))
    exact (congrArg (fun x : AlgebraicClosure F ↦ τ_s ((sepEquivAlgClosure F).symm x)) h1).trans
      ((congrArg τ_s (Subtype.ext h2)).trans (absoluteGaloisGroupMap_commutes τ_s g.1 _))
  let g_u := ((absoluteGaloisGroupEquivFixingSubgroup K E_loc κ_s).symm :
    κ_s.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E_loc) ⟨g.1, hU_eq ▸ g.2⟩
  have hrhs : τ_s ((sepEquivAlgClosure F).symm
      (((eClos (((absToOutsideHom L T) (absoluteGaloisGroupMap θ g_u)) z)) :
        ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) =
      g.1 (τ_s ((sepEquivAlgClosure F).symm ((eClos z : ↥(unramifiedOutsideMaximalField F S)) :
          _))) := by
    rw [← hθ_clos, ← hθ_clos z]
    have hactL : (sepEquivAlgClosure L).symm
        ((((absToOutsideHom L T) (absoluteGaloisGroupMap θ g_u)) z :
            ↥(unramifiedOutsideMaximalField L T)) : _) =
        (absoluteGaloisGroupMap θ g_u)
          ((sepEquivAlgClosure L).symm ((z : ↥(unramifiedOutsideMaximalField L T)) :
              AlgebraicClosure L)) := by
      apply Subtype.ext
      let σL : Field.absoluteGaloisGroup L :=
        (absoluteGaloisGroupRestrictEquiv L).symm (absoluteGaloisGroupMap θ g_u)
      have h1L : ((((absToOutsideHom L T) (absoluteGaloisGroupMap θ g_u)) z) :
          AlgebraicClosure L) = (galAut σL) (z : AlgebraicClosure L) := by
        rw [absToOutsideHom_apply, unramifiedOutsideMk_apply]
        exact (galAut σL).restrictNormal_commutes (unramifiedOutsideMaximalField L T) z
      exact h1L.trans
        (absoluteGaloisGroupRestrictEquiv_symm_apply_coe L (absoluteGaloisGroupMap θ g_u)
          ((sepEquivAlgClosure L).symm (z : AlgebraicClosure L)))
    rw [hactL, absoluteGaloisGroupMap_commutes]
    change separableClosureRingEquiv K E_loc κ_s
      (((absoluteGaloisGroupEquivFixingSubgroup K E_loc κ_s).symm ⟨g.1, hU_eq ▸ g.2⟩) _) = _
    rw [absoluteGaloisGroupEquivFixingSubgroup_symm_apply, RingEquiv.apply_symm_apply]
  exact hlhs.trans hrhs.symm

private theorem local_baseChange_coeff_eq {F L K E_loc : Type}
    [Field F] [NumberField F] [Field L] [NumberField L]
    [Field K] [Field E_loc] [Algebra F K] [Algebra L E_loc] [Algebra K E_loc]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T : Set (HeightOneSpectrum (𝓞 L))}
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S))
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure K)
    (s : unramifiedOutsideGaloisGroup F S) (s_abs : AbsoluteGaloisGroup F)
    (hs_abs : absToOutsideHom F S s_abs = s) (τ_s : SeparableClosure F →ₐ[F] SeparableClosure K)
    (hτ_s_def : ∀ z : SeparableClosure F, τ_s z = τ_std (s_abs z))
    (κ_s : E_loc →ₐ[K] SeparableClosure K) {m : ℕ} (hm : 0 < m)
    (θ : SeparableClosure L →ₐ[L] SeparableClosure E_loc)
    (hθ_clos : ∀ z : ↥(unramifiedOutsideMaximalField L T), separableClosureRingEquiv K E_loc κ_s
        (θ ((sepEquivAlgClosure L).symm ((z : ↥(unramifiedOutsideMaximalField L T)) :
            AlgebraicClosure L))) =
        τ_s ((sepEquivAlgClosure F).symm ((eClos z : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F))) :
    ((((unitsCoeffBaseChange τ_std).comp ((sClosureUnitsCoeffHom F S).comp
      ((sClosureUnitsInclHom F S).toAddMonoidHom.comp
        (sClosureRootsInclHom F S hm).toAddMonoidHom))).comp
      (DistribSMul.toAddMonoidHom (SClosureRootsAdd F S m) s)).comp
      (sClosureRootsMapOfEquiv eClos m)) =
      (unitsCoeffMapSymm K E_loc κ_s).comp
        ((unitsCoeffBaseChange θ).comp ((sClosureUnitsCoeffHom L T).comp
          ((sClosureUnitsInclHom L T).toAddMonoidHom.comp
            (sClosureRootsInclHom L T hm).toAddMonoidHom))) := by
  let nToUnits : SClosureRootsAdd F S m →+ UnitsCoeff K :=
    (unitsCoeffBaseChange τ_std).comp ((sClosureUnitsCoeffHom F S).comp
      ((sClosureUnitsInclHom F S).toAddMonoidHom.comp
        (sClosureRootsInclHom F S hm).toAddMonoidHom))
  let eRoots := sClosureRootsMapOfEquiv eClos m
  refine AddMonoidHom.ext fun ζ ↦ Additive.toMul.injective (Units.ext ?_)
  have hrhs_val : ((((unitsCoeffMapSymm K E_loc κ_s)
      ((unitsCoeffBaseChange θ) ((sClosureUnitsCoeffHom L T)
        ((sClosureUnitsInclHom L T) ((sClosureRootsInclHom L T hm) ζ))))).toMul :
          (SeparableClosure K)ˣ) : SeparableClosure K) =
      separableClosureRingEquiv K E_loc κ_s
        (θ ((sepEquivAlgClosure L).symm
          (((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
              ↥(unramifiedOutsideMaximalField L T)) : AlgebraicClosure L))) := by
    simp only [toMul_unitsCoeffMapSymm, toMul_unitsCoeffBaseChange, Units.coe_map,
      MonoidHom.coe_ofClass, toMul_sClosureUnitsCoeffHom_coe,
      toMul_sClosureUnitsInclHom, toMul_sClosureRootsInclHom]
    rfl
  have hlhs_val : ((((nToUnits (s • eRoots ζ)).toMul :
      (SeparableClosure K)ˣ) : SeparableClosure K)) =
      τ_s ((sepEquivAlgClosure F).symm
        ((eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
            ↥(unramifiedOutsideMaximalField L T)) :
          ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) := by
    have hs_act : s_abs
        ((sepEquivAlgClosure F).symm
          ((eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
              ↥(unramifiedOutsideMaximalField L T)) :
            ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) =
        (sepEquivAlgClosure F).symm
          (((s (eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
              ↥(unramifiedOutsideMaximalField L T)))) :
            ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      apply Subtype.ext
      let σF : Field.absoluteGaloisGroup F := (absoluteGaloisGroupRestrictEquiv F).symm s_abs
      have h1s : ((s (eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
          ↥(unramifiedOutsideMaximalField L T)))) :
          AlgebraicClosure F) =
          (galAut σF) ((eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) : _) :
              ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) := by
        rw [← hs_abs, absToOutsideHom_apply, unramifiedOutsideMk_apply]
        exact (galAut σF).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
      exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe F s_abs _).symm.trans h1s.symm
    have hn_val : ((((nToUnits (s • eRoots ζ)).toMul :
        (SeparableClosure K)ˣ) : SeparableClosure K)) =
        τ_std ((sepEquivAlgClosure F).symm
          (((s (eClos ((ζ.toMul : (↥(unramifiedOutsideMaximalField L T))ˣ) :
              ↥(unramifiedOutsideMaximalField L T)))) :
            ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) := by
      change ((((unitsCoeffBaseChange τ_std (sClosureUnitsCoeffHom F S
          (sClosureUnitsInclHom F S (sClosureRootsInclHom F S hm (s • eRoots ζ))))).toMul :
          (SeparableClosure K)ˣ) : SeparableClosure K)) = _
      rw [toMul_unitsCoeffBaseChange, Units.coe_map, MonoidHom.coe_ofClass,
        toMul_sClosureUnitsCoeffHom_coe, toMul_sClosureUnitsInclHom, toMul_sClosureRootsInclHom]
      exact congrArg (fun u : (↥(unramifiedOutsideMaximalField F S))ˣ ↦ τ_std ((sepEquivAlgClosure
          F).symm (u : _)))
        (SClosureRootsAdd.coe_toMul_smul s (eRoots ζ))
    rw [hn_val, ← hs_act, ← hτ_s_def]
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
  exact hlhs_val.trans ((hθ_clos _).symm.trans hrhs_val.symm)

private theorem mackey_term_inv_eq_localInv_abstract {F L K E_loc : Type}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field E_loc] [ValuativeRel E_loc] [TopologicalSpace E_loc] [IsNonarchimedeanLocalField E_loc]
    [Algebra F K] [Algebra L E_loc] [Algebra K E_loc] [ValuativeExtension K E_loc]
    [FiniteDimensional K E_loc] [IsGalois K E_loc]
    {S : Set (HeightOneSpectrum (𝓞 F))} {T : Set (HeightOneSpectrum (𝓞 L))}
    {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    [W.FiniteIndex] (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (eClos : ↥(unramifiedOutsideMaximalField L T) ≃+* ↥(unramifiedOutsideMaximalField F S))
    (eGrp : unramifiedOutsideGaloisGroup L T ≃ₜ* W)
    (heClos_alg : ∀ y : L, eClos (algebraMap L (↥(unramifiedOutsideMaximalField L T)) y) = jL y)
    (heGrp_comm : ∀ (g : unramifiedOutsideGaloisGroup L T) (z :
        ↥(unramifiedOutsideMaximalField L T)),
      (eGrp g).1 (eClos z) = eClos (g z))
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure K)
    (s : unramifiedOutsideGaloisGroup F S) (s_abs : AbsoluteGaloisGroup F)
    (hs_abs : absToOutsideHom F S s_abs = s) (τ_s : SeparableClosure F →ₐ[F] SeparableClosure K)
    (hτ_s_def : ∀ z : SeparableClosure F, τ_s z = τ_std (s_abs z))
    (ψ_s : AbsoluteGaloisGroup K →ₜ* unramifiedOutsideGaloisGroup F S)
    (hψ_s_def : ψ_s = (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_s))
    (hψ_s_conj : ∀ h : AbsoluteGaloisGroup K,
      ψ_s h = s⁻¹ * ((absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_std)) h * s)
    (κ_s : E_loc →ₐ[K] SeparableClosure K) (hτ_s_jL : ∀ y : L,
      τ_s ((sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F)) =
        κ_s (algebraMap L E_loc y))
    (hU_eq : W.comap (ψ_s : AbsoluteGaloisGroup K →* _) = κ_s.fieldRange.fixingSubgroup)
    {m : ℕ} (hm : 0 < m) (ξ_L : H2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T m)) :
    invMap K (unitsRepH2Equiv K
      (explicitMap2 (localOutsideRange S τ_std) (SClosureRootsAdd F S m)
        (AbsoluteGaloisGroup K) (UnitsCoeff K) (localOutsideRangeRestrict S τ_std)
        (localRootsToUnitsHom S hm τ_std) continuous_of_discreteTopology
        (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std)
        (explicitMackeyTerm2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m) W
          (localOutsideRange S τ_std) hW_open s
          (sClosureRootsPullbackH2 eClos eGrp heGrp_comm m ξ_L)))) =
      invMap E_loc (brBaseChange L E_loc (sRamifiedMuToBr L T hm ξ_L)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let ψ_v : AbsoluteGaloisGroup K →ₜ* G := localOutsideHom S τ_std
  let ξ : H2 W (SClosureRootsAdd F S m) := sClosureRootsPullbackH2 eClos eGrp heGrp_comm m ξ_L
  let nToUnits : SClosureRootsAdd F S m →+ UnitsCoeff K := localRootsToUnitsHom S hm τ_std
  have h_inst17 : Normal K κ_s.fieldRange := Normal.of_algEquiv κ_s.equivFieldRange
  obtain ⟨θ, hθ_clos⟩ := exists_local_baseChange_embedding jL eClos heClos_alg τ_s κ_s hτ_s_jL
  have hgrp_eq := local_baseChange_group_eq eClos eGrp heGrp_comm τ_s ψ_s hψ_s_def κ_s hU_eq
    θ hθ_clos
  have hcoeff_eq := local_baseChange_coeff_eq eClos τ_std s s_abs hs_abs τ_s hτ_s_def κ_s hm
    θ hθ_clos
  have hstep1 := congrArg (fun x ↦ invMap K (unitsRepH2Equiv K x))
    (explicitMap2_explicitMackeyTerm2_pullback hW_open ψ_v nToUnits continuous_of_discreteTopology
      (unitsCoeffBaseChange_sClosureRoots_smul S hm τ_std)
      (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std) s ψ_s hψ_s_conj ξ)
  refine hstep1.trans ((subgroupInvMap_apply K (W.comap (ψ_s : AbsoluteGaloisGroup K →* G))
    (hW_open.preimage ψ_s.continuous) _).symm.trans ?_)
  have hrhs1 := (subgroupInvMap_explicitMap2 K E_loc κ_s
    (brBaseChange L E_loc (sRamifiedMuToBr L T hm ξ_L))).symm
  refine Eq.trans ?_ hrhs1.symm
  have hlhs_comp := DFunLike.congr_fun (explicitMap2_comp (unramifiedOutsideGaloisGroup L T)
    (SClosureRootsAdd L T m) W (SClosureRootsAdd F S m)
    (ContinuousMonoidHom.toContinuousMonoidHom eGrp.symm) (sClosureRootsMapOfEquiv eClos m)
    continuous_of_discreteTopology (fun w ζ ↦ sClosureRootsMapOfEquiv_smul eClos eGrp heGrp_comm
      m w ζ) (W.comap (ψ_s : AbsoluteGaloisGroup K →* G)) (UnitsCoeff K) (ψ_s.subgroupComap W)
    (nToUnits.comp (DistribSMul.toAddMonoidHom (SClosureRootsAdd F S m) s))
    ((continuous_of_discreteTopology (f := nToUnits)).comp
      ((continuous_const_smul s).congr fun x ↦
        (DistribSMul.toAddMonoidHom_apply (SClosureRootsAdd F S m) s x).symm))
    (comp_toAddMonoidHom_subgroupComap_smul ψ_v nToUnits
      (unitsCoeffBaseChange_sClosureRoots_smul S hm τ_std) W s ψ_s hψ_s_conj)).symm ξ_L
  let nToUnitsL : SClosureRootsAdd L T m →+ UnitsCoeff E_loc :=
    (unitsCoeffBaseChange θ).comp ((sClosureUnitsCoeffHom L T).comp
      ((sClosureUnitsInclHom L T).toAddMonoidHom.comp
        (sClosureRootsInclHom L T hm).toAddMonoidHom))
  have hU_open : IsOpen (κ_s.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup K)) :=
    hU_eq ▸ (hW_open.preimage ψ_s.continuous)
  have hrhs_bc := congrArg (subgroupInvMap K κ_s.fieldRange.fixingSubgroup hU_open ∘
      explicitMap2 (AbsoluteGaloisGroup E_loc) (UnitsCoeff E_loc) _ (UnitsCoeff K)
        ((absoluteGaloisGroupEquivFixingSubgroup K E_loc κ_s).symm :
          κ_s.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E_loc)
        (unitsCoeffMapSymm K E_loc κ_s) continuous_of_discreteTopology
        (unitsCoeffMapSymm_smul K E_loc κ_s))
    (sRamifiedMuToBr_baseChange_abstract T hm θ ξ_L)
  have hrhs_comp := DFunLike.congr_fun (explicitMap2_comp (unramifiedOutsideGaloisGroup L T)
    (SClosureRootsAdd L T m) (AbsoluteGaloisGroup E_loc) (UnitsCoeff E_loc)
    ((absToOutsideHom L T).comp (absoluteGaloisGroupMap θ)) nToUnitsL
    continuous_of_discreteTopology (unitsCoeffBaseChange_sClosureRoots_smul T hm θ)
    κ_s.fieldRange.fixingSubgroup (UnitsCoeff K)
    ((absoluteGaloisGroupEquivFixingSubgroup K E_loc κ_s).symm :
      κ_s.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E_loc)
    (unitsCoeffMapSymm K E_loc κ_s) continuous_of_discreteTopology
    (unitsCoeffMapSymm_smul K E_loc κ_s)).symm ξ_L
  refine (congrArg (subgroupInvMap K (W.comap (ψ_s : AbsoluteGaloisGroup K →* G))
      (hW_open.preimage ψ_s.continuous)) hlhs_comp).trans
    (Eq.trans ?_ ((congrArg (subgroupInvMap K κ_s.fieldRange.fixingSubgroup hU_open)
      hrhs_comp).symm.trans hrhs_bc.symm))
  exact subgroupInvMap_congr_explicitMap2 hU_eq (hW_open.preimage ψ_s.continuous) hU_open _ _
    (fun g ↦ hgrp_eq g) _ _ hcoeff_eq _ _ _ _ ξ_L

private theorem mackey_term_inv_eq_finiteInvAt_of_smul {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    [W.FiniteIndex] (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (qGal : unramifiedOutsideGaloisGroup F S →* (L ≃ₐ[F] L))
    (hqGal_apply : ∀ (g : unramifiedOutsideGaloisGroup F S) (y : L), jL (qGal g y) = g (jL y))
    (jL_sep : L →ₐ[F] SeparableClosure F) (hjL_sep : ∀ y : L, jL_sep y =
      (sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F))
    (hqGal_abs : ∀ (γ : AbsoluteGaloisGroup F) (y : L),
      γ (jL_sep y) = jL_sep (qGal (absToOutsideHom F S γ) y))
    (eClos : ↥(unramifiedOutsideMaximalField L (primesAbovePullback (E := L) S)) ≃+*
        ↥(unramifiedOutsideMaximalField F S))
    (eGrp : unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S) ≃ₜ* W)
    (heClos_alg : ∀ y : L,
      eClos (algebraMap L (↥(unramifiedOutsideMaximalField L (primesAbovePullback (E := L) S))) y) =
          jL y)
    (heGrp_comm : ∀ (g : unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
      (z : ↥(unramifiedOutsideMaximalField L (primesAbovePullback (E := L) S))),
      (eGrp g).1 (eClos z) = eClos (g z))
    (v : HeightOneSpectrum (𝓞 F))
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (u₀ u : HeightOneSpectrum (𝓞 L))
    (hu₀ : u₀.asIdeal.LiesOver v.asIdeal) (hu : u.asIdeal.LiesOver v.asIdeal)
    (κ_u₀ : u₀.adicCompletion L →ₐ[v.adicCompletion F]
      SeparableClosure (v.adicCompletion F))
    (hτ_std_jL : ∀ y : L, τ_std (jL_sep y) = κ_u₀ (algebraMap L (u₀.adicCompletion L) y))
    (s : unramifiedOutsideGaloisGroup F S) (hu_eq : u₀.asIdeal = qGal s • u.asIdeal)
    {m : ℕ} (hm : 0 < m)
    (ξ_L : H2 (unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
      (SClosureRootsAdd L (primesAbovePullback (E := L) S) m)) :
    invMap (v.adicCompletion F) (unitsRepH2Equiv (v.adicCompletion F)
      (explicitMap2 (localOutsideRange S τ_std) (SClosureRootsAdd F S m)
        (AbsoluteGaloisGroup (v.adicCompletion F)) (UnitsCoeff (v.adicCompletion F))
        (localOutsideRangeRestrict S τ_std) (localRootsToUnitsHom S hm τ_std)
        continuous_of_discreteTopology
        (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std)
        (explicitMackeyTerm2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m) W
          (localOutsideRange S τ_std) hW_open s
          (sClosureRootsPullbackH2 eClos eGrp heGrp_comm m ξ_L)))) =
      finiteInvAt L u (sRamifiedMuToBr L (primesAbovePullback (E := L) S) hm ξ_L) := by
  let G := unramifiedOutsideGaloisGroup F S
  let ψ_v : AbsoluteGaloisGroup (v.adicCompletion F) →ₜ* G := localOutsideHom S τ_std
  have h_inst18 : u₀.asIdeal.LiesOver v.asIdeal := hu₀
  have h_inst19 : u.asIdeal.LiesOver v.asIdeal := hu
  obtain ⟨s_abs, hs_abs⟩ := surjective_absToOutsideHom F S s
  let τ_s : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F) :=
    τ_std.comp (s_abs : SeparableClosure F →ₐ[F] SeparableClosure F)
  let ψ_s : AbsoluteGaloisGroup (v.adicCompletion F) →ₜ* G :=
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_s)
  have hψ_s_conj : ∀ h : AbsoluteGaloisGroup (v.adicCompletion F), ψ_s h = s⁻¹ * ψ_v h * s :=
    fun h ↦ by
      change absToOutsideHom F S (absoluteGaloisGroupMap τ_s h) =
        s⁻¹ * absToOutsideHom F S (absoluteGaloisGroupMap τ_std h) * s
      rw [absoluteGaloisGroupMap_comp τ_std s_abs h, map_mul, map_mul, map_inv, hs_abs]
  let κ_s : u.adicCompletion L →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F) :=
    κ_u₀.comp (HeightOneSpectrum.completionCongr v (qGal s) hu_eq).toAlgHom
  have hτ_s_jL : ∀ y : L, τ_s (jL_sep y) = κ_s (algebraMap L (u.adicCompletion L) y) := fun y ↦ by
    change τ_std (s_abs (jL_sep y)) = _
    rw [hqGal_abs s_abs y, hs_abs]
    exact (hτ_std_jL (qGal s y)).trans
      (congrArg κ_u₀ (HeightOneSpectrum.completionCongr_algebraMap (qGal s) hu_eq y)).symm
  have hτ_s_jL' : ∀ y : L,
      τ_s ((sepEquivAlgClosure F).symm ((jL y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F)) =
        κ_s (algebraMap L (u.adicCompletion L) y) := fun y ↦ by
    rw [← hjL_sep y]
    exact hτ_s_jL y
  have hU_eq : W.comap (ψ_s : AbsoluteGaloisGroup (v.adicCompletion F) →* G) =
      κ_s.fieldRange.fixingSubgroup :=
    comap_fixingSubgroup_eq_of_completion jL hL_fix qGal hqGal_apply jL_sep hjL_sep
      hqGal_abs v u τ_s κ_s hτ_s_jL
  have h_inst20 : IsGalois (v.adicCompletion F) (u.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v u
  rw [finiteInvAt_apply]
  exact mackey_term_inv_eq_localInv_abstract hW_open jL eClos eGrp heClos_alg heGrp_comm τ_std s
    s_abs hs_abs τ_s (fun _ ↦ rfl) ψ_s rfl hψ_s_conj κ_s hτ_s_jL' hU_eq hm ξ_L

/-- Double-coset bijection with primes of $\mathcal{O}_L$ above $v$ and local Brauer invariant
compatibility for Mackey summands. -/
theorem local_place_doubleCoset_data {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} {W : Subgroup (unramifiedOutsideGaloisGroup F S)}
    [W.FiniteIndex] (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (eClos : ↥(unramifiedOutsideMaximalField L (primesAbovePullback (E := L) S)) ≃+*
        ↥(unramifiedOutsideMaximalField F S))
    (eGrp : unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S) ≃ₜ* W)
    (heClos_alg : ∀ y : L,
      eClos (algebraMap L (↥(unramifiedOutsideMaximalField L (primesAbovePullback (E := L) S))) y) =
          jL y)
    (heGrp_comm : ∀ (g : unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
      (z : ↥(unramifiedOutsideMaximalField L (primesAbovePullback (E := L) S))),
      (eGrp g).1 (eClos z) = eClos (g z))
    (v : HeightOneSpectrum (𝓞 F))
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    ∃ (ePlace : DoubleCoset.Quotient
        (localOutsideRange S τ_std : Set (unramifiedOutsideGaloisGroup F S))
        (W : Set (unramifiedOutsideGaloisGroup F S)) ≃
        {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.asIdeal}),
      (∀ (s : unramifiedOutsideGaloisGroup F S)
        (D : DoubleCoset.Quotient
          (localOutsideRange S τ_std : Set (unramifiedOutsideGaloisGroup F S))
          (W : Set (unramifiedOutsideGaloisGroup F S))),
        DoubleCoset.mk (localOutsideRange S τ_std) W s = D →
        ∀ (m : ℕ) (hm : 0 < m)
          (ξ_L : H2 (unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
            (SClosureRootsAdd L (primesAbovePullback (E := L) S) m)),
          invMap (v.adicCompletion F) (unitsRepH2Equiv (v.adicCompletion F)
            (explicitMap2 (localOutsideRange S τ_std) (SClosureRootsAdd F S m)
              (AbsoluteGaloisGroup (v.adicCompletion F)) (UnitsCoeff (v.adicCompletion F))
              (localOutsideRangeRestrict S τ_std) (localRootsToUnitsHom S hm τ_std)
              continuous_of_discreteTopology
              (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std)
              (explicitMackeyTerm2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m) W
                (localOutsideRange S τ_std) hW_open s
                (sClosureRootsPullbackH2 eClos eGrp heGrp_comm m ξ_L)))) =
            finiteInvAt L (ePlace D).1
              (sRamifiedMuToBr L (primesAbovePullback (E := L) S) hm ξ_L)) := by
  obtain ⟨qGal, hqGal_apply, hqGal_ker, hqGal_surj⟩ := openSubfield_galois_quotient jL hL_fix
  obtain ⟨⟨u₀, hu₀_lies⟩, κ_u₀, hτ_std_jL, hR_range⟩ :=
    exists_std_completion_place jL qGal hqGal_apply v τ_std
  have h_inst21 : u₀.asIdeal.LiesOver v.asIdeal := hu₀_lies
  obtain ⟨ePlace, hePlace_mk⟩ :=
    exists_doubleCosetPlaceEquiv qGal hqGal_ker hqGal_surj v u₀ hR_range
  let jL_sep : L →ₐ[F] SeparableClosure F :=
    { toRingHom := (sepEquivAlgClosure F).symm.toRingHom.comp
        ((unramifiedOutsideMaximalField F S).val.toRingHom.comp jL.toRingHom)
      commutes' := fun c ↦ Subtype.ext <| by
        change ((jL (algebraMap F L c) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) =
          algebraMap F (AlgebraicClosure F) c
        rw [jL.commutes c]
        rfl }
  have hqGal_abs : ∀ (γ : AbsoluteGaloisGroup F) (y : L),
      γ (jL_sep y) = jL_sep (qGal (absToOutsideHom F S γ) y) := fun γ y ↦ by
    apply Subtype.ext
    let σF : Field.absoluteGaloisGroup F := (absoluteGaloisGroupRestrictEquiv F).symm γ
    have hact : ((absToOutsideHom F S γ) (jL y) : AlgebraicClosure F) =
        (galAut σF) ((jL y : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
      change ((unramifiedOutsideMk F S σF) (jL y) : AlgebraicClosure F) = _
      rw [unramifiedOutsideMk_apply]
      exact (galAut σF).restrictNormal_commutes (unramifiedOutsideMaximalField F S) (jL y)
    exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe F γ (jL_sep y)).symm.trans
      (hact.symm.trans (congrArg Subtype.val (hqGal_apply (absToOutsideHom F S γ) y).symm))
  refine ⟨ePlace, fun s D hsD m hm ξ_L ↦ ?_⟩
  have h_inst22 : (ePlace D).1.asIdeal.LiesOver v.asIdeal := (ePlace D).2
  have hu_eq : u₀.asIdeal = qGal s • (ePlace D).1.asIdeal := by
    rw [← hsD]
    dsimp only [localOutsideRange, localOutsideHom]
    rw [hePlace_mk s]
    change u₀.asIdeal = qGal s • ((qGal s)⁻¹ • u₀.asIdeal)
    rw [smul_inv_smul]
  exact mackey_term_inv_eq_finiteInvAt_of_smul hW_open jL hL_fix qGal hqGal_apply jL_sep
    (fun _ ↦ rfl) hqGal_abs eClos eGrp heClos_alg heGrp_comm v τ_std u₀ (ePlace D).1 hu₀_lies
    (ePlace D).2 κ_u₀ hτ_std_jL s hu_eq hm ξ_L
end DoubleCosetPlaces
end PaperLib.NumberTheory.Iwasawa
end
