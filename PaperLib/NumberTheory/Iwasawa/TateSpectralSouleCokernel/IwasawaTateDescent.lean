module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.NumberTheory.Padics.RingHoms
public import PaperLib.NumberTheory.Iwasawa.RelativeNorm

import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Iwasawa Cohomology, Tate Twists, and Tate Descent
Foundational algebra and homological descent over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$:
augmentation resolution and $\mathrm{cd}_p(\Gamma) = 1$, exactness of $\Delta$-isotypic components
for $|\Delta| \in \mathbb{Z}_p^\times$, canonical Tate-twist automorphisms $\tau_u$ and twisted
modules $M(m)$, Tate's Hochschild–Serre descent exact sequences via the mapping cone of $X$,
Nakayama torsion criteria, and explicit nontrivial witnesses. All results use standard Lean axioms.
-/

public section

namespace PaperLib.Iwasawa.TateDescent
noncomputable section
open scoped PowerSeries Pointwise
open PowerSeries

/-! ### 1. Canonical Iwasawa Algebra Resolution and $\mathrm{cd}_p(\Gamma) = 1$ -/

section AugmentationResolution
variable (p : ℕ) [Fact p.Prime]
/-- Multiplication by $X$ as a $\Lambda$-linear endomorphism of $\Lambda$. -/
def mulXLinearMap : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ :=
  LinearMap.lsmul ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (X : ℤ_[p]⟦X⟧)

/-- Evaluation formula for `mulXLinearMap`. -/
@[simp] theorem mulXLinearMap_apply (F : ℤ_[p]⟦X⟧) : mulXLinearMap p F = X * F := by
  rw [mulXLinearMap]; rfl

/-- Multiplication by $X$ on $\Lambda$ is injective. -/
theorem mulXLinearMap_injective : Function.Injective (mulXLinearMap p) :=
  fun _ _ h ↦ mul_left_cancel₀ X_ne_zero (by simpa using h)

/-- Constant-coefficient augmentation $\Lambda \to \mathbb{Z}_p$ as a $\mathbb{Z}_p$-linear map. -/
def constantCoeffLinearMap : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p] :=
  { toFun := fun F ↦ F.constantCoeff, map_add' := fun _ _ ↦ map_add _ _ _,
    map_smul' := fun _ _ ↦ by simp }

/-- Evaluation formula for `constantCoeffLinearMap`. -/
@[simp] theorem constantCoeffLinearMap_apply (F : ℤ_[p]⟦X⟧) :
    constantCoeffLinearMap p F = F.constantCoeff := by rw [constantCoeffLinearMap]; rfl

/-- The augmentation map $\Lambda \to \mathbb{Z}_p$ is surjective. -/
theorem constantCoeffLinearMap_surjective : Function.Surjective (constantCoeffLinearMap p) :=
  fun r ↦ ⟨C r, by simp⟩

/-- Exactness of $0 \to \Lambda \xrightarrow{\cdot X} \Lambda \to \mathbb{Z}_p \to 0$. -/
theorem exact_mulX_constantCoeff :
    Function.Exact (mulXLinearMap p) (constantCoeffLinearMap p) := fun F ↦ by
  simp only [Set.mem_range, mulXLinearMap_apply, constantCoeffLinearMap_apply, ← X_dvd_iff]
  exact ⟨fun ⟨G, hG⟩ ↦ ⟨G, hG.symm⟩, fun ⟨G, hG⟩ ↦ ⟨G, hG.symm⟩⟩

/-- The kernel of the augmentation map is the principal ideal $(X)$. -/
theorem ker_constantCoeff_eq_span_X :
    RingHom.ker (constantCoeff (R := ℤ_[p])) = Ideal.span {(X : ℤ_[p]⟦X⟧)} := by
  ext F; simp only [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]

/-- Canonical isomorphism $\Lambda/(X) \simeq_{\mathbb{Z}_p} \mathbb{Z}_p$. -/
def quotMulXEquivPadicInt : (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ≃ₐ[ℤ_[p]] ℤ_[p] :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Ideal.span {(X : ℤ_[p]⟦X⟧)})
      { toRingHom := constantCoeff, commutes' := constantCoeff_C }
      fun F hF ↦ by rw [← ker_constantCoeff_eq_span_X p, RingHom.mem_ker] at hF; exact hF)
    ⟨fun x y hxy ↦ Quotient.inductionOn' x (fun F ↦ Quotient.inductionOn' y fun G hFG ↦ by
        change F.constantCoeff = G.constantCoeff at hFG; apply Ideal.Quotient.eq.mpr
        rw [← ker_constantCoeff_eq_span_X p, RingHom.mem_ker, map_sub, hFG, sub_self]) hxy,
     fun r ↦ ⟨Ideal.Quotient.mk _ (C r), constantCoeff_C r⟩⟩

/-- Evaluation of `quotMulXEquivPadicInt` on a quotient class. -/
@[simp] theorem quotMulXEquivPadicInt_mk (F : ℤ_[p]⟦X⟧) :
    quotMulXEquivPadicInt p (Ideal.Quotient.mk _ F) = F.constantCoeff := by
  rw [quotMulXEquivPadicInt]; rfl

/-- Identification of $X$ with $\gamma - 1$ inside $\mathbb{Z}_p\llbracket \Gamma \rrbracket$. -/
theorem completedCoordinate_X_eq_gamma_sub_one :
    TauCeti.Iwasawa.completedCoordinate (p := p) (O := ℤ_[p])
        (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl) (X : ℤ_[p]⟦X⟧) =
      TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) - 1 :=
  TauCeti.Iwasawa.completedCoordinate_X _
end AugmentationResolution
section GammaInvariantsCoinvariants
variable (p : ℕ) [Fact p.Prime]
/-- The $\Gamma$-invariants $M^\Gamma = \ker(X \cdot -)$ of a $\Lambda$-module $M$. -/
def gammaInvariants (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] : Submodule ℤ_[p]⟦X⟧ M :=
  LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧))

/-- Definitional formula for `gammaInvariants`. -/
theorem gammaInvariants_def (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] :
    gammaInvariants p M = LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧)) := by
  rw [gammaInvariants]

/-- Membership characterization for $\Gamma$-invariants. -/
@[simp] theorem mem_gammaInvariants_iff {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] {x : M} :
    x ∈ gammaInvariants p M ↔ (X : ℤ_[p]⟦X⟧) • x = 0 := by rw [gammaInvariants_def]; rfl

/-- The $\Gamma$-coinvariants $M_\Gamma = M / X M$ of a $\Lambda$-module $M$. -/
abbrev gammaCoinvariants (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] :=
  QuotSMulTop (X : ℤ_[p]⟦X⟧) M

/-- $\Gamma$-coinvariants of a subsingleton module are subsingleton. -/
theorem gammaCoinvariants_of_subsingleton (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Subsingleton M] : Subsingleton (gammaCoinvariants p M) := inferInstance

/-- $\Gamma$-invariants of a subsingleton module are subsingleton. -/
theorem gammaInvariants_of_subsingleton (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Subsingleton M] : Subsingleton (gammaInvariants p M) := inferInstance
section Snake
variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℤ_[p]⟦X⟧ M₁]
  [AddCommGroup M₂] [Module ℤ_[p]⟦X⟧ M₂] [AddCommGroup M₃] [Module ℤ_[p]⟦X⟧ M₃]
/-- Functoriality of $\Gamma$-invariants on $\Lambda$-linear maps. -/
def gammaInvariantsMap (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂) :
    gammaInvariants p M₁ →ₗ[ℤ_[p]⟦X⟧] gammaInvariants p M₂ :=
  { toFun := fun x ↦ ⟨f x.1, by
      rw [mem_gammaInvariants_iff, ← map_smul, (mem_gammaInvariants_iff p).mp x.2, map_zero]⟩,
    map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _),
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul f _ _) }

/-- Evaluation of `gammaInvariantsMap`. -/
@[simp] theorem coe_gammaInvariantsMap_apply (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂) (x : gammaInvariants p M₁) :
    (gammaInvariantsMap p f x : M₂) = f x.1 := by rw [gammaInvariantsMap]; rfl

/-- Functoriality of $\Gamma$-coinvariants on $\Lambda$-linear maps. -/
def gammaCoinvariantsMap (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂) :
    gammaCoinvariants p M₁ →ₗ[ℤ_[p]⟦X⟧] gammaCoinvariants p M₂ :=
  QuotSMulTop.map (X : ℤ_[p]⟦X⟧) f

/-- Evaluation of `gammaCoinvariantsMap` on quotient classes. -/
@[simp] theorem gammaCoinvariantsMap_mk (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂) (x : M₁) :
    gammaCoinvariantsMap p f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  rw [gammaCoinvariantsMap]; exact QuotSMulTop.map_apply_mk (X : ℤ_[p]⟦X⟧) f x

private theorem snake_lift_spec {f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂} {g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) {y₁ y₂ : M₂} {x₁ x₂ : M₁}
    (hy : g y₁ = g y₂) (hx₁ : f x₁ = (X : ℤ_[p]⟦X⟧) • y₁) (hx₂ : f x₂ = (X : ℤ_[p]⟦X⟧) • y₂) :
    (Submodule.Quotient.mk x₁ : gammaCoinvariants p M₁) = Submodule.Quotient.mk x₂ := by
  obtain ⟨u, hu⟩ := (hfg (y₁ - y₂)).mp (by rw [map_sub, hy, sub_self])
  have hdiff : x₁ - x₂ = (X : ℤ_[p]⟦X⟧) • u :=
    hf (by rw [map_sub, hx₁, hx₂, ← smul_sub, ← hu, map_smul])
  rw [Submodule.Quotient.eq]; exact ⟨u, Submodule.mem_top, hdiff.symm⟩

private theorem snake_exists_lift {f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂} {g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (z : gammaInvariants p M₃) :
    ∃ (y : M₂) (x : M₁), g y = z.1 ∧ f x = (X : ℤ_[p]⟦X⟧) • y := by
  obtain ⟨y, hy⟩ := hg z.1
  obtain ⟨x, hx⟩ := (hfg _).mp (by rw [map_smul, hy, (mem_gammaInvariants_iff p).mp z.2])
  exact ⟨y, x, hy, hx⟩

/-- Connecting homomorphism $\delta : M_3^\Gamma \to (M_1)_\Gamma$ in the Snake Lemma. -/
def snakeConnectingMap {f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂} {g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    gammaInvariants p M₃ →ₗ[ℤ_[p]⟦X⟧] gammaCoinvariants p M₁ where
  toFun z := Submodule.Quotient.mk (snake_exists_lift p hfg hg z).choose_spec.choose
  map_add' z₁ z₂ := by
    have h₁ := (snake_exists_lift p hfg hg z₁).choose_spec.choose_spec
    have h₂ := (snake_exists_lift p hfg hg z₂).choose_spec.choose_spec
    have h₃ := (snake_exists_lift p hfg hg (z₁ + z₂)).choose_spec.choose_spec
    rw [← Submodule.Quotient.mk_add]
    exact snake_lift_spec p hf hfg
      (show g (snake_exists_lift p hfg hg (z₁ + z₂)).choose =
          g ((snake_exists_lift p hfg hg z₁).choose + (snake_exists_lift p hfg hg z₂).choose) by
        rw [map_add, h₁.1, h₂.1, h₃.1]; rfl)
      h₃.2 (by rw [map_add, h₁.2, h₂.2, smul_add])
  map_smul' r z := by
    have h := (snake_exists_lift p hfg hg z).choose_spec.choose_spec
    have h' := (snake_exists_lift p hfg hg (r • z)).choose_spec.choose_spec
    simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact snake_lift_spec p hf hfg
      (show g (snake_exists_lift p hfg hg (r • z)).choose =
          g (r • (snake_exists_lift p hfg hg z).choose) by rw [map_smul, h.1, h'.1]; rfl)
      h'.2 (by rw [map_smul, h.2, smul_comm])

/-- Characterization of `snakeConnectingMap` via any preimage lift. -/
theorem snakeConnectingMap_eq_mk {f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂} {g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {z : gammaInvariants p M₃} {y : M₂} {x : M₁}
    (hy : g y = z.1) (hx : f x = (X : ℤ_[p]⟦X⟧) • y) :
    snakeConnectingMap p hf hfg hg z = Submodule.Quotient.mk x := by
  have hspec := (snake_exists_lift p hfg hg z).choose_spec.choose_spec
  exact snake_lift_spec p hf hfg (hspec.1.trans hy.symm) hspec.2 hx

/-- **Six-term Snake Lemma exact sequence** ($\mathrm{cd}_p(\Gamma) = 1$). -/
theorem snakeExactSequence_gamma {f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂} {g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (gammaInvariantsMap p f) ∧
    Function.Exact (gammaInvariantsMap p f) (gammaInvariantsMap p g) ∧
    Function.Exact (gammaInvariantsMap p g) (snakeConnectingMap p hf hfg hg) ∧
    Function.Exact (snakeConnectingMap p hf hfg hg) (gammaCoinvariantsMap p f) ∧
    Function.Exact (gammaCoinvariantsMap p f) (gammaCoinvariantsMap p g) ∧
    Function.Surjective (gammaCoinvariantsMap p g) := by
  refine ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), ?_, ?_, ?_,
    QuotSMulTop.map_exact (X : ℤ_[p]⟦X⟧) hfg hg, QuotSMulTop.map_surjective (X : ℤ_[p]⟦X⟧) hg⟩
  · intro y; refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ Subtype.ext (hfg.apply_apply_eq_zero x.1)⟩
    obtain ⟨x, hx⟩ := (hfg y.1).mp (congrArg Subtype.val hy)
    exact ⟨⟨x, (mem_gammaInvariants_iff p).mpr
      (hf (by rw [map_smul, hx, map_zero, (mem_gammaInvariants_iff p).mp y.2]))⟩, Subtype.ext hx⟩
  · intro z
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ snakeConnectingMap_eq_mk p hf hfg hg rfl
      (by rw [(mem_gammaInvariants_iff p).mp y.2, map_zero])⟩
    obtain ⟨y, x, hy, hx⟩ := snake_exists_lift p hfg hg z
    rw [snakeConnectingMap_eq_mk p hf hfg hg hy hx] at hz
    obtain ⟨u, _, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    change (X : ℤ_[p]⟦X⟧) • u = x at hu
    refine ⟨⟨y - f u, (mem_gammaInvariants_iff p).mpr
      (by rw [smul_sub, ← map_smul, hu, hx, sub_self])⟩,
      Subtype.ext (by simp [map_sub, hy, hfg.apply_apply_eq_zero])⟩
  · intro q
    refine Submodule.Quotient.induction_on _ q fun x ↦ ⟨fun hfx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨y, _, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hfx
      change (X : ℤ_[p]⟦X⟧) • y = f x at hy
      exact ⟨⟨g y, (mem_gammaInvariants_iff p).mpr
        (by rw [← map_smul, hy, hfg.apply_apply_eq_zero])⟩,
        snakeConnectingMap_eq_mk p hf hfg hg rfl hy.symm⟩
    · obtain ⟨y, x', hy, hx'⟩ := snake_exists_lift p hfg hg z
      rw [snakeConnectingMap_eq_mk p hf hfg hg hy hx'] at hz
      rw [← hz, gammaCoinvariantsMap_mk, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, Submodule.mem_top, hx'.symm⟩
end Snake
end GammaInvariantsCoinvariants

/-! ### 2. Exactness of $\Delta$-Isotypic Components -/

section IsotypicExactness
variable {p : ℕ} [Fact p.Prime] {Δ : Type*} [Group Δ] [Fintype Δ]
  (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ)
section SingleModule
variable {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
  [DistribMulAction Δ M] [SMulCommClass Δ ℤ_[p]⟦X⟧ M]
/-- The $\chi$-isotypic projector $e_\chi(x) = |\Delta|^{-1} \sum_{g \in \Delta}
C(\chi(g)^{-1}) \cdot (g \cdot x)$ as a $\Lambda$-linear endomorphism of $M$. -/
def isotypicProjector : M →ₗ[ℤ_[p]⟦X⟧] M where
  toFun x := PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
    ∑ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x)
  map_add' _ _ := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' F x := by
    simp only [RingHom.id_apply]
    conv_rhs =>
      rw [smul_comm F (PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])), Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [smul_comm g F, smul_comm F (PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))]

/-- Evaluation formula for `isotypicProjector`. -/
theorem isotypicProjector_apply (x : M) :
    isotypicProjector hcard χ x = PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
      ∑ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x) := by
  rw [isotypicProjector]; rfl

/-- $\Delta$-equivariance of `isotypicProjector`:
$g \cdot e_\chi(x) = C(\chi(g)) \cdot e_\chi(x)$. -/
theorem isotypicProjector_smul (g : Δ) (x : M) :
    g • isotypicProjector hcard χ x =
      PowerSeries.C ((χ g : ℤ_[p]ˣ) : ℤ_[p]) • isotypicProjector hcard χ x := by
  rw [isotypicProjector_apply, smul_comm g (PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])),
    smul_comm (PowerSeries.C ((χ g : ℤ_[p]ˣ) : ℤ_[p]))
      (PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))]
  congr 1; rw [Finset.smul_sum, Finset.smul_sum]
  refine Equiv.sum_comp (Equiv.mulLeft g)
    (fun h ↦ PowerSeries.C ((χ g : ℤ_[p]ˣ) : ℤ_[p]) •
      (PowerSeries.C (((χ h)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (h • x))) ▸
    Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Equiv.coe_mulLeft]
  rw [smul_comm g (PowerSeries.C (((χ h)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])), mul_smul,
    smul_smul (PowerSeries.C ((χ g : ℤ_[p]ˣ) : ℤ_[p])), ← map_mul, ← Units.val_mul,
    show χ g * (χ (g * h))⁻¹ = (χ h)⁻¹ by
      rw [map_mul, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]]

/-- Elements transforming by $\chi$ are fixed by `isotypicProjector`. -/
theorem isotypicProjector_apply_of_forall_smul {x : M}
    (hx : ∀ g : Δ, g • x = PowerSeries.C ((χ g : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    isotypicProjector hcard χ x = x := by
  rw [isotypicProjector_apply]
  have hterm : ∀ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x) = x := fun g ↦ by
    rw [hx g, smul_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
      one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℤ_[p]⟦X⟧, smul_smul, ← map_natCast PowerSeries.C, ← map_mul,
    IsUnit.val_inv_mul hcard, map_one, one_smul]

/-- Idempotence of `isotypicProjector`. -/
@[simp] theorem isotypicProjector_idem (x : M) :
    isotypicProjector hcard χ (isotypicProjector hcard χ x) = isotypicProjector hcard χ x :=
  isotypicProjector_apply_of_forall_smul hcard χ fun g ↦ isotypicProjector_smul hcard χ g x
end SingleModule
/-- The $\chi$-isotypic $\Lambda$-submodule $M^\chi$ of $M$. -/
def isotypicSubmodule (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [DistribMulAction Δ M] [SMulCommClass Δ ℤ_[p]⟦X⟧ M] : Submodule ℤ_[p]⟦X⟧ M :=
  LinearMap.range (isotypicProjector (M := M) hcard χ)

/-- Definitional formula for `isotypicSubmodule`. -/
theorem isotypicSubmodule_def (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [DistribMulAction Δ M] [SMulCommClass Δ ℤ_[p]⟦X⟧ M] :
    isotypicSubmodule hcard χ M = LinearMap.range (isotypicProjector (M := M) hcard χ) := by
  rw [isotypicSubmodule]
section SingleModuleSub
variable {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
  [DistribMulAction Δ M] [SMulCommClass Δ ℤ_[p]⟦X⟧ M]
/-- Membership in `isotypicSubmodule` is equivalent to transforming by $\chi$. -/
theorem mem_isotypicSubmodule_iff (x : M) :
    x ∈ isotypicSubmodule hcard χ M ↔
      ∀ g : Δ, g • x = PowerSeries.C ((χ g : ℤ_[p]ˣ) : ℤ_[p]) • x :=
  ⟨fun ⟨_, hy⟩ g ↦ hy ▸ isotypicProjector_smul hcard χ g _,
   fun hx ↦ ⟨x, isotypicProjector_apply_of_forall_smul hcard χ hx⟩⟩

/-- Membership in `isotypicSubmodule` in terms of $\mathbb{Z}_p$-scalar multiplication. -/
theorem mem_isotypicSubmodule_iff_padic [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (x : M) :
    x ∈ isotypicSubmodule hcard χ M ↔ ∀ g : Δ, g • x = ((χ g : ℤ_[p]ˣ) : ℤ_[p]) • x := by
  rw [mem_isotypicSubmodule_iff]
  refine forall_congr' fun g ↦ ?_
  rw [← PowerSeries.algebraMap_eq, algebraMap_smul]

/-- Restriction of the $\chi$-isotypic projector to $\Gamma$-invariants $M^\Gamma$. -/
def isotypicProjectorInv : gammaInvariants p M →ₗ[ℤ_[p]⟦X⟧] gammaInvariants p M :=
  gammaInvariantsMap p (isotypicProjector hcard χ)

/-- Definitional formula for `isotypicProjectorInv`. -/
theorem isotypicProjectorInv_def :
    isotypicProjectorInv (p := p) (M := M) hcard χ =
      gammaInvariantsMap p (isotypicProjector hcard χ) := by
  rw [isotypicProjectorInv]

/-- Evaluation of `isotypicProjectorInv`. -/
@[simp] theorem coe_isotypicProjectorInv_apply (x : gammaInvariants p M) :
    (isotypicProjectorInv (p := p) (M := M) hcard χ x : M) =
      isotypicProjector hcard χ x.1 := by
  rw [isotypicProjectorInv_def, coe_gammaInvariantsMap_apply]

/-- Induced $\chi$-isotypic projector on $\Gamma$-coinvariants $M_\Gamma$. -/
def isotypicProjectorCoinv : gammaCoinvariants p M →ₗ[ℤ_[p]⟦X⟧] gammaCoinvariants p M :=
  gammaCoinvariantsMap p (isotypicProjector hcard χ)

/-- Definitional formula for `isotypicProjectorCoinv`. -/
theorem isotypicProjectorCoinv_def :
    isotypicProjectorCoinv (p := p) (M := M) hcard χ =
      gammaCoinvariantsMap p (isotypicProjector hcard χ) := by
  rw [isotypicProjectorCoinv]

/-- Evaluation of `isotypicProjectorCoinv` on a quotient class. -/
@[simp] theorem isotypicProjectorCoinv_mk (x : M) :
    isotypicProjectorCoinv (p := p) (M := M) hcard χ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (isotypicProjector hcard χ x) := by
  rw [isotypicProjectorCoinv_def, gammaCoinvariantsMap_mk]

/-- Commutation of $\chi$-isotypic components with $\Gamma$-invariants:
$(M^\chi)^\Gamma \simeq_{\Lambda} (M^\Gamma)^\chi$. -/
def isotypicGammaInvariantsEquiv :
    gammaInvariants p (isotypicSubmodule hcard χ M) ≃ₗ[ℤ_[p]⟦X⟧]
      LinearMap.range (isotypicProjectorInv (p := p) (M := M) hcard χ) where
  toFun x := ⟨⟨x.1.1, (mem_gammaInvariants_iff p).mpr
    (congrArg Subtype.val ((mem_gammaInvariants_iff p).mp x.2))⟩,
    ⟨⟨x.1.1, (mem_gammaInvariants_iff p).mpr
      (congrArg Subtype.val ((mem_gammaInvariants_iff p).mp x.2))⟩,
      Subtype.ext (by
        rw [coe_isotypicProjectorInv_apply]
        exact isotypicProjector_apply_of_forall_smul hcard χ
          ((mem_isotypicSubmodule_iff hcard χ x.1.1).mp x.1.2))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1.1, let ⟨z, hz⟩ := y.2; ⟨z.1, congrArg Subtype.val hz⟩⟩,
    (mem_gammaInvariants_iff p).mpr (Subtype.ext ((mem_gammaInvariants_iff p).mp y.1.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Commutation of $\chi$-isotypic components with $\Gamma$-coinvariants:
$(M^\chi)_\Gamma \simeq_{\Lambda} (M_\Gamma)^\chi$. -/
def isotypicGammaCoinvariantsEquiv :
    gammaCoinvariants p (isotypicSubmodule hcard χ M) ≃ₗ[ℤ_[p]⟦X⟧]
      LinearMap.range (isotypicProjectorCoinv (p := p) (M := M) hcard χ) := by
  let toSub : M →ₗ[ℤ_[p]⟦X⟧] isotypicSubmodule hcard χ M :=
    (isotypicProjector hcard χ).rangeRestrict
  let fwd : gammaCoinvariants p (isotypicSubmodule hcard χ M) →ₗ[ℤ_[p]⟦X⟧]
      LinearMap.range (isotypicProjectorCoinv (p := p) (M := M) hcard χ) :=
    LinearMap.codRestrict _ (gammaCoinvariantsMap p (isotypicSubmodule hcard χ M).subtype)
      fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ⟨Submodule.Quotient.mk x.1, by
        simp only [isotypicProjectorCoinv_mk, gammaCoinvariantsMap_mk, Submodule.coe_subtype]
        rw [isotypicProjector_apply_of_forall_smul hcard χ
          ((mem_isotypicSubmodule_iff hcard χ x.1).mp x.2)]⟩
  let bwd : LinearMap.range (isotypicProjectorCoinv (p := p) (M := M) hcard χ) →ₗ[ℤ_[p]⟦X⟧]
      gammaCoinvariants p (isotypicSubmodule hcard χ M) :=
    (gammaCoinvariantsMap p toSub).comp (Submodule.subtype _)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun y ↦ ?_)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦ ?_)
  · obtain ⟨q₀, hq₀⟩ := y.2
    refine Submodule.Quotient.induction_on _ q₀ (fun x hx ↦ Subtype.ext ?_) hq₀
    change gammaCoinvariantsMap p (isotypicSubmodule hcard χ M).subtype
      (gammaCoinvariantsMap p toSub y.1) = y.1
    rw [← hx, isotypicProjectorCoinv_mk, gammaCoinvariantsMap_mk, gammaCoinvariantsMap_mk]
    change Submodule.Quotient.mk (isotypicProjector hcard χ (isotypicProjector hcard χ x)) = _
    rw [isotypicProjector_idem]
  · change Submodule.Quotient.mk (toSub y.1) = Submodule.Quotient.mk y
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      (isotypicProjector_apply_of_forall_smul hcard χ
        ((mem_isotypicSubmodule_iff hcard χ y.1).mp y.2)))
end SingleModuleSub
section EquivariantMaps
variable {M₁ M₂ M₃ : Type*}
  [AddCommGroup M₁] [Module ℤ_[p]⟦X⟧ M₁] [DistribMulAction Δ M₁] [SMulCommClass Δ ℤ_[p]⟦X⟧ M₁]
  [AddCommGroup M₂] [Module ℤ_[p]⟦X⟧ M₂] [DistribMulAction Δ M₂] [SMulCommClass Δ ℤ_[p]⟦X⟧ M₂]
  [AddCommGroup M₃] [Module ℤ_[p]⟦X⟧ M₃] [DistribMulAction Δ M₃] [SMulCommClass Δ ℤ_[p]⟦X⟧ M₃]
/-- A $\Delta$-equivariant $\Lambda$-linear map commutes with `isotypicProjector`. -/
theorem map_isotypicProjector (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂)
    (hfΔ : ∀ (g : Δ) (x : M₁), f (g • x) = g • f x) (x : M₁) :
    f (isotypicProjector hcard χ x) = isotypicProjector hcard χ (f x) := by
  simp only [isotypicProjector_apply, map_smul, map_sum, hfΔ]

/-- Induced $\Lambda$-linear map on $\chi$-isotypic submodules. -/
def isotypicMap (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂) (hfΔ : ∀ (g : Δ) (x : M₁), f (g • x) = g • f x) :
    isotypicSubmodule hcard χ M₁ →ₗ[ℤ_[p]⟦X⟧] isotypicSubmodule hcard χ M₂ :=
  { toFun := fun x ↦ ⟨f x.1, (mem_isotypicSubmodule_iff hcard χ _).mpr fun g ↦ by
      rw [← hfΔ, (mem_isotypicSubmodule_iff hcard χ x.1).mp x.2 g, map_smul]⟩,
    map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _),
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul f _ _) }

/-- Evaluation of `isotypicMap`. -/
@[simp] theorem coe_isotypicMap_apply (f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂)
    (hfΔ : ∀ (g : Δ) (x : M₁), f (g • x) = g • f x)
    (x : isotypicSubmodule hcard χ M₁) : (isotypicMap hcard χ f hfΔ x : M₂) = f x.1 := by
  rw [isotypicMap]; rfl

/-- **Exactness of the $\chi$-isotypic functor** when $|\Delta| \in \mathbb{Z}_p^\times$. -/
theorem isotypic_exact_of_shortExact {f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂} {g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₃}
    (hfΔ : ∀ (δ : Δ) (x : M₁), f (δ • x) = δ • f x)
    (hgΔ : ∀ (δ : Δ) (y : M₂), g (δ • y) = δ • g y)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (isotypicMap hcard χ f hfΔ) ∧
    Function.Exact (isotypicMap hcard χ f hfΔ) (isotypicMap hcard χ g hgΔ) ∧
    Function.Surjective (isotypicMap hcard χ g hgΔ) := by
  refine ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun y ↦ ?_, fun z ↦ ?_⟩
  · refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ Subtype.ext (hfg.apply_apply_eq_zero x.1)⟩
    obtain ⟨x, hx⟩ := (hfg y.1).mp (congrArg Subtype.val hy)
    refine ⟨⟨isotypicProjector hcard χ x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    rw [coe_isotypicMap_apply, map_isotypicProjector hcard χ f hfΔ x, hx]
    exact isotypicProjector_apply_of_forall_smul hcard χ
      ((mem_isotypicSubmodule_iff hcard χ y.1).mp y.2)
  · obtain ⟨y, hy⟩ := hg z.1
    refine ⟨⟨isotypicProjector hcard χ y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
    rw [coe_isotypicMap_apply, map_isotypicProjector hcard χ g hgΔ y, hy]
    exact isotypicProjector_apply_of_forall_smul hcard χ
      ((mem_isotypicSubmodule_iff hcard χ z.1).mp z.2)
end EquivariantMaps
end IsotypicExactness

/-! ### 3. Canonical Tate-Twist Automorphism and Twisted Modules $M(m)$ -/

section TateTwistAutomorphism
variable {p : ℕ} [Fact p.Prime]
/-- Convergent $p$-adic evaluation $\sum_{n = 0}^{\infty} F_n x^n \in \mathbb{Z}_p$ of a formal
power series $F \in \mathbb{Z}_p\llbracket X \rrbracket$ at $x \in \mathbb{Z}_p$. -/
def evalPadicPowerSeries (F : ℤ_[p]⟦X⟧) (x : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, F.coeff n * x ^ n

/-- Definitional series formula for `evalPadicPowerSeries`. -/
theorem evalPadicPowerSeries_def (F : ℤ_[p]⟦X⟧) (x : ℤ_[p]) :
    evalPadicPowerSeries F x = ∑' n : ℕ, F.coeff n * x ^ n := by rw [evalPadicPowerSeries]

/-- Evaluating a power series at $0$ recovers its constant coefficient. -/
@[simp] theorem evalPadicPowerSeries_zero (F : ℤ_[p]⟦X⟧) :
    evalPadicPowerSeries F 0 = F.constantCoeff := by
  rw [evalPadicPowerSeries_def, tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, mul_zero])]; simp

/-- Evaluating the zero power series at any point yields $0$. -/
@[simp] theorem zero_evalPadicPowerSeries (x : ℤ_[p]) :
    evalPadicPowerSeries (0 : ℤ_[p]⟦X⟧) x = 0 := by simp [evalPadicPowerSeries_def]

/-- Evaluating a constant power series $C(c)$ yields $c$. -/
@[simp] theorem evalPadicPowerSeries_C (c x : ℤ_[p]) :
    evalPadicPowerSeries (PowerSeries.C c) x = c := by
  rw [evalPadicPowerSeries_def,
    tsum_eq_single 0 (fun n hn ↦ by simp [PowerSeries.coeff_C, hn])]; simp

/-- Evaluating the indeterminate $X$ at $x$ yields $x$. -/
@[simp] theorem evalPadicPowerSeries_X (x : ℤ_[p]) :
    evalPadicPowerSeries (PowerSeries.X : ℤ_[p]⟦X⟧) x = x := by
  rw [evalPadicPowerSeries_def,
    tsum_eq_single 1 (fun n hn ↦ by simp [PowerSeries.coeff_X, hn])]; simp

private theorem norm_lt_one_of_prime_dvd {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) : ‖a‖ < 1 := by
  obtain ⟨b, rfl⟩ := ha
  rw [norm_mul, PadicInt.norm_p]
  calc (p : ℝ)⁻¹ * ‖b‖
      ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b) (by positivity)
    _ = (p : ℝ)⁻¹ := mul_one _
    _ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

/-- Every power series $F \in \mathbb{Z}_p\llbracket X \rrbracket$ is summable at
$a \in p \mathbb{Z}_p$. -/
theorem summable_evalPadicPowerSeries (F : ℤ_[p]⟦X⟧) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    Summable fun n : ℕ ↦ F.coeff n * a ^ n := by
  refine .of_norm_bounded (g := fun n : ℕ ↦ ‖a‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg a) (norm_lt_one_of_prime_dvd ha)) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg a) n) (PadicInt.norm_le_one _)

/-- Additivity of `evalPadicPowerSeries` on $p \mathbb{Z}_p$. -/
theorem evalPadicPowerSeries_add (F G : ℤ_[p]⟦X⟧) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    evalPadicPowerSeries (F + G) a = evalPadicPowerSeries F a + evalPadicPowerSeries G a := by
  simp only [evalPadicPowerSeries_def, map_add, add_mul]
  exact (summable_evalPadicPowerSeries F ha).tsum_add (summable_evalPadicPowerSeries G ha)

/-- Subtraction linearity of `evalPadicPowerSeries` on $p \mathbb{Z}_p$. -/
theorem evalPadicPowerSeries_sub (F G : ℤ_[p]⟦X⟧) {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a) :
    evalPadicPowerSeries (F - G) a = evalPadicPowerSeries F a - evalPadicPowerSeries G a := by
  simp only [evalPadicPowerSeries_def, map_sub, sub_mul]
  exact (summable_evalPadicPowerSeries F ha).tsum_sub (summable_evalPadicPowerSeries G ha)

/-- Coefficient formula for the Tate-twist automorphism $F(X) \mapsto F((u - 1) + u X)$. -/
def twistPowerSeries (u : ℤ_[p]ˣ) (F : ℤ_[p]⟦X⟧) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun j ↦
    ∑' k : ℕ, F.coeff (k + j) * ((k + j).choose j : ℤ_[p]) *
      (u : ℤ_[p]) ^ j * ((u : ℤ_[p]) - 1) ^ k

/-- Coefficient formula for `twistPowerSeries`. -/
@[simp] theorem coeff_twistPowerSeries (u : ℤ_[p]ˣ) (F : ℤ_[p]⟦X⟧) (j : ℕ) :
    (twistPowerSeries u F).coeff j =
      ∑' k : ℕ, F.coeff (k + j) * ((k + j).choose j : ℤ_[p]) *
        (u : ℤ_[p]) ^ j * ((u : ℤ_[p]) - 1) ^ k := by rw [twistPowerSeries, PowerSeries.coeff_mk]

private theorem summable_twist_coeff {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1)
    (F : ℤ_[p]⟦X⟧) (j : ℕ) :
    Summable fun k : ℕ ↦ F.coeff (k + j) * ((k + j).choose j : ℤ_[p]) *
      (u : ℤ_[p]) ^ j * ((u : ℤ_[p]) - 1) ^ k := by
  have hlt : ‖(u : ℤ_[p]) - 1‖ < 1 := lt_of_le_of_lt
    ((TauCeti.mem_unitsPrincipal_iff_norm (p := p) (f := 1)).mp hu)
    (by rw [Nat.cast_one, zpow_neg_one]
        exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt))
  refine .of_norm_bounded (g := fun k : ℕ ↦ ‖(u : ℤ_[p]) - 1‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hlt) fun k ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) (PadicInt.norm_le_one _)

private def twistModSeries (N : ℕ) (u : ℤ_[p]ˣ) : (ZMod (p ^ N))⟦X⟧ :=
  PowerSeries.C (PadicInt.toZModPow N ((u : ℤ_[p]) - 1)) +
    PowerSeries.C (PadicInt.toZModPow N (u : ℤ_[p])) * PowerSeries.X

private theorem toZModPow_sub_one_pow_eq_zero (N : ℕ) {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) {k : ℕ} (hk : N ≤ k) :
    PadicInt.toZModPow N ((u : ℤ_[p]) - 1) ^ k = 0 := by
  rw [← map_pow, PadicInt.toZModPow_eq_zero_iff_dvd]
  have hdvd1 : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1 := by
    simpa using (TauCeti.mem_unitsPrincipal_iff (p := p) (f := 1)).mp hu
  exact (pow_dvd_pow (p : ℤ_[p]) hk).trans (pow_dvd_pow_of_dvd hdvd1 k)

private theorem hasSubst_twistModSeries (N : ℕ) {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) : PowerSeries.HasSubst (twistModSeries N u) := by
  rw [PowerSeries.hasSubst_iff]
  refine MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun _ ↦ ⟨N, ?_⟩
  change (PowerSeries.constantCoeff (twistModSeries N u)) ^ N = 0
  simp only [twistModSeries, map_add, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, add_zero]
  exact toZModPow_sub_one_pow_eq_zero N hu le_rfl

private theorem coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (r s : R) (d j : ℕ) :
    PowerSeries.coeff j ((PowerSeries.C r + PowerSeries.C s * PowerSeries.X) ^ d) =
      if j ≤ d then (d.choose j : R) * s ^ j * r ^ (d - j) else 0 := by
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      PowerSeries.coeff j ((PowerSeries.C s * PowerSeries.X) ^ m * PowerSeries.C r ^ (d - m) *
        (d.choose m : R⟦X⟧)) =
      if m = j then (d.choose j : R) * s ^ j * r ^ (d - j) else 0 := fun m _ ↦ by
    have hpow : (PowerSeries.C s * PowerSeries.X) ^ m * PowerSeries.C r ^ (d - m) *
        (d.choose m : R⟦X⟧) =
        PowerSeries.C ((d.choose m : R) * s ^ m * r ^ (d - m)) * PowerSeries.X ^ m := by
      rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast PowerSeries.C, map_mul, map_mul]; ring
    rw [hpow, PowerSeries.coeff_C_mul_X_pow]
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj, Ne.symm hmj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem map_toZModPow_twistPowerSeries (N : ℕ) {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (F : ℤ_[p]⟦X⟧) :
    PowerSeries.map (PadicInt.toZModPow N) (twistPowerSeries u F) =
      PowerSeries.subst (twistModSeries N u) (PowerSeries.map (PadicInt.toZModPow N) F) := by
  ext j
  rw [PowerSeries.coeff_map, coeff_twistPowerSeries,
    PowerSeries.coeff_subst' (hasSubst_twistModSeries N hu)]
  have htsum := ((summable_twist_coeff hu F j).hasSum.map (PadicInt.toZModPow N)
    (PadicInt.continuous_toZModPow N)).tsum_eq.symm
  rw [htsum, tsum_eq_sum (s := Finset.range N)]
  · rw [finsum_eq_sum_of_support_subset (s := Finset.Ico j (j + N))]
    · rw [Finset.sum_Ico_eq_sum_range]; simp only [add_tsub_cancel_left]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_map, twistModSeries, coeff_C_add_C_mul_X_pow]
      simp only [Function.comp_apply, Nat.le_add_right j k, ↓reduceIte, add_tsub_cancel_left,
        smul_eq_mul, add_comm k j, map_mul, map_pow, map_natCast]; ring
    · intro d hd
      simp only [Function.mem_support, ne_eq, smul_eq_mul, PowerSeries.coeff_map,
        twistModSeries, coeff_C_add_C_mul_X_pow] at hd
      simp only [Finset.mem_coe, Finset.mem_Ico]
      by_cases hjd : j ≤ d
      · refine ⟨hjd, ?_⟩
        by_contra hge; push Not at hge
        have hzero : (PadicInt.toZModPow N (u : ℤ_[p]) - 1) ^ (d - j) = 0 := by
          rw [← map_one (PadicInt.toZModPow N), ← map_sub]
          exact toZModPow_sub_one_pow_eq_zero N hu (by omega)
        simp [hjd, hzero] at hd
      · simp [hjd] at hd
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    simp only [Function.comp_apply, map_mul, map_pow, toZModPow_sub_one_pow_eq_zero N hu hk,
      mul_zero]

private theorem powerSeries_eq_of_forall_map_toZModPow_eq {F G : ℤ_[p]⟦X⟧}
    (h : ∀ N : ℕ, PowerSeries.map (PadicInt.toZModPow N) F =
      PowerSeries.map (PadicInt.toZModPow N) G) : F = G := by
  refine PowerSeries.ext fun j ↦ ?_
  have hN : ∀ N : ℕ, PadicInt.toZModPow N (F.coeff j) = PadicInt.toZModPow N (G.coeff j) :=
    fun N ↦ by simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff j) (h N)
  have happr : (fun N ↦ ((F.coeff j).appr N : ℤ_[p])) =
      (fun N ↦ ((G.coeff j).appr N : ℤ_[p])) :=
    funext fun N ↦ by rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr, hN N]
  have hx := PadicInt.tendsto_appr (F.coeff j)
  rw [happr] at hx; exact tendsto_nhds_unique hx (PadicInt.tendsto_appr (G.coeff j))

private theorem twistPowerSeries_comp {u₁ u₂ : ℤ_[p]ˣ}
    (hu₁ : u₁ ∈ TauCeti.unitsPrincipal p 1) (hu₂ : u₂ ∈ TauCeti.unitsPrincipal p 1)
    (F : ℤ_[p]⟦X⟧) :
    twistPowerSeries u₁ (twistPowerSeries u₂ F) = twistPowerSeries (u₁ * u₂) F := by
  have hu₁₂ : u₁ * u₂ ∈ TauCeti.unitsPrincipal p 1 := Subgroup.mul_mem _ hu₁ hu₂
  refine powerSeries_eq_of_forall_map_toZModPow_eq fun N ↦ ?_
  rw [map_toZModPow_twistPowerSeries N hu₁, map_toZModPow_twistPowerSeries N hu₂,
    map_toZModPow_twistPowerSeries N hu₁₂,
    PowerSeries.subst_comp_subst_apply (hasSubst_twistModSeries N hu₂)
      (hasSubst_twistModSeries N hu₁)]
  congr 1
  have hsub := hasSubst_twistModSeries N hu₁
  conv_lhs => arg 2; rw [twistModSeries]
  rw [PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
    PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_X hsub]
  change PowerSeries.C (PadicInt.toZModPow N ((u₂ : ℤ_[p]) - 1)) +
      PowerSeries.C (PadicInt.toZModPow N (u₂ : ℤ_[p])) * twistModSeries N u₁ =
    twistModSeries N (u₁ * u₂)
  simp only [twistModSeries, Units.val_mul, map_sub, map_mul, map_one]; ring

/-- Canonical Tate-twist automorphism $\tau_u : \Lambda \simeq_{\mathbb{Z}_p} \Lambda$ sending
$1 + X \mapsto u(1 + X)$. -/
def twistAlgEquiv {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  have hone : ∀ F : ℤ_[p]⟦X⟧, twistPowerSeries 1 F = F := fun F ↦
    powerSeries_eq_of_forall_map_toZModPow_eq fun N ↦ by
      rw [map_toZModPow_twistPowerSeries N (Subgroup.one_mem _)]
      rw [show twistModSeries N (1 : ℤ_[p]ˣ) = PowerSeries.X by simp [twistModSeries],
        PowerSeries.X_subst]
  { toFun := twistPowerSeries u, invFun := twistPowerSeries u⁻¹,
    left_inv := fun F ↦ by
      rw [twistPowerSeries_comp (Subgroup.inv_mem _ hu) hu, inv_mul_cancel, hone],
    right_inv := fun F ↦ by
      rw [twistPowerSeries_comp hu (Subgroup.inv_mem _ hu), mul_inv_cancel, hone],
    map_mul' := fun _ _ ↦ powerSeries_eq_of_forall_map_toZModPow_eq fun N ↦ by
      simp only [map_mul, map_toZModPow_twistPowerSeries N hu,
        PowerSeries.subst_mul (hasSubst_twistModSeries N hu)],
    map_add' := fun _ _ ↦ powerSeries_eq_of_forall_map_toZModPow_eq fun N ↦ by
      simp only [map_add, map_toZModPow_twistPowerSeries N hu,
        PowerSeries.subst_add (hasSubst_twistModSeries N hu)],
    commutes' := fun _ ↦ powerSeries_eq_of_forall_map_toZModPow_eq fun N ↦ by
      rw [map_toZModPow_twistPowerSeries N hu, PowerSeries.algebraMap_eq, PowerSeries.map_C]
      exact PowerSeries.subst_C _ }

/-- Application formula for `twistAlgEquiv`. -/
theorem twistAlgEquiv_apply {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (F : ℤ_[p]⟦X⟧) :
    twistAlgEquiv hu F = twistPowerSeries u F := by rw [twistAlgEquiv]; rfl

/-- Image of $X$ under `twistAlgEquiv`: $\tau_u(X) = (u - 1) + u X$. -/
@[simp] theorem twistAlgEquiv_X {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    twistAlgEquiv hu (PowerSeries.X : ℤ_[p]⟦X⟧) =
      PowerSeries.C ((u : ℤ_[p]) - 1) + PowerSeries.C (u : ℤ_[p]) * PowerSeries.X :=
  powerSeries_eq_of_forall_map_toZModPow_eq fun N ↦ by
    rw [twistAlgEquiv_apply, map_toZModPow_twistPowerSeries N hu, PowerSeries.map_X,
      PowerSeries.subst_X (hasSubst_twistModSeries N hu)]
    simp [twistModSeries]

/-- Image of $1 + X$ under `twistAlgEquiv`: $\tau_u(1 + X) = u (1 + X)$. -/
@[simp] theorem twistAlgEquiv_one_add_X {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    twistAlgEquiv hu (1 + PowerSeries.X : ℤ_[p]⟦X⟧) =
      PowerSeries.C (u : ℤ_[p]) * (1 + PowerSeries.X) := by
  rw [map_add, map_one, twistAlgEquiv_X]; simp only [map_sub, map_one]; ring

/-- Constant coefficient of $\tau_u(F)$ equals the $p$-adic evaluation $F(u - 1)$. -/
theorem constantCoeff_twistAlgEquiv {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1)
    (F : ℤ_[p]⟦X⟧) :
    (twistAlgEquiv hu F).constantCoeff = evalPadicPowerSeries F ((u : ℤ_[p]) - 1) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, twistAlgEquiv_apply, coeff_twistPowerSeries,
    evalPadicPowerSeries_def]; simp

/-- Inverse of `twistAlgEquiv`: $\tau_u^{-1} = \tau_{u^{-1}}$. -/
@[simp] theorem twistAlgEquiv_symm {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    (twistAlgEquiv hu).symm = twistAlgEquiv (Subgroup.inv_mem _ hu) :=
  AlgEquiv.ext fun _ ↦ by rw [twistAlgEquiv, twistAlgEquiv]; rfl

/-- Composition of Tate-twist automorphisms: $\tau_{u_1} \circ \tau_{u_2} = \tau_{u_1 u_2}$. -/
theorem twistAlgEquiv_trans {u₁ u₂ : ℤ_[p]ˣ} (hu₁ : u₁ ∈ TauCeti.unitsPrincipal p 1)
    (hu₂ : u₂ ∈ TauCeti.unitsPrincipal p 1) :
    (twistAlgEquiv hu₂).trans (twistAlgEquiv hu₁) =
      twistAlgEquiv (Subgroup.mul_mem _ hu₁ hu₂) :=
  AlgEquiv.ext fun F ↦ twistPowerSeries_comp hu₁ hu₂ F

/-- The $m$-fold Tate-twist automorphism $\tau_{u^m} : \Lambda \simeq_{\mathbb{Z}_p} \Lambda$. -/
def tateTwistAlgEquiv {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) :
    ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ := twistAlgEquiv (Subgroup.zpow_mem _ hu m)

/-- Definitional expansion of `tateTwistAlgEquiv`. -/
theorem tateTwistAlgEquiv_def {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) :
    tateTwistAlgEquiv hu m = twistAlgEquiv (Subgroup.zpow_mem _ hu m) := by rw [tateTwistAlgEquiv]

/-- The $m$-th Tate twist $M(m)$ of a $\Lambda$-module $M$, with
$F \cdot_{\mathrm{tw}} x = \tau_{u^m}(F) \cdot x$. -/
structure TateTwist (M : Type*) [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) where
  /-- The underlying element of $M$. -/
  val : M

namespace TateTwist
variable {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
  {u : ℤ_[p]ˣ} {hu : u ∈ TauCeti.unitsPrincipal p 1} {m : ℤ}
/-- Extensionality for `TateTwist`. -/
@[ext] theorem ext {x y : TateTwist M hu m} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (TateTwist M hu m) :=
  { add := fun x y ↦ ⟨x.val + y.val⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.val⟩,
    sub := fun x y ↦ ⟨x.val - y.val⟩, nsmul := fun n x ↦ ⟨n • x.val⟩,
    zsmul := fun n x ↦ ⟨n • x.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    add_comm := fun _ _ ↦ ext (add_comm _ _), neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), nsmul_zero := fun _ ↦ ext (zero_nsmul _),
    nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _), zsmul_zero' := fun _ ↦ ext (zero_zsmul _),
    zsmul_succ' := fun n x ↦ ext (by
      change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
      push_cast; rw [add_zsmul, one_zsmul]),
    zsmul_neg' := fun n x ↦ ext (by
      change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
      rw [negSucc_zsmul, Nat.cast_smul_eq_nsmul]) }

/-- Underlying value of `0` in `TateTwist`. -/
@[simp] theorem val_zero : (0 : TateTwist M hu m).val = 0 := rfl

/-- Underlying value of addition in `TateTwist`. -/
@[simp] theorem val_add (x y : TateTwist M hu m) : (x + y).val = x.val + y.val := rfl

/-- Underlying value of negation in `TateTwist`. -/
@[simp] theorem val_neg (x : TateTwist M hu m) : (-x).val = -x.val := rfl

/-- Underlying value of subtraction in `TateTwist`. -/
@[simp] theorem val_sub (x y : TateTwist M hu m) : (x - y).val = x.val - y.val := rfl

instance instModuleLambda : Module ℤ_[p]⟦X⟧ (TateTwist M hu m) :=
  { smul := fun F x ↦ ⟨tateTwistAlgEquiv hu m F • x.val⟩,
    one_smul := fun x ↦ ext (by change tateTwistAlgEquiv hu m 1 • x.val = x.val; simp),
    mul_smul := fun F G x ↦ ext (by
      change tateTwistAlgEquiv hu m (F * G) • x.val = _; rw [map_mul, mul_smul]; rfl),
    smul_zero := fun F ↦ ext (by change tateTwistAlgEquiv hu m F • (0 : M) = 0; simp),
    smul_add := fun F x y ↦ ext (by
      change tateTwistAlgEquiv hu m F • (x.val + y.val) = _; rw [smul_add]; rfl),
    add_smul := fun F G x ↦ ext (by
      change tateTwistAlgEquiv hu m (F + G) • x.val = _; rw [map_add, add_smul]; rfl),
    zero_smul := fun x ↦ ext (by change tateTwistAlgEquiv hu m 0 • x.val = 0; simp) }

/-- Scalar action formula on `TateTwist`. -/
@[simp] theorem val_smul_lambda (F : ℤ_[p]⟦X⟧) (x : TateTwist M hu m) :
    (F • x).val = tateTwistAlgEquiv hu m F • x.val := rfl

instance instModulePadicInt [Module ℤ_[p] M] : Module ℤ_[p] (TateTwist M hu m) :=
  { smul := fun r x ↦ ⟨r • x.val⟩, one_smul := fun x ↦ ext (one_smul ℤ_[p] x.val),
    mul_smul := fun r s x ↦ ext (mul_smul r s x.val), smul_zero := fun r ↦ ext (smul_zero r),
    smul_add := fun r x y ↦ ext (smul_add r x.val y.val),
    add_smul := fun r s x ↦ ext (add_smul r s x.val),
    zero_smul := fun x ↦ ext (zero_smul ℤ_[p] x.val) }

/-- $\mathbb{Z}_p$-scalar action formula on `TateTwist`. -/
@[simp] theorem val_smul_padicInt [Module ℤ_[p] M] (r : ℤ_[p]) (x : TateTwist M hu m) :
    (r • x).val = r • x.val := rfl

instance instIsScalarTower [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (TateTwist M hu m) :=
  ⟨fun r F x ↦ ext (by simp only [val_smul_lambda, val_smul_padicInt, map_smul, smul_assoc])⟩
end TateTwist
section TateTwistModuleAPI
variable {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
  {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
/-- Canonical $\mathbb{Z}_p$-linear equivalence $M(m) \simeq_{\mathbb{Z}_p} M$. -/
def tateTwistLinearEquiv [Module ℤ_[p] M] : TateTwist M hu m ≃ₗ[ℤ_[p]] M :=
  { toFun := TateTwist.val, invFun := TateTwist.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `tateTwistLinearEquiv`. -/
@[simp] theorem tateTwistLinearEquiv_apply [Module ℤ_[p] M] (x : TateTwist M hu m) :
    tateTwistLinearEquiv hu m x = x.val := by rw [tateTwistLinearEquiv]; rfl

/-- Factoring $\tau_{u^m}(X) = u^m \cdot (X - (u^{-m} - 1))$ in $\Lambda$. -/
theorem tateTwistAlgEquiv_X_eq_unit_mul :
    tateTwistAlgEquiv hu m (X : ℤ_[p]⟦X⟧) =
      C ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * (X - C (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)) := by
  rw [tateTwistAlgEquiv_def, twistAlgEquiv_X]
  have hmul : ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * ((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
  simp only [map_sub, map_one]; rw [mul_sub, mul_sub, ← map_mul, hmul, map_one, mul_one]; ring

/-- Characterization of $\Gamma$-invariants of $M(m)$:
$M(m)^\Gamma \simeq_{\mathbb{Z}_p} \ker(X - (u^{-m} - 1) \mid M)$. -/
def tateTwistGammaInvariantsEquiv [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    gammaInvariants p (TateTwist M hu m) ≃ₗ[ℤ_[p]]
      LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (X - C (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1))) := by
  have hmul : ((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) * ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one]
  have hker : ∀ x : M, tateTwistAlgEquiv hu m (X : ℤ_[p]⟦X⟧) • x = 0 ↔
      (X - C (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)) • x = 0 := fun x ↦ by
    rw [tateTwistAlgEquiv_X_eq_unit_mul hu m, mul_smul]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
    have h' := congrArg (C (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p])) • ·) h
    rwa [smul_zero, ← mul_smul, ← map_mul, hmul, map_one, one_smul] at h'
  exact
    { toFun := fun x ↦ ⟨x.1.val, (hker x.1.val).mp
        (congrArg TateTwist.val ((mem_gammaInvariants_iff p).mp x.2))⟩,
      invFun := fun y ↦
        ⟨⟨y.1⟩, (mem_gammaInvariants_iff p).mpr (TateTwist.ext ((hker y.1).mpr y.2))⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Characterization of $\Gamma$-coinvariants of $M(m)$:
$M(m)_\Gamma \simeq_{\mathbb{Z}_p} M / (X - (u^{-m} - 1)) M$. -/
def tateTwistGammaCoinvariantsEquiv [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    gammaCoinvariants p (TateTwist M hu m) ≃ₗ[ℤ_[p]]
      (M ⧸ (X - C (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ M)) := by
  let S₁ : Submodule ℤ_[p] (TateTwist M hu m) :=
    ((X : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ (TateTwist M hu m))).restrictScalars ℤ_[p]
  let S₂ : Submodule ℤ_[p] M :=
    ((X - C (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)).restrictScalars ℤ_[p]
  have hmul : ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * ((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
  have hmap : S₁.map (tateTwistLinearEquiv hu m).toLinearMap = S₂ := by
    ext y
    simp only [Submodule.mem_map, S₁, S₂, Submodule.restrictScalars_mem,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      LinearEquiv.coe_toLinearMap, tateTwistLinearEquiv_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨C ((u ^ m : ℤ_[p]ˣ) : ℤ_[p]) • z.val, ?_⟩
      simp only [TateTwist.val_smul_lambda, tateTwistAlgEquiv_X_eq_unit_mul hu m, mul_smul]
      rw [smul_comm]
    · rintro ⟨w, rfl⟩
      refine ⟨(X : ℤ_[p]⟦X⟧) • (⟨C ((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) • w⟩ : TateTwist M hu m),
        ⟨⟨C ((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) • w⟩, rfl⟩, ?_⟩
      simp only [TateTwist.val_smul_lambda, tateTwistAlgEquiv_X_eq_unit_mul hu m]
      rw [← mul_smul, mul_comm (C ((u ^ m : ℤ_[p]ˣ) : ℤ_[p])), mul_assoc,
        ← map_mul, hmul, map_one, mul_one]
  exact Submodule.Quotient.equiv S₁ S₂ (tateTwistLinearEquiv hu m) hmap

/-- Finiteness of a $\Lambda$-module is invariant under Tate twist. -/
theorem tateTwist_module_finite_iff :
    Module.Finite ℤ_[p]⟦X⟧ (TateTwist M hu m) ↔ Module.Finite ℤ_[p]⟦X⟧ M := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨s, hs⟩ := h.fg_top
    refine ⟨⟨s.image TateTwist.val, eq_top_iff.mpr fun x _ ↦ Submodule.span_induction
      (p := fun z _ ↦ z.val ∈ Submodule.span ℤ_[p]⟦X⟧ (s.image TateTwist.val : Set M))
      (fun _ ha ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun F _ _ ha ↦ Submodule.smul_mem _ (tateTwistAlgEquiv hu m F) ha)
      (show (⟨x⟩ : TateTwist M hu m) ∈ Submodule.span ℤ_[p]⟦X⟧ (s : Set _) from hs ▸ trivial)⟩⟩
  · obtain ⟨s, hs⟩ := h.fg_top
    let s' : Finset (TateTwist M hu m) := s.image TateTwist.mk
    let T : Submodule ℤ_[p]⟦X⟧ (TateTwist M hu m) := Submodule.span ℤ_[p]⟦X⟧ (s' : Set _)
    refine ⟨⟨s', eq_top_iff.mpr fun x _ ↦ Submodule.span_induction
      (p := fun y _ ↦ (⟨y⟩ : TateTwist M hu m) ∈ T)
      (fun _ ha ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
      (Submodule.zero_mem T) (fun _ _ _ _ ha hb ↦ Submodule.add_mem T ha hb)
      (fun F y _ ha ↦ by
        rw [show (⟨F • y⟩ : TateTwist M hu m) = (tateTwistAlgEquiv hu m).symm F • ⟨y⟩ from
          TateTwist.ext (by simp)]
        exact Submodule.smul_mem T _ ha)
      (show x.val ∈ Submodule.span ℤ_[p]⟦X⟧ (s : Set M) from hs ▸ trivial)⟩⟩

/-- Torsion over $\Lambda$ is invariant under Tate twist. -/
theorem tateTwist_isTorsion_iff :
    Module.IsTorsion ℤ_[p]⟦X⟧ (TateTwist M hu m) ↔ Module.IsTorsion ℤ_[p]⟦X⟧ M := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, hax⟩ := @h ⟨x⟩
    refine ⟨⟨tateTwistAlgEquiv hu m a, ?_⟩, congrArg TateTwist.val hax⟩
    rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
    exact fun h0 ↦ ha ((tateTwistAlgEquiv hu m).injective (h0.trans (map_zero _).symm))
  · obtain ⟨⟨a, ha⟩, hax⟩ := @h x.val; change a • x.val = 0 at hax
    refine ⟨⟨(tateTwistAlgEquiv hu m).symm a, ?_⟩, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
      exact fun h0 ↦ ha ((tateTwistAlgEquiv hu m).symm.injective (h0.trans (map_zero _).symm))
    · apply TateTwist.ext
      change (tateTwistAlgEquiv hu m ((tateTwistAlgEquiv hu m).symm a)) • x.val = 0
      simpa using hax

/-- Characteristic ideal of a Tate twist:
$\mathrm{char}_\Lambda(M(m)) = \tau_{u^m}^{-1}(\mathrm{char}_\Lambda(M))$. -/
theorem tateTwist_charIdeal :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (TateTwist M hu m) =
      (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M).comap (tateTwistAlgEquiv hu m).toRingHom := by
  have : RingHomInvPair (tateTwistAlgEquiv hu m).toRingHom
      (tateTwistAlgEquiv hu m).symm.toRingHom :=
    ⟨RingHom.ext fun x ↦ (tateTwistAlgEquiv hu m).left_inv x,
     RingHom.ext fun x ↦ (tateTwistAlgEquiv hu m).right_inv x⟩
  have : RingHomInvPair (tateTwistAlgEquiv hu m).symm.toRingHom
      (tateTwistAlgEquiv hu m).toRingHom :=
    ⟨RingHom.ext fun x ↦ (tateTwistAlgEquiv hu m).right_inv x,
     RingHom.ext fun x ↦ (tateTwistAlgEquiv hu m).left_inv x⟩
  let e : TateTwist M hu m ≃ₛₗ[(tateTwistAlgEquiv hu m).toRingHom] M :=
    { toFun := TateTwist.val, invFun := TateTwist.mk, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact LinearEquiv.charIdeal_eq_comap e
end TateTwistModuleAPI
end TateTwistAutomorphism

/-! ### 4. Tate's Hochschild–Serre Descent Exact Sequences via Mapping Cone of $X$ -/

universe u
section TateDescentComplex
variable (p : ℕ) [Fact p.Prime]
/-- A $\mathbb{Z}$-graded cochain complex of $\Lambda$-modules with compatible
$\mathbb{Z}_p$-module structures. -/
structure IwasawaCochainComplex : Type (u + 1) where
  /-- Cochain module in degree $n \in \mathbb{Z}$. -/
  obj : ℤ → Type u
  /-- Additive group structure in each degree. -/
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  /-- $\mathbb{Z}_p$-module structure in each degree. -/
  [modulePadic : ∀ n, Module ℤ_[p] (obj n)]
  /-- $\Lambda$-module structure in each degree. -/
  [moduleLambda : ∀ n, Module ℤ_[p]⟦X⟧ (obj n)]
  /-- Scalar tower compatibility between $\mathbb{Z}_p$ and $\Lambda$. -/
  [isScalarTower : ∀ n, IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (obj n)]
  /-- Coboundary differential $d^n : C^n \to C^{n+1}$. -/
  d : ∀ n, obj n →ₗ[ℤ_[p]⟦X⟧] obj (n + 1)
  /-- Cochain complex condition $d^{n+1} \circ d^n = 0$. -/
  d_comp_d : ∀ n (x : obj n), d (n + 1) (d n x) = 0
attribute [instance] IwasawaCochainComplex.addCommGroup IwasawaCochainComplex.modulePadic
  IwasawaCochainComplex.moduleLambda IwasawaCochainComplex.isScalarTower
variable {p}
private def objShiftEquiv (C : IwasawaCochainComplex p) {i j : ℤ} (h : i = j) :
    C.obj i ≃ₗ[ℤ_[p]⟦X⟧] C.obj j := by subst h; exact LinearEquiv.refl _ _

private def dShift (C : IwasawaCochainComplex p) {i j : ℤ} (h : i + 1 = j) :
    C.obj i →ₗ[ℤ_[p]⟦X⟧] C.obj j := (objShiftEquiv C h).toLinearMap.comp (C.d i)

private theorem dShift_objShiftEquiv (C : IwasawaCochainComplex p) {i j k : ℤ}
    (hij : i = j) (hjk : j + 1 = k) (w : C.obj i) :
    dShift C hjk (objShiftEquiv C hij w) = dShift C (hij ▸ hjk) w := by subst hij; subst hjk; rfl

private theorem d_dShift (C : IwasawaCochainComplex p) {i j : ℤ} (h : i + 1 = j) (w : C.obj i) :
    C.d j (dShift C h w) = 0 := by subst h; exact C.d_comp_d i w

/-- Incoming differential $d^{k-1} : C^{k-1} \to \ker(d^k)$. -/
def incomingCoboundaryMap (C : IwasawaCochainComplex p) (k : ℤ) :
    C.obj (k - 1) →ₗ[ℤ_[p]⟦X⟧] LinearMap.ker (C.d k) :=
  { toFun := fun w ↦ ⟨dShift C (sub_add_cancel k 1) w, d_dShift C (sub_add_cancel k 1) w⟩,
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _),
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

/-- The $k$-th cohomology $\Lambda$-module $H^k(C) = \ker(d^k) / \mathrm{im}(d^{k-1})$. -/
abbrev cohom (C : IwasawaCochainComplex p) (k : ℤ) :=
  LinearMap.ker (C.d k) ⧸ LinearMap.range (incomingCoboundaryMap C k)

/-- Quotient projection from $k$-cocycles to $H^k(C)$. -/
def cohomMk (C : IwasawaCochainComplex p) (k : ℤ) (x : LinearMap.ker (C.d k)) : cohom C k :=
  Submodule.Quotient.mk x

/-- Definitional characterization of `cohomMk` as the quotient projection. -/
theorem cohomMk_def (C : IwasawaCochainComplex p) (k : ℤ) (x : LinearMap.ker (C.d k)) :
    cohomMk C k x = Submodule.Quotient.mk x := by rw [cohomMk]

private theorem cohomMk_eq_zero_iff_of_eq (C : IwasawaCochainComplex p) {m k : ℤ}
    (h : m + 1 = k) (x : LinearMap.ker (C.d k)) :
    cohomMk C k x = 0 ↔ ∃ w : C.obj m, dShift C h w = x.1 := by
  subst h; rw [cohomMk, Submodule.Quotient.mk_eq_zero]
  have hm : m + 1 - 1 = m := add_sub_cancel_right m 1
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨objShiftEquiv C hm w, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨objShiftEquiv C hm.symm w, Subtype.ext ?_⟩⟩
  · rw [dShift_objShiftEquiv C hm rfl w]; exact congrArg Subtype.val hw
  · change dShift C (sub_add_cancel (m + 1) 1) (objShiftEquiv C hm.symm w) = x.1
    rw [dShift_objShiftEquiv C hm.symm (sub_add_cancel (m + 1) 1) w]; exact hw

/-- Vanishing criterion in $H^{k+1}(C)$: $[y] = 0 \iff \exists u \in C^k,\, d^k u = y$. -/
theorem cohomMk_succ_eq_zero_iff (C : IwasawaCochainComplex p) (k : ℤ)
    (y : LinearMap.ker (C.d (k + 1))) :
    cohomMk C (k + 1) y = 0 ↔ ∃ u : C.obj k, C.d k u = y.1 := cohomMk_eq_zero_iff_of_eq C rfl y

/-- Range characterization of `incomingCoboundaryMap` at degree $k + 1$. -/
theorem mem_range_incomingCoboundaryMap_succ_iff (C : IwasawaCochainComplex p) (k : ℤ)
    (y : LinearMap.ker (C.d (k + 1))) :
    y ∈ LinearMap.range (incomingCoboundaryMap C (k + 1)) ↔ ∃ u : C.obj k, C.d k u = y.1 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← cohomMk_def, cohomMk_succ_eq_zero_iff]

/-- The **Tate descent complex** $\mathrm{Cone}(X : C \to C)$ with degree-$n$ module
$C^n \times C^{n+1}$ and differential $d(x, y) = (d^n x + X \cdot y,\; -d^{n+1} y)$. -/
@[expose] def tateDescentComplex (C : IwasawaCochainComplex p) : IwasawaCochainComplex p where
  obj n := C.obj n × C.obj (n + 1)
  d n :=
    { toFun := fun xy ↦ (C.d n xy.1 + (PowerSeries.X : ℤ_[p]⟦X⟧) • xy.2, -C.d (n + 1) xy.2),
      map_add' := fun _ _ ↦ Prod.ext (by simp [map_add, smul_add]; abel) (by simp [map_add]; abel),
      map_smul' := fun F _ ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add,
          smul_comm F (PowerSeries.X : ℤ_[p]⟦X⟧)])
        (by simp [map_smul]) }
  d_comp_d n xy := Prod.ext
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, C.d_comp_d, zero_add,
      smul_neg, add_neg_cancel, Prod.fst_zero])
    (by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_neg, C.d_comp_d, neg_zero, Prod.snd_zero])

private theorem dShift_tateDescent (C : IwasawaCochainComplex p) {m k : ℤ} (h : m + 1 = k)
    (w : C.obj m) (z : C.obj (m + 1)) :
    dShift (tateDescentComplex C) h (w, z) =
      (dShift C h w + (PowerSeries.X : ℤ_[p]⟦X⟧) • objShiftEquiv C h z,
        -C.d k (objShiftEquiv C h z)) := by subst h; rfl

/-- Canonical map $\iota_k : H^k(C)_\Gamma \to H^k(\mathrm{Cone}(X))$, $[[x]] \mapsto [(x, 0)]$. -/
def tateDescentIota (C : IwasawaCochainComplex p) (k : ℤ) :
    gammaCoinvariants p (cohom C k) →ₗ[ℤ_[p]⟦X⟧] cohom (tateDescentComplex C) k := by
  let f₀ : LinearMap.ker (C.d k) →ₗ[ℤ_[p]⟦X⟧] cohom (tateDescentComplex C) k :=
    { toFun := fun x ↦ cohomMk (tateDescentComplex C) k
        ⟨(x.1, 0), Prod.ext (by change C.d k x.1 + (PowerSeries.X : ℤ_[p]⟦X⟧) • 0 = 0; simp)
          (by change -C.d (k + 1) 0 = 0; simp)⟩,
      map_add' := fun _ _ ↦ by
        simp only [cohomMk, ← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact Prod.ext rfl (add_zero 0).symm,
      map_smul' := fun _ _ ↦ by
        simp only [cohomMk, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact Prod.ext rfl (smul_zero _).symm }
  let f₁ : cohom C k →ₗ[ℤ_[p]⟦X⟧] cohom (tateDescentComplex C) k :=
    Submodule.liftQ _ f₀ fun x ⟨w, hw⟩ ↦ by
      rw [LinearMap.mem_ker]; change cohomMk (tateDescentComplex C) k _ = 0
      rw [cohomMk_eq_zero_iff_of_eq (tateDescentComplex C) (sub_add_cancel k 1)]
      refine ⟨(w, 0), ?_⟩; rw [dShift_tateDescent C (sub_add_cancel k 1) w 0]
      have hval : dShift C (sub_add_cancel k 1) w = x.1 := congrArg Subtype.val hw
      exact Prod.ext (by simp [hval]) (by simp)
  exact Submodule.liftQ _ f₁ fun q ⟨c, _, hc⟩ ↦ by
    change (PowerSeries.X : ℤ_[p]⟦X⟧) • c = q at hc; subst hc
    refine Submodule.Quotient.induction_on _ c fun x ↦ ?_
    rw [LinearMap.mem_ker]; change cohomMk (tateDescentComplex C) k _ = 0
    rw [cohomMk_eq_zero_iff_of_eq (tateDescentComplex C) (sub_add_cancel k 1)]
    refine ⟨(0, (objShiftEquiv C (sub_add_cancel k 1)).symm x.1), ?_⟩
    rw [dShift_tateDescent C (sub_add_cancel k 1)]; exact Prod.ext (by simp) (by simp)

/-- Evaluation of `tateDescentIota` on a doubly-quotiented cocycle class. -/
theorem tateDescentIota_mk (C : IwasawaCochainComplex p) (k : ℤ)
    (x : LinearMap.ker (C.d k)) :
    tateDescentIota C k (Submodule.Quotient.mk (cohomMk C k x)) =
      cohomMk (tateDescentComplex C) k
        ⟨(x.1, 0), Prod.ext (by change C.d k x.1 + (PowerSeries.X : ℤ_[p]⟦X⟧) • 0 = 0; simp)
          (by change -C.d (k + 1) 0 = 0; simp)⟩ := by
  rw [tateDescentIota]; rfl

/-- Canonical map $\pi_k : H^k(\mathrm{Cone}(X)) \to H^{k+1}(C)^\Gamma$, $[(x, y)] \mapsto [y]$. -/
def tateDescentPi (C : IwasawaCochainComplex p) (k : ℤ) :
    cohom (tateDescentComplex C) k →ₗ[ℤ_[p]⟦X⟧] gammaInvariants p (cohom C (k + 1)) := by
  let g₀ : LinearMap.ker ((tateDescentComplex C).d k) →ₗ[ℤ_[p]⟦X⟧]
      gammaInvariants p (cohom C (k + 1)) :=
    { toFun := fun xy ↦
        ⟨cohomMk C (k + 1) ⟨xy.1.2, neg_eq_zero.mp (congrArg Prod.snd xy.2)⟩, by
          rw [mem_gammaInvariants_iff]
          change cohomMk C (k + 1) ⟨(PowerSeries.X : ℤ_[p]⟦X⟧) • xy.1.2, _⟩ = 0
          rw [cohomMk_succ_eq_zero_iff]; refine ⟨-xy.1.1, ?_⟩
          have h1 : C.d k xy.1.1 + (PowerSeries.X : ℤ_[p]⟦X⟧) • xy.1.2 = 0 :=
            congrArg Prod.fst xy.2
          rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h1).symm⟩,
      map_add' := fun _ _ ↦ Subtype.ext (by simp [cohomMk, ← Submodule.Quotient.mk_add]; rfl),
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [cohomMk, ← Submodule.Quotient.mk_smul]; rfl) }
  exact Submodule.liftQ _ g₀ fun xy ⟨⟨w, z⟩, hwz⟩ ↦ by
    rw [LinearMap.mem_ker]; apply Subtype.ext
    change cohomMk C (k + 1) _ = 0; rw [cohomMk_succ_eq_zero_iff]
    refine ⟨-objShiftEquiv C (sub_add_cancel k 1) z, ?_⟩
    have hEq : (dShift (tateDescentComplex C) (sub_add_cancel k 1) (w, z)).2 = xy.1.2 :=
      congrArg (fun t ↦ t.1.2) hwz
    rw [dShift_tateDescent C (sub_add_cancel k 1) w z] at hEq; rw [map_neg]; exact hEq

/-- Evaluation of `tateDescentPi` on a cone cocycle class. -/
theorem tateDescentPi_mk (C : IwasawaCochainComplex p) (k : ℤ)
    (xy : LinearMap.ker ((tateDescentComplex C).d k)) :
    (tateDescentPi C k (cohomMk (tateDescentComplex C) k xy) : cohom C (k + 1)) =
      cohomMk C (k + 1) ⟨xy.1.2, neg_eq_zero.mp (congrArg Prod.snd xy.2)⟩ := by
  rw [tateDescentPi]; rfl

/-- **Tate's Hochschild–Serre descent exact sequence**: for every $k \in \mathbb{Z}$,
$0 \to H^k(C)_\Gamma \xrightarrow{\iota_k} H^k(\mathrm{Cone}(X)) \xrightarrow{\pi_k}
H^{k+1}(C)^\Gamma \to 0$ is exact. -/
theorem tateDescent_exact_seq (C : IwasawaCochainComplex p) (k : ℤ) :
    Function.Injective ((tateDescentIota C k).restrictScalars ℤ_[p]) ∧
    Function.Exact ((tateDescentIota C k).restrictScalars ℤ_[p])
      ((tateDescentPi C k).restrictScalars ℤ_[p]) ∧
    Function.Surjective ((tateDescentPi C k).restrictScalars ℤ_[p]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    refine Submodule.Quotient.induction_on _ q (fun c hq ↦
      Submodule.Quotient.induction_on _ c (fun x hq ↦ ?_) hq) hq
    have h0 : cohomMk (tateDescentComplex C) k
        ⟨(x.1, 0), Prod.ext (by change C.d k x.1 + (X : ℤ_[p]⟦X⟧) • 0 = 0; simp)
          (by change -C.d (k + 1) 0 = 0; simp)⟩ = 0 := hq
    obtain ⟨⟨w, z⟩, hwz⟩ := (cohomMk_eq_zero_iff_of_eq (tateDescentComplex C)
      (sub_add_cancel k 1) _).mp h0
    rw [dShift_tateDescent C (sub_add_cancel k 1) w z] at hwz
    have hfst := congrArg Prod.fst hwz; have hsnd := congrArg Prod.snd hwz; simp only at hfst hsnd
    set z' : C.obj k := objShiftEquiv C (sub_add_cancel k 1) z; rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨cohomMk C k ⟨z', neg_eq_zero.mp hsnd⟩, Submodule.mem_top, ?_⟩
    change cohomMk C k ⟨(X : ℤ_[p]⟦X⟧) • z', _⟩ = cohomMk C k x
    rw [cohomMk, cohomMk, Submodule.Quotient.eq]; refine ⟨-w, Subtype.ext ?_⟩
    simp only [incomingCoboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, map_neg, Submodule.coe_sub]
    exact (show (X : ℤ_[p]⟦X⟧) • z' - x.1 = -dShift C (sub_add_cancel k 1) w by
      rw [← hfst]; abel).symm
  · intro q
    refine Submodule.Quotient.induction_on _ q fun xy ↦ ⟨fun hpi ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hy0 : cohomMk C (k + 1) ⟨xy.1.2, neg_eq_zero.mp (congrArg Prod.snd xy.2)⟩ = 0 :=
        congrArg Subtype.val hpi
      obtain ⟨z, hz⟩ := (cohomMk_succ_eq_zero_iff C k _).mp hy0
      have hdx' : C.d k (xy.1.1 + (X : ℤ_[p]⟦X⟧) • z) = 0 := by
        rw [map_add, map_smul, hz]; exact congrArg Prod.fst xy.2
      refine ⟨Submodule.Quotient.mk (cohomMk C k ⟨xy.1.1 + (X : ℤ_[p]⟦X⟧) • z, hdx'⟩), ?_⟩
      change cohomMk (tateDescentComplex C) k _ = cohomMk (tateDescentComplex C) k xy
      rw [cohomMk, cohomMk, Submodule.Quotient.eq]
      refine ⟨(0, (objShiftEquiv C (sub_add_cancel k 1)).symm z), Subtype.ext ?_⟩
      change dShift (tateDescentComplex C) (sub_add_cancel k 1)
        (0, (objShiftEquiv C (sub_add_cancel k 1)).symm z) = _
      rw [dShift_tateDescent C (sub_add_cancel k 1)]
      refine Prod.ext ?_ ?_
      · change dShift C (sub_add_cancel k 1) 0 + (X : ℤ_[p]⟦X⟧) •
          objShiftEquiv C (sub_add_cancel k 1) ((objShiftEquiv C (sub_add_cancel k 1)).symm z) =
          (xy.1.1 + (X : ℤ_[p]⟦X⟧) • z) - xy.1.1
        simp
      · change -C.d k (objShiftEquiv C (sub_add_cancel k 1)
          ((objShiftEquiv C (sub_add_cancel k 1)).symm z)) = 0 - xy.1.2; simp [hz]
    · rw [← hc]
      exact Submodule.Quotient.induction_on _ c fun r ↦ Submodule.Quotient.induction_on _ r fun _ ↦
        Subtype.ext (Submodule.Quotient.mk_zero _)
  · intro z; obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.1
    have hXy : cohomMk C (k + 1) ⟨(X : ℤ_[p]⟦X⟧) • y.1, by
        rw [LinearMap.mem_ker, map_smul, y.2, smul_zero]⟩ = 0 := by
      have h := (mem_gammaInvariants_iff p).mp z.2; rw [← hy] at h; exact h
    obtain ⟨u, hu⟩ := (cohomMk_succ_eq_zero_iff C k _).mp hXy
    have hxy : (tateDescentComplex C).d k (-u, y.1) = 0 := Prod.ext
      (by change C.d k (-u) + (X : ℤ_[p]⟦X⟧) • y.1 = 0; rw [map_neg, hu]; simp)
      (by change -C.d (k + 1) y.1 = 0; rw [LinearMap.mem_ker.mp y.2, neg_zero])
    exact ⟨cohomMk (tateDescentComplex C) k ⟨(-u, y.1), hxy⟩, Subtype.ext hy⟩

/-- **Degree-2 Tate descent isomorphism**: when $H^3(C) = 0$, $\iota_2$ induces
$H^2(C)_\Gamma \simeq_{\mathbb{Z}_p} H^2(\mathrm{Cone}(X))$. -/
def tateDescentDegreeTwoEquiv (C : IwasawaCochainComplex p) [Subsingleton (cohom C 3)] :
    gammaCoinvariants p (cohom C 2) ≃ₗ[ℤ_[p]] cohom (tateDescentComplex C) 2 := by
  have hseq := tateDescent_exact_seq C 2
  have : Subsingleton (cohom C (2 + 1)) := ‹Subsingleton (cohom C 3)›
  have : Subsingleton (gammaInvariants p (cohom C (2 + 1))) := gammaInvariants_of_subsingleton p _
  exact LinearEquiv.ofBijective ((tateDescentIota C 2).restrictScalars ℤ_[p])
    ⟨hseq.1, fun q ↦ (hseq.2.1 q).mp (Subsingleton.elim _ _)⟩

/-- Degreewise $m$-th Tate twist of an `IwasawaCochainComplex`. -/
@[expose] def tateTwistComplex (C : IwasawaCochainComplex p)
    {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) : IwasawaCochainComplex p where
  obj n := TateTwist (C.obj n) hu m
  d n := { toFun := fun x ↦ ⟨C.d n x.val⟩, map_add' := fun _ _ ↦ TateTwist.ext (map_add _ _ _),
           map_smul' := fun _ _ ↦ TateTwist.ext (map_smul _ _ _) }
  d_comp_d n x := TateTwist.ext (C.d_comp_d n x.val)

/-- Cohomology commutes with degreewise Tate twists:
$H^k(C(m)) \simeq_{\Lambda} H^k(C)(m)$ for every $k, m \in \mathbb{Z}$. -/
def tateTwistComplexCohomEquiv (C : IwasawaCochainComplex p)
    {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    cohom (tateTwistComplex C hu m) k ≃ₗ[ℤ_[p]⟦X⟧] TateTwist (cohom C k) hu m := by
  have hshift : ∀ {i j : ℤ} (h : i + 1 = j) (w : TateTwist (C.obj i) hu m),
      (dShift (tateTwistComplex C hu m) h w).val = dShift C h w.val := by
    intro _ _ h _; subst h; rfl
  let kerEquiv : LinearMap.ker ((tateTwistComplex C hu m).d k) ≃ₗ[ℤ_[p]⟦X⟧]
      TateTwist (LinearMap.ker (C.d k)) hu m :=
    { toFun := fun x ↦ ⟨⟨x.1.val, congrArg TateTwist.val x.2⟩⟩,
      invFun := fun y ↦ ⟨⟨y.val.1⟩, TateTwist.ext y.val.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toTw : cohom (tateTwistComplex C hu m) k →ₗ[ℤ_[p]⟦X⟧] TateTwist (cohom C k) hu m :=
    Submodule.liftQ _
      { toFun := fun x ↦ ⟨cohomMk C k (kerEquiv x).val⟩,
        map_add' := fun a b ↦ TateTwist.ext (by
          change Submodule.Quotient.mk ((kerEquiv a).val + (kerEquiv b).val) =
            Submodule.Quotient.mk (kerEquiv a).val + Submodule.Quotient.mk (kerEquiv b).val
          exact Submodule.Quotient.mk_add _),
        map_smul' := fun F x ↦ TateTwist.ext (by
          change Submodule.Quotient.mk (tateTwistAlgEquiv hu m F • (kerEquiv x).val) =
            tateTwistAlgEquiv hu m F • Submodule.Quotient.mk (kerEquiv x).val
          exact Submodule.Quotient.mk_smul _ (tateTwistAlgEquiv hu m F) (kerEquiv x).val) }
      fun x ⟨w, hw⟩ ↦ by
        rw [LinearMap.mem_ker]; apply TateTwist.ext; change cohomMk C k _ = 0
        rw [cohomMk_eq_zero_iff_of_eq C (sub_add_cancel k 1)]
        exact ⟨w.val, (hshift (sub_add_cancel k 1) w).symm.trans (congrArg (fun t ↦ t.1.val) hw)⟩
  let fromTwLift : cohom C k →ₗ[ℤ_[p]] cohom (tateTwistComplex C hu m) k :=
    Submodule.liftQ ((LinearMap.range (incomingCoboundaryMap C k)).restrictScalars ℤ_[p])
      { toFun := fun x ↦ cohomMk (tateTwistComplex C hu m) k (kerEquiv.symm ⟨x⟩),
        map_add' := fun a b ↦ by
          change Submodule.Quotient.mk (kerEquiv.symm ⟨a⟩ + kerEquiv.symm ⟨b⟩) = _
          exact Submodule.Quotient.mk_add _,
        map_smul' := fun r x ↦ by
          change Submodule.Quotient.mk (r • kerEquiv.symm ⟨x⟩) = _
          exact Submodule.Quotient.mk_smul _ r (kerEquiv.symm ⟨x⟩) }
      fun x ⟨w, hw⟩ ↦ by
        rw [LinearMap.mem_ker]; change cohomMk (tateTwistComplex C hu m) k _ = 0
        rw [cohomMk_eq_zero_iff_of_eq (tateTwistComplex C hu m) (sub_add_cancel k 1)]
        exact ⟨⟨w⟩, TateTwist.ext ((hshift (sub_add_cancel k 1) ⟨w⟩).trans
          (congrArg Subtype.val hw))⟩
  let fromTw : TateTwist (cohom C k) hu m →ₗ[ℤ_[p]⟦X⟧] cohom (tateTwistComplex C hu m) k :=
    { toFun := fun q ↦ fromTwLift q.val, map_add' := fun a b ↦ map_add fromTwLift a.val b.val,
      map_smul' := fun F q ↦ by
        simp only [RingHom.id_apply, TateTwist.val_smul_lambda]
        refine Submodule.Quotient.induction_on _ q.val fun x ↦ ?_
        have hF : kerEquiv.symm ⟨tateTwistAlgEquiv hu m F • x⟩ = F • kerEquiv.symm ⟨x⟩ :=
          Subtype.ext (TateTwist.ext rfl)
        change Submodule.Quotient.mk (kerEquiv.symm ⟨tateTwistAlgEquiv hu m F • x⟩) =
          F • Submodule.Quotient.mk (kerEquiv.symm ⟨x⟩)
        rw [hF]; exact Submodule.Quotient.mk_smul _ F (kerEquiv.symm ⟨x⟩) }
  exact LinearEquiv.ofLinearMap toTw fromTw
    (LinearMap.ext fun ⟨q₀⟩ ↦ Submodule.Quotient.induction_on _ q₀ fun _ ↦ rfl)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
end TateDescentComplex

/-! ### 5. Iwasawa's Nakayama Torsion Criteria -/

section NakayamaTorsion
variable {p : ℕ} [Fact p.Prime]
/-- **Iwasawa torsion criterion via $\omega_n(X)$-quotients**: if a finitely generated
$\Lambda$-module $M$ has finite quotient $M / \omega_n(X) M$ for some $n$, then $M$ is
$\Lambda$-torsion. -/
theorem isTorsion_of_finite_omegaSeries_quotient {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    {n : ℕ} (hfin : Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) :
    Module.IsTorsion ℤ_[p]⟦X⟧ M := by
  let g := Iwasawa.omegaSeries p ℤ_[p] n
  let c : ℤ_[p] := (Nat.card (QuotSMulTop g M) : ℤ_[p])
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsmul : ∀ m : M, c • m ∈ g • (⊤ : Submodule ℤ_[p]⟦X⟧ M) := fun m ↦ by
    have h0 : c • (Submodule.Quotient.mk m : QuotSMulTop g M) = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; exact card_nsmul_eq_zero'
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  let P : Ideal ℤ_[p]⟦X⟧ := Ideal.span {(X : ℤ_[p]⟦X⟧)}
  have hP_ker : RingHom.ker (constantCoeff (R := ℤ_[p])) = P := ker_constantCoeff_eq_span_X p
  have hP_prime : P.IsPrime := hP_ker ▸ RingHom.ker_isPrime _
  let S := P.primeCompl
  have hcS : (C c : ℤ_[p]⟦X⟧) ∈ S := by
    rw [Ideal.mem_primeCompl_iff, ← hP_ker, RingHom.mem_ker, constantCoeff_C]; exact hc0
  have hgP : g ∈ P := by
    rw [← hP_ker, RingHom.mem_ker]; exact Iwasawa.constantCoeff_omegaSeries p ℤ_[p] n
  let Rₚ := Localization.AtPrime P
  have htop : (⊤ : Submodule Rₚ (LocalizedModule S M)) = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal Rₚ) _
      Module.Finite.fg_top
    · intro x _; induction x using LocalizedModule.induction_on with
      | h m s =>
        obtain ⟨y, _, hy⟩ := hsmul m
        have hcy : (⟨C c, hcS⟩ : S) • m = g • y := by
          change C c • m = g • y; rw [← algebraMap_eq, algebraMap_smul]; exact hy.symm
        rw [show LocalizedModule.mk m s =
            algebraMap ℤ_[p]⟦X⟧ Rₚ g • LocalizedModule.mk y (⟨C c, hcS⟩ * s) by
          rw [algebraMap_smul, LocalizedModule.smul'_mk, ← hcy,
            LocalizedModule.mk_cancel_common_left]]
        refine Submodule.smul_mem_smul ?_ trivial
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ]; exact Ideal.mem_map_of_mem _ hgP
    · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have : Subsingleton (LocalizedModule S M) :=
    subsingleton_of_forall_eq 0 fun x ↦ (Submodule.mem_bot Rₚ).mp (htop ▸ Submodule.mem_top)
  intro m
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)).mp
    (Subsingleton.elim _ 0)
  exact ⟨⟨u, mem_nonZeroDivisors_of_ne_zero fun hu0 ↦ u.2 (hu0 ▸ P.zero_mem)⟩, hu⟩

/-- **Exact-sequence closure for Iwasawa torsion**: in an exact sequence
$X_S \xrightarrow{f} H^2_{\mathrm{Iw}} \xrightarrow{g} B_S$, if $X_S$ and $B_S$ are torsion,
then so is $H^2_{\mathrm{Iw}}$. -/
theorem isTorsion_h2Iw_of_exact_boundary {X_S H2_Iw B_S : Type*}
    [AddCommGroup X_S] [Module ℤ_[p]⟦X⟧ X_S] [AddCommGroup H2_Iw] [Module ℤ_[p]⟦X⟧ H2_Iw]
    [AddCommGroup B_S] [Module ℤ_[p]⟦X⟧ B_S]
    {f : X_S →ₗ[ℤ_[p]⟦X⟧] H2_Iw} {g : H2_Iw →ₗ[ℤ_[p]⟦X⟧] B_S} (hfg : Function.Exact f g)
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_S) (hB : Module.IsTorsion ℤ_[p]⟦X⟧ B_S) :
    Module.IsTorsion ℤ_[p]⟦X⟧ H2_Iw := fun y ↦ by
  obtain ⟨⟨b, hb⟩, hby⟩ := @hB (g y); change b • g y = 0 at hby
  obtain ⟨x, hx⟩ := (hfg (b • y)).mp (by rw [map_smul, hby])
  obtain ⟨⟨a, ha⟩, hax⟩ := @hX x; change a • x = 0 at hax
  refine ⟨⟨a * b, Submonoid.mul_mem _ ha hb⟩, ?_⟩
  change (a * b) • y = 0; rw [mul_smul, ← hx, ← map_smul, hax, map_zero]

/-- **Nakayama vanishing for all Tate twists**: if a finitely generated $\Lambda$-module $M$
satisfies $M_\Gamma = 0$, then $M = 0$ and $M(m)_\Gamma = M(m)^\Gamma = 0$ for all
$m \in \mathbb{Z}$. -/
theorem subsingleton_tateTwist_of_subsingleton_gammaCoinvariants {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Subsingleton (gammaCoinvariants p M)]
    {u : ℤ_[p]ˣ} (hu : u ∈ TauCeti.unitsPrincipal p 1) :
    Subsingleton M ∧
      (∀ m : ℤ, Subsingleton (gammaCoinvariants p (TateTwist M hu m))) ∧
      (∀ m : ℤ, Subsingleton (gammaInvariants p (TateTwist M hu m))) := by
  have hbot : (⊥ : Submodule ℤ_[p]⟦X⟧ M) = ⊤ := eq_top_iff.mpr <|
    Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {(X : ℤ_[p]⟦X⟧)})
      Module.Finite.fg_top
      (by rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
            Ideal.span_singleton_le_iff_mem,
            TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
            Ideal.mem_comap, constantCoeff_X]; exact (IsLocalRing.maximalIdeal ℤ_[p]).zero_mem)
      (by rw [bot_sup_eq, Submodule.ideal_span_singleton_smul]
          exact (Submodule.Quotient.subsingleton_iff.mp inferInstance).symm.le)
  have hM : Subsingleton M :=
    subsingleton_of_forall_eq 0 fun m ↦ (Submodule.mem_bot ℤ_[p]⟦X⟧).mp (hbot.symm ▸ trivial)
  have hTw : ∀ m : ℤ, Subsingleton (TateTwist M hu m) :=
    fun _ ↦ ⟨fun a b ↦ TateTwist.ext (Subsingleton.elim a.val b.val)⟩
  exact ⟨hM, fun m ↦ have := hTw m; gammaCoinvariants_of_subsingleton p (TateTwist M hu m),
    fun m ↦ have := hTw m; gammaInvariants_of_subsingleton p (TateTwist M hu m)⟩
end NakayamaTorsion

/-! ### 6. Instantiated Non-Vacuity Witnesses -/

section NonVacuityWitnesses
variable (p : ℕ) [Fact p.Prime]
/-- The explicit principal unit $1 + p \in U_1(\mathbb{Z}_p)$. -/
def oneAddPPrincipalUnit : TauCeti.unitsPrincipal p 1 :=
  TauCeti.unitsPrincipalMk one_ne_zero (v := 1 + (p : ℤ_[p])) (by simp)

/-- Underlying $\mathbb{Z}_p$-value of `oneAddPPrincipalUnit`. -/
@[simp] theorem coe_oneAddPPrincipalUnit :
    ((oneAddPPrincipalUnit p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) := by
  rw [oneAddPPrincipalUnit]; exact TauCeti.coe_unitsPrincipalMk one_ne_zero _

/-- Non-triviality witness for `twistAlgEquiv`: for $u = 1 + p$, $\tau_u(X) \neq X$. -/
theorem twistAlgEquiv_oneAddP_ne_X :
    twistAlgEquiv (oneAddPPrincipalUnit p).2 (X : ℤ_[p]⟦X⟧) ≠ X := by
  intro h; have hc := congrArg constantCoeff h
  simp only [twistAlgEquiv_X, map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero,
    add_zero, coe_oneAddPPrincipalUnit, add_sub_cancel_left] at hc
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hc

/-- Explicit computation of twisted $\Gamma$-coinvariants on $\Lambda / (X)$: for $u = 1 + p$
and $m = -1$, $(\Lambda/(X))(-1)_\Gamma \simeq_{\mathbb{Z}_p} \mathbb{Z}_p / (p)$. -/
private theorem tateTwist_augmentation_coinvariants_witness :
    Nonempty (gammaCoinvariants p
      (TateTwist (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) (oneAddPPrincipalUnit p).2 (-1)) ≃ₗ[ℤ_[p]]
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) ∧
    Nontrivial (gammaCoinvariants p
      (TateTwist (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) (oneAddPPrincipalUnit p).2 (-1))) ∧
    Finite (gammaCoinvariants p
      (TateTwist (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) (oneAddPPrincipalUnit p).2 (-1))) := by
  let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}
  let e₁ := tateTwistGammaCoinvariantsEquiv (M := M) (oneAddPPrincipalUnit p).2 (-1)
  have huval : (((oneAddPPrincipalUnit p : ℤ_[p]ˣ)⁻¹ ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
      (p : ℤ_[p]) := by simp [inv_inv]
  let S : Submodule ℤ_[p] M :=
    ((X - C ((((oneAddPPrincipalUnit p : ℤ_[p]ˣ)⁻¹ ^ (-1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) - 1) : ℤ_[p]⟦X⟧) •
      (⊤ : Submodule ℤ_[p]⟦X⟧ M)).restrictScalars ℤ_[p]
  have hS : S.map (quotMulXEquivPadicInt p).toLinearEquiv.toLinearMap =
      Ideal.span {(p : ℤ_[p])} := by
    ext r
    simp only [Submodule.mem_map, S, huval, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      LinearEquiv.coe_toLinearMap]
    refine ⟨?_, fun ⟨c, hc⟩ ↦ hc ▸ ⟨(X - C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) • Ideal.Quotient.mk _ (C (-c)),
      ⟨Ideal.Quotient.mk _ (C (-c)), Submodule.mem_top, rfl⟩, by
      change quotMulXEquivPadicInt p (Ideal.Quotient.mk _ ((X - C (p : ℤ_[p])) * C (-c))) = _
      simp⟩⟩
    rintro ⟨w, ⟨y, _, hy⟩, rfl⟩
    change (X - C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) • y = w at hy; subst hy
    refine Quotient.inductionOn' y fun F ↦ ⟨-F.constantCoeff, ?_⟩
    change quotMulXEquivPadicInt p (Ideal.Quotient.mk _ ((X - C (p : ℤ_[p])) * F)) = _
    simp [mul_comm]
  let e := e₁.trans (Submodule.Quotient.equiv S (Ideal.span {(p : ℤ_[p])})
    (quotMulXEquivPadicInt p).toLinearEquiv hS)
  have hZMod : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃+* ZMod p := by
    have h := PadicInt.quotientSpanPowEquivZMod (p := p) 1; rw [pow_one, pow_one] at h; exact h
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  have : Nontrivial (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := hZMod.toEquiv.nontrivial
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    PadicInt.finite_quotient_span (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact ⟨⟨e⟩, e.toEquiv.nontrivial, Finite.of_equiv _ e.symm.toEquiv⟩

/-- Degree-$n$ module of the witness complex: $\Lambda$ in $1$, $\Lambda/(X)$ in $2$, else $0$. -/
abbrev witnessObj : ℤ → Type
  | 1 => ℤ_[p]⟦X⟧
  | 2 => ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}
  | _ => PUnit

instance instWitnessAddCommGroup : ∀ n : ℤ, AddCommGroup (witnessObj p n)
  | 1 => inferInstanceAs (AddCommGroup ℤ_[p]⟦X⟧)
  | 2 => inferInstanceAs (AddCommGroup (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}))
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

instance instWitnessModulePadic : ∀ n : ℤ, Module ℤ_[p] (witnessObj p n)
  | 1 => inferInstanceAs (Module ℤ_[p] ℤ_[p]⟦X⟧)
  | 2 => inferInstanceAs (Module ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}))
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => inferInstanceAs (Module ℤ_[p] PUnit)

instance instWitnessModuleLambda : ∀ n : ℤ, Module ℤ_[p]⟦X⟧ (witnessObj p n)
  | 1 => inferInstanceAs (Module ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)
  | 2 => inferInstanceAs (Module ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}))
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => inferInstanceAs (Module ℤ_[p]⟦X⟧ PUnit)

instance instWitnessIsScalarTower : ∀ n : ℤ, IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (witnessObj p n)
  | 1 => inferInstanceAs (IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)
  | 2 => inferInstanceAs (IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}))
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ =>
      inferInstanceAs (IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ PUnit)

/-- Concrete nontrivial `IwasawaCochainComplex` with $H^1 = \Lambda$, $H^2 = \Lambda/(X)$,
$H^3 = 0$. -/
@[expose] def witnessIwasawaComplex : IwasawaCochainComplex.{0} p :=
  { obj := witnessObj p, d := fun _ ↦ 0, d_comp_d := fun _ _ ↦ rfl }

/-- Explicit instantiation of `tateDescent_exact_seq` and `tateDescentDegreeTwoEquiv` on
`witnessIwasawaComplex`. -/
theorem witnessIwasawaComplex_descent :
    Subsingleton (cohom (witnessIwasawaComplex p) 3) ∧
    (Function.Injective ((tateDescentIota (witnessIwasawaComplex p) 1).restrictScalars ℤ_[p]) ∧
      Function.Exact ((tateDescentIota (witnessIwasawaComplex p) 1).restrictScalars ℤ_[p])
        ((tateDescentPi (witnessIwasawaComplex p) 1).restrictScalars ℤ_[p]) ∧
      Function.Surjective ((tateDescentPi (witnessIwasawaComplex p) 1).restrictScalars ℤ_[p])) ∧
    Nontrivial (cohom (tateDescentComplex (witnessIwasawaComplex p)) 2) := by
  have h3 : Subsingleton (cohom (witnessIwasawaComplex p) 3) := by
    have : Subsingleton ((witnessIwasawaComplex p).obj 3) := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (LinearMap.ker ((witnessIwasawaComplex p).d 3)) := inferInstance
    exact inferInstance
  have hseq1 := tateDescent_exact_seq (witnessIwasawaComplex p) 1
  have e2 := tateDescentDegreeTwoEquiv (witnessIwasawaComplex p)
  have hnt2 : Nontrivial (gammaCoinvariants p (cohom (witnessIwasawaComplex p) 2)) := by
    have hX0 : ∀ x : cohom (witnessIwasawaComplex p) 2, (X : ℤ_[p]⟦X⟧) • x = 0 := fun q ↦
      Submodule.Quotient.induction_on _ q fun x ↦ by
        change Submodule.Quotient.mk ((X : ℤ_[p]⟦X⟧) • x) = 0
        have hx0 : (X : ℤ_[p]⟦X⟧) • x = 0 := Subtype.ext <| by
          change (X : ℤ_[p]⟦X⟧) • (x.1 : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = 0
          refine Submodule.Quotient.induction_on _
            (x.1 : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) fun F ↦ ?_
          change Submodule.Quotient.mk (p := Ideal.span {(X : ℤ_[p]⟦X⟧)}) ((X : ℤ_[p]⟦X⟧) * F) = 0
          rw [Submodule.Quotient.mk_eq_zero]; exact Ideal.mul_mem_right F _ (Ideal.subset_span rfl)
        rw [hx0, Submodule.Quotient.mk_zero]
    let x1 : (witnessIwasawaComplex p).obj 2 :=
      Ideal.Quotient.mk (Ideal.span {(X : ℤ_[p]⟦X⟧)}) (1 : ℤ_[p]⟦X⟧)
    refine ⟨⟨Submodule.Quotient.mk (cohomMk (witnessIwasawaComplex p) 2 ⟨x1, rfl⟩), 0, fun hq ↦ ?_⟩⟩
    obtain ⟨c, _, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    change (X : ℤ_[p]⟦X⟧) • c = _ at hc; rw [hX0 c] at hc
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc.symm
    have hxw : (x1 : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = 0 :=
      (congrArg Subtype.val hw).symm.trans (by
        change objShiftEquiv (witnessIwasawaComplex p) (sub_add_cancel 2 1) 0 = 0; exact map_zero _)
    have h10 : quotMulXEquivPadicInt p (x1 : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = 0 :=
      hxw ▸ map_zero (quotMulXEquivPadicInt p)
    have h11 : quotMulXEquivPadicInt p (x1 : ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = 1 := by
      change quotMulXEquivPadicInt p (Ideal.Quotient.mk _ (1 : ℤ_[p]⟦X⟧)) = 1
      rw [quotMulXEquivPadicInt_mk, map_one]
    exact one_ne_zero (h11.symm.trans h10)
  exact ⟨h3, hseq1, e2.symm.toEquiv.nontrivial⟩
end NonVacuityWitnesses
end
end PaperLib.Iwasawa.TateDescent
