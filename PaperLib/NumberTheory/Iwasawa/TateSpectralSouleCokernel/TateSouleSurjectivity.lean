module

public import PaperLib.NumberTheory.Iwasawa.TateSpectralSouleCokernel.CyclotomicUnitDescent
public import PaperLib.NumberTheory.Iwasawa.TateSpectralSouleCokernel.IwasawaTateDescent
public import PaperLib.NumberTheory.Iwasawa.TateSpectralSouleCokernel.SouleFiniteCokernel
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Teichmuller

import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.Tactic.IntervalCases
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Twisted Tate Descent, Soulé's Chern Character Surjectivity, and Arithmetic Witnesses

Under standard Lean axioms, this capstone module synthesizes twisted Tate Hochschild–Serre
descent, $\Delta$-isotypic decomposition for $G_\infty = \Delta \times \Gamma$, the master
six-way TFAE finiteness criterion over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, Soulé's
Chern-character finite-cokernel and exact surjectivity theorems in degrees $1$ and $2$,
unconditional Bernoulli regularity for odd primes $p \le 31$ and irregularity at $p = 37$,
and fully instantiated regular and irregular ($p = 37$) equivariant cochain-complex witnesses.

## Main declarations

1. **Twisted Tate descent and $\Delta$-isotypic subcomplexes**:
   `twistedTateDescentIota`, `twistedTateDescentPi`, `twisted_tateDescent_shortExact`,
   `twistedTateDescentDegreeTwoEquiv`, `DeltaEquivariantComplex`, `isotypicComplex`,
   `isotypicComplexCohomEquiv`, `isotypic_twisted_tateDescent_shortExact`,
   `isotypicTwistedTateDescentDegreeTwoEquiv`, `CharActionModule`,
   `subsingleton_isotypicSubmodule_charActionModule_of_ne`.
2. **Master six-way TFAE finiteness criterion and Soulé finiteness ($i \ge 2$)**:
   `isTorsion_h2_of_exact_boundary`, `tfae_finite_tateDescent_h2`,
   `finite_exceptional_h2_weights`, `finite_h2_of_h1_rank_eq`,
   `subsingleton_h2_of_not_dvd_card`.
3. **Synthesis with Soulé's Chern character descent**:
   `mkSouleChernDescent`, `soule_finite_coker_and_baseChange_surjective`,
   `soule_finite_coker_for_cofinitely_many_weights`, `soule_regular_exact_surjectivity`,
   `soule_surjective_chern_h2`.
4. **Bernoulli regularity ($p \le 31$), irregularity ($p = 37$), and instantiated witnesses**:
   `IsBernoulliRegularPrime`, `regular_odd_primes_le_31`, `classNumber_cyclotomicField_five`,
   `surjective_modPowQuot_cyclotomicField_five`, `bernoulli_32_eq`, `dvd_bernoulli_32_num_37`,
   `not_dvd_bernoulli_32_den_37`, `not_isBernoulliRegularPrime_37`,
   `not_dvd_bernoulli_even_ne_32_37`, `regularPrimeWitnessComplex`, `teichmullerUnitHom`,
   `irregular37Complex`, `irregular37Complex_weight32_properties`,
   `irregular37Complex_regular_weights_3_5_7`.
-/

public section

universe u v w

namespace PaperLib.Iwasawa.TateSoule
noncomputable section

open PowerSeries NumberField
open PaperLib.Iwasawa.TateDescent PaperLib.Iwasawa.SouleCokernel
  PaperLib.Iwasawa.CyclotomicDescent
open scoped PowerSeries Pointwise TensorProduct NumberField PaperLib.Iwasawa.SouleCokernel

/-! ### 1. Twisted Tate Descent and $\Delta$-Isotypic Subcomplexes -/

section TwistedTateDescent
variable {p : ℕ} [Fact p.Prime]
/-- Twisted Tate descent injection
$\iota_{k,m} : H^k(C)(m)_\Gamma \to H^k(\mathrm{Cone}(X)(C(m)))$. -/
def twistedTateDescentIota (C : IwasawaCochainComplex.{u} p)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    gammaCoinvariants p (TateTwist (cohom C k) hu m) →ₗ[ℤ_[p]]
      cohom (tateDescentComplex (tateTwistComplex C hu m)) k :=
  ((tateDescentIota (tateTwistComplex C hu m) k).comp
    (gammaCoinvariantsMap p
      (tateTwistComplexCohomEquiv C hu m k).symm.toLinearMap)).restrictScalars ℤ_[p]
/-- Definitional expansion of `twistedTateDescentIota`. -/
theorem twistedTateDescentIota_def (C : IwasawaCochainComplex.{u} p)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    twistedTateDescentIota C hu m k =
      ((tateDescentIota (tateTwistComplex C hu m) k).comp
        (gammaCoinvariantsMap p
          (tateTwistComplexCohomEquiv C hu m k).symm.toLinearMap)).restrictScalars ℤ_[p] := by
  rw [twistedTateDescentIota]
/-- Twisted Tate descent surjection
$\pi_{k,m} : H^k(\mathrm{Cone}(X)(C(m))) \to H^{k+1}(C)(m)^\Gamma$. -/
def twistedTateDescentPi (C : IwasawaCochainComplex.{u} p)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    cohom (tateDescentComplex (tateTwistComplex C hu m)) k →ₗ[ℤ_[p]]
      gammaInvariants p (TateTwist (cohom C (k + 1)) hu m) :=
  ((gammaInvariantsMap p (tateTwistComplexCohomEquiv C hu m (k + 1)).toLinearMap).comp
    (tateDescentPi (tateTwistComplex C hu m) k)).restrictScalars ℤ_[p]
/-- Definitional expansion of `twistedTateDescentPi`. -/
theorem twistedTateDescentPi_def (C : IwasawaCochainComplex.{u} p)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    twistedTateDescentPi C hu m k =
      ((gammaInvariantsMap p (tateTwistComplexCohomEquiv C hu m (k + 1)).toLinearMap).comp
        (tateDescentPi (tateTwistComplex C hu m) k)).restrictScalars ℤ_[p] := by
  rw [twistedTateDescentPi]
private def gammaCoinvariantsEquivOfLinearEquiv {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    (e : M ≃ₗ[ℤ_[p]⟦X⟧] N) :
    gammaCoinvariants p M ≃ₗ[ℤ_[p]⟦X⟧] gammaCoinvariants p N :=
  LinearEquiv.ofLinearMap (gammaCoinvariantsMap p e.toLinearMap)
    (gammaCoinvariantsMap p e.symm.toLinearMap)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, gammaCoinvariantsMap_mk,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, gammaCoinvariantsMap_mk,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])
private theorem gammaCoinvariantsEquivOfLinearEquiv_apply {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    (e : M ≃ₗ[ℤ_[p]⟦X⟧] N) (x : gammaCoinvariants p M) :
    gammaCoinvariantsEquivOfLinearEquiv (p := p) e x = gammaCoinvariantsMap p e.toLinearMap x :=
  rfl
private def gammaInvariantsEquivOfLinearEquiv {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    (e : M ≃ₗ[ℤ_[p]⟦X⟧] N) :
    gammaInvariants p M ≃ₗ[ℤ_[p]⟦X⟧] gammaInvariants p N :=
  LinearEquiv.ofLinearMap (gammaInvariantsMap p e.toLinearMap)
    (gammaInvariantsMap p e.symm.toLinearMap)
    (LinearMap.ext fun _ ↦ Subtype.ext (by simp))
    (LinearMap.ext fun _ ↦ Subtype.ext (by simp))
private theorem gammaInvariantsEquivOfLinearEquiv_apply {M N : Type*}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    (e : M ≃ₗ[ℤ_[p]⟦X⟧] N) (x : gammaInvariants p M) :
    gammaInvariantsEquivOfLinearEquiv (p := p) e x = gammaInvariantsMap p e.toLinearMap x :=
  rfl
private def tateTwistCongr {M N : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    (e : M ≃ₗ[ℤ_[p]⟦X⟧] N) : TateTwist M hu m ≃ₗ[ℤ_[p]⟦X⟧] TateTwist N hu m where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := TateTwist.ext (e.left_inv x.val)
  right_inv y := TateTwist.ext (e.right_inv y.val)
  map_add' x y := TateTwist.ext (map_add e x.val y.val)
  map_smul' F x := TateTwist.ext (by
    simp only [TateTwist.val_smul_lambda, RingHom.id_apply, map_smul])
/-- **Twisted Tate Hochschild–Serre descent short exact sequence**: for every $k, m \in \mathbb{Z}$,
$0 \to H^k(C)(m)_\Gamma \to H^k(\mathrm{Cone}(X)(C(m))) \to H^{k+1}(C)(m)^\Gamma \to 0$
is exact. -/
theorem twisted_tateDescent_shortExact (C : IwasawaCochainComplex.{u} p)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    Function.Injective (twistedTateDescentIota C hu m k) ∧
    Function.Exact (twistedTateDescentIota C hu m k) (twistedTateDescentPi C hu m k) ∧
    Function.Surjective (twistedTateDescentPi C hu m k) := by
  have hseq := tateDescent_exact_seq (tateTwistComplex C hu m) k
  let eCoinv := gammaCoinvariantsEquivOfLinearEquiv (p := p)
    (tateTwistComplexCohomEquiv C hu m k).symm
  let eInv := gammaInvariantsEquivOfLinearEquiv (p := p)
    (tateTwistComplexCohomEquiv C hu m (k + 1))
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact eCoinv.injective (hseq.1 (by simpa [twistedTateDescentIota_def, eCoinv,
      gammaCoinvariantsEquivOfLinearEquiv] using hxy))
  · intro y
    have hker : twistedTateDescentPi C hu m k y = 0 ↔
        (tateDescentPi (tateTwistComplex C hu m) k).restrictScalars ℤ_[p] y = 0 := by
      rw [twistedTateDescentPi_def]
      change eInv ((tateDescentPi (tateTwistComplex C hu m) k).restrictScalars ℤ_[p] y) = 0 ↔ _
      exact map_eq_zero_iff eInv eInv.injective
    rw [hker, hseq.2.1 y]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨eCoinv.symm z, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨eCoinv x, ?_⟩⟩
    · rw [twistedTateDescentIota_def]
      change ((tateDescentIota (tateTwistComplex C hu m) k).restrictScalars ℤ_[p])
        (eCoinv (eCoinv.symm z)) = y
      rw [eCoinv.apply_symm_apply]; exact hz
    · rw [twistedTateDescentIota_def] at hx; exact hx
  · intro z
    obtain ⟨y, hy⟩ := hseq.2.2 (eInv.symm z)
    refine ⟨y, ?_⟩
    rw [twistedTateDescentPi_def]
    change eInv ((tateDescentPi (tateTwistComplex C hu m) k).restrictScalars ℤ_[p] y) = z
    rw [hy, eInv.apply_symm_apply]
/-- **Twisted degree-$2$ Tate descent isomorphism**: when $H^3(C) = 0$,
$H^2(C)(m)_\Gamma \simeq_{\mathbb{Z}_p} H^2(\mathrm{Cone}(X)(C(m)))$. -/
def twistedTateDescentDegreeTwoEquiv (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) :
    gammaCoinvariants p (TateTwist (cohom C 2) hu m) ≃ₗ[ℤ_[p]]
      cohom (tateDescentComplex (tateTwistComplex C hu m)) 2 := by
  have hseq := twisted_tateDescent_shortExact C hu m 2
  have : Subsingleton (cohom C (2 + 1)) := ‹Subsingleton (cohom C 3)›
  have : Subsingleton (TateTwist (cohom C (2 + 1)) hu m) :=
    ⟨fun a b ↦ TateTwist.ext (Subsingleton.elim a.val b.val)⟩
  have : Subsingleton (gammaInvariants p (TateTwist (cohom C (2 + 1)) hu m)) :=
    gammaInvariants_of_subsingleton p _
  exact LinearEquiv.ofBijective (twistedTateDescentIota C hu m 2)
    ⟨hseq.1, fun q ↦ (hseq.2.1 q).mp (Subsingleton.elim _ _)⟩
/-- Evaluation of `twistedTateDescentDegreeTwoEquiv`. -/
@[simp] theorem twistedTateDescentDegreeTwoEquiv_apply (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    (x : gammaCoinvariants p (TateTwist (cohom C 2) hu m)) :
    twistedTateDescentDegreeTwoEquiv C hu m x = twistedTateDescentIota C hu m 2 x := by
  rw [twistedTateDescentDegreeTwoEquiv]; rfl
end TwistedTateDescent

section DeltaEquivariant
variable (p : ℕ) [Fact p.Prime]
/-- A $\Delta$-equivariant Iwasawa cochain complex: an `IwasawaCochainComplex` equipped with
degreewise $\Delta$-actions commuting with both $\Lambda$ and $\mathbb{Z}_p$ and preserved by
all differentials. -/
structure DeltaEquivariantComplex (Δ : Type v) [Group Δ] : Type (max (u + 1) v)
    extends IwasawaCochainComplex.{u} p where
  /-- Degreewise distributive $\Delta$-action on cochain modules. -/
  [distribMulAction : ∀ n, DistribMulAction Δ (obj n)]
  /-- $\Delta$-action commutes with the $\Lambda$-module structure. -/
  [smulCommLambda : ∀ n, SMulCommClass Δ ℤ_[p]⟦X⟧ (obj n)]
  /-- $\Delta$-action commutes with the $\mathbb{Z}_p$-module structure. -/
  [smulCommPadic : ∀ n, SMulCommClass Δ ℤ_[p] (obj n)]
  /-- Equivariance of the coboundary differentials: $d^n(\delta \cdot x) = \delta \cdot d^n(x)$. -/
  d_smul : ∀ n (δ : Δ) (x : obj n), d n (δ • x) = δ • d n x
attribute [instance] DeltaEquivariantComplex.distribMulAction
  DeltaEquivariantComplex.smulCommLambda DeltaEquivariantComplex.smulCommPadic
variable {p}
private theorem forall_int_of_succ {P : ℤ → Prop} (h : ∀ k' : ℤ, P (k' + 1)) (k : ℤ) : P k := by
  have := h (k - 1); rwa [sub_add_cancel] at this
variable {Δ : Type v} [Group Δ]
/-- Degreewise $\Delta$-action on cocycles $\ker(d^k)$ of a `DeltaEquivariantComplex`. -/
scoped instance instDistribMulActionDeltaKer (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) :
    DistribMulAction Δ (LinearMap.ker (C.d k)) where
  smul δ x := ⟨δ • x.1, by rw [LinearMap.mem_ker, C.d_smul, LinearMap.mem_ker.mp x.2, smul_zero]⟩
  one_smul x := Subtype.ext (one_smul Δ x.1)
  mul_smul δ₁ δ₂ x := Subtype.ext (mul_smul δ₁ δ₂ x.1)
  smul_zero δ := Subtype.ext (smul_zero δ)
  smul_add δ x y := Subtype.ext (smul_add δ x.1 y.1)
/-- Commutativity of $\Delta$ and $\Lambda$ on cocycles $\ker(d^k)$. -/
scoped instance instSMulCommLambdaKer (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) :
    SMulCommClass Δ ℤ_[p]⟦X⟧ (LinearMap.ker (C.d k)) :=
  ⟨fun δ F x ↦ Subtype.ext (smul_comm δ F x.1)⟩
/-- Commutativity of $\Delta$ and $\mathbb{Z}_p$ on cocycles $\ker(d^k)$. -/
scoped instance instSMulCommPadicKer (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) :
    SMulCommClass Δ ℤ_[p] (LinearMap.ker (C.d k)) :=
  ⟨fun δ r x ↦ Subtype.ext (smul_comm δ r x.1)⟩
private theorem smul_mem_range_incomingCoboundary (C : DeltaEquivariantComplex.{u, v} p Δ)
    (k : ℤ) (δ : Δ) :
    ∀ y ∈ LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex k),
      δ • y ∈ LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex k) :=
  forall_int_of_succ (P := fun n ↦ ∀ y ∈ LinearMap.range
      (incomingCoboundaryMap C.toIwasawaCochainComplex n),
      δ • y ∈ LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex n))
    (fun k' y hy ↦ by
      rw [mem_range_incomingCoboundaryMap_succ_iff] at hy ⊢
      obtain ⟨w, hw⟩ := hy
      exact ⟨δ • w, by rw [C.d_smul, hw]; rfl⟩) k
/-- The $\Lambda$-linear action of $\delta \in \Delta$ on cohomology $H^k(C)$. -/
def cohomSmulLinear (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) (δ : Δ) :
    cohom C.toIwasawaCochainComplex k →ₗ[ℤ_[p]⟦X⟧] cohom C.toIwasawaCochainComplex k :=
  Submodule.mapQ _ _
    { toFun := fun x ↦ δ • x, map_add' := fun x y ↦ smul_add δ x y,
      map_smul' := fun F x ↦ by simp only [RingHom.id_apply, smul_comm δ F x] }
    (smul_mem_range_incomingCoboundary C k δ)
/-- Evaluation of `cohomSmulLinear` on a cocycle coset. -/
@[simp] theorem cohomSmulLinear_mk (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) (δ : Δ)
    (x : LinearMap.ker (C.d k)) :
    cohomSmulLinear C k δ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (δ • x) := by
  rw [cohomSmulLinear]; rfl
/-- Induced $\Delta$-action on cohomology $H^k(C)$ of a `DeltaEquivariantComplex`. -/
scoped instance instDistribMulActionDeltaCohom (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) :
    DistribMulAction Δ (cohom C.toIwasawaCochainComplex k) where
  smul δ q := cohomSmulLinear C k δ q
  one_smul q := Submodule.Quotient.induction_on _ q fun x ↦ by
    change cohomSmulLinear C k 1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk x
    rw [cohomSmulLinear_mk, one_smul]
  mul_smul δ₁ δ₂ q := Submodule.Quotient.induction_on _ q fun x ↦ by
    change cohomSmulLinear C k (δ₁ * δ₂) (Submodule.Quotient.mk x) =
      cohomSmulLinear C k δ₁ (cohomSmulLinear C k δ₂ (Submodule.Quotient.mk x))
    rw [cohomSmulLinear_mk, cohomSmulLinear_mk, cohomSmulLinear_mk, mul_smul]
  smul_zero δ := map_zero (cohomSmulLinear C k δ)
  smul_add δ q₁ q₂ := map_add (cohomSmulLinear C k δ) q₁ q₂
/-- Commutativity of $\Delta$ and $\Lambda$ on cohomology $H^k(C)$. -/
scoped instance instSMulCommLambdaCohom (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) :
    SMulCommClass Δ ℤ_[p]⟦X⟧ (cohom C.toIwasawaCochainComplex k) :=
  ⟨fun δ F q ↦ map_smul (cohomSmulLinear C k δ) F q⟩
/-- Commutativity of $\Delta$ and $\mathbb{Z}_p$ on cohomology $H^k(C)$. -/
scoped instance instSMulCommPadicCohom (C : DeltaEquivariantComplex.{u, v} p Δ) (k : ℤ) :
    SMulCommClass Δ ℤ_[p] (cohom C.toIwasawaCochainComplex k) :=
  ⟨fun δ r q ↦ by
    rw [← algebraMap_smul (ℤ_[p]⟦X⟧) r, ← algebraMap_smul (ℤ_[p]⟦X⟧) r, smul_comm]⟩
/-- The $\chi$-isotypic subcomplex $C^\chi$ of a `DeltaEquivariantComplex` when
$|\Delta| \in \mathbb{Z}_p^\times$. -/
@[expose] def isotypicComplex [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) :
    IwasawaCochainComplex.{u} p where
  obj n := isotypicSubmodule hcard χ (C.obj n)
  d n := isotypicMap hcard χ (C.d n) (C.d_smul n)
  d_comp_d n x := Subtype.ext (by
    rw [coe_isotypicMap_apply, coe_isotypicMap_apply, C.d_comp_d]; rfl)
/-- Differential evaluation on `isotypicComplex`. -/
@[simp] theorem coe_isotypicComplex_d [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) (n : ℤ)
    (x : (isotypicComplex C hcard χ).obj n) :
    ((isotypicComplex C hcard χ).d n x : isotypicSubmodule hcard χ (C.obj (n + 1))).1 =
      C.d n (x : isotypicSubmodule hcard χ (C.obj n)).1 :=
  coe_isotypicMap_apply hcard χ (C.d n) (C.d_smul n) x
private def isotypicKerIncl [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) (k : ℤ) :
    LinearMap.ker ((isotypicComplex C hcard χ).d k) →ₗ[ℤ_[p]⟦X⟧] LinearMap.ker (C.d k) where
  toFun x := ⟨(x.1 : isotypicSubmodule hcard χ (C.obj k)).1, by
    rw [LinearMap.mem_ker, ← coe_isotypicComplex_d C hcard χ k x.1]
    have hx2 : (isotypicComplex C hcard χ).d k x.1 = 0 := x.2
    exact congrArg (fun z : isotypicSubmodule hcard χ (C.obj (k + 1)) ↦ z.1) hx2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def isotypicKerProj [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) (k : ℤ) :
    LinearMap.ker (C.d k) →ₗ[ℤ_[p]⟦X⟧] LinearMap.ker ((isotypicComplex C hcard χ).d k) where
  toFun x :=
    ⟨(⟨isotypicProjector hcard χ x.1,
        (mem_isotypicSubmodule_iff hcard χ _).mpr fun g ↦ isotypicProjector_smul hcard χ g x.1⟩ :
        isotypicSubmodule hcard χ (C.obj k)),
      by
        change isotypicMap hcard χ (C.d k) (C.d_smul k) _ = 0
        apply Subtype.ext
        rw [coe_isotypicMap_apply, map_isotypicProjector hcard χ (C.d k) (C.d_smul k),
          LinearMap.mem_ker.mp x.2, map_zero]; rfl⟩
  map_add' a b := Subtype.ext (Subtype.ext (map_add _ a.1 b.1))
  map_smul' F a := Subtype.ext (Subtype.ext (map_smul _ F a.1))
private theorem isotypicKerIncl_mem_range [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) (k : ℤ) :
    ∀ y ∈ LinearMap.range (incomingCoboundaryMap (isotypicComplex C hcard χ) k),
      isotypicKerIncl C hcard χ k y ∈
        LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex k) :=
  forall_int_of_succ (P := fun n ↦ ∀ y ∈ LinearMap.range
      (incomingCoboundaryMap (isotypicComplex C hcard χ) n),
      isotypicKerIncl C hcard χ n y ∈
        LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex n))
    (fun k' y hy ↦ by
      rw [mem_range_incomingCoboundaryMap_succ_iff] at hy ⊢
      obtain ⟨w, hw⟩ := hy
      refine ⟨(w : isotypicSubmodule hcard χ (C.obj k')).1, ?_⟩
      rw [← coe_isotypicComplex_d C hcard χ k' w]
      exact congrArg (fun z : isotypicSubmodule hcard χ (C.obj (k' + 1)) ↦ z.1) hw) k
private theorem isotypicKerProj_mem_range [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) (k : ℤ) :
    ∀ y ∈ LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex k),
      isotypicKerProj C hcard χ k y ∈
        LinearMap.range (incomingCoboundaryMap (isotypicComplex C hcard χ) k) :=
  forall_int_of_succ (P := fun n ↦ ∀ y ∈ LinearMap.range
      (incomingCoboundaryMap C.toIwasawaCochainComplex n),
      isotypicKerProj C hcard χ n y ∈
        LinearMap.range (incomingCoboundaryMap (isotypicComplex C hcard χ) n))
    (fun k' y hy ↦ by
      rw [mem_range_incomingCoboundaryMap_succ_iff] at hy ⊢
      obtain ⟨w, hw⟩ := hy
      refine ⟨(⟨isotypicProjector hcard χ w,
        (mem_isotypicSubmodule_iff hcard χ _).mpr fun g ↦ isotypicProjector_smul hcard χ g w⟩ :
        isotypicSubmodule hcard χ (C.obj k')), ?_⟩
      change isotypicMap hcard χ (C.d k') (C.d_smul k') _ = _
      apply Subtype.ext
      rw [coe_isotypicMap_apply, map_isotypicProjector hcard χ (C.d k') (C.d_smul k'), hw]; rfl) k
/-- **Commutation of $\Delta$-isotypic decomposition with cohomology**:
$H^k(C^\chi) \simeq_{\Lambda} H^k(C)^\chi$ whenever $|\Delta| \in \mathbb{Z}_p^\times$. -/
def isotypicComplexCohomEquiv [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ) (k : ℤ) :
    cohom (isotypicComplex C hcard χ) k ≃ₗ[ℤ_[p]⟦X⟧]
      isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex k) := by
  let fwd0 : cohom (isotypicComplex C hcard χ) k →ₗ[ℤ_[p]⟦X⟧] cohom C.toIwasawaCochainComplex k :=
    Submodule.mapQ _ _ (isotypicKerIncl C hcard χ k) (isotypicKerIncl_mem_range C hcard χ k)
  let fwd : cohom (isotypicComplex C hcard χ) k →ₗ[ℤ_[p]⟦X⟧]
      isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex k) :=
    LinearMap.codRestrict _ fwd0 fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      rw [mem_isotypicSubmodule_iff]
      intro δ
      change cohomSmulLinear C k δ (Submodule.Quotient.mk (isotypicKerIncl C hcard χ k x)) =
        PowerSeries.C ((χ δ : ℤ_[p]ˣ) : ℤ_[p]) •
          Submodule.Quotient.mk (isotypicKerIncl C hcard χ k x)
      rw [cohomSmulLinear_mk, ← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      exact (mem_isotypicSubmodule_iff hcard χ (x.1 : isotypicSubmodule hcard χ (C.obj k)).1).mp
        (x.1 : isotypicSubmodule hcard χ (C.obj k)).2 δ
  let bwd0 : cohom C.toIwasawaCochainComplex k →ₗ[ℤ_[p]⟦X⟧] cohom (isotypicComplex C hcard χ) k :=
    Submodule.mapQ _ _ (isotypicKerProj C hcard χ k) (isotypicKerProj_mem_range C hcard χ k)
  let bwd : isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex k) →ₗ[ℤ_[p]⟦X⟧]
      cohom (isotypicComplex C hcard χ) k := bwd0.comp (Submodule.subtype _)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun y ↦ Subtype.ext ?_)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_)
  · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.1
    change fwd0 (bwd0 y.1) = y.1
    have hproj : fwd0 (bwd0 (Submodule.Quotient.mk x)) =
        isotypicProjector hcard χ
          (Submodule.Quotient.mk x : cohom C.toIwasawaCochainComplex k) := by
      rw [isotypicProjector_apply]
      change Submodule.Quotient.mk (isotypicKerIncl C hcard χ k (isotypicKerProj C hcard χ k x)) = _
      have hkerSum : (LinearMap.range (incomingCoboundaryMap C.toIwasawaCochainComplex k)).mkQ
            (∑ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x)) =
          ∑ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
            (g • (Submodule.Quotient.mk x : cohom C.toIwasawaCochainComplex k)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        change Submodule.Quotient.mk (PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x)) = _
        rw [Submodule.Quotient.mk_smul]
        exact congrArg (PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ·)
          (cohomSmulLinear_mk C k g x).symm
      rw [← hkerSum]
      change Submodule.Quotient.mk (isotypicKerIncl C hcard χ k (isotypicKerProj C hcard χ k x)) =
        PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
          Submodule.Quotient.mk (∑ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x))
      rw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change isotypicProjector hcard χ x.1 =
        PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
          ((∑ g : Δ, PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x) :
            LinearMap.ker (C.d k)) : C.obj k)
      rw [isotypicProjector_apply]
      congr 1
      exact (map_sum (Submodule.subtype (LinearMap.ker (C.d k)))
        (fun g : Δ ↦ PowerSeries.C (((χ g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • x)) Finset.univ).symm
    rw [← hx, hproj, hx]
    exact isotypicProjector_apply_of_forall_smul hcard χ
      ((mem_isotypicSubmodule_iff hcard χ y.1).mp y.2)
  · change Submodule.Quotient.mk (isotypicKerProj C hcard χ k (isotypicKerIncl C hcard χ k x)) =
      Submodule.Quotient.mk x
    congr 1; apply Subtype.ext; apply Subtype.ext
    exact isotypicProjector_apply_of_forall_smul hcard χ
      ((mem_isotypicSubmodule_iff hcard χ (x.1 : isotypicSubmodule hcard χ (C.obj k)).1).mp
        (x.1 : isotypicSubmodule hcard χ (C.obj k)).2)
/-- Isotypic twisted Tate descent injection
$H^k(C)^\chi(m)_\Gamma \to H^k(\mathrm{Cone}(X)(C^\chi(m)))$. -/
def isotypicTwistedTateDescentIota [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    gammaCoinvariants p
      (TateTwist (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex k)) hu m) →ₗ[ℤ_[p]]
      cohom (tateDescentComplex (tateTwistComplex (isotypicComplex C hcard χ) hu m)) k :=
  ((tateDescentIota (tateTwistComplex (isotypicComplex C hcard χ) hu m) k).comp
    ((gammaCoinvariantsMap p
        (tateTwistComplexCohomEquiv (isotypicComplex C hcard χ) hu m k).symm.toLinearMap).comp
      (gammaCoinvariantsMap p
        (tateTwistCongr hu m
          (isotypicComplexCohomEquiv C hcard χ k).symm).toLinearMap))).restrictScalars ℤ_[p]
/-- Isotypic twisted Tate descent surjection
$H^k(\mathrm{Cone}(X)(C^\chi(m))) \to H^{k+1}(C)^\chi(m)^\Gamma$. -/
def isotypicTwistedTateDescentPi [Fintype Δ] (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    cohom (tateDescentComplex (tateTwistComplex (isotypicComplex C hcard χ) hu m)) k →ₗ[ℤ_[p]]
      gammaInvariants p
        (TateTwist (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex (k + 1))) hu m) :=
  ((gammaInvariantsMap p
      (tateTwistCongr hu m (isotypicComplexCohomEquiv C hcard χ (k + 1))).toLinearMap).comp
    ((gammaInvariantsMap p
        (tateTwistComplexCohomEquiv (isotypicComplex C hcard χ) hu m (k + 1)).toLinearMap).comp
      (tateDescentPi (tateTwistComplex (isotypicComplex C hcard χ) hu m) k))).restrictScalars ℤ_[p]
private theorem shortExact_comp_equiv {A A' B C C' : Type*} [Zero C] [Zero C']
    {ι : A → B} {π : B → C}
    (hseq : Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π)
    (eA : A' ≃ A) (eC : C ≃ C') (hC0 : eC 0 = 0)
    {ι' : A' → B} {π' : B → C'}
    (hι : ∀ x, ι' x = ι (eA x)) (hπ : ∀ y, π' y = eC (π y)) :
    Function.Injective ι' ∧ Function.Exact ι' π' ∧ Function.Surjective π' := by
  refine ⟨fun x y hxy ↦ eA.injective (hseq.1 (by rwa [← hι, ← hι])), fun y ↦ ?_, fun z ↦ ?_⟩
  · have hker : π' y = 0 ↔ π y = 0 := by
      rw [hπ y, ← hC0]; exact eC.injective.eq_iff
    rw [hker, hseq.2.1 y]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨eA.symm a, by rw [hι, eA.apply_symm_apply, ha]⟩,
      fun ⟨a', ha'⟩ ↦ ⟨eA a', by rwa [← hι]⟩⟩
  · obtain ⟨y, hy⟩ := hseq.2.2 (eC.symm z)
    exact ⟨y, by rw [hπ y, hy, eC.apply_symm_apply]⟩
/-- **Full $G_\infty = \Delta \times \Gamma$ descent short exact sequence** for every character
$\chi : \Delta \to \mathbb{Z}_p^\times$ and twist $m \in \mathbb{Z}$. -/
theorem isotypic_twisted_tateDescent_shortExact [Fintype Δ]
    (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m k : ℤ) :
    Function.Injective (isotypicTwistedTateDescentIota C hcard χ hu m k) ∧
    Function.Exact (isotypicTwistedTateDescentIota C hcard χ hu m k)
      (isotypicTwistedTateDescentPi C hcard χ hu m k) ∧
    Function.Surjective (isotypicTwistedTateDescentPi C hcard χ hu m k) := by
  let e1 := gammaCoinvariantsEquivOfLinearEquiv (p := p)
    (tateTwistCongr hu m (isotypicComplexCohomEquiv C hcard χ k).symm)
  let e2 := gammaCoinvariantsEquivOfLinearEquiv (p := p)
    (tateTwistComplexCohomEquiv (isotypicComplex C hcard χ) hu m k).symm
  let f1 := gammaInvariantsEquivOfLinearEquiv (p := p)
    (tateTwistComplexCohomEquiv (isotypicComplex C hcard χ) hu m (k + 1))
  let f2 := gammaInvariantsEquivOfLinearEquiv (p := p)
    (tateTwistCongr hu m (isotypicComplexCohomEquiv C hcard χ (k + 1)))
  refine shortExact_comp_equiv
    (tateDescent_exact_seq (tateTwistComplex (isotypicComplex C hcard χ) hu m) k)
    (e1.trans e2).toEquiv (f1.trans f2).toEquiv (map_zero (f1.trans f2)) (fun x ↦ ?_) (fun y ↦ ?_)
  · simp only [isotypicTwistedTateDescentIota, LinearMap.restrictScalars_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply, e1, e2,
      gammaCoinvariantsEquivOfLinearEquiv_apply]
  · simp only [isotypicTwistedTateDescentPi, LinearMap.restrictScalars_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply, f1, f2,
      gammaInvariantsEquivOfLinearEquiv_apply]
/-- **Isotypic degree-$2$ twisted Tate descent isomorphism**: when $H^3(C)^\chi = 0$,
$H^2(C)^\chi(m)_\Gamma \simeq_{\mathbb{Z}_p} H^2(\mathrm{Cone}(X)(C^\chi(m)))$. -/
def isotypicTwistedTateDescentDegreeTwoEquiv [Fintype Δ]
    (C : DeltaEquivariantComplex.{u, v} p Δ)
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ)
    [Subsingleton (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex 3))]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) :
    gammaCoinvariants p
      (TateTwist (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex 2)) hu m) ≃ₗ[ℤ_[p]]
      cohom (tateDescentComplex (tateTwistComplex (isotypicComplex C hcard χ) hu m)) 2 := by
  have hseq := isotypic_twisted_tateDescent_shortExact C hcard χ hu m 2
  have : Subsingleton (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex (2 + 1))) :=
    ‹Subsingleton (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex 3))›
  have : Subsingleton (TateTwist
      (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex (2 + 1))) hu m) :=
    ⟨fun a b ↦ TateTwist.ext (Subsingleton.elim a.val b.val)⟩
  have : Subsingleton (gammaInvariants p
      (TateTwist (isotypicSubmodule hcard χ (cohom C.toIwasawaCochainComplex (2 + 1))) hu m)) :=
    gammaInvariants_of_subsingleton p _
  exact LinearEquiv.ofBijective (isotypicTwistedTateDescentIota C hcard χ hu m 2)
    ⟨hseq.1, fun q ↦ (hseq.2.1 q).mp (Subsingleton.elim _ _)⟩
/-- A $\Lambda$-module $M$ equipped with the character action $\delta \cdot x = \chi(\delta) x$
for a character $\chi : \Delta \to \mathbb{Z}_p^\times$. -/
structure CharActionModule (χ : Δ →* ℤ_[p]ˣ) (M : Type u)
    [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] where
  /-- Underlying element of $M$. -/
  val : M
namespace CharActionModule
variable {χ : Δ →* ℤ_[p]ˣ} {M : Type u}
  [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
/-- Extensionality for `CharActionModule`. -/
@[ext] theorem ext {x y : CharActionModule χ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
instance instAddCommGroup : AddCommGroup (CharActionModule χ M) :=
  { add := fun x y ↦ ⟨x.val + y.val⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.val⟩,
    sub := fun x y ↦ ⟨x.val - y.val⟩, nsmul := fun n x ↦ ⟨n • x.val⟩,
    zsmul := fun n x ↦ ⟨n • x.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    add_comm := fun _ _ ↦ ext (add_comm _ _), neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _),
    nsmul_zero := fun _ ↦ ext (zero_nsmul _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_zsmul _),
    zsmul_succ' := fun n x ↦ ext (by
      change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
      push_cast; rw [add_zsmul, one_zsmul]),
    zsmul_neg' := fun n x ↦ ext (by
      change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
      rw [negSucc_zsmul, Nat.cast_smul_eq_nsmul]) }
instance instModulePadicInt : Module ℤ_[p] (CharActionModule χ M) :=
  { smul := fun r x ↦ ⟨r • x.val⟩, one_smul := fun _ ↦ ext (one_smul ℤ_[p] _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul ℤ_[p] _) }
instance instModuleLambda : Module ℤ_[p]⟦X⟧ (CharActionModule χ M) :=
  { smul := fun F x ↦ ⟨F • x.val⟩, one_smul := fun _ ↦ ext (one_smul ℤ_[p]⟦X⟧ _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul ℤ_[p]⟦X⟧ _) }
instance instIsScalarTower : IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (CharActionModule χ M) :=
  ⟨fun r F x ↦ ext (smul_assoc r F x.val)⟩
instance instDistribMulAction : DistribMulAction Δ (CharActionModule χ M) where
  smul δ x := ⟨((χ δ : ℤ_[p]ˣ) : ℤ_[p]) • x.val⟩
  one_smul x := ext (by
    change ((χ 1 : ℤ_[p]ˣ) : ℤ_[p]) • x.val = x.val; rw [map_one, Units.val_one, one_smul])
  mul_smul δ₁ δ₂ x := ext (by
    change ((χ (δ₁ * δ₂) : ℤ_[p]ˣ) : ℤ_[p]) • x.val =
      ((χ δ₁ : ℤ_[p]ˣ) : ℤ_[p]) • (((χ δ₂ : ℤ_[p]ˣ) : ℤ_[p]) • x.val)
    rw [map_mul, Units.val_mul, mul_smul])
  smul_zero _ := ext (smul_zero _)
  smul_add _ x y := ext (smul_add _ x.val y.val)
instance instSMulCommPadic : SMulCommClass Δ ℤ_[p] (CharActionModule χ M) :=
  ⟨fun δ r x ↦ ext (smul_comm ((χ δ : ℤ_[p]ˣ) : ℤ_[p]) r x.val)⟩
instance instSMulCommLambda : SMulCommClass Δ ℤ_[p]⟦X⟧ (CharActionModule χ M) :=
  ⟨fun δ F x ↦ ext (by
    change ((χ δ : ℤ_[p]ˣ) : ℤ_[p]) • (F • x.val) = F • (((χ δ : ℤ_[p]ˣ) : ℤ_[p]) • x.val)
    rw [← algebraMap_smul (ℤ_[p]⟦X⟧) ((χ δ : ℤ_[p]ˣ) : ℤ_[p]) (F • x.val),
      ← algebraMap_smul (ℤ_[p]⟦X⟧) ((χ δ : ℤ_[p]ˣ) : ℤ_[p]) x.val, smul_comm])⟩
/-- Underlying $\Lambda$-linear equivalence `CharActionModule χ M ≃ₗ[ℤ_[p]⟦X⟧] M`. -/
def linearEquiv : CharActionModule χ M ≃ₗ[ℤ_[p]⟦X⟧] M where
  toFun := val; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Evaluation of `CharActionModule.linearEquiv`. -/
@[simp] theorem linearEquiv_apply (x : CharActionModule χ M) : linearEquiv x = x.val := by
  rw [linearEquiv]; rfl
end CharActionModule
/-- **Schur orthogonality for $\chi$-isotypic components**: if $\chi' \ne \chi$, then the
$\chi'$-isotypic component of `CharActionModule χ M` vanishes. -/
theorem subsingleton_isotypicSubmodule_charActionModule_of_ne [Fintype Δ]
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) {χ χ' : Δ →* ℤ_[p]ˣ} (hne : χ' ≠ χ)
    (M : Type u) [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    Subsingleton (isotypicSubmodule hcard χ' (CharActionModule χ M)) := by
  have hsum_zero : (∑ g : Δ, (((χ' g)⁻¹ * χ g : ℤ_[p]ˣ) : ℤ_[p])) = 0 := by
    obtain ⟨h, hh⟩ : ∃ h : Δ, χ' h ≠ χ h := by
      by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
    set S : ℤ_[p] := ∑ g : Δ, (((χ' g)⁻¹ * χ g : ℤ_[p]ˣ) : ℤ_[p])
    have hmulS : (((χ' h)⁻¹ * χ h : ℤ_[p]ˣ) : ℤ_[p]) * S = S := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.mulLeft h)
        (fun g ↦ (((χ' g)⁻¹ * χ g : ℤ_[p]ˣ) : ℤ_[p]))).symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [Equiv.coe_mulLeft, ← Units.val_mul]
      congr 1; rw [map_mul, map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _
    have hdiff : ((((χ' h)⁻¹ * χ h : ℤ_[p]ˣ) : ℤ_[p]) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmulS, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left fun h0 ↦ hh (inv_mul_eq_one.mp (Units.ext
      (sub_eq_zero.mp h0)))
  refine subsingleton_of_forall_eq 0 fun y ↦ Subtype.ext ?_
  have hy := isotypicProjector_apply_of_forall_smul hcard χ'
    ((mem_isotypicSubmodule_iff hcard χ' y.1).mp y.2)
  rw [← hy, isotypicProjector_apply]; apply CharActionModule.ext
  have hterm : ∀ g : Δ, (PowerSeries.C (((χ' g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • y.1)).val =
      (((χ' g)⁻¹ * χ g : ℤ_[p]ˣ) : ℤ_[p]) • y.1.val := fun g ↦ by
    change PowerSeries.C (((χ' g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (((χ g : ℤ_[p]ˣ) : ℤ_[p]) • y.1.val) = _
    rw [← PowerSeries.algebraMap_eq, algebraMap_smul, smul_smul, ← Units.val_mul]
  change PowerSeries.C ((hcard.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) •
      (∑ g : Δ, (PowerSeries.C (((χ' g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • y.1))).val = 0
  have hval_sum : (∑ g : Δ, (PowerSeries.C (((χ' g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • y.1))).val =
      ∑ g : Δ, (PowerSeries.C (((χ' g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (g • y.1)).val :=
    map_sum (CharActionModule.linearEquiv (χ := χ) (M := M)) _ Finset.univ
  rw [hval_sum, Finset.sum_congr rfl fun g _ ↦ hterm g, ← Finset.sum_smul, hsum_zero,
    zero_smul, smul_zero]
/-- On `CharActionModule χ M`, the $\chi$-isotypic submodule is the whole module. -/
def isotypicSubmoduleCharActionEquiv [Fintype Δ]
    (hcard : IsUnit (Nat.card Δ : ℤ_[p])) (χ : Δ →* ℤ_[p]ˣ)
    (M : Type u) [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    isotypicSubmodule hcard χ (CharActionModule χ M) ≃ₗ[ℤ_[p]⟦X⟧] M where
  toFun x := x.1.val
  invFun m := ⟨⟨m⟩, (mem_isotypicSubmodule_iff_padic hcard χ (⟨m⟩ : CharActionModule χ M)).mpr
    fun _ ↦ rfl⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
end DeltaEquivariant

/-! ### 2. Master Six-Way TFAE Finiteness Criterion and Soulé's Finiteness Theorems -/

section MasterTFAE
variable {p : ℕ} [Fact p.Prime]
/-- Exact-sequence torsion transfer for degree-$2$ Iwasawa cohomology: in an exact sequence
$X_S \xrightarrow{f} H^2(C) \xrightarrow{g} B_S$, if $X_S$ and $B_S$ are $\Lambda$-torsion,
then so is $H^2(C)$. -/
theorem isTorsion_h2_of_exact_boundary (C : IwasawaCochainComplex.{u} p)
    {X_S B_S : Type*} [AddCommGroup X_S] [Module ℤ_[p]⟦X⟧ X_S]
    [AddCommGroup B_S] [Module ℤ_[p]⟦X⟧ B_S]
    {f : X_S →ₗ[ℤ_[p]⟦X⟧] cohom C 2} {g : cohom C 2 →ₗ[ℤ_[p]⟦X⟧] B_S}
    (hfg : Function.Exact f g)
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_S) (hB : Module.IsTorsion ℤ_[p]⟦X⟧ B_S) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2) :=
  isTorsion_h2Iw_of_exact_boundary hfg hX hB
private theorem dvd_tateTwist_shift {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) :
    (p : ℤ_[p]) ∣ (((u₀⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  simpa only [pow_one] using (TauCeti.mem_unitsPrincipal_iff (p := p) (f := 1)).mp
    (Subgroup.zpow_mem _ (Subgroup.inv_mem _ hu) m)
/-- **Master six-way TFAE finiteness criterion for twisted Tate descent in degree $2$**. -/
theorem tfae_finite_tateDescent_h2 (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2))
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ) :
    let a_m : ℤ_[p] := ((u₀⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1
    List.TFAE [
      Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2),
      Finite (gammaCoinvariants p (TateTwist (cohom C 2) hu m)),
      Finite (gammaInvariants p (TateTwist (cohom C 2) hu m)),
      Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸
        LinearMap.range (twistedTateDescentIota C hu m 1)),
      ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2) ≤
          Ideal.span {(PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧)}),
      ∃ F ∈ TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2), evalPadicPowerSeries F a_m ≠ 0
    ] := by
  intro a_m
  have ha : (p : ℤ_[p]) ∣ a_m := dvd_tateTwist_shift hu m
  have htfae0 := tfae_finite_quotSMulTop_X_sub_C hTors ha
  have h12 : Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2) ↔
      Finite (gammaCoinvariants p (TateTwist (cohom C 2) hu m)) :=
    Equiv.finite_iff (twistedTateDescentDegreeTwoEquiv C hu m).symm.toEquiv
  have h23 : Finite (gammaCoinvariants p (TateTwist (cohom C 2) hu m)) ↔
      Finite (gammaInvariants p (TateTwist (cohom C 2) hu m)) := by
    rw [Equiv.finite_iff (tateTwistGammaCoinvariantsEquiv (M := cohom C 2) hu m).toEquiv,
      Equiv.finite_iff (tateTwistGammaInvariantsEquiv (M := cohom C 2) hu m).toEquiv]
    exact htfae0.out 1 2
  have h34 : Finite (gammaInvariants p (TateTwist (cohom C 2) hu m)) ↔
      Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸
        LinearMap.range (twistedTateDescentIota C hu m 1)) := by
    have hseq := twisted_tateDescent_shortExact C hu m 1
    have hker : LinearMap.ker (twistedTateDescentPi C hu m 1) =
        LinearMap.range (twistedTateDescentIota C hu m 1) := LinearMap.exact_iff.mp hseq.2.1
    exact (Equiv.finite_iff ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (twistedTateDescentPi C hu m 1) hseq.2.2)).toEquiv).symm
  have h25 : Finite (gammaCoinvariants p (TateTwist (cohom C 2) hu m)) ↔
      ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2) ≤
          Ideal.span {(PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧)}) := by
    rw [Equiv.finite_iff (tateTwistGammaCoinvariantsEquiv (M := cohom C 2) hu m).toEquiv]
    exact htfae0.out 1 3
  have h56 : ¬ (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2) ≤
        Ideal.span {(PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧)}) ↔
      ∃ F ∈ TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2), evalPadicPowerSeries F a_m ≠ 0 := by
    have hle : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2) ≤
        Ideal.span {(PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧)} ↔
        ∀ F ∈ TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2), evalPadicPowerSeries F a_m = 0 :=
      ⟨fun h F hF ↦ (dvd_X_sub_C_iff_eval_eq_zero ha F).mp (Ideal.mem_span_singleton.mp (h hF)),
       fun h F hF ↦ Ideal.mem_span_singleton.mpr ((dvd_X_sub_C_iff_eval_eq_zero ha F).mpr
         (h F hF))⟩
    rw [hle]; push Not; rfl
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_have 2 ↔ 5 := h25
  tfae_have 5 ↔ 6 := h56
  tfae_finish
/-- **Finiteness of exceptional weights ($i \ge 2$) for twisted Tate descent in degree $2$**. -/
theorem finite_exceptional_h2_weights (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2))
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1)
    (hu2 : p = 2 → u₀ ∈ TauCeti.unitsPrincipal p 2) (hu1 : u₀ ≠ 1) :
    {i : ℕ | 2 ≤ i ∧
      ¬ Finite (cohom (tateDescentComplex (tateTwistComplex C hu ((i : ℤ) - 1))) 2)}.Finite := by
  refine (finite_exceptional_tateTwist_weights_nat hTors hu hu2 hu1).1.subset
    fun i hi ↦ ⟨hi.1, fun hq ↦ hi.2 ?_⟩
  have hcoinv : Finite (gammaCoinvariants p (TateTwist (cohom C 2) hu ((i : ℤ) - 1))) :=
    Finite.of_equiv _
      (tateTwistGammaCoinvariantsEquiv (M := cohom C 2) hu ((i : ℤ) - 1)).symm.toEquiv
  exact ((tfae_finite_tateDescent_h2 C hTors hu ((i : ℤ) - 1)).out 1 2).mpr hcoinv
/-- **Rank-equality finiteness criterion**: if $H^1_{\mathrm{cont}}$ is finitely generated over
$\mathbb{Z}_p$ and has the same $\mathbb{Q}_p$-rank as $H^1(C)(m)_\Gamma$, then both
$H^2(C)(m)^\Gamma$ and $H^2_{\mathrm{cont}}$ are finite. -/
theorem finite_h2_of_h1_rank_eq (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2))
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    [Module.Finite ℤ_[p] (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1)]
    (hrank :
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] gammaCoinvariants p (TateTwist (cohom C 1) hu m)) =
      Module.finrank ℚ_[p]
        (ℚ_[p] ⊗[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 1)) :
    Finite (gammaInvariants p (TateTwist (cohom C 2) hu m)) ∧
      Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2) := by
  have hseq := twisted_tateDescent_shortExact C hu m 1
  have hinv : Finite (gammaInvariants p (TateTwist (cohom C 2) hu m)) :=
    finite_invariants_of_rank_eq (twistedTateDescentIota C hu m 1)
      (twistedTateDescentPi C hu m 1) hseq.1 hseq.2.2 hseq.2.1 hrank
  exact ⟨hinv, ((tfae_finite_tateDescent_h2 C hTors hu m).out 1 3).mpr hinv⟩
/-- Any finite $\mathbb{Z}_p$-module whose cardinality is not divisible by $p$ is trivial. -/
theorem subsingleton_of_finite_padicInt_of_not_dvd_card
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Finite M] (hndvd : ¬ p ∣ Nat.card M) :
    Subsingleton M := by
  have hval : padicValNat p (Nat.card M) = 0 := by
    rw [← PadicInt.valuation_natCast (p := p)]
    exact PadicInt.valuation_eq_zero_of_isUnit ((PadicInt.isUnit_natCast_iff (p := p)).mpr hndvd)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  simpa only [hval, pow_zero, one_nsmul] using
    pow_prime_nsmul_eq_zero_of_finite_padicInt (p := p) M x
/-- **Prime-coprime vanishing in degree $2$**: if $H^2_{\mathrm{cont}}$ is finite and
$p \nmid |H^2(C)(m)_\Gamma|$, then $H^2_{\mathrm{cont}} = 0$. -/
theorem subsingleton_h2_of_not_dvd_card (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    (hfin : Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2))
    (hndvd : ¬ p ∣ Nat.card (gammaCoinvariants p (TateTwist (cohom C 2) hu m))) :
    Subsingleton (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2) := by
  let e := twistedTateDescentDegreeTwoEquiv C hu m
  have : Finite (gammaCoinvariants p (TateTwist (cohom C 2) hu m)) :=
    Finite.of_equiv _ e.symm.toEquiv
  have : Subsingleton (gammaCoinvariants p (TateTwist (cohom C 2) hu m)) :=
    subsingleton_of_finite_padicInt_of_not_dvd_card (p := p) _ hndvd
  exact e.symm.injective.subsingleton
end MasterTFAE

/-! ### 3. Synthesis with Soulé's Chern Character Descent -/

section SouleSynthesis
variable {p : ℕ} [Fact p.Prime]
/-- Construct a `SouleChernDescent` diagram from twisted Tate descent in degree $1$ and a
Chern-character comparison square $\mathrm{ch}_1 \circ \psi = p^c \cdot \iota_{1,m}$. -/
def mkSouleChernDescent (C : IwasawaCochainComplex.{u} p)
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    {K : Type v} [AddCommGroup K] [Module ℤ_[p] K]
    (ψ : gammaCoinvariants p (TateTwist (cohom C 1) hu m) →ₗ[ℤ_[p]] K)
    (ch₁ : K →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 1)
    (c : ℕ)
    (hcomm : ∀ x, ch₁ (ψ x) = (p ^ c : ℤ_[p]) • twistedTateDescentIota C hu m 1 x) :
    SouleChernDescent p
      (gammaCoinvariants p (TateTwist (cohom C 1) hu m)) K
      (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1)
      (gammaInvariants p (TateTwist (cohom C 2) hu m)) where
  ι := twistedTateDescentIota C hu m 1
  π := twistedTateDescentPi C hu m 1
  ψ := ψ; ch := ch₁; c := c
  ι_injective := (twisted_tateDescent_shortExact C hu m 1).1
  π_surjective := (twisted_tateDescent_shortExact C hu m 1).2.2
  exact_ι_π := (twisted_tateDescent_shortExact C hu m 1).2.1
  comm := hcomm
/-- **Soulé's finite-cokernel, divisibility, $\mathbb{Q}_p$-surjectivity, and Serre-class
synthesis**. -/
theorem soule_finite_coker_and_baseChange_surjective (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2))
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    (hfin2 : Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2))
    [Module.Finite ℤ_[p] (gammaCoinvariants p (TateTwist (cohom C 1) hu m))]
    {K : Type v} [AddCommGroup K] [Module ℤ_[p] K]
    (ψ : gammaCoinvariants p (TateTwist (cohom C 1) hu m) →ₗ[ℤ_[p]] K)
    (ch₁ : K →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 1)
    (c : ℕ)
    (hcomm : ∀ x, ch₁ (ψ x) = (p ^ c : ℤ_[p]) • twistedTateDescentIota C hu m 1 x) :
    Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸ LinearMap.range ch₁) ∧
    Nat.card (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸ LinearMap.range ch₁) ∣
      Nat.card (gammaCoinvariants p (TateTwist (cohom C 1) hu m) ⧸
        (p ^ c : ℤ_[p]) •
          (⊤ : Submodule ℤ_[p] (gammaCoinvariants p (TateTwist (cohom C 1) hu m)))) *
      Nat.card (gammaInvariants p (TateTwist (cohom C 2) hu m)) ∧
    Function.Surjective (ch₁.baseChange ℚ_[p]) ∧
    ∀ n : ℕ, (p = 2 ∨ p < n) →
      AddCommGroup.IsInSouleSerreClass n
        (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸ LinearMap.range ch₁) := by
  have : Finite (gammaInvariants p (TateTwist (cohom C 2) hu m)) :=
    ((tfae_finite_tateDescent_h2 C hTors hu m).out 1 3).mp hfin2
  let D := mkSouleChernDescent C hu m ψ ch₁ c hcomm
  exact ⟨D.finite_coker_chern, D.natCard_coker_chern_dvd,
    surjective_chern_baseChange_padic D.ι D.π D.ψ D.ch D.c D.π_surjective D.exact_ι_π D.comm,
    fun _ hp ↦ isInSouleSerreClass_coker_chern D.ι D.π D.ψ D.ch D.c
      D.π_surjective D.exact_ι_π D.comm hp⟩
/-- **Characteristic-series non-vanishing form of Soulé's finite-cokernel synthesis**. -/
theorem soule_finite_coker_of_eval_ne_zero (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2))
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    (heval : ∃ F ∈ TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (cohom C 2),
      evalPadicPowerSeries F (((u₀⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) ≠ 0)
    [Module.Finite ℤ_[p] (gammaCoinvariants p (TateTwist (cohom C 1) hu m))]
    {K : Type v} [AddCommGroup K] [Module ℤ_[p] K]
    (ψ : gammaCoinvariants p (TateTwist (cohom C 1) hu m) →ₗ[ℤ_[p]] K)
    (ch₁ : K →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 1)
    (c : ℕ)
    (hcomm : ∀ x, ch₁ (ψ x) = (p ^ c : ℤ_[p]) • twistedTateDescentIota C hu m 1 x) :
    Finite (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸ LinearMap.range ch₁) ∧
    Nat.card (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸ LinearMap.range ch₁) ∣
      Nat.card (gammaCoinvariants p (TateTwist (cohom C 1) hu m) ⧸
        (p ^ c : ℤ_[p]) •
          (⊤ : Submodule ℤ_[p] (gammaCoinvariants p (TateTwist (cohom C 1) hu m)))) *
      Nat.card (gammaInvariants p (TateTwist (cohom C 2) hu m)) ∧
    Function.Surjective (ch₁.baseChange ℚ_[p]) ∧
    ∀ n : ℕ, (p = 2 ∨ p < n) →
      AddCommGroup.IsInSouleSerreClass n
        (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1 ⧸ LinearMap.range ch₁) :=
  soule_finite_coker_and_baseChange_surjective C hTors hu m
    (((tfae_finite_tateDescent_h2 C hTors hu m).out 1 6).mpr heval) ψ ch₁ c hcomm
/-- **Cofinite-weight Soulé finite-cokernel theorem**: over a fixed complex with finitely
generated torsion $H^2(C)$, only finitely many weights $i \ge 2$ can fail to have finite
$\mathrm{coker}(\mathrm{ch}_{i,1})$ and surjective $\mathrm{ch}_{i,1} \otimes \mathbb{Q}_p$. -/
theorem soule_finite_coker_for_cofinitely_many_weights (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    (hTors : Module.IsTorsion ℤ_[p]⟦X⟧ (cohom C 2))
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1)
    (hu2 : p = 2 → u₀ ∈ TauCeti.unitsPrincipal p 2) (hu1 : u₀ ≠ 1)
    (K : ℕ → Type v) [∀ i : ℕ, AddCommGroup (K i)] [∀ i : ℕ, Module ℤ_[p] (K i)]
    [∀ i : ℕ, Module.Finite ℤ_[p] (gammaCoinvariants p (TateTwist (cohom C 1) hu ((i : ℤ) - 1)))]
    (ψ : ∀ i : ℕ, gammaCoinvariants p (TateTwist (cohom C 1) hu ((i : ℤ) - 1)) →ₗ[ℤ_[p]] K i)
    (ch₁ : ∀ i : ℕ, K i →ₗ[ℤ_[p]]
      cohom (tateDescentComplex (tateTwistComplex C hu ((i : ℤ) - 1))) 1)
    (c : ℕ → ℕ)
    (hcomm : ∀ (i : ℕ) x, ch₁ i (ψ i x) =
      (p ^ c i : ℤ_[p]) • twistedTateDescentIota C hu ((i : ℤ) - 1) 1 x) :
    {i : ℕ | 2 ≤ i ∧ ¬ (
      Finite (cohom (tateDescentComplex (tateTwistComplex C hu ((i : ℤ) - 1))) 1 ⧸
        LinearMap.range (ch₁ i)) ∧
      Function.Surjective ((ch₁ i).baseChange ℚ_[p]))}.Finite := by
  refine (finite_exceptional_h2_weights C hTors hu hu2 hu1).subset fun i hi ↦ ⟨hi.1, fun hfin ↦ ?_⟩
  have hres := soule_finite_coker_and_baseChange_surjective C hTors hu ((i : ℤ) - 1) hfin
    (ψ i) (ch₁ i) (c i) (hcomm i)
  exact hi.2 ⟨hres.1, hres.2.2.1⟩
/-- **Regular-prime exact surjectivity theorem**: under the Iwasawa–Nakayama vanishing hypothesis
$H^2(C)_\Gamma = 0$, $H^2(C) = 0$ and for every twist $m \in \mathbb{Z}$, $H^2_{\mathrm{cont}} = 0$,
$H^2(C)(m)^\Gamma = 0$, $\iota_{1,m}$ is bijective, and every $c = 0$ degree-$1$ Chern map
$\mathrm{ch}_1$ and every degree-$2$ map $\mathrm{ch}_2$ is surjective. -/
theorem soule_regular_exact_surjectivity (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)] [Module.Finite ℤ_[p]⟦X⟧ (cohom C 2)]
    [Subsingleton (gammaCoinvariants p (cohom C 2))]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) :
    Subsingleton (cohom C 2) ∧
    (∀ m : ℤ, Subsingleton (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2)) ∧
    (∀ m : ℤ, Subsingleton (gammaInvariants p (TateTwist (cohom C 2) hu m))) ∧
    (∀ m : ℤ, Function.Bijective (twistedTateDescentIota C hu m 1)) ∧
    (∀ (m : ℤ) {K₁ : Type v} [AddCommGroup K₁] [Module ℤ_[p] K₁]
      (ψ : gammaCoinvariants p (TateTwist (cohom C 1) hu m) →ₗ[ℤ_[p]] K₁)
      (ch₁ : K₁ →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 1),
      (∀ x, ch₁ (ψ x) = twistedTateDescentIota C hu m 1 x) → Function.Surjective ch₁) ∧
    (∀ (m : ℤ) {K₂ : Type w} [AddCommGroup K₂] [Module ℤ_[p] K₂]
      (ch₂ : K₂ →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 2),
      Function.Surjective ch₂) := by
  obtain ⟨hH2, hCoinv, hInv⟩ :=
    subsingleton_tateTwist_of_subsingleton_gammaCoinvariants (p := p) (M := cohom C 2) hu
  have hH2cont : ∀ m : ℤ,
      Subsingleton (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2) := fun m ↦ by
    have := hCoinv m
    exact (twistedTateDescentDegreeTwoEquiv C hu m).symm.injective.subsingleton
  refine ⟨hH2, hH2cont, hInv, fun m ↦ ?_, fun m K₁ _ _ ψ ch₁ hcomm ↦ ?_, fun m K₂ _ _ ch₂ ↦ ?_⟩
  · have hseq := twisted_tateDescent_shortExact C hu m 1
    have : Subsingleton (gammaInvariants p (TateTwist (cohom C (1 + 1)) hu m)) := hInv m
    exact ⟨hseq.1, fun y ↦ (hseq.2.1 y).mp (Subsingleton.elim _ _)⟩
  · have hseq := twisted_tateDescent_shortExact C hu m 1
    have : Subsingleton (gammaInvariants p (TateTwist (cohom C (1 + 1)) hu m)) := hInv m
    exact surjective_chern_of_subsingleton_inv (twistedTateDescentIota C hu m 1)
      (twistedTateDescentPi C hu m 1) ψ ch₁ 0 rfl hseq.2.1 (by simpa using hcomm)
  · have := hCoinv m
    exact surjective_chern_h2_of_subsingleton (twistedTateDescentDegreeTwoEquiv C hu m) ch₂
/-- **Degree-$2$ Chern character surjectivity via twisted Tate descent**. -/
theorem soule_surjective_chern_h2 (C : IwasawaCochainComplex.{u} p)
    [Subsingleton (cohom C 3)]
    {u₀ : ℤ_[p]ˣ} (hu : u₀ ∈ TauCeti.unitsPrincipal p 1) (m : ℤ)
    {K₂Lift : Type v} {K₂ : Type w}
    [AddCommGroup K₂Lift] [Module ℤ_[p] K₂Lift] [AddCommGroup K₂] [Module ℤ_[p] K₂]
    (ψ₂ : K₂Lift →ₗ[ℤ_[p]] K₂)
    (ch₂ : K₂ →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 2)
    (q₂ : K₂Lift →ₗ[ℤ_[p]] gammaCoinvariants p (TateTwist (cohom C 2) hu m))
    (hq₂ : Function.Surjective q₂)
    (hcomm : ∀ x : K₂Lift, ch₂ (ψ₂ x) = twistedTateDescentDegreeTwoEquiv C hu m (q₂ x)) :
    Function.Surjective ch₂ :=
  surjective_chern_h2_of_tate_descent (twistedTateDescentDegreeTwoEquiv C hu m)
    ψ₂ ch₂ q₂ hq₂ hcomm
end SouleSynthesis

/-! ### 4. Bernoulli Regularity ($p \le 31$), Irregularity ($p = 37$), and Witnesses -/

section BernoulliRegularity
/-- Kummer–Bernoulli regularity of an odd prime $p$: $p$ does not divide the numerator of
$B_{2k}$ for any $1 \le k$ with $2k \le p - 3$. -/
def IsBernoulliRegularPrime (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ p - 3 → ¬ (p : ℤ) ∣ (bernoulli (2 * k)).num
private lemma bernoulli_two_mul (m : ℕ) (hm : 1 ≤ m) :
    bernoulli (2 * m) = -(((2 * m + 1 : ℕ) : ℚ)⁻¹ *
      (1 - ((2 * m + 1 : ℕ) : ℚ) / 2 +
        ∑ j ∈ Finset.range (m - 1),
          (((2 * m + 1).descFactorial (2 * (j + 1)) / (2 * (j + 1)).factorial : ℕ) : ℚ) *
            bernoulli (2 * (j + 1)))) := by
  have hsum := sum_bernoulli (2 * m + 1)
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hsum
  have hlast : ∑ k ∈ Finset.range (2 * m + 1), ((2 * m + 1).choose k : ℚ) * bernoulli k =
      ∑ k ∈ Finset.range (2 * m), ((2 * m + 1).choose k : ℚ) * bernoulli k +
        ((2 * m + 1 : ℕ) : ℚ) * bernoulli (2 * m) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right]
  have hsplit : ∑ k ∈ Finset.range (2 * m), ((2 * m + 1).choose k : ℚ) * bernoulli k =
      1 - ((2 * m + 1 : ℕ) : ℚ) / 2 +
        ∑ k ∈ Finset.Ico 2 (2 * m), ((2 * m + 1).choose k : ℚ) * bernoulli k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ 2 * m), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, mul_one, Nat.choose_one_right,
      bernoulli_one]; ring
  have heven : ∑ k ∈ Finset.Ico 2 (2 * m), ((2 * m + 1).choose k : ℚ) * bernoulli k =
      ∑ j ∈ Finset.range (m - 1),
        (((2 * m + 1).descFactorial (2 * (j + 1)) / (2 * (j + 1)).factorial : ℕ) : ℚ) *
          bernoulli (2 * (j + 1)) := by
    have hfilt : ∑ k ∈ Finset.Ico 2 (2 * m), ((2 * m + 1).choose k : ℚ) * bernoulli k =
        ∑ k ∈ (Finset.Ico 2 (2 * m)).filter Even, ((2 * m + 1).choose k : ℚ) * bernoulli k := by
      rw [Finset.sum_filter_of_ne]
      intro k hk hne; by_contra hnot
      have h1lt : 1 < k := by simp only [Finset.mem_Ico] at hk; omega
      exact hne (by rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp hnot) h1lt, mul_zero])
    rw [hfilt]
    refine (Finset.sum_nbij' (fun j ↦ 2 * (j + 1)) (fun k ↦ k / 2 - 1)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
                     exact ⟨⟨by omega, by omega⟩, even_two_mul (j + 1)⟩)
      (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega)
      (fun j _ ↦ by omega)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hk
                     rcases hk.2 with ⟨r, rfl⟩; omega)
      (fun j _ ↦ by rw [Nat.choose_eq_descFactorial_div_factorial])).symm
  rw [hlast, hsplit, heven] at hsum
  have hne : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hne
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; linarith
private def bernoulliEvenRatTable : ℕ → ℚ
  | 1 => 1 / 6 | 2 => -1 / 30 | 3 => 1 / 42 | 4 => -1 / 30 | 5 => 5 / 66
  | 6 => -691 / 2730 | 7 => 7 / 6 | 8 => -3617 / 510 | 9 => 43867 / 798
  | 10 => -174611 / 330 | 11 => 854513 / 138 | 12 => -236364091 / 2730
  | 13 => 8553103 / 6 | 14 => -23749461029 / 870 | 15 => 8615841276005 / 14322
  | 16 => -7709321041217 / 510 | 17 => 2577687858367 / 6 | _ => 0
private def bernoulliEvenNumTable : ℕ → ℤ
  | 1 => 1 | 2 => -1 | 3 => 1 | 4 => -1 | 5 => 5 | 6 => -691 | 7 => 7 | 8 => -3617
  | 9 => 43867 | 10 => -174611 | 11 => 854513 | 12 => -236364091 | 13 => 8553103
  | 14 => -23749461029 | 15 => 8615841276005 | 16 => -7709321041217 | 17 => 2577687858367
  | _ => 0
private lemma bernoulli_two_mul_eq_table :
    ∀ m : ℕ, 1 ≤ m → m ≤ 17 → bernoulli (2 * m) = bernoulliEvenRatTable m := by
  intro m hm1 hm17
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [bernoulli_two_mul m hm1]
    have hsum : ∑ j ∈ Finset.range (m - 1),
        (((2 * m + 1).descFactorial (2 * (j + 1)) / (2 * (j + 1)).factorial : ℕ) : ℚ) *
          bernoulli (2 * (j + 1)) =
      ∑ j ∈ Finset.range (m - 1),
        (((2 * m + 1).descFactorial (2 * (j + 1)) / (2 * (j + 1)).factorial : ℕ) : ℚ) *
          bernoulliEvenRatTable (j + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [ih (j + 1) (by omega) (by omega) (by omega)]
    rw [hsum]
    interval_cases m <;>
      simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
        Nat.reduceMul, bernoulliEvenRatTable] <;>
      norm_num
private lemma bernoulli_even_num_eq (k : ℕ) (hk1 : 1 ≤ k) (hk17 : k ≤ 17) :
    (bernoulli (2 * k)).num = bernoulliEvenNumTable k := by
  rw [bernoulli_two_mul_eq_table k hk1 hk17]
  interval_cases k <;> norm_num [bernoulliEvenRatTable, bernoulliEvenNumTable]
/-- Exact value of the $32$-nd Bernoulli number: $B_{32} = -7709321041217 / 510$. -/
theorem bernoulli_32_eq : bernoulli 32 = -7709321041217 / 510 :=
  bernoulli_two_mul_eq_table 16 (by norm_num) (by norm_num)
/-- Divisibility of the numerator of $B_{32}$ by $37$. -/
theorem dvd_bernoulli_32_num_37 : (37 : ℤ) ∣ (bernoulli 32).num := by
  rw [bernoulli_32_eq]; norm_num
/-- Non-divisibility of the denominator of $B_{32}$ by $37$. -/
theorem not_dvd_bernoulli_32_den_37 : ¬ (37 : ℕ) ∣ (bernoulli 32).den := by
  rw [bernoulli_32_eq]; norm_num
/-- **Irregularity of $p = 37$**: $37$ fails Kummer–Bernoulli regularity because
$37 \mid \mathrm{num}(B_{32})$. -/
theorem not_isBernoulliRegularPrime_37 : ¬ IsBernoulliRegularPrime 37 := fun h ↦
  h.2.2 16 (by norm_num) (by norm_num) dvd_bernoulli_32_num_37
/-- **Uniqueness of the irregular index at $p = 37$**: $37$ divides $\mathrm{num}(B_{2k})$
for $2 \le 2k \le 34$ only at $2k = 32$. -/
theorem not_dvd_bernoulli_even_ne_32_37 :
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ 34 → 2 * k ≠ 32 → ¬ (37 : ℤ) ∣ (bernoulli (2 * k)).num := by
  intro k hk1 hk34 hk32
  rw [bernoulli_even_num_eq k hk1 (by omega)]
  have hlt : k ≤ 17 := by omega
  interval_cases k <;> simp_all [bernoulliEvenNumTable]
private lemma regular_prime_of_table {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ 31)
    (h : ∀ k : Fin ((p - 3) / 2), ¬ (p : ℤ) ∣ bernoulliEvenNumTable (k.1 + 1)) :
    IsBernoulliRegularPrime p :=
  ⟨hp, hodd, fun k hk1 hkp ↦ by
    rw [bernoulli_even_num_eq k hk1 (by omega)]
    simpa [Nat.sub_add_cancel hk1] using h ⟨k - 1, by omega⟩⟩
/-- **Unconditional Kummer–Bernoulli regularity for all odd primes $p \le 31$**:
every $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$ is regular. -/
theorem regular_odd_primes_le_31 :
    ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), IsBernoulliRegularPrime p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact regular_prime_of_table (by decide) ⟨1, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨3, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨5, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨6, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨8, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨9, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨11, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨14, rfl⟩ (by decide) (by decide)
  · exact regular_prime_of_table (by decide) ⟨15, rfl⟩ (by decide) (by decide)
/-- For $p = 5$, the fifth cyclotomic field $\mathbb{Q}(\zeta_5)$ has class number $1$. -/
theorem classNumber_cyclotomicField_five :
    NumberField.classNumber (CyclotomicField 5 ℚ) = 1 := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  exact NumberField.classNumber_eq_one_iff.mpr
    (IsCyclotomicExtension.Rat.five_pid (K := CyclotomicField 5 ℚ))
/-- **Concrete cyclotomic unit surjectivity witness for $p = 5$**. -/
theorem surjective_modPowQuot_cyclotomicField_five (C : Subgroup (𝓞 (CyclotomicField 5 ℚ))ˣ)
    (hidx : C.index = NumberField.classNumber (CyclotomicField 5 ℚ)) (m : ℕ) :
    Function.Surjective ((QuotientGroup.mk' (powMonoidHom (5 ^ m) :
      (𝓞 (CyclotomicField 5 ℚ))ˣ →* (𝓞 (CyclotomicField 5 ℚ))ˣ).range).comp C.subtype) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact surjective_modPowQuot_units_of_index_eq_classNumber 5 C hidx
    (by rw [classNumber_cyclotomicField_five]; decide) m
end BernoulliRegularity

section RegularPrimeWitness
variable (p : ℕ) [Fact p.Prime]
/-- Degree-$n$ cochain module for `regularPrimeWitnessComplex`: $\Lambda$ in degree $1$ and $0$
elsewhere. -/
abbrev regularWitnessObj : ℤ → Type
  | 1 => ℤ_[p]⟦X⟧
  | _ => PUnit
instance instRegularWitnessAddCommGroup : ∀ n : ℤ, AddCommGroup (regularWitnessObj p n)
  | 1 => inferInstanceAs (AddCommGroup ℤ_[p]⟦X⟧)
  | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)
instance instRegularWitnessModulePadic : ∀ n : ℤ, Module ℤ_[p] (regularWitnessObj p n)
  | 1 => inferInstanceAs (Module ℤ_[p] ℤ_[p]⟦X⟧)
  | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc _ => inferInstanceAs (Module ℤ_[p] PUnit)
instance instRegularWitnessModuleLambda : ∀ n : ℤ, Module ℤ_[p]⟦X⟧ (regularWitnessObj p n)
  | 1 => inferInstanceAs (Module ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)
  | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc _ => inferInstanceAs (Module ℤ_[p]⟦X⟧ PUnit)
instance instRegularWitnessIsScalarTower :
    ∀ n : ℤ, IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (regularWitnessObj p n)
  | 1 => inferInstanceAs (IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)
  | Int.ofNat 0 | Int.ofNat (_ + 2) | Int.negSucc _ =>
      inferInstanceAs (IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ PUnit)
/-- **Instantiated regular-prime Iwasawa cochain complex**: $H^1 \simeq \Lambda$, $H^2 = 0$,
$H^3 = 0$. -/
@[expose] def regularPrimeWitnessComplex : IwasawaCochainComplex.{0} p where
  obj := regularWitnessObj p
  d _ := 0
  d_comp_d _ _ := rfl
/-- Degree-$1$ cohomology of `regularPrimeWitnessComplex` is $\Lambda$-isomorphic to $\Lambda$. -/
def regularPrimeWitnessComplexCohom1Equiv :
    cohom (regularPrimeWitnessComplex p) 1 ≃ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ := by
  have hker : LinearMap.ker ((regularPrimeWitnessComplex p).d 1) = ⊤ := LinearMap.ker_zero
  have hsub : Subsingleton ((regularPrimeWitnessComplex p).obj (1 - 1)) :=
    inferInstanceAs (Subsingleton PUnit)
  have hbot : LinearMap.range (incomingCoboundaryMap (regularPrimeWitnessComplex p) 1) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ ⟨w, hw⟩ ↦ by
      rw [Subsingleton.elim w 0, map_zero] at hw; exact hw.symm
  exact (Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)
/-- **Full regular-prime witness verification** for every prime $p$ and every weight $i$:
$H^2_{\mathrm{cont}} = 0$, $\iota_{1, i-1}$ is bijective, $H^1_{\mathrm{cont}}$ is nontrivial,
and every $c = 0$ Chern map $\mathrm{ch}_1$ and every $\mathrm{ch}_2$ is surjective. -/
theorem regularPrimeWitnessComplex_properties (i : ℕ) :
    let C := regularPrimeWitnessComplex p
    let hu := (oneAddPPrincipalUnit p).2
    let m : ℤ := (i : ℤ) - 1
    Subsingleton (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2) ∧
    Function.Bijective (twistedTateDescentIota C hu m 1) ∧
    Nontrivial (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1) ∧
    (∀ {K₁ : Type v} [AddCommGroup K₁] [Module ℤ_[p] K₁]
      (ψ : gammaCoinvariants p (TateTwist (cohom C 1) hu m) →ₗ[ℤ_[p]] K₁)
      (ch₁ : K₁ →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 1),
      (∀ x, ch₁ (ψ x) = twistedTateDescentIota C hu m 1 x) → Function.Surjective ch₁) ∧
    (∀ {K₂ : Type w} [AddCommGroup K₂] [Module ℤ_[p] K₂]
      (ch₂ : K₂ →ₗ[ℤ_[p]] cohom (tateDescentComplex (tateTwistComplex C hu m)) 2),
      Function.Surjective ch₂) := by
  intro C hu m
  have : Subsingleton (C.obj 2) := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (C.obj 3) := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (cohom C 2) := inferInstance
  have : Subsingleton (cohom C 3) := inferInstance
  have : Subsingleton (gammaCoinvariants p (cohom C 2)) := gammaCoinvariants_of_subsingleton p _
  have : Module.Finite ℤ_[p]⟦X⟧ (cohom C 2) := Module.Finite.of_surjective (0 : ℤ_[p]⟦X⟧ →ₗ[_] _)
    fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨_, hH2, _, hBij, hCh1, hCh2⟩ := soule_regular_exact_surjectivity C hu
  have hnt1 : Nontrivial (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1) := by
    let e1 := gammaCoinvariantsEquivOfLinearEquiv (p := p)
      (tateTwistCongr hu m (regularPrimeWitnessComplexCohom1Equiv p))
    let e2 := tateTwistGammaCoinvariantsEquiv (M := ℤ_[p]⟦X⟧) hu m
    let a_m : ℤ_[p] := (((oneAddPPrincipalUnit p : ℤ_[p]ˣ)⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1
    have ha : (p : ℤ_[p]) ∣ a_m := dvd_tateTwist_shift hu m
    have hsmul : (PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧) •
        (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧) =
        Ideal.span {(PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧)} := by
      ext F
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
        smul_eq_mul, Ideal.mem_span_singleton, dvd_def, eq_comm]
    let e3 : (ℤ_[p]⟦X⟧ ⧸ (PowerSeries.X - PowerSeries.C a_m : ℤ_[p]⟦X⟧) •
        (⊤ : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧)) ≃ₗ[ℤ_[p]] ℤ_[p] :=
      ((Submodule.quotEquivOfEq _ _ hsmul).restrictScalars ℤ_[p]).trans
        (quotSpanXSubCEquivPadicInt ha).toLinearEquiv
    let eTot : gammaCoinvariants p (TateTwist (cohom C 1) hu m) ≃ₗ[ℤ_[p]] ℤ_[p] :=
      (e1.restrictScalars ℤ_[p]).trans (e2.trans e3)
    have : Nontrivial (gammaCoinvariants p (TateTwist (cohom C 1) hu m)) :=
      eTot.toEquiv.nontrivial
    exact (Equiv.ofBijective _ (hBij m)).symm.nontrivial
  exact ⟨hH2 m, hBij m, hnt1, fun ψ ch₁ hcomm ↦ hCh1 m ψ ch₁ hcomm, fun ch₂ ↦ hCh2 m ch₂⟩
/-- Explicit instantiation of regular-prime Soulé surjectivity together with Bernoulli regularity
for every odd prime $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$ and every weight $i \ge 2$. -/
theorem regular_primes_le_31_witness_surjectivity :
    ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ),
      IsBernoulliRegularPrime p ∧
      ∀ [Fact p.Prime] (i : ℕ), 2 ≤ i →
        let C := regularPrimeWitnessComplex p
        let hu := (oneAddPPrincipalUnit p).2
        let m : ℤ := (i : ℤ) - 1
        Subsingleton (cohom (tateDescentComplex (tateTwistComplex C hu m)) 2) ∧
        Function.Bijective (twistedTateDescentIota C hu m 1) ∧
        Nontrivial (cohom (tateDescentComplex (tateTwistComplex C hu m)) 1) := by
  intro p hp
  refine ⟨regular_odd_primes_le_31 p hp, fun i _ ↦ ?_⟩
  have h := regularPrimeWitnessComplex_properties.{0, 0} p i
  exact ⟨h.1, h.2.1, h.2.2.1⟩
end RegularPrimeWitness

section IrregularPrime37Witness
/-- Canonical Teichmüller character $\omega : (\mathbb{Z}/p\mathbb{Z})^\times \to
\mathbb{Z}_p^\times$ constructed via `TauCeti.teichmuller` and `PadicInt.residueField`. -/
def teichmullerUnitHom (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℤ_[p]ˣ :=
  (TauCeti.teichmuller ℤ_[p]).comp
    (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv).toMonoidHom
/-- The Teichmüller character `teichmullerUnitHom` is injective. -/
theorem teichmullerUnitHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (teichmullerUnitHom p) := by
  rw [teichmullerUnitHom]
  exact (TauCeti.teichmuller_injective ℤ_[p]).comp
    (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv).injective
/-- Reduction modulo $p$ of `teichmullerUnitHom p δ` recovers `δ`. -/
@[simp] theorem toZMod_teichmullerUnitHom (p : ℕ) [Fact p.Prime] (δ : (ZMod p)ˣ) :
    PadicInt.toZMod ((teichmullerUnitHom p δ : ℤ_[p]ˣ) : ℤ_[p]) = (δ : ZMod p) := by
  rw [teichmullerUnitHom, MonoidHom.comp_apply, PadicInt.toZMod_eq_residueField_comp_residue,
    RingHom.comp_apply, TauCeti.residue_teichmuller]
  change PadicInt.residueField ((PadicInt.residueField (p := p)).symm (δ : ZMod p)) = (δ : ZMod p)
  exact (PadicInt.residueField (p := p)).apply_symm_apply (δ : ZMod p)
/-- The $k$-th integer power $\omega^k : (\mathbb{Z}/p\mathbb{Z})^\times \to \mathbb{Z}_p^\times$
of the Teichmüller character. -/
def teichmullerChar (p : ℕ) [Fact p.Prime] (k : ℤ) : (ZMod p)ˣ →* ℤ_[p]ˣ :=
  (zpowGroupHom k).comp (teichmullerUnitHom p)
/-- Evaluation of `teichmullerChar`. -/
@[simp] theorem teichmullerChar_apply (p : ℕ) [Fact p.Prime] (k : ℤ) (δ : (ZMod p)ˣ) :
    teichmullerChar p k δ = (teichmullerUnitHom p δ) ^ k := by
  rw [teichmullerChar]; rfl
/-- Scoped primality instance for $p = 37$. -/
scoped instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
/-- The cardinality $|(\mathbb{Z}/37\mathbb{Z})^\times| = 36$ is a unit in $\mathbb{Z}_{37}$. -/
theorem isUnit_card_zmod37_units : IsUnit (Nat.card (ZMod 37)ˣ : ℤ_[37]) := by
  have hcard : Nat.card (ZMod 37)ˣ = 36 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : Nat.Prime 37)]
  rw [hcard, PadicInt.isUnit_natCast_iff]
  decide
/-- The irregular-prime parameter $\alpha_{37} = (u_0^{-31} - 1) + 37 \in 37 \mathbb{Z}_{37}$
where $u_0 = 1 + 37$. -/
def alpha37 : ℤ_[37] :=
  ((((oneAddPPrincipalUnit 37 : ℤ_[37]ˣ)⁻¹ ^ (31 : ℤ) : ℤ_[37]ˣ) : ℤ_[37]) - 1) + 37
private lemma dvd_alpha37 : (37 : ℤ_[37]) ∣ alpha37 :=
  dvd_add (dvd_tateTwist_shift (oneAddPPrincipalUnit 37).2 31) (dvd_refl 37)
/-- The rank-$1$ $\mathbb{Z}_{37}$-free Iwasawa torsion module
$X_{37} = \Lambda / (X - \alpha_{37})$. -/
abbrev Irregular37Module : Type :=
  ℤ_[37]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C alpha37 : ℤ_[37]⟦X⟧)}
/-- Degree-$1$ character-twisted module for `irregular37Complex`. -/
abbrev Irreg37H1 : Type := CharActionModule (teichmullerChar 37 (-31)) ℤ_[37]⟦X⟧
/-- Degree-$2$ character-twisted module for `irregular37Complex`. -/
abbrev Irreg37H2 : Type := CharActionModule (teichmullerChar 37 (-31)) Irregular37Module
/-- Degree-$n$ cochain module for `irregular37Complex`. -/
abbrev irregular37Obj : ℤ → Type
  | 1 => Irreg37H1
  | 2 => Irreg37H2
  | _ => PUnit
instance instIrreg37AddCommGroup : ∀ n : ℤ, AddCommGroup (irregular37Obj n)
  | 1 => inferInstanceAs (AddCommGroup Irreg37H1)
  | 2 => inferInstanceAs (AddCommGroup Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)
instance instIrreg37ModulePadic : ∀ n : ℤ, Module ℤ_[37] (irregular37Obj n)
  | 1 => inferInstanceAs (Module ℤ_[37] Irreg37H1)
  | 2 => inferInstanceAs (Module ℤ_[37] Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => inferInstanceAs (Module ℤ_[37] PUnit)
instance instIrreg37ModuleLambda : ∀ n : ℤ, Module ℤ_[37]⟦X⟧ (irregular37Obj n)
  | 1 => inferInstanceAs (Module ℤ_[37]⟦X⟧ Irreg37H1)
  | 2 => inferInstanceAs (Module ℤ_[37]⟦X⟧ Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ => inferInstanceAs (Module ℤ_[37]⟦X⟧ PUnit)
instance instIrreg37IsScalarTower : ∀ n : ℤ, IsScalarTower ℤ_[37] ℤ_[37]⟦X⟧ (irregular37Obj n)
  | 1 => inferInstanceAs (IsScalarTower ℤ_[37] ℤ_[37]⟦X⟧ Irreg37H1)
  | 2 => inferInstanceAs (IsScalarTower ℤ_[37] ℤ_[37]⟦X⟧ Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ =>
      inferInstanceAs (IsScalarTower ℤ_[37] ℤ_[37]⟦X⟧ PUnit)
instance instIrreg37DistribMulAction : ∀ n : ℤ, DistribMulAction (ZMod 37)ˣ (irregular37Obj n)
  | 1 => inferInstanceAs (DistribMulAction (ZMod 37)ˣ Irreg37H1)
  | 2 => inferInstanceAs (DistribMulAction (ZMod 37)ˣ Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ =>
      inferInstanceAs (DistribMulAction (ZMod 37)ˣ PUnit)
instance instIrreg37SMulCommLambda :
    ∀ n : ℤ, SMulCommClass (ZMod 37)ˣ ℤ_[37]⟦X⟧ (irregular37Obj n)
  | 1 => inferInstanceAs (SMulCommClass (ZMod 37)ˣ ℤ_[37]⟦X⟧ Irreg37H1)
  | 2 => inferInstanceAs (SMulCommClass (ZMod 37)ˣ ℤ_[37]⟦X⟧ Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ =>
      inferInstanceAs (SMulCommClass (ZMod 37)ˣ ℤ_[37]⟦X⟧ PUnit)
instance instIrreg37SMulCommPadic :
    ∀ n : ℤ, SMulCommClass (ZMod 37)ˣ ℤ_[37] (irregular37Obj n)
  | 1 => inferInstanceAs (SMulCommClass (ZMod 37)ˣ ℤ_[37] Irreg37H1)
  | 2 => inferInstanceAs (SMulCommClass (ZMod 37)ˣ ℤ_[37] Irreg37H2)
  | Int.ofNat 0 | Int.ofNat (_ + 3) | Int.negSucc _ =>
      inferInstanceAs (SMulCommClass (ZMod 37)ˣ ℤ_[37] PUnit)
/-- **Instantiated irregular prime $p = 37$ equivariant cochain complex** over
$\Delta = (\mathbb{Z}/37\mathbb{Z})^\times$: nontrivial $H^1$, $H^2 \simeq \Lambda/(X - \alpha)$
with $\Delta$-action $\omega^{-31}$, and $H^3 = 0$. -/
@[expose] def irregular37Complex : DeltaEquivariantComplex.{0, 0} 37 (ZMod 37)ˣ where
  obj := irregular37Obj
  d _ := 0
  d_comp_d _ _ := rfl
  d_smul _ _ _ := (smul_zero _).symm
private def cohomEquivObjOfZeroD {p : ℕ} [Fact p.Prime] (C : IwasawaCochainComplex.{u} p)
    (hd : ∀ n, C.d n = 0) (k : ℤ) : cohom C k ≃ₗ[ℤ_[p]⟦X⟧] C.obj k := by
  have hker : LinearMap.ker (C.d k) = ⊤ := by rw [hd k]; exact LinearMap.ker_zero
  have hbot : LinearMap.range (incomingCoboundaryMap C k) = ⊥ :=
    forall_int_of_succ (P := fun n ↦ LinearMap.range (incomingCoboundaryMap C n) = ⊥)
      (fun k' ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
        rw [mem_range_incomingCoboundaryMap_succ_iff] at hy
        obtain ⟨w, hw⟩ := hy
        rw [hd k', LinearMap.zero_apply] at hw
        exact Subtype.ext hw.symm) k
  exact (Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)
private theorem isInSouleSerreClass_iff_of_addEquiv {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ B) (n : ℕ) :
    AddCommGroup.IsInSouleSerreClass n A ↔ AddCommGroup.IsInSouleSerreClass n B := by
  simp only [AddCommGroup.isInSouleSerreClass_iff_exists_pos_nat]
  refine ⟨fun ⟨m, hm, hp, hann⟩ ↦ ⟨m, hm, hp, fun y ↦ ?_⟩,
    fun ⟨m, hm, hp, hann⟩ ↦ ⟨m, hm, hp, fun x ↦ ?_⟩⟩
  · simpa [map_nsmul, map_zero] using congrArg e (hann (e.symm y))
  · simpa [map_nsmul, map_zero] using congrArg e.symm (hann (e x))
/-- **Irregular weight $i = 32$ witness at $p = 37$ ($\chi = \omega^{-31}$, $m = 31$)**:
$H^2_{\mathrm{cont}} \simeq_{\mathbb{Z}_{37}} \mathbb{Z}/37\mathbb{Z}$ is finite, nontrivial,
has cardinality $37$ (divisible by $37$), fails membership in $\mathcal{S}_{37}$, and belongs
to $\mathcal{S}_{38}$. -/
theorem irregular37Complex_weight32_properties :
    let χ := teichmullerChar 37 (-31)
    let Cχ := isotypicComplex irregular37Complex isUnit_card_zmod37_units χ
    let H2 := cohom (tateDescentComplex (tateTwistComplex Cχ (oneAddPPrincipalUnit 37).2 31)) 2
    Nontrivial (cohom irregular37Complex.toIwasawaCochainComplex 1) ∧
    Finite H2 ∧
    Nonempty (H2 ≃ₗ[ℤ_[37]] ZMod 37) ∧
    Nat.card H2 = 37 ∧
    Nontrivial H2 ∧
    37 ∣ Nat.card H2 ∧
    ¬ AddCommGroup.IsInSouleSerreClass 37 H2 ∧
    AddCommGroup.IsInSouleSerreClass 38 H2 := by
  intro χ Cχ H2
  have hnt1 : Nontrivial (cohom irregular37Complex.toIwasawaCochainComplex 1) := by
    let e1 : cohom irregular37Complex.toIwasawaCochainComplex 1 ≃ₗ[ℤ_[37]⟦X⟧] ℤ_[37]⟦X⟧ :=
      (cohomEquivObjOfZeroD irregular37Complex.toIwasawaCochainComplex
        (fun _ ↦ rfl) 1).trans CharActionModule.linearEquiv
    exact e1.toEquiv.nontrivial
  have h3sub : Subsingleton (cohom Cχ 3) := by
    have : Subsingleton (irregular37Complex.obj 3) := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (Cχ.obj 3) := inferInstanceAs
      (Subsingleton (isotypicSubmodule isUnit_card_zmod37_units χ PUnit))
    exact inferInstance
  have hCχ_d0 : ∀ n, Cχ.d n = 0 := fun n ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_isotypicComplex_d irregular37Complex isUnit_card_zmod37_units χ n x]; rfl
  let eCohom2 : cohom Cχ 2 ≃ₗ[ℤ_[37]⟦X⟧] Irregular37Module :=
    (cohomEquivObjOfZeroD Cχ hCχ_d0 2).trans
      (isotypicSubmoduleCharActionEquiv isUnit_card_zmod37_units χ Irregular37Module)
  let eDesc := twistedTateDescentDegreeTwoEquiv Cχ (oneAddPPrincipalUnit 37).2 31
  let eCoinv1 := (gammaCoinvariantsEquivOfLinearEquiv (p := 37)
    (tateTwistCongr (oneAddPPrincipalUnit 37).2 31 eCohom2)).restrictScalars ℤ_[37]
  let eCoinv2 := tateTwistGammaCoinvariantsEquiv (M := Irregular37Module)
    (oneAddPPrincipalUnit 37).2 31
  let eEval : Irregular37Module ≃ₗ[ℤ_[37]] ℤ_[37] :=
    (quotSpanXSubCEquivPadicInt dvd_alpha37).toLinearEquiv
  let a31 : ℤ_[37] :=
    (((oneAddPPrincipalUnit 37 : ℤ_[37]ˣ)⁻¹ ^ (31 : ℤ) : ℤ_[37]ˣ) : ℤ_[37]) - 1
  let S₁ : Submodule ℤ_[37] Irregular37Module :=
    ((PowerSeries.X - PowerSeries.C a31 : ℤ_[37]⟦X⟧) •
      (⊤ : Submodule ℤ_[37]⟦X⟧ Irregular37Module)).restrictScalars ℤ_[37]
  have hS : S₁.map eEval.toLinearMap = Ideal.span {(37 : ℤ_[37])} := by
    ext r
    simp only [Submodule.mem_map, S₁, Submodule.restrictScalars_mem,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, LinearEquiv.coe_toLinearMap]
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨evalPadicPowerSeries F alpha37, ?_⟩
      change quotSpanXSubCEquivPadicInt dvd_alpha37
        (Ideal.Quotient.mk _ ((PowerSeries.X - PowerSeries.C a31) * F)) = _
      rw [quotSpanXSubCEquivPadicInt_mk, evalPadicPowerSeries_mul dvd_alpha37,
        evalPadicPowerSeries_sub _ _ dvd_alpha37, evalPadicPowerSeries_X,
        evalPadicPowerSeries_C, alpha37, add_sub_cancel_left]
    · refine ⟨(PowerSeries.X - PowerSeries.C a31 : ℤ_[37]⟦X⟧) •
        Ideal.Quotient.mk _ (PowerSeries.C c), ⟨Ideal.Quotient.mk _ (PowerSeries.C c), rfl⟩, ?_⟩
      change quotSpanXSubCEquivPadicInt dvd_alpha37
        (Ideal.Quotient.mk _ ((PowerSeries.X - PowerSeries.C a31) * PowerSeries.C c)) = r
      rw [quotSpanXSubCEquivPadicInt_mk, evalPadicPowerSeries_mul dvd_alpha37,
        evalPadicPowerSeries_sub _ _ dvd_alpha37, evalPadicPowerSeries_X,
        evalPadicPowerSeries_C, evalPadicPowerSeries_C, alpha37, add_sub_cancel_left, hc]
  let eMod37 : (ℤ_[37] ⧸ Ideal.span {(37 : ℤ_[37])}) ≃ₗ[ℤ_[37]] ZMod 37 := by
    have hker : RingHom.ker (PadicInt.toZMod (p := 37)) = Ideal.span {(37 : ℤ_[37])} := by
      ext x; rw [RingHom.mem_ker, PadicInt.toZMod_eq_zero_iff_dvd, Ideal.mem_span_singleton]
      norm_num
    have hsurj : Function.Surjective (PadicInt.toZMod (p := 37)) := fun z ↦
      ⟨(z.val : ℤ_[37]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    let hring : (ℤ_[37] ⧸ Ideal.span {(37 : ℤ_[37])}) ≃+* ZMod 37 :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective hsurj)
    exact
      { toFun := hring, invFun := hring.symm, left_inv := hring.left_inv,
        right_inv := hring.right_inv, map_add' := hring.map_add,
        map_smul' := fun r q ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
          simp only [RingHom.id_apply]
          have h1 : hring (r • Ideal.Quotient.mk _ s) = hring (Ideal.Quotient.mk _ (r * s)) := rfl
          rw [h1, show Ideal.Quotient.mk (Ideal.span {(37 : ℤ_[37])}) (r * s) =
            Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ s from map_mul _ r s, map_mul]
          have hr : hring (Ideal.Quotient.mk _ r) = PadicInt.toZMod r := rfl
          rw [hr]; rfl }
  let eTot : H2 ≃ₗ[ℤ_[37]] ZMod 37 :=
    eDesc.symm.trans (eCoinv1.trans (eCoinv2.trans
      ((Submodule.Quotient.equiv S₁ (Ideal.span {(37 : ℤ_[37])}) eEval hS).trans eMod37)))
  have hfin : Finite H2 := Finite.of_equiv (ZMod 37) eTot.symm.toEquiv
  have hcard : Nat.card H2 = 37 := by rw [Nat.card_congr eTot.toEquiv, Nat.card_zmod]
  have hnt : Nontrivial H2 := eTot.toEquiv.nontrivial
  have hnot37 : ¬ AddCommGroup.IsInSouleSerreClass 37 H2 := by
    rw [isInSouleSerreClass_iff_of_addEquiv eTot.toAddEquiv 37]
    exact not_isInSouleSerreClass_37_zmod_37
  have hin38 : AddCommGroup.IsInSouleSerreClass 38 H2 := by
    rw [isInSouleSerreClass_iff_of_addEquiv eTot.toAddEquiv 38]
    exact isInSouleSerreClass_38_zmod_37
  exact ⟨hnt1, hfin, ⟨eTot⟩, hcard, hnt, by rw [hcard], hnot37, hin38⟩
/-- For any integer weight $i$ with $\omega^{1-i} \ne \omega^{-31}$, the $\omega^{1-i}$-isotypic
component of $H^2$ of `irregular37Complex` and the corresponding twisted descent group
$H^2_{\mathrm{cont}}$ both vanish. -/
theorem irregular37Complex_vanishing_of_char_ne (i : ℤ)
    (hne : teichmullerChar 37 (1 - i) ≠ teichmullerChar 37 (-31)) :
    let χ := teichmullerChar 37 (1 - i)
    let Cχ := isotypicComplex irregular37Complex isUnit_card_zmod37_units χ
    Subsingleton (isotypicSubmodule isUnit_card_zmod37_units χ
      (cohom irregular37Complex.toIwasawaCochainComplex 2)) ∧
    Subsingleton (cohom (tateDescentComplex (tateTwistComplex Cχ
      (oneAddPPrincipalUnit 37).2 (i - 1))) 2) := by
  intro χ Cχ
  have hsubObj2 : Subsingleton (Cχ.obj 2) :=
    subsingleton_isotypicSubmodule_charActionModule_of_ne isUnit_card_zmod37_units hne
      Irregular37Module
  have hsubObj3 : Subsingleton (Cχ.obj 3) :=
    inferInstanceAs (Subsingleton (isotypicSubmodule isUnit_card_zmod37_units χ PUnit))
  have hsubCohom2 : Subsingleton (cohom Cχ 2) := inferInstance
  have hsubCohom3 : Subsingleton (cohom Cχ 3) := inferInstance
  have hsubIso : Subsingleton (isotypicSubmodule isUnit_card_zmod37_units χ
      (cohom irregular37Complex.toIwasawaCochainComplex 2)) :=
    (isotypicComplexCohomEquiv irregular37Complex isUnit_card_zmod37_units χ
      2).symm.toEquiv.subsingleton
  have hsubTw : Subsingleton (TateTwist (cohom Cχ 2) (oneAddPPrincipalUnit 37).2 (i - 1)) :=
    ⟨fun a b ↦ TateTwist.ext (Subsingleton.elim a.val b.val)⟩
  have hsubCoinv : Subsingleton
      (gammaCoinvariants 37 (TateTwist (cohom Cχ 2) (oneAddPPrincipalUnit 37).2 (i - 1))) :=
    gammaCoinvariants_of_subsingleton 37 _
  have hsubCont : Subsingleton (cohom (tateDescentComplex (tateTwistComplex Cχ
      (oneAddPPrincipalUnit 37).2 (i - 1))) 2) :=
    (twistedTateDescentDegreeTwoEquiv Cχ (oneAddPPrincipalUnit 37).2
      (i - 1)).symm.injective.subsingleton
  exact ⟨hsubIso, hsubCont⟩
private theorem teichmullerChar37_ne_of_pow_ne {i : ℤ} {k : ℕ} (hk : (k : ℤ) = 32 - i)
    (hpow : (2 : ZMod 37) ^ k ≠ 1) :
    teichmullerChar 37 (1 - i) ≠ teichmullerChar 37 (-31) := by
  intro heq
  let δ₂ : (ZMod 37)ˣ := Units.mkOfMulEqOne 2 19 (by decide)
  have hδ := congrArg (fun f : (ZMod 37)ˣ →* ℤ_[37]ˣ ↦ f δ₂) heq
  simp only [teichmullerChar_apply, ← map_zpow] at hδ
  have hunit : δ₂ ^ (1 - i) = δ₂ ^ (-31 : ℤ) := teichmullerUnitHom_injective 37 hδ
  have hdiff : δ₂ ^ (32 - i) = 1 := by
    have hmul : δ₂ ^ (1 - i) * (δ₂ ^ (-31 : ℤ))⁻¹ = 1 := by rw [hunit, mul_inv_cancel]
    rw [← zpow_neg, ← zpow_add, show (1 - i) + -(-31 : ℤ) = 32 - i by ring] at hmul
    exact hmul
  rw [← hk, zpow_natCast] at hdiff
  exact hpow (by simpa [δ₂] using congrArg Units.val hdiff)
/-- **Vanishing of $H^2_{\mathrm{cont}}$ at weights $i = 3, 5, 7$ for `irregular37Complex`**,
proved unconditionally by evaluating Teichmüller characters at the primitive root
$2 \in (\mathbb{Z}/37\mathbb{Z})^\times$. -/
theorem irregular37Complex_regular_weights_3_5_7 :
    ∀ i ∈ ({3, 5, 7} : Finset ℤ),
      let χ := teichmullerChar 37 (1 - i)
      let Cχ := isotypicComplex irregular37Complex isUnit_card_zmod37_units χ
      Subsingleton (isotypicSubmodule isUnit_card_zmod37_units χ
        (cohom irregular37Complex.toIwasawaCochainComplex 2)) ∧
      Subsingleton (cohom (tateDescentComplex (tateTwistComplex Cχ
        (oneAddPPrincipalUnit 37).2 (i - 1))) 2) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact irregular37Complex_vanishing_of_char_ne 3
      (teichmullerChar37_ne_of_pow_ne (k := 29) (by norm_num) (by decide))
  · exact irregular37Complex_vanishing_of_char_ne 5
      (teichmullerChar37_ne_of_pow_ne (k := 27) (by norm_num) (by decide))
  · exact irregular37Complex_vanishing_of_char_ne 7
      (teichmullerChar37_ne_of_pow_ne (k := 25) (by norm_num) (by decide))
end IrregularPrime37Witness
end
end PaperLib.Iwasawa.TateSoule
