/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.AbelianMuZero.CyclotomicTowerLayers
public import PaperLib.NumberTheory.Iwasawa.ClassGroupTower
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.Summary
public import PaperLib.NumberTheory.Iwasawa.FerreroWashington.AbelianMuTower
public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.PlusShaGrowth.MuBase
public import PaperLib.NumberTheory.Iwasawa.PlusShaGrowth.MuVanishing
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Ferrero–Washington $\mu = 0$ Bounds Along Cyclotomic $\mathbb{Z}_p$-Towers

Quantitative Ferrero–Washington $\mu = 0$ bounds for Iwasawa modules, involution minus-eigenspaces,
controlled finite-layer sequences, cyclotomic class-group towers, Weierstrass $(\mu, \lambda)$
divisibility squeezes, and the shifted Stickelberger / Kubota–Leopoldt power series:

1. `CyclotomicTowerControlBundle`, `HasFiniteKernelAmbientMap`, `HasUniformLayerControl`.
2. `plusMinusSectorEquiv`, `mu_lambda_charIdeal_plus_minus_split`,
   `isTorsion_mu_lambda_le_of_finite_ker`, `mu_eq_zero_minusSector_of_ambient_mu_zero`.
3. All-prime `ferreroWashington_mu_eq_zero_minusSector` and `_composite`.
4. `cyclotomicTower_layer_growth_bound`, `cyclotomicTwoTower_minusSector_layer_bound` (conductors
   $4 d_i$, $d_i$ odd), `cyclotomicOddTower_minusSector_layer_bound`, class-number growth.
5. Weierstrass squeeze (`associated_of_dvd_of_mu_lambda_eq`) and ACNF slope uniqueness
   (`sum_mu_lambda_eq_of_bounded_valuation_diff`).
6. `kubotaLeopoldtIwasawaSeries`, `_muInvariant_eq_zero`, and mod-$p^{n + 1}$ evaluation.
7. Closed `0`-binder verifications and four drop-one sharpness counterexamples.

## References

* B. Ferrero and L. C. Washington, Ann. of Math. (2) **109** (1979), 377–395, MR0528968.
* B. Mazur and A. Wiles, Invent. Math. **76** (1984), 179–330, MR0742853.
* A. Wiles, Ann. of Math. (2) **131** (1990), 493–540, MR1053488.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer (1997),
  Ch. 7 & 13, ISBN 978-0-387-94762-4.
-/

public section

noncomputable section

open IsLocalRing Iwasawa Iwasawa.DigitMuVanishing NumberField PowerSeries
  PaperLib.Iwasawa.CoatesLichtenbaumTorsion
  PaperLib.Iwasawa.CyclotomicTower
  PaperLib.Iwasawa.PlusShaGrowth.MuBase
  PaperLib.Iwasawa.PlusShaGrowth.MuVanishing
open scoped BigOperators NumberField Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

/-! ### 1. Data-Only Cyclotomic Tower-Control Bundle and Standalone Predicates -/

section TowerControlAndPredicates

/-- Data-only carrier for a cyclotomic $\mathbb{Z}_p$-tower Iwasawa control system over a DVR
$\mathcal{O}$ (`uniformizer`, `ambientMap`, `controlMap`). -/
structure CyclotomicTowerControlBundle (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (M M_amb : Type*) [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb]
    (A : ℕ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)] where
  /-- Uniformizer $\varpi \in \mathcal{O}$ generating $\mathfrak{m}_{\mathcal{O}}$. -/
  uniformizer : O
  /-- Comparison $\Lambda$-linear homomorphism $M \to M_{\mathrm{amb}}$. -/
  ambientMap : M →ₗ[O⟦X⟧] M_amb
  /-- Level-$n$ coinvariant control map $M / \omega_{p, n} M \to_{\mathcal{O}} A_n$. -/
  controlMap : ∀ n : ℕ, QuotSMulTop (Iwasawa.omegaSeries p O n) M →ₗ[O] A n

/-- Standalone admissibility predicate on `D.ambientMap`. -/
@[expose]
def HasFiniteKernelAmbientMap {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M M_amb : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
    (D : CyclotomicTowerControlBundle p O M M_amb A) : Prop :=
  Irreducible D.uniformizer ∧ Module.Finite O⟦X⟧ M ∧ Module.Finite O⟦X⟧ M_amb ∧
    Module.IsTorsion O⟦X⟧ M_amb ∧ Finite (LinearMap.ker D.ambientMap)

/-- Standalone Mazur–Greenberg uniform control predicate with cokernel bound $C_{\mathrm{ctrl}}$. -/
@[expose]
def HasUniformLayerControl {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {M M_amb : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
    (D : CyclotomicTowerControlBundle p O M M_amb A) (C_ctrl : ℕ) : Prop :=
  (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) ∧
    (∀ n : ℕ, Finite (A n ⧸ LinearMap.range (D.controlMap n)) ∧
      Nat.card (A n ⧸ LinearMap.range (D.controlMap n)) ≤ C_ctrl)

end TowerControlAndPredicates

/-! ### 2. Plus/Minus Eigenspace Splitting and Finite-Kernel Inheritance -/

section EigenspaceAndInheritance

/-- The minus-eigenspace $\Lambda$-submodule $N^- = \ker(\tau + \mathrm{id})$. -/
@[expose]
def minusSectorSubmodule {O N : Type*} [CommRing O] [AddCommGroup N] [Module O⟦X⟧ N]
    (τ : N →ₗ[O⟦X⟧] N) : Submodule O⟦X⟧ N := LinearMap.ker (τ + LinearMap.id)

/-- Membership criterion for `minusSectorSubmodule`: $x \in N^- \iff \tau x = -x$. -/
@[simp]
theorem mem_minusSectorSubmodule {O N : Type*} [CommRing O] [AddCommGroup N] [Module O⟦X⟧ N]
    (τ : N →ₗ[O⟦X⟧] N) {x : N} : x ∈ minusSectorSubmodule τ ↔ τ x = -x := by
  simp [minusSectorSubmodule, add_eq_zero_iff_eq_neg]

/-- The plus-eigenspace $\Lambda$-submodule $N^+ = \ker(\tau - \mathrm{id})$. -/
@[expose]
def plusSectorSubmodule {O N : Type*} [CommRing O] [AddCommGroup N] [Module O⟦X⟧ N]
    (τ : N →ₗ[O⟦X⟧] N) : Submodule O⟦X⟧ N := LinearMap.ker (τ - LinearMap.id)

/-- Membership criterion for `plusSectorSubmodule`: $x \in N^+ \iff \tau x = x$. -/
@[simp]
theorem mem_plusSectorSubmodule {O N : Type*} [CommRing O] [AddCommGroup N] [Module O⟦X⟧ N]
    (τ : N →ₗ[O⟦X⟧] N) {x : N} : x ∈ plusSectorSubmodule τ ↔ τ x = x := by
  simp [plusSectorSubmodule, sub_eq_zero]

/-- **Canonical plus/minus eigenspace splitting over $\mathcal{O}\llbracket X \rrbracket$**:
when $2 \in \mathcal{O}^\times$ and $\tau \circ \tau = \mathrm{id}$,
$x \mapsto (\frac{1}{2}(x + \tau x), \frac{1}{2}(x - \tau x))$ is an isomorphism
$N \simeq_\Lambda N^+ \times N^-$. -/
@[expose]
def plusMinusSectorEquiv {O N : Type*} [CommRing O] [AddCommGroup N] [Module O⟦X⟧ N]
    (h2 : IsUnit (2 : O)) {τ : N →ₗ[O⟦X⟧] N} (hτ : τ.comp τ = LinearMap.id) :
    N ≃ₗ[O⟦X⟧] plusSectorSubmodule τ × minusSectorSubmodule τ :=
  let inv2 : O⟦X⟧ := PowerSeries.C ((h2.unit⁻¹ : Oˣ) : O)
  have h2inv : (2 : O⟦X⟧) * inv2 = 1 := by
    rw [show (2 : O⟦X⟧) = PowerSeries.C (2 : O) from (map_ofNat PowerSeries.C 2).symm,
      ← map_mul, show (2 : O) * ((h2.unit⁻¹ : Oˣ) : O) = 1 from by simp, map_one]
  have hτ2 : ∀ x : N, τ (τ x) = x := fun x ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hτ x
  { toFun := fun x ↦
      (⟨inv2 • (x + τ x), by
          rw [mem_plusSectorSubmodule, map_smul, map_add, hτ2, add_comm]⟩,
       ⟨inv2 • (x - τ x), by
          rw [mem_minusSectorSubmodule, map_smul, map_sub, hτ2, ← smul_neg, neg_sub]⟩)
    invFun := fun y ↦ y.1.1 + y.2.1
    map_add' := fun x y ↦ by
      ext
      · change inv2 • ((x + y) + τ (x + y)) = inv2 • (x + τ x) + inv2 • (y + τ y)
        rw [map_add, ← smul_add]; congr 1; abel
      · change inv2 • ((x + y) - τ (x + y)) = inv2 • (x - τ x) + inv2 • (y - τ y)
        rw [map_add, ← smul_add]; congr 1; abel
    map_smul' := fun r x ↦ by
      ext
      · change inv2 • (r • x + τ (r • x)) = r • (inv2 • (x + τ x))
        rw [map_smul, ← smul_add, smul_comm]
      · change inv2 • (r • x - τ (r • x)) = r • (inv2 • (x - τ x))
        rw [map_smul, ← smul_sub, smul_comm]
    left_inv := fun x ↦ by
      change inv2 • (x + τ x) + inv2 • (x - τ x) = x
      rw [← smul_add, show (x + τ x) + (x - τ x) = (2 : O⟦X⟧) • x by rw [two_smul]; abel,
        ← mul_smul, mul_comm inv2 2, h2inv, one_smul]
    right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
      have ha' := (mem_plusSectorSubmodule τ).mp ha; have hb' := (mem_minusSectorSubmodule τ).mp hb
      ext
      · change inv2 • ((a + b) + τ (a + b)) = a
        rw [map_add, ha', hb', show (a + b) + (a + -b) = (2 : O⟦X⟧) • a by rw [two_smul]; abel,
          ← mul_smul, mul_comm inv2 2, h2inv, one_smul]
      · change inv2 • ((a + b) - τ (a + b)) = b
        rw [map_add, ha', hb', show (a + b) - (a + -b) = (2 : O⟦X⟧) • b by rw [two_smul]; abel,
          ← mul_smul, mul_comm inv2 2, h2inv, one_smul] }

/-- Inverse action of `plusMinusSectorEquiv`: $(a, b) \mapsto a + b$. -/
@[simp]
theorem plusMinusSectorEquiv_symm_apply {O N : Type*} [CommRing O] [AddCommGroup N]
    [Module O⟦X⟧ N] (h2 : IsUnit (2 : O)) {τ : N →ₗ[O⟦X⟧] N} (hτ : τ.comp τ = LinearMap.id)
    (y : plusSectorSubmodule τ × minusSectorSubmodule τ) :
    (plusMinusSectorEquiv h2 hτ).symm y = y.1.1 + y.2.1 := rfl

/-- **Additivity of $\mu$, $\lambda$, and multiplicativity of $\mathrm{char}_\Lambda$ under
plus/minus involution splitting** when $2 \in \mathcal{O}^\times$. -/
theorem mu_lambda_charIdeal_plus_minus_split {O N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N]
    (h2 : IsUnit (2 : O)) {τ : N →ₗ[O⟦X⟧] N} (hτ : τ.comp τ = LinearMap.id)
    (hN : Module.IsTorsion O⟦X⟧ N) :
    Module.Finite O⟦X⟧ (plusSectorSubmodule τ) ∧ Module.Finite O⟦X⟧ (minusSectorSubmodule τ) ∧
      Module.IsTorsion O⟦X⟧ (plusSectorSubmodule τ) ∧
      Module.IsTorsion O⟦X⟧ (minusSectorSubmodule τ) ∧
      TauCeti.Iwasawa.muInvariant O N = TauCeti.Iwasawa.muInvariant O (plusSectorSubmodule τ) +
        TauCeti.Iwasawa.muInvariant O (minusSectorSubmodule τ) ∧
      TauCeti.Iwasawa.lambdaInvariant O N =
        TauCeti.Iwasawa.lambdaInvariant O (plusSectorSubmodule τ) +
          TauCeti.Iwasawa.lambdaInvariant O (minusSectorSubmodule τ) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ N =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ (plusSectorSubmodule τ) *
          TauCeti.Iwasawa.charIdeal O⟦X⟧ (minusSectorSubmodule τ) := by
  let e := plusMinusSectorEquiv h2 hτ
  let P := plusSectorSubmodule τ; let Q := minusSectorSubmodule τ
  have _ : Module.Finite O⟦X⟧ (P × Q) := Module.Finite.equiv e
  have hfg_p := Module.Finite.of_surjective (LinearMap.fst O⟦X⟧ P Q) Prod.fst_surjective
  have hfg_m := Module.Finite.of_surjective (LinearMap.snd O⟦X⟧ P Q) Prod.snd_surjective
  have htors_p : Module.IsTorsion O⟦X⟧ P := fun x ↦ by
    obtain ⟨a, ha⟩ := @hN x.val; exact ⟨a, Subtype.ext ha⟩
  have htors_m : Module.IsTorsion O⟦X⟧ Q := fun x ↦ by
    obtain ⟨a, ha⟩ := @hN x.val; exact ⟨a, Subtype.ext ha⟩
  have hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ N =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ P * TauCeti.Iwasawa.charIdeal O⟦X⟧ Q := by
    rw [e.charIdeal_eq]
    have htors_prod : Module.IsTorsion O⟦X⟧ (P × Q) := fun ⟨a, b⟩ ↦ by
      obtain ⟨r₁, hr₁⟩ := @htors_p a; obtain ⟨r₂, hr₂⟩ := @htors_m b
      refine ⟨r₁ * r₂, Prod.ext ?_ ?_⟩
      · change ((r₁ : O⟦X⟧) * (r₂ : O⟦X⟧)) • a = 0
        rw [mul_comm, mul_smul, show (r₁ : O⟦X⟧) • a = 0 from hr₁, smul_zero]
      · change ((r₁ : O⟦X⟧) * (r₂ : O⟦X⟧)) • b = 0
        rw [mul_smul, show (r₂ : O⟦X⟧) • b = 0 from hr₂, smul_zero]
    have hex : Function.Exact (LinearMap.inl O⟦X⟧ P Q) (LinearMap.snd O⟦X⟧ P Q) :=
      fun ⟨a, b⟩ ↦ ⟨fun hb ↦ ⟨a, Prod.ext rfl hb.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩
    exact TauCeti.Iwasawa.charIdeal_eq_mul_of_exact htors_prod hex
      LinearMap.inl_injective Prod.snd_surjective
  exact ⟨hfg_p, hfg_m, htors_p, htors_m,
    by rw [e.muInvariant_eq, TauCeti.Iwasawa.muInvariant_prod],
    by rw [e.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_prod], hchar⟩

private lemma isTorsion_of_exact_short {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Function.Exact f g)
    (hA : Module.IsTorsion R A) (hC : Module.IsTorsion R C) : Module.IsTorsion R B := fun b ↦ by
  obtain ⟨r₁, hr₁⟩ := @hC (g b)
  obtain ⟨a, ha⟩ := (hfg (r₁.1 • b)).mp (by rw [map_smul]; exact hr₁)
  obtain ⟨r₂, hr₂⟩ := @hA a
  refine ⟨r₂ * r₁, ?_⟩; change (r₂.1 * r₁.1) • b = 0
  rw [mul_smul, ← ha, ← map_smul, show (r₂ : R) • a = 0 from hr₂, map_zero]

/-- **Finite-kernel $\mu$- and $\lambda$-inheritance**: a $\Lambda$-linear homomorphism
$f : M \to M_{\mathrm{amb}}$ with finite kernel into a finitely generated torsion module forces
$M$ to be torsion with $\mu_{\mathcal{O}}(M) \le \mu_{\mathcal{O}}(M_{\mathrm{amb}})$ and
$\lambda_{\mathcal{O}}(M) \le \lambda_{\mathcal{O}}(M_{\mathrm{amb}})$. -/
theorem isTorsion_mu_lambda_le_of_finite_ker {O M M_amb : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb] [Module.Finite O⟦X⟧ M_amb]
    (hM_amb : Module.IsTorsion O⟦X⟧ M_amb) (f : M →ₗ[O⟦X⟧] M_amb)
    [Finite (LinearMap.ker f)] :
    Module.IsTorsion O⟦X⟧ M ∧
      TauCeti.Iwasawa.muInvariant O M ≤ TauCeti.Iwasawa.muInvariant O M_amb ∧
      TauCeti.Iwasawa.lambdaInvariant O M ≤ TauCeti.Iwasawa.lambdaInvariant O M_amb := by
  have hker_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (LinearMap.ker f) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mpr inferInstance
  have hrange_tors : Module.IsTorsion O⟦X⟧ (LinearMap.range f) := fun x ↦ by
    obtain ⟨a, ha⟩ := @hM_amb x.val; exact ⟨a, Subtype.ext ha⟩
  have hex_kr : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := fun m ↦
    ⟨fun hm ↦ ⟨⟨m, by rw [LinearMap.mem_ker]; exact congrArg Subtype.val hm⟩, rfl⟩,
     fun ⟨⟨_, ha⟩, h⟩ ↦ Subtype.ext (h ▸ ha)⟩
  have hM_tors := isTorsion_of_exact_short hex_kr hker_pn.isTorsion hrange_tors
  have hmu_kr := TauCeti.Iwasawa.muInvariant_eq_add_of_exact hM_tors hex_kr
    (Submodule.injective_subtype _) f.surjective_rangeRestrict
  have hlam_kr := TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact hM_tors hex_kr
    (Submodule.injective_subtype _) f.surjective_rangeRestrict
  have hmu_ker : TauCeti.Iwasawa.muInvariant O (LinearMap.ker f) = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_eq_charDivisor hker_pn.isTorsion,
      hker_pn.charDivisor_eq_zero, Finsupp.zero_apply]
  have hlam_ker := hker_pn.lambdaInvariant_eq_zero
  have hex_ra : Function.Exact (LinearMap.range f).subtype (LinearMap.range f).mkQ := fun y ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hy⟩, heq⟩ ↦ heq ▸ hy⟩
  have hmu_ra := TauCeti.Iwasawa.muInvariant_eq_add_of_exact hM_amb hex_ra
    (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
  have hlam_ra := TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact hM_amb hex_ra
    (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
  exact ⟨hM_tors, by omega, by omega⟩

/-- **General $\mu = 0$ transfer from a $\mu = 0$ ambient cyclotomic module**. -/
theorem mu_eq_zero_minusSector_of_ambient_mu_zero {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {M M_amb : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
    (D : CyclotomicTowerControlBundle p O M M_amb A)
    (hamb : HasFiniteKernelAmbientMap D)
    (hμ_amb : TauCeti.Iwasawa.muInvariant O M_amb = 0) :
    Module.IsTorsion O⟦X⟧ M ∧
      TauCeti.Iwasawa.muInvariant O M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O M ≤ TauCeti.Iwasawa.lambdaInvariant O M_amb ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
        Ideal.span {(TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} ∧
      Module.Finite O M ∧
      Finite (QuotSMulTop (PowerSeries.C D.uniformizer : O⟦X⟧) M) ∧
      TauCeti.Iwasawa.lambdaInvariant O M ≤ modUniformizerRank O M := by
  rcases hamb with ⟨hϖ, hfgM, hfgA, htorsA, hker⟩
  obtain ⟨hM_tors, hmu_le, hlam_le⟩ := isTorsion_mu_lambda_le_of_finite_ker htorsA D.ambientMap
  have hmuM := Nat.eq_zero_of_le_zero (hmu_le.trans_eq hμ_amb)
  have htfae := tfae_muInvariant_eq_zero_of_isTorsion (M := M) hϖ hM_tors
  exact ⟨hM_tors, hmuM, hlam_le, (htfae.out 1 4).mp hmuM, (htfae.out 1 6).mp hmuM,
    (htfae.out 1 5).mp hmuM, lambdaInvariant_le_modUniformizerRank hM_tors hmuM⟩

end EigenspaceAndInheritance

/-! ### 3. Unconditional All-Prime Ferrero–Washington $\mu = 0$ on the Minus Sector -/

section FerreroWashingtonMinusSector

private lemma isTorsion_quotient_span_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] {f : R}
    (hf : f ≠ 0) : Module.IsTorsion R (R ⧸ Ideal.span {f}) := fun q ↦ by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨⟨f, mem_nonZeroDivisors_of_ne_zero hf⟩,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right f r))⟩

private lemma isTorsion_pi_of_forall {R ι : Type*} [CommRing R] [Finite ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hN : ∀ i, Module.IsTorsion R (N i)) : Module.IsTorsion R (∀ i, N i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  intro x; choose r hr using fun i ↦ @hN i (x i)
  refine ⟨∏ i : ι, r i, ?_⟩; ext i
  rw [Submonoid.smul_def, Pi.smul_apply, Pi.zero_apply,
    show ((∏ j : ι, r j : nonZeroDivisors R) : R) = ∏ j : ι, (r j : R) from
      map_prod (Submonoid.subtype (nonZeroDivisors R)) r Finset.univ,
    show (∏ j : ι, (r j : R)) = (∏ j ∈ Finset.univ.erase i, (r j : R)) * (r i : R) by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ (r j : R)) (Finset.mem_univ i)],
    mul_smul, show (r i : R) • x i = 0 from hr i, smul_zero]

/-- **Unconditional All-Prime Ferrero–Washington $\mu = 0$ Theorem on the Minus Sector**
(Ferrero–Washington 1979, MR0528968; Washington GTM 83, §7.5). -/
theorem ferreroWashington_mu_eq_zero_minusSector (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (hp : (p : O) ∈ maximalIdeal O) {ι : Type*} [Finite ι]
    (χ : ι → MulChar (ZMod (if p = 2 then 4 * 1 else 1 * p)) O) (hχ_odd : ∀ i, χ i (-1) = -1)
    {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
    (D : CyclotomicTowerControlBundle p O M
      (∀ i : ι, O⟦X⟧ ⧸
        Ideal.span {primeConductorStickelbergerSeries p hp (χ i) (hχ_odd i)}) A)
    (hϖ : Irreducible D.uniformizer) (hfgM : Module.Finite O⟦X⟧ M)
    [Finite (LinearMap.ker D.ambientMap)] :
    Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {(TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} ∧
      Module.Finite O M ∧ Finite (QuotSMulTop (PowerSeries.C D.uniformizer : O⟦X⟧) M) ∧
      TauCeti.Iwasawa.lambdaInvariant O M ≤ modUniformizerRank O M := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have htorsA := isTorsion_pi_of_forall fun i ↦ isTorsion_quotient_span_of_ne_zero
    (primeConductorStickelbergerSeries_ne_zero p hp (χ i) (hχ_odd i))
  obtain ⟨hM_tors, hmuM, _, hchar, hfinO, hfinC, hlam_rk⟩ :=
    mu_eq_zero_minusSector_of_ambient_mu_zero D ⟨hϖ, hfgM, inferInstance, htorsA, inferInstance⟩
      (iwasawaMuInvariant_pi_primeConductorStickelberger_eq_zero p hp χ hχ_odd)
  exact ⟨hM_tors, hmuM, hchar, hfinO, hfinC, hlam_rk⟩

/-- **Unconditional All-Prime Composite-Conductor Ferrero–Washington $\mu = 0$ Theorem**. -/
theorem ferreroWashington_mu_eq_zero_minusSector_composite (p : ℕ) [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    (hp : (p : O) ∈ maximalIdeal O) {ι : Type*} [Finite ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (hd_cop : ∀ i, Nat.Coprime (d i) p)
    (χ : ∀ i, MulChar (ZMod (d i * (if p = 2 then 4 else p))) O)
    (hχ_odd : ∀ i, χ i (-1) = -1)
    (hχd : ∀ i, charModD (coprime_fundamentalFactor (hd_cop i)) (χ i) ≠ 1)
    {M : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
    (D : CyclotomicTowerControlBundle p O M
      (∀ i : ι, O⟦X⟧ ⧸
        Ideal.span {compositeUnregStickelbergerSeries p (hd_cop i) hp (hχ_odd i) (hχd i)}) A)
    (hϖ : Irreducible D.uniformizer) (hfgM : Module.Finite O⟦X⟧ M)
    [Finite (LinearMap.ker D.ambientMap)] :
    Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {(TauCeti.Iwasawa.charPoly O M : O⟦X⟧)} ∧
      Module.Finite O M ∧ Finite (QuotSMulTop (PowerSeries.C D.uniformizer : O⟦X⟧) M) ∧
      TauCeti.Iwasawa.lambdaInvariant O M ≤ modUniformizerRank O M := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have htorsA := isTorsion_pi_of_forall fun i ↦ isTorsion_quotient_span_of_ne_zero
    (compositeUnregStickelbergerSeries_ne_zero p (hd_cop i) hp (hχ_odd i) (hχd i))
  obtain ⟨hM_tors, hmuM, _, hchar, hfinO, hfinC, hlam_rk⟩ :=
    mu_eq_zero_minusSector_of_ambient_mu_zero D ⟨hϖ, hfgM, inferInstance, htorsA, inferInstance⟩
      (iwasawaMuInvariant_pi_compositeUnregStickelberger_eq_zero p hp d hd_cop χ hχ_odd hχd)
  exact ⟨hM_tors, hmuM, hchar, hfinO, hfinC, hlam_rk⟩

end FerreroWashingtonMinusSector

/-! ### 4. Quantitative Controlled Layer Growth and Cyclotomic Class-Group Bounds -/

section QuantitativeLayerBounds

private lemma finite_and_natCard_le_of_finite_coker {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) [Finite A] [Finite (B ⧸ LinearMap.range f)] :
    Finite B ∧ Nat.card B ≤ Nat.card (B ⧸ LinearMap.range f) * Nat.card A := by
  have _ := Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hmul : Nat.card B = Nat.card (B ⧸ LinearMap.range f) * Nat.card (LinearMap.range f) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.range f).toAddSubgroup
  exact ⟨Nat.finite_of_card_ne_zero (hmul ▸ Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'),
    hmul ▸ Nat.mul_le_mul_left _
      (Nat.card_le_card_of_surjective f.rangeRestrict f.surjective_rangeRestrict)⟩

private lemma finite_and_natCard_quotSMulTop_le_of_finite_coker {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (ϖ : R) (f : A →ₗ[R] B) [Finite (QuotSMulTop ϖ A)] [Finite (B ⧸ LinearMap.range f)] :
    Finite (QuotSMulTop ϖ B) ∧
      Nat.card (QuotSMulTop ϖ B) ≤
        Nat.card (B ⧸ LinearMap.range f) * Nat.card (QuotSMulTop ϖ A) := by
  let g : B →ₗ[R] (B ⧸ LinearMap.range f) := (LinearMap.range f).mkQ
  have hqex := quotSMulTop_map_exact ϖ (fun b ↦ by simp [g] : Function.Exact f g)
    (Submodule.mkQ_surjective _)
  have hqsurj := QuotSMulTop.map_surjective ϖ (Submodule.mkQ_surjective (p := LinearMap.range f))
  have _ := Finite.of_surjective (Submodule.mkQ (ϖ • (⊤ : Submodule R (B ⧸ LinearMap.range f))))
    (Submodule.mkQ_surjective _)
  have heq_ker : LinearMap.ker (QuotSMulTop.map ϖ g) = LinearMap.range (QuotSMulTop.map ϖ f) :=
    Submodule.ext hqex
  let e_coker : (QuotSMulTop ϖ B ⧸ LinearMap.range (QuotSMulTop.map ϖ f)) ≃ₗ[R]
      QuotSMulTop ϖ (B ⧸ LinearMap.range f) :=
    (Submodule.quotEquivOfEq _ _ heq_ker.symm) ≪≫ₗ
      (QuotSMulTop.map ϖ g).quotKerEquivOfSurjective hqsurj
  have _ := Finite.of_equiv _ e_coker.symm.toEquiv
  obtain ⟨hfinQB, hcardQB⟩ := finite_and_natCard_le_of_finite_coker (QuotSMulTop.map ϖ f)
  exact ⟨hfinQB, hcardQB.trans (by
    rw [Nat.card_congr e_coker.toEquiv]
    exact Nat.mul_le_mul_right _
      (Nat.card_le_card_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)))⟩

private lemma padicValNat_le_of_le_mul_pow {p a c k : ℕ} [hp : Fact p.Prime] (ha : a ≠ 0)
    (hle : a ≤ c * p ^ k) : padicValNat p a ≤ c + k := by
  have hc_le : c ≤ p ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.out.two_le c)
  have htot : a ≤ p ^ (c + k) := by rw [pow_add]; exact hle.trans (Nat.mul_le_mul_right _ hc_le)
  rw [Nat.padicValNat_def]
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (pow_multiplicity_dvd p a)).trans htot)

/-- **Quantitative Ferrero–Washington $\mu = 0$ Linear Layer Growth and Uniform Mod-$\varpi$
Rank Bound Along Cyclotomic $\mathbb{Z}_p$- and $\mathbb{Z}_2$-Towers**. -/
theorem cyclotomicTower_layer_growth_bound {p : ℕ} [hp : Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {M M_amb : Type*} [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [AddCommGroup M_amb] [Module O⟦X⟧ M_amb]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
    (D : CyclotomicTowerControlBundle p O M M_amb A) {C_ctrl : ℕ}
    (hamb : HasFiniteKernelAmbientMap D)
    (hμ_amb : TauCeti.Iwasawa.muInvariant O M_amb = 0)
    (hctrl : HasUniformLayerControl D C_ctrl) :
    TauCeti.Iwasawa.muInvariant O M = 0 ∧
      Module.IsTorsion O⟦X⟧ M ∧
      Module.Finite O M ∧
      (∀ n : ℕ, Finite (A n)) ∧
      (∃ (N₀ : ℕ) (ν : ℤ), ∀ n ≥ N₀,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
          (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν ∧
        Nat.card (A n) ≤ C_ctrl * Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N₀) M) *
          Nat.card (ResidueField O) ^
            (Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N₀))) ∧
      (∃ B : ℕ, ∀ n : ℕ,
        padicValNat p (Nat.card (A n)) ≤
          Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O *
            TauCeti.Iwasawa.lambdaInvariant O M * n + B) ∧
      (∀ n : ℕ, Finite (QuotSMulTop D.uniformizer (A n)) ∧
        Nat.card (QuotSMulTop D.uniformizer (A n)) ≤
          C_ctrl * Nat.card (ResidueField O) ^ modUniformizerRank O M) := by
  have hϖ := hamb.1; have _ := hamb.2.1
  obtain ⟨hM_tors, hμM, _, _, hfinO, _, _⟩ :=
    mu_eq_zero_minusSector_of_ambient_mu_zero D hamb hμ_amb
  rcases hctrl with ⟨hfin_om, hcoker⟩
  have hfinA : ∀ n, Finite (A n) ∧
      Nat.card (A n) ≤ C_ctrl * Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M) := fun n ↦ by
    have _ := hfin_om n; have _ := (hcoker n).1
    obtain ⟨hf, hc⟩ := finite_and_natCard_le_of_finite_coker (D.controlMap n)
    exact ⟨hf, hc.trans (Nat.mul_le_mul_right _ (hcoker n).2)⟩
  obtain ⟨N₁, hcard_om⟩ :=
    exists_natCard_quotSMulTop_omegaSeries_of_muInvariant_eq_zero hfin_om hμM
  obtain ⟨N₂, ν, hval_om⟩ :=
    exists_padicValNat_natCard_quotSMulTop_omegaSeries_of_muInvariant_eq_zero hfin_om hμM
  set N₀ := max N₁ N₂
  have hmain : ∀ n ≥ N₀,
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
        (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
          (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + ν ∧
      Nat.card (A n) ≤ C_ctrl * Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N₀) M) *
        Nat.card (ResidueField O) ^
          (Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N₀)) := by
    intro n hn; refine ⟨?_, ?_⟩
    · have hv := (hval_om n ((le_max_right N₁ N₂).trans hn)).2
      rw [linearGrowthSlope_def, Nat.cast_mul] at hv; linarith
    · have hcard_N₀ : Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M) =
          Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N₀) M) *
            Nat.card (ResidueField O) ^ (Iwasawa.ramificationIndex p O *
              TauCeti.Iwasawa.lambdaInvariant O M * (n - N₀)) := by
        rw [hcard_om n ((le_max_left N₁ N₂).trans hn), hcard_om N₀ (le_max_left N₁ N₂),
          mul_assoc (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N₁) M)), ← pow_add]
        congr 2; rw [← mul_add, show N₀ - N₁ + (n - N₀) = n - N₁ by omega]
      exact (hfinA n).2.trans (by rw [hcard_N₀, ← mul_assoc])
  set B_t := C_ctrl * Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N₀) M)
  set B_h := (Finset.range N₀).sup fun m ↦ padicValNat p (Nat.card (A m))
  refine ⟨hμM, hM_tors, hfinO, fun n ↦ (hfinA n).1, ⟨N₀, ν, hmain⟩, ⟨max B_t B_h, fun n ↦ ?_⟩,
    fun n ↦ ?_⟩
  · by_cases hn : n < N₀
    · exact (Finset.le_sup (f := fun m ↦ padicValNat p (Nat.card (A m)))
        (Finset.mem_range.mpr hn)).trans ((le_max_right B_t B_h).trans (Nat.le_add_left _ _))
    · push Not at hn; have _ := (hfinA n).1; have hle := (hmain n hn).2
      rw [Iwasawa.natCard_residueField_eq_pow_residueDegree p O, ← pow_mul] at hle
      have hvl := padicValNat_le_of_le_mul_pow (p := p) Nat.card_pos.ne' hle
      have hsl : Iwasawa.residueDegree p O *
            (Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N₀)) ≤
          Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O *
            TauCeti.Iwasawa.lambdaInvariant O M * n := by
        rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.sub_le n N₀)
      have := le_max_left B_t B_h; omega
  · obtain ⟨_, _, hcard_mc⟩ := natCard_modCoinvariant_le_of_muInvariant_eq_zero p hϖ hM_tors hμM n
    let e_rest : QuotSMulTop D.uniformizer (QuotSMulTop (Iwasawa.omegaSeries p O n) M) ≃ₗ[O]
        ModCoinvariant p O D.uniformizer n M :=
      (QuotSMulTop.restrictScalarsEquiv (A := O⟦X⟧) D.uniformizer).symm
    have _ := Finite.of_equiv _ e_rest.symm.toEquiv; have _ := (hcoker n).1
    obtain ⟨hfinQ, hcardQ⟩ :=
      finite_and_natCard_quotSMulTop_le_of_finite_coker D.uniformizer (D.controlMap n)
    exact ⟨hfinQ, hcardQ.trans (by
      rw [Nat.card_congr e_rest.toEquiv]; exact Nat.mul_le_mul (hcoker n).2 hcard_mc)⟩

/-- **Cyclotomic $\mathbb{Z}_2$-Tower Composite-Conductor Minus-Sector Layer Bound**
(conductors $4 d_i$, $d_i$ odd, nontrivial odd part). -/
theorem cyclotomicTwoTower_minusSector_layer_bound {ι : Type*} [Finite ι]
    (d : ι → ℕ) (hd : ∀ i, Odd (d i))
    (χ : ∀ i, MulChar (ZMod (4 * d i)) ℤ_[2]) (hχ_odd : ∀ i, χ i (-1) = -1)
    (hχ_d : ∀ i, dyadicCharOddPart (d i) (hd i) (χ i) ≠ 1)
    {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module ℤ_[2]⟦X⟧ M]
    [IsScalarTower ℤ_[2] ℤ_[2]⟦X⟧ M]
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[2] (A n)]
    (D : CyclotomicTowerControlBundle 2 ℤ_[2] M
      (∀ i : ι, ℤ_[2]⟦X⟧ ⧸
        Ideal.span {(dyadicUnregStickelbergerSeries ℤ_[2] (prime_mem_maximalIdeal_padicInt 2)
          (d i) (hd i) (χ i) (hχ_odd i) (hχ_d i))}) A)
    {C_ctrl : ℕ} (hϖ : D.uniformizer = 2) (hfgM : Module.Finite ℤ_[2]⟦X⟧ M)
    [Finite (LinearMap.ker D.ambientMap)]
    (hctrl : HasUniformLayerControl D C_ctrl) :
    TauCeti.Iwasawa.muInvariant ℤ_[2] M = 0 ∧
      Module.Finite ℤ_[2] M ∧
      (∀ n : ℕ, Finite (A n)) ∧
      (∃ B : ℕ, ∀ n : ℕ,
        padicValNat 2 (Nat.card (A n)) ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[2] M * n + B) ∧
      (∀ n : ℕ, Finite (QuotSMulTop (2 : ℤ_[2]) (A n)) ∧
        Nat.card (QuotSMulTop (2 : ℤ_[2]) (A n)) ≤
          C_ctrl * 2 ^ modUniformizerRank ℤ_[2] M) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hμ_each : ∀ i : ι,
      (dyadicUnregStickelbergerSeries ℤ_[2] (prime_mem_maximalIdeal_padicInt 2)
        (d i) (hd i) (χ i) (hχ_odd i) (hχ_d i)).muInvariant = 0 := fun i ↦
    muInvariant_dyadicUnregStickelbergerSeries ℤ_[2]
      (prime_mem_maximalIdeal_padicInt 2) (d i) (hd i) (χ i) (hχ_odd i) (hχ_d i)
  have hne_i : ∀ i : ι, dyadicUnregStickelbergerSeries ℤ_[2] (prime_mem_maximalIdeal_padicInt 2)
      (d i) (hd i) (χ i) (hχ_odd i) (hχ_d i) ≠ 0 := fun i h0 ↦ by
    have hμ0 := hμ_each i; rw [h0, PowerSeries.muInvariant_zero] at hμ0
    exact WithTop.top_ne_zero hμ0
  have htorsA := isTorsion_pi_of_forall fun i ↦ isTorsion_quotient_span_of_ne_zero (hne_i i)
  obtain ⟨hμM, _, hfinO, hfinA, _, ⟨B, hB⟩, hmod⟩ := cyclotomicTower_layer_growth_bound D
    ⟨hϖ ▸ PadicInt.irreducible_p (p := 2), hfgM, inferInstance, htorsA, inferInstance⟩
    (iwasawaMuInvariant_pi_quotient_span_eq_zero _ hμ_each) hctrl
  have hcard_res : Nat.card (ResidueField ℤ_[2]) = 2 := by
    rw [Iwasawa.natCard_residueField_eq_pow_residueDegree 2 ℤ_[2],
      Iwasawa.residueDegree_padicInt, pow_one]
  refine ⟨hμM, hfinO, hfinA, ⟨B, fun n ↦ by
    simpa [Iwasawa.residueDegree_padicInt, Iwasawa.ramificationIndex_padicInt] using hB n⟩,
    fun n ↦ by obtain ⟨hf, hc⟩ := hmod n; rw [hϖ] at hf hc; rw [hcard_res] at hc; exact ⟨hf, hc⟩⟩

/-- **Odd-Prime Cyclotomic $\mathbb{Z}_p$-Tower Minus-Sector Layer Bound** with derived
involution action $\tau x = -x$ on $N^-$. -/
theorem cyclotomicOddTower_minusSector_layer_bound {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {N : Type*} [AddCommGroup N] [Module ℤ_[p] N] [Module ℤ_[p]⟦X⟧ N]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ N] [Module.Finite ℤ_[p]⟦X⟧ N]
    {τ : N →ₗ[ℤ_[p]⟦X⟧] N} (hτ : τ.comp τ = LinearMap.id)
    (hNtors : Module.IsTorsion ℤ_[p]⟦X⟧ N) (hNμ : TauCeti.Iwasawa.muInvariant ℤ_[p] N = 0)
    {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[p] (A n)]
    (ctrl : ∀ n : ℕ,
      QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (minusSectorSubmodule τ) →ₗ[ℤ_[p]] A n)
    {C_ctrl : ℕ}
    (hfin_om : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (minusSectorSubmodule τ)))
    (hcoker : ∀ n : ℕ, Finite (A n ⧸ LinearMap.range (ctrl n)) ∧
      Nat.card (A n ⧸ LinearMap.range (ctrl n)) ≤ C_ctrl) :
    (∀ x : minusSectorSubmodule τ, τ x.val = -x.val) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (minusSectorSubmodule τ) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (minusSectorSubmodule τ) ≤
        TauCeti.Iwasawa.lambdaInvariant ℤ_[p] N ∧
      (∀ n : ℕ, Finite (A n)) ∧
      (∃ B : ℕ, ∀ n : ℕ,
        padicValNat p (Nat.card (A n)) ≤
          TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (minusSectorSubmodule τ) * n + B) ∧
      (∀ n : ℕ, Finite (QuotSMulTop (p : ℤ_[p]) (A n)) ∧
        Nat.card (QuotSMulTop (p : ℤ_[p]) (A n)) ≤
          C_ctrl * p ^ modUniformizerRank ℤ_[p] (minusSectorSubmodule τ)) := by
  have h2unit : IsUnit (2 : ℤ_[p]) := by
    by_contra hnu; rw [PadicInt.not_isUnit_iff,
      show (2 : ℤ_[p]) = ((2 : ℤ) : ℤ_[p]) by norm_num, PadicInt.norm_int_lt_one_iff_dvd] at hnu
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (Int.ofNat_dvd.mp hnu))
  obtain ⟨_, hfg_m, _, _, _, hlam_eq, _⟩ := mu_lambda_charIdeal_plus_minus_split h2unit hτ hNtors
  have _ : IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (minusSectorSubmodule τ) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ Subtype.ext (algebraMap_smul ℤ_[p]⟦X⟧ r x.val)
  let D : CyclotomicTowerControlBundle p ℤ_[p] (minusSectorSubmodule τ) N A :=
    ⟨(p : ℤ_[p]), (minusSectorSubmodule τ).subtype, ctrl⟩
  have _ : Subsingleton (LinearMap.ker D.ambientMap) :=
    ⟨fun a b ↦ Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
  obtain ⟨hμm, _, _, hfinA, _, ⟨B, hB⟩, hmod⟩ := cyclotomicTower_layer_growth_bound D
    ⟨PadicInt.irreducible_p, hfg_m, inferInstance, hNtors, Finite.of_subsingleton⟩ hNμ
    ⟨hfin_om, hcoker⟩
  have hcard_res : Nat.card (ResidueField ℤ_[p]) = p := by
    rw [Iwasawa.natCard_residueField_eq_pow_residueDegree p ℤ_[p],
      Iwasawa.residueDegree_padicInt, pow_one]
  refine ⟨fun x ↦ (mem_minusSectorSubmodule τ).mp x.property, hμm, by omega, hfinA,
    ⟨B, fun n ↦ by
      simpa [Iwasawa.residueDegree_padicInt, Iwasawa.ramificationIndex_padicInt] using hB n⟩,
    fun n ↦ by obtain ⟨hf, hc⟩ := hmod n; rw [hcard_res] at hc; exact ⟨hf, hc⟩⟩

/-- **Cyclotomic Class-Number Linear Growth from Subexponential $p$-Torsion**. -/
theorem cyclotomicTower_classNumber_linear_of_subexp_p_torsion (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] {C : ℕ}
    (hC : ∀ n : ℕ, padicValNat p
      (Nat.card {c : ClassGroup (𝓞 ↥(cyclotomicZpLayer p K n)) // c ^ p = 1}) ≤ C * n + C) :
    ∃ (lam : ℕ) (nu : ℤ) (n₀ B : ℕ),
      (∀ n : ℕ, n₀ ≤ n →
        (padicValNat p (NumberField.classNumber ↥(cyclotomicZpLayer p K n)) : ℤ) =
          (lam : ℤ) * (n : ℤ) + nu) ∧
      (∀ n : ℕ,
        padicValNat p (NumberField.classNumber ↥(cyclotomicZpLayer p K n)) ≤ lam * n + B) := by
  have : Iwasawa.IsZpExtension p K (cyclotomicZpExtension p K) := instIsZpExtensionCyclotomic p K
  have hKinf : ∀ σ : Gal(AlgebraicClosure K / K), σ ∈ (cyclotomicZpExtension p K).fixingSubgroup ↔
      (TauCeti.padicIntUnitsEquivZModUnitsProd p (TauCeti.localCyclotomicCharacter p K σ)).2 = 1 :=
    fun σ ↦ by rw [fixingSubgroup_cyclotomicZpExtension, mem_cyclotomicZpKer_iff,
      cyclotomicZpChar_apply p K σ]
  obtain ⟨lam, nu, n₀, hform⟩ :=
    PaperLib.NumberTheory.Iwasawa.cyclotomic_mu_zero_of_subexponential_p_torsion p hKinf hC
  let B_h := (Finset.range n₀).sup fun m ↦
    padicValNat p (NumberField.classNumber ↥(cyclotomicZpLayer p K m))
  refine ⟨lam, nu, n₀, max B_h nu.toNat, hform, fun n ↦ ?_⟩
  by_cases hn : n < n₀
  · exact (Finset.le_sup (f := fun m ↦ padicValNat p (NumberField.classNumber
        ↥(cyclotomicZpLayer p K m))) (Finset.mem_range.mpr hn)).trans
      ((le_max_left _ _).trans (Nat.le_add_left _ _))
  · push Not at hn
    have h2 : (padicValNat p (NumberField.classNumber ↥(cyclotomicZpLayer p K n)) : ℤ) =
        (lam : ℤ) * (n : ℤ) + nu := hform n hn
    rw [← Nat.cast_mul lam n] at h2
    have : nu ≤ ((max B_h nu.toNat : ℕ) : ℤ) := by omega
    exact Int.ofNat_le.mp (by rw [Nat.cast_add]; linarith)

/-- **Coupled Abelian Kronecker–Weber Cyclotomic Tower Embedding & Linear Class-Number Growth**:
couples `exists_cyclotomicField_tower_embedding` and
`cyclotomicTower_classNumber_linear_of_subexp_p_torsion` on the layers $K_{n, p}$. -/
theorem abelian_cyclotomicTower_kroneckerWeber_and_classNumber_bound (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] {C : ℕ}
    (hC : ∀ n : ℕ, padicValNat p
      (Nat.card {c : ClassGroup (𝓞 ↥(cyclotomicZpLayer p K n)) // c ^ p = 1}) ≤ C * n + C) :
    (∃ (m : ℕ) (_ : NeZero m) (d : ℕ),
      p ∣ m ∧ (p = 2 → 4 ∣ m) ∧ 1 ≤ d ∧ d ≤ m.totient ∧
        ∀ n : ℕ, ∃ ι : ↥(cyclotomicZpLayer p K n) →ₐ[ℚ] CyclotomicField (m * p ^ n) ℚ,
          Module.finrank ↥ι.fieldRange (CyclotomicField (m * p ^ n) ℚ) = d) ∧
      (∃ (lam : ℕ) (nu : ℤ) (n₀ B : ℕ),
        (∀ n : ℕ, n₀ ≤ n →
          (padicValNat p (NumberField.classNumber ↥(cyclotomicZpLayer p K n)) : ℤ) =
            (lam : ℤ) * (n : ℤ) + nu) ∧
        (∀ n : ℕ,
          padicValNat p (NumberField.classNumber ↥(cyclotomicZpLayer p K n)) ≤ lam * n + B)) :=
  ⟨exists_cyclotomicField_tower_embedding p K,
    cyclotomicTower_classNumber_linear_of_subexp_p_torsion p K hC⟩

end QuantitativeLayerBounds

/-! ### 5. Weierstrass Divisibility Squeeze and ACNF Asymptotics -/

section WeierstrassSqueeze

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Monotonicity of Weierstrass $(\mu, \lambda)$ under divisibility**: if $f \mid g$ with
$g \ne 0$, then $f \ne 0$, $\mu(f) \le \mu(g)$, and $\lambda(f) \le \lambda(g)$. -/
theorem weierstrass_mu_lambda_le_of_dvd {f g : O⟦X⟧} (hdvd : f ∣ g) (hg : g ≠ 0) :
    f ≠ 0 ∧ f.muInvariant ≤ g.muInvariant ∧ f.lambdaInvariant ≤ g.lambdaInvariant := by
  rcases hdvd with ⟨h, rfl⟩
  have hf := left_ne_zero_of_mul hg; have hh := right_ne_zero_of_mul hg
  exact ⟨hf, by rw [PowerSeries.muInvariant_mul]; exact le_self_add,
    by rw [PowerSeries.lambdaInvariant_mul hf hh]; exact Nat.le_add_right _ _⟩

/-- **Weierstrass divisibility squeeze** (Washington, Lemma 13.15): if $f \mid g$ with $g \ne 0$,
$\mu(f) = \mu(g)$, and $\lambda(f) = \lambda(g)$, then $f \sim g$ and $(f) = (g)$. -/
theorem associated_of_dvd_of_mu_lambda_eq [IsAdicComplete (maximalIdeal O) O] {f g : O⟦X⟧}
    (hdvd : f ∣ g) (hg : g ≠ 0) (hmu : f.muInvariant = g.muInvariant)
    (hlam : f.lambdaInvariant = g.lambdaInvariant) :
    Associated f g ∧ Ideal.span {f} = Ideal.span {g} := by
  rcases hdvd with ⟨h, rfl⟩
  have hf := left_ne_zero_of_mul hg; have hh := right_ne_zero_of_mul hg
  have hmu_mul : f.muInvariant + h.muInvariant = f.muInvariant := by
    rw [← PowerSeries.muInvariant_mul, hmu]
  have hh_mu0 : h.muInvariant = 0 := by
    have hf_nt := PowerSeries.muInvariant_eq_top_iff.not.mpr hf
    have hh_nt := PowerSeries.muInvariant_eq_top_iff.not.mpr hh
    rw [← ENat.natCast_toNat hf_nt, ← ENat.natCast_toNat hh_nt] at hmu_mul
    have : f.muInvariant.toNat + h.muInvariant.toNat = f.muInvariant.toNat := by
      exact_mod_cast hmu_mul
    rw [← ENat.natCast_toNat hh_nt]; exact_mod_cast (by omega : h.muInvariant.toNat = 0)
  have hh_lam0 : h.lambdaInvariant = 0 := by
    rw [PowerSeries.lambdaInvariant_mul hf hh] at hlam; omega
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, u, hm, hPdeg, hPdist, hh_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hh
  have hm0 : m = 0 := Nat.cast_injective (hm.symm.trans hh_mu0)
  have hP1 := Polynomial.eq_one_of_monic_natDegree_zero hPdist.monic (hPdeg.trans hh_lam0)
  have hassoc := associated_mul_unit_right f h (by
    rw [hh_eq, hm0, pow_zero, map_one, one_mul, hP1, Polynomial.coe_one, mul_one]; exact u.isUnit)
  exact ⟨hassoc, Ideal.span_singleton_eq_span_singleton.mpr hassoc⟩

/-- **Agreement of module and generator $(\mu, \lambda)$ invariants**. -/
theorem mu_lambda_eq_of_charIdeal_eq_span [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {G : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {G}) :
    G ≠ 0 ∧ G.muInvariant = (TauCeti.Iwasawa.muInvariant O M : ℕ∞) ∧
      G.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hgen := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM; rw [hchar] at hgen
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hgen.symm
  have hF_ne : (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff (TauCeti.Iwasawa.charPoly O M).natDegree) h0
    rw [Polynomial.coeff_coe, Polynomial.coeff_natDegree,
      (TauCeti.Iwasawa.monic_charPoly (O := O) (M := M)).leadingCoeff, map_zero] at h1
    exact one_ne_zero h1
  have hC_ne : (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) : O⟦X⟧) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h0
    rw [PowerSeries.constantCoeff_C, map_zero] at h1; exact pow_ne_zero _ hϖ.ne_zero h1
  have hG_ne : G ≠ 0 := hu ▸ mul_ne_zero (mul_ne_zero hC_ne hF_ne) u.ne_zero
  obtain ⟨m, P, v, hm, hPdeg, hPdist, hG_eq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hG_ne
  obtain ⟨hm_eq, _, hP_eq⟩ := (PowerSeries.C_pow_mul_unit_mul_inj hϖ hPdist
    (TauCeti.Iwasawa.isDistinguishedAt_charPoly (O := O) (M := M))).mp
    (by rw [← hG_eq, ← hu]; ring :
      PowerSeries.C (ϖ ^ m) * (v : O⟦X⟧) * (P : O⟦X⟧) =
        PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) * (u : O⟦X⟧) *
          (TauCeti.Iwasawa.charPoly O M : O⟦X⟧))
  exact ⟨hG_ne, by rw [hm, hm_eq], by rw [← hPdeg, hP_eq, TauCeti.Iwasawa.lambdaInvariant_def]⟩

/-- **Lower-divisibility characteristic-ideal criterion** (Rubin / Euler-system direction). -/
theorem charIdeal_eq_span_of_le_of_mu_lambda_eq [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    {G : O⟦X⟧} (hG : G ≠ 0)
    (hle : Ideal.span {G} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ M)
    (hmu : G.muInvariant = (TauCeti.Iwasawa.muInvariant O M : ℕ∞))
    (hlam : G.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O M) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {G} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hcharF := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM
  obtain ⟨_, hF_mu, hF_lam⟩ := mu_lambda_eq_of_charIdeal_eq_span hM hcharF
  rw [hcharF, Ideal.span_singleton_le_span_singleton] at hle; rw [hcharF]
  exact (associated_of_dvd_of_mu_lambda_eq hle hG (hF_mu.trans hmu.symm)
    (hF_lam.trans hlam.symm)).2

/-- **Upper-divisibility characteristic-ideal criterion** (Mazur–Wiles / Ribet direction). -/
theorem charIdeal_eq_span_of_ge_of_mu_lambda_eq [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {G : O⟦X⟧}
    (hge : TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ Ideal.span {G})
    (hmu : (TauCeti.Iwasawa.muInvariant O M : ℕ∞) = G.muInvariant)
    (hlam : TauCeti.Iwasawa.lambdaInvariant O M = G.lambdaInvariant) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {G} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hcharF := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM
  obtain ⟨hF_ne, hF_mu, hF_lam⟩ := mu_lambda_eq_of_charIdeal_eq_span hM hcharF
  rw [hcharF, Ideal.span_singleton_le_span_singleton] at hge; rw [hcharF]
  exact (associated_of_dvd_of_mu_lambda_eq hge hF_ne (hmu.symm.trans hF_mu.symm)
    (hlam.symm.trans hF_lam.symm)).2.symm

/-- **Bounded-difference asymptotic uniqueness of Iwasawa $(\mu, \lambda)$ slopes**. -/
theorem eq_of_bounded_iwasawa_asymp_diff {p : ℕ} (hp : 2 ≤ p) {N : ℕ} {C : ℤ}
    {μ₁ μ₂ l₁ l₂ ν₁ ν₂ : ℤ}
    (h : ∀ n ≥ N, |(μ₁ * (p : ℤ) ^ n + l₁ * (n : ℤ) + ν₁) -
      (μ₂ * (p : ℤ) ^ n + l₂ * (n : ℤ) + ν₂)| ≤ C) : μ₁ = μ₂ ∧ l₁ = l₂ := by
  have hCeq : (C.toNat : ℤ) = C := Int.toNat_of_nonneg ((abs_nonneg _).trans (h N le_rfl))
  set g : ℕ → ℤ := fun n ↦
    (μ₁ * (p : ℤ) ^ n + l₁ * (n : ℤ) + ν₁) - (μ₂ * (p : ℤ) ^ n + l₂ * (n : ℤ) + ν₂)
  have hmu : μ₁ = μ₂ := by
    by_contra hne
    have hdg : (1 : ℤ) ≤ |μ₁ - μ₂| := by have := abs_pos.mpr (sub_ne_zero.mpr hne); omega
    set n : ℕ := max N (4 * C.toNat + 1); have hn : N ≤ n := le_max_left _ _
    have h0 := h n hn; have h1 := h (n + 1) (hn.trans (Nat.le_succ _))
    have h2 := h (n + 2) (hn.trans (Nat.le_add_right _ _))
    have hΔ2 : g (n + 2) - 2 * g (n + 1) + g n =
        (μ₁ - μ₂) * ((p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2) := by
      simp only [g, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [show n + 2 = n + 1 + 1 from rfl, pow_succ, pow_succ]; ring
    have habs_le : |g (n + 2) - 2 * g (n + 1) + g n| ≤ 4 * C := by
      have := abs_add_le (g (n + 2) - 2 * g (n + 1)) (g n)
      have := abs_sub (g (n + 2)) (2 * g (n + 1))
      have : |2 * g (n + 1)| = 2 * |g (n + 1)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      linarith
    have hpow_ge : (n + 1 : ℤ) ≤ (p : ℤ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left hp n)
    have hp1_ge : (1 : ℤ) ≤ ((p : ℤ) - 1) ^ 2 := by
      have : (2 : ℤ) ≤ (p : ℤ) := Nat.ofNat_le_cast.mpr hp; nlinarith
    have hfac_ge : (4 * C + 2 : ℤ) ≤ (p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2 := by
      have : (4 * C + 1 : ℤ) ≤ (n : ℤ) := by have := le_max_right N (4 * C.toNat + 1); omega
      have : (0 : ℤ) ≤ (p : ℤ) ^ n := by positivity
      nlinarith
    rw [hΔ2, abs_mul, abs_of_nonneg
      (show (0 : ℤ) ≤ (p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2 by linarith)] at habs_le; nlinarith
  subst hmu; refine ⟨rfl, ?_⟩; by_contra hne
  have hdg : (1 : ℤ) ≤ |l₁ - l₂| := by have := abs_pos.mpr (sub_ne_zero.mpr hne); omega
  set k : ℕ := 2 * C.toNat + 1; have h0 := h N le_rfl; have hk := h (N + k) (Nat.le_add_right _ _)
  have hΔ1 : g (N + k) - g N = (l₁ - l₂) * (k : ℤ) := by simp only [g, Nat.cast_add]; ring
  have habs_le : |g (N + k) - g N| ≤ 2 * C := by have := abs_sub (g (N + k)) (g N); linarith
  have hk_ge : (2 * C + 1 : ℤ) ≤ (k : ℤ) := by omega
  rw [hΔ1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ))] at habs_le; nlinarith

/-- **ACNF sum-level $(\mu, \lambda)$ extraction**: bounded finite-layer valuation differences
across a finite family $S$ force equal summed $\mu$- and $\lambda$-invariants. -/
theorem sum_mu_lambda_eq_of_bounded_valuation_diff {p : ℕ} [hp : Fact p.Prime]
    [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [CharP (ResidueField O) p] {S : Type*} [Fintype S]
    {M N : S → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module O⟦X⟧ (M i)]
    [∀ i, Module.Finite O⟦X⟧ (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module O⟦X⟧ (N i)] [∀ i, Module.Finite O⟦X⟧ (N i)]
    (hfinM : ∀ i n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (M i)))
    (hfinN : ∀ i n, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (N i)))
    {C : ℤ} {N₀ : ℕ}
    (hdiff : ∀ n ≥ N₀,
      |(∑ i : S, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (M i))) : ℤ)) -
        (∑ i : S, (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (N i))) :
          ℤ))| ≤ C) :
    (∑ i : S, TauCeti.Iwasawa.muInvariant O (M i)) =
        (∑ i : S, TauCeti.Iwasawa.muInvariant O (N i)) ∧
      (∑ i : S, TauCeti.Iwasawa.lambdaInvariant O (M i)) =
        (∑ i : S, TauCeti.Iwasawa.lambdaInvariant O (N i)) := by
  choose NM νM hM using fun i ↦
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries (hfinM i)
  choose NN νN hN using fun i ↦
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries (hfinN i)
  set N_big := max N₀ (max (Finset.univ.sup NM) (Finset.univ.sup NN))
  set f : ℤ := (Iwasawa.residueDegree p O : ℤ); set e : ℤ := (Iwasawa.ramificationIndex p O : ℤ)
  have hsum_asymp : ∀ n ≥ N_big,
      |(f * (∑ i : S, (TauCeti.Iwasawa.muInvariant O (M i) : ℤ)) * (p : ℤ) ^ n +
          f * e * (∑ i : S, (TauCeti.Iwasawa.lambdaInvariant O (M i) : ℤ)) * (n : ℤ) +
          (∑ i : S, νM i)) -
        (f * (∑ i : S, (TauCeti.Iwasawa.muInvariant O (N i) : ℤ)) * (p : ℤ) ^ n +
          f * e * (∑ i : S, (TauCeti.Iwasawa.lambdaInvariant O (N i) : ℤ)) * (n : ℤ) +
          (∑ i : S, νN i))| ≤ C := fun n hn ↦ by
    have h := hdiff n ((le_max_left _ _).trans hn)
    simp_rw [fun i ↦ (hM i n (((Finset.le_sup (f := NM) (Finset.mem_univ i)).trans
        (le_max_left _ _)).trans ((le_max_right _ _).trans hn))).2,
      fun i ↦ (hN i n (((Finset.le_sup (f := NN) (Finset.mem_univ i)).trans
        (le_max_right _ _)).trans ((le_max_right _ _).trans hn))).2,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
    exact h
  obtain ⟨hmu_f, hlam_fe⟩ := eq_of_bounded_iwasawa_asymp_diff hp.out.two_le hsum_asymp
  have hf_ne : f ≠ 0 := Nat.cast_ne_zero.mpr (Iwasawa.residueDegree_pos p O).ne'
  have he_ne : e ≠ 0 := Nat.cast_ne_zero.mpr (Iwasawa.ramificationIndex_pos (p := p) (O := O)).ne'
  exact ⟨by exact_mod_cast mul_left_cancel₀ hf_ne hmu_f,
    by exact_mod_cast mul_left_cancel₀ (mul_ne_zero hf_ne he_ne) hlam_fe⟩

end WeierstrassSqueeze

/-! ### 6. Shifted Kubota–Leopoldt / Stickelberger Power Series and Level Congruence -/

section StickelbergerKubotaLeopoldtSeries

private noncomputable def teichmullerPadicChar (p : ℕ) [Fact p.Prime] :
    MulChar (ZMod p) ℤ_[p] where
  toFun x := if hx : IsUnit x then (teichmullerPadic p hx.unit : ℤ_[p]) else 0
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : IsUnit a <;> by_cases hb : IsUnit b
    · have hab := ha.mul hb; simp only [ha, hb, hab, ↓reduceDIte]
      rw [show hab.unit = ha.unit * hb.unit from Units.ext (by simp), map_mul, Units.val_mul]
    · simp only [hb, show ¬ IsUnit (a * b) from fun h ↦ hb (IsUnit.mul_iff.mp h).2,
        ↓reduceDIte, mul_zero]
    · simp only [ha, show ¬ IsUnit (a * b) from fun h ↦ ha (IsUnit.mul_iff.mp h).1,
        ↓reduceDIte, zero_mul]
    · simp only [ha, show ¬ IsUnit (a * b) from fun h ↦ ha (IsUnit.mul_iff.mp h).1,
        ↓reduceDIte, zero_mul]
  map_nonunit' a ha := by simp only [ha, ↓reduceDIte]

private lemma teichmullerPadicChar_unit {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    teichmullerPadicChar p (u : ZMod p) = (teichmullerPadic p u : ℤ_[p]) := by
  change (if hx : IsUnit (u : ZMod p) then (teichmullerPadic p hx.unit : ℤ_[p]) else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true u.isUnit), show u.isUnit.unit = u from Units.ext rfl]

private noncomputable def branchStickelbergerChar {p d : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod d) ℤ_[p]) (e₀ : ℕ) : MulChar (ZMod (d * p)) ℤ_[p] :=
  DirichletCharacter.changeLevel (dvd_mul_right d p) χ *
    DirichletCharacter.changeLevel (dvd_mul_left p d) ((teichmullerPadicChar p) ^ (2 * e₀))

private lemma branchStickelbergerChar_neg_one {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod d) ℤ_[p]} (hχ_odd : χ (-1) = -1) (e₀ : ℕ) :
    branchStickelbergerChar χ e₀ (-1) = -1 := by
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) (Fact.out : p.Prime).ne_zero⟩
  have hneg : ∀ {n : ℕ} (hm : n ∣ d * p) (ψ : DirichletCharacter ℤ_[p] n),
      DirichletCharacter.changeLevel hm ψ (-1 : ZMod (d * p)) = ψ (-1 : ZMod n) := fun hm ψ ↦ by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := ψ) hm
      (IsCoprime.neg_left isCoprime_one_left)
  rw [branchStickelbergerChar, MulChar.mul_apply, hneg, hneg, hχ_odd,
    show (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) from rfl, MulChar.pow_apply_coe,
    teichmullerPadicChar_unit, teichmullerPadic_neg_one hp2, Units.val_neg, Units.val_one,
    Even.neg_one_pow (even_two_mul e₀), mul_one]

private lemma charModD_branchStickelbergerChar_ne_one {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hd_cop : Nat.Coprime d p) {χ : MulChar (ZMod d) ℤ_[p]}
    (hχ_odd : χ (-1) = -1) (e₀ : ℕ) :
    charModD hd_cop (branchStickelbergerChar χ e₀) ≠ 1 := by
  have hmod : charModD hd_cop (branchStickelbergerChar χ e₀) = χ := by
    ext u; rw [charModD_unit_apply, branchStickelbergerChar, MulChar.mul_apply]
    set z := (ZMod.chineseRemainder hd_cop).symm ((u : ZMod d), 1)
    have hzp : ZMod.chineseRemainder hd_cop z = ((u : ZMod d), 1) :=
      (ZMod.chineseRemainder hd_cop).apply_symm_apply ((u : ZMod d), 1)
    have hzn : z = ((z.val : ℕ) : ZMod (d * p)) := (ZMod.natCast_zmod_val z).symm
    rw [hzn, map_natCast] at hzp
    have hzd : ((z.val : ℕ) : ZMod d) = (u : ZMod d) := congrArg Prod.fst hzp
    have hzp' : ((z.val : ℕ) : ZMod p) = 1 := congrArg Prod.snd hzp
    have hz_cop : IsCoprime (z.val : ℤ) ((d * p : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.mul_right (by rw [← ZMod.isUnit_iff_coprime, hzd]; exact u.isUnit)
        (by rw [← ZMod.isUnit_iff_coprime, hzp']; exact isUnit_one))
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) (dvd_mul_right d p) hz_cop
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd'
      (χ := (teichmullerPadicChar p) ^ (2 * e₀)) (dvd_mul_left p d) hz_cop
    simp only [Int.cast_natCast] at h1 h2; rw [hzn, h1, h2, hzd, hzp', map_one, mul_one]
  rw [hmod]; intro h1; have h := congrArg (fun f : MulChar (ZMod d) ℤ_[p] ↦ f (-1)) h1
  rw [hχ_odd, MulChar.one_apply isUnit_one.neg] at h
  exact (by norm_num : (2 : ℤ_[p]) ≠ 0) (by linear_combination -h)

/-- **Kubota–Leopoldt Iwasawa power series** (Washington, Theorem 7.10) for odd $p \ne 2$,
$\gcd(d, p) = 1$, odd $\chi : (\mathbb{Z}/d\mathbb{Z})^\times \to \mathbb{Z}_p^\times$, and
branch $e_0 \in \mathbb{N}$: obtained by shifting $1 + X \mapsto (1 + p)^{-1}(1 + X)$ on the
negated unregularized Stickelberger series of $\chi \omega_p^{2 e_0}$. -/
def kubotaLeopoldtIwasawaSeries {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    (hd_cop : Nat.Coprime d p) (χ : MulChar (ZMod d) ℤ_[p]) (hχ_odd : χ (-1) = -1)
    (e₀ : ℕ) : ℤ_[p]⟦X⟧ :=
  twistRingEquiv (padicOneAddP p)⁻¹.2
    (-(unregStickelbergerSeries hp2 hd_cop (prime_mem_maximalIdeal_padicInt p)
      (charModD_branchStickelbergerChar_ne_one hd_cop hχ_odd e₀)))

private lemma muInvariant_eq_zero_iff_not_C_p_dvd {p : ℕ} [Fact p.Prime] {F : ℤ_[p]⟦X⟧}
    (hF : F ≠ 0) : F.muInvariant = 0 ↔ ¬ PowerSeries.C (p : ℤ_[p]) ∣ F := by
  obtain ⟨m, P, u, hm, _, hPdist, hFeq⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit (PadicInt.irreducible_p (p := p)) hF
  constructor
  · intro hμ ⟨H, hH⟩; have hm0 : m = 0 := Nat.cast_injective (hm.symm.trans hμ)
    rw [hm0, pow_zero, map_one, one_mul] at hFeq
    have hP_eq : (P : ℤ_[p]⟦X⟧) =
        PowerSeries.C (p : ℤ_[p]) * (H * ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧)) := by
      calc (P : ℤ_[p]⟦X⟧) = ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) * ((u : ℤ_[p]⟦X⟧) * P) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) * F := by rw [← hFeq]
        _ = _ := by rw [hH]; ring
    have hdeg := congrArg (PowerSeries.coeff P.natDegree) hP_eq
    rw [Polynomial.coeff_coe, Polynomial.coeff_natDegree, hPdist.monic.leadingCoeff,
      PowerSeries.coeff_C_mul] at hdeg
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one)
      (hdeg ▸ (maximalIdeal ℤ_[p]).mul_mem_right _ (prime_mem_maximalIdeal_padicInt p))
  · intro hndvd; rcases m with _ | k
    · exact hm
    · exfalso; apply hndvd; rw [hFeq, pow_succ', map_mul]
      exact ⟨PowerSeries.C ((p : ℤ_[p]) ^ k) * (P : ℤ_[p]⟦X⟧) * (u : ℤ_[p]⟦X⟧), by ring⟩

/-- **Ferrero–Washington vanishing for `kubotaLeopoldtIwasawaSeries`**: $\mu(G_{\chi, e_0}) = 0$
and $G_{\chi, e_0} \ne 0$. -/
theorem kubotaLeopoldtIwasawaSeries_muInvariant_eq_zero {p d : ℕ} [Fact p.Prime] [NeZero d]
    (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) (χ : MulChar (ZMod d) ℤ_[p])
    (hχ_odd : χ (-1) = -1) (e₀ : ℕ) :
    (kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀).muInvariant = 0 ∧
      kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀ ≠ 0 := by
  set U := unregStickelbergerSeries hp2 hd_cop (prime_mem_maximalIdeal_padicInt p)
    (charModD_branchStickelbergerChar_ne_one hd_cop hχ_odd e₀)
  have hμU : U.muInvariant = 0 := muInvariant_unregStickelbergerSeries_eq_zero hp2 hd_cop
    (prime_mem_maximalIdeal_padicInt p) (branchStickelbergerChar_neg_one hp2 hχ_odd e₀)
    (charModD_branchStickelbergerChar_ne_one hd_cop hχ_odd e₀)
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    rw [h0, PowerSeries.muInvariant_zero] at hμU; exact WithTop.top_ne_zero hμU
  have hG_ne : kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀ ≠ 0 := fun h0 ↦ hU_ne
    (neg_eq_zero.mp ((twistRingEquiv (padicOneAddP p)⁻¹.2).injective
      (h0.trans (map_zero (twistRingEquiv (padicOneAddP p)⁻¹.2)).symm)))
  refine ⟨(muInvariant_eq_zero_iff_not_C_p_dvd hG_ne).mpr fun hdvd ↦ ?_, hG_ne⟩
  have hC : twistRingEquiv (padicOneAddP p)⁻¹.2 (PowerSeries.C (p : ℤ_[p])) =
      PowerSeries.C (p : ℤ_[p]) := map_natCast (twistRingEquiv (padicOneAddP p)⁻¹.2) p
  rw [kubotaLeopoldtIwasawaSeries, ← hC, map_dvd_iff (twistRingEquiv (padicOneAddP p)⁻¹.2),
    dvd_neg] at hdvd
  exact (muInvariant_eq_zero_iff_not_C_p_dvd hU_ne).mp hμU hdvd

/-- **Finite-level mod-$p^{n + 1}$ Stickelberger evaluation congruence for
`kubotaLeopoldtIwasawaSeries`**: for $e \equiv e_0 \pmod{(p - 1) / 2}$ and every $n \in \mathbb{N}$,
$d \cdot G_{\chi, e_0}((1 + p)^{1 + 2 e} - 1) \equiv
-\sum_{u \in (\mathbb{Z}/p^{n + 1}\mathbb{Z})^\times} \sum_{j = 0}^{d - 1} j \chi(u + j p^{n + 1})
u^{2 e} \pmod{p^{n + 1}}$. -/
theorem toZModPow_mul_eval_kubotaLeopoldtIwasawaSeries {p d : ℕ} [hp : Fact p.Prime] [NeZero d]
    (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p) (χ : MulChar (ZMod d) ℤ_[p])
    (hχ_odd : χ (-1) = -1) (e₀ e : ℕ) (hmod : e ≡ e₀ [MOD (p - 1) / 2]) (n : ℕ) :
    PadicInt.toZModPow (n + 1) ((d : ℤ_[p]) *
        evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (padicOneAddP p ^ (1 + 2 * e : ℤ)))
          (kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀)) =
      PadicInt.toZModPow (n + 1) (-(∑ u : (ZMod (p ^ (n + 1)))ˣ,
        ∑ j : Fin d, (j.val : ℤ_[p]) *
          χ (((u : ZMod (p ^ (n + 1))).val + j.val * p ^ (n + 1) : ℕ) : ZMod d) *
          ((u : ZMod (p ^ (n + 1))).val : ℤ_[p]) ^ (2 * e))) := by
  set F := unregStickelbergerSeries hp2 hd_cop (prime_mem_maximalIdeal_padicInt p)
    (charModD_branchStickelbergerChar_ne_one hd_cop hχ_odd e₀)
  let ev2e := evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (padicOneAddP p ^ (2 * e : ℤ)))
  have hshift : evalAtMaximalIdeal
      (coe_sub_one_mem_maximalIdeal (padicOneAddP p ^ (1 + 2 * e : ℤ)))
      (kubotaLeopoldtIwasawaSeries hp2 hd_cop χ hχ_odd e₀) = -ev2e F := by
    rw [kubotaLeopoldtIwasawaSeries, evalAtMaximalIdeal_twistRingEquiv, map_neg]; congr 1
    refine evalAtMaximalIdeal_congr ?_ _
      (coe_sub_one_mem_maximalIdeal (padicOneAddP p ^ (2 * e : ℤ))) F
    have hmul : (((((padicOneAddP p)⁻¹ : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) *
        ((((padicOneAddP p ^ (1 + 2 * e : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) =
        ((((padicOneAddP p ^ (2 * e : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) := by
      change ((((padicOneAddP p : ℤ_[p]ˣ)⁻¹ *
        (padicOneAddP p : ℤ_[p]ˣ) ^ (1 + 2 * e : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) = _
      rw [← zpow_neg_one, ← zpow_add,
        show (-1 : ℤ) + (1 + 2 * e : ℤ) = (2 * e : ℤ) by omega]; rfl
    rw [add_sub_cancel, hmul]
  rw [hshift, mul_neg, map_neg, map_neg]; congr 1
  set q : ℕ := p ^ (n + 1)
  have h1p_pow : (1 + (p : ZMod q)) ^ (p ^ n) = 1 := by
    have hv := congrArg Units.val (orderOf_unitModPow_oneAddPUnit hp2 n ▸
      pow_orderOf_eq_one (unitModPow p (n + 1) (oneAddPUnit p)))
    rwa [Units.val_pow_eq_pow_val, coe_unitModPow_apply, val_oneAddPUnit, map_add, map_one,
      map_natCast, Units.val_one] at hv
  let cF : Multiplicative (ZMod (p ^ n)) → ℤ_[p] :=
    fun g ↦ (TauCeti.Iwasawa.levelCoordinate (prime_mem_maximalIdeal_padicInt p) n F).coeff g
  let P : ℤ_[p][X] := ∑ g : Multiplicative (ZMod (p ^ n)),
    Polynomial.C (cF g) * (1 + Polynomial.X) ^ g.toAdd.val
  have hlevP : TauCeti.Iwasawa.levelCoordinate (prime_mem_maximalIdeal_padicInt p) n
      (P : ℤ_[p]⟦X⟧) =
      TauCeti.Iwasawa.levelCoordinate (prime_mem_maximalIdeal_padicInt p) n F := by
    have hPcoe : (P : ℤ_[p]⟦X⟧) = ∑ g : Multiplicative (ZMod (p ^ n)),
        PowerSeries.C (cF g) * (1 + PowerSeries.X) ^ g.toAdd.val := by
      change Polynomial.coeToPowerSeries.ringHom P = _
      simp only [P, map_sum, map_mul, map_pow, map_add, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [hPcoe, map_sum]
    simp_rw [map_mul, TauCeti.Iwasawa.levelCoordinate_C,
      TauCeti.Iwasawa.levelCoordinate_one_add_X_pow, MonoidAlgebra.single_mul_single, one_mul,
      mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    ext g; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, cF]
  obtain ⟨H, hH⟩ : (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ n - 1 ∣ F - (P : ℤ_[p]⟦X⟧) := by
    rw [← TauCeti.Iwasawa.levelCoordinate_eq_zero_iff (prime_mem_maximalIdeal_padicInt p),
      map_sub, hlevP, sub_self]
  have heval_u : ((((padicOneAddP p ^ (2 * e : ℤ) : principalUnits ℤ_[p]) : ℤ_[p]ˣ) : ℤ_[p])) =
      (1 + (p : ℤ_[p])) ^ (2 * e) := by
    change (((((padicOneAddP p : ℤ_[p]ˣ) ^ ((2 * e : ℕ) : ℤ)) : ℤ_[p]ˣ) : ℤ_[p])) = _
    rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_padicOneAddP]
  have hFP_mod : PadicInt.toZModPow (n + 1) (ev2e F) =
      PadicInt.toZModPow (n + 1) (∑ g : Multiplicative (ZMod (p ^ n)),
        cF g * (1 + (p : ℤ_[p])) ^ (2 * e * g.toAdd.val)) := by
    have hω0 : PadicInt.toZModPow (n + 1) (ev2e ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ n - 1)) =
        0 := by
      rw [map_sub, map_pow, map_add, map_one, evalAtMaximalIdeal_X, add_sub_cancel, heval_u,
        ← pow_mul, mul_comm (2 * e), pow_mul, map_sub, map_pow, map_pow, map_add, map_one,
        map_natCast, h1p_pow, one_pow, sub_self]
    have hsub : PadicInt.toZModPow (n + 1) (ev2e (F - (P : ℤ_[p]⟦X⟧))) = 0 := by
      rw [hH, map_mul, map_mul, hω0, zero_mul]
    rw [map_sub, map_sub, sub_eq_zero] at hsub; rw [hsub, evalAtMaximalIdeal_coe]; congr 1
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      add_sub_cancel, heval_u, ← pow_mul]
  let φ : MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n))) → ZMod q := fun x ↦
    ∑ g : Multiplicative (ZMod (p ^ n)),
      PadicInt.toZModPow (n + 1) (x.coeff g) * (1 + (p : ZMod q)) ^ (2 * e * g.toAdd.val)
  have hφ_sum : ∀ {ι : Type} (s : Finset ι)
      (f : ι → MonoidAlgebra ℤ_[p] (Multiplicative (ZMod (p ^ n)))),
      φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [φ]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, ← ih, φ, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        map_add, add_mul, Finset.sum_add_distrib]
  have hφ_single : ∀ (g : Multiplicative (ZMod (p ^ n))) (c : ℤ_[p]),
      φ (MonoidAlgebra.single g c) =
        PadicInt.toZModPow (n + 1) c * (1 + (p : ZMod q)) ^ (2 * e * g.toAdd.val) := fun g c ↦ by
    simp only [φ, MonoidAlgebra.coeff_single]
    rw [Finset.sum_eq_single g (fun b _ hb ↦ by rw [Finsupp.single_eq_of_ne hb, map_zero,
      zero_mul]) (fun hg ↦ (hg (Finset.mem_univ g)).elim), Finsupp.single_eq_same]
  have hφ_eq : PadicInt.toZModPow (n + 1) ((d : ℤ_[p]) * ev2e F) =
      (d : ZMod q) * φ (TauCeti.Iwasawa.levelCoordinate
        (prime_mem_maximalIdeal_padicInt p) n F) := by
    rw [map_mul, map_natCast, hFP_mod, map_sum]; congr 1
    refine Finset.sum_congr rfl fun g _ ↦ by rw [map_mul, map_pow, map_add, map_one, map_natCast]
  rw [hφ_eq, levelCoordinate_unregStickelbergerSeries, unregStickelbergerLevel_def,
    hφ_sum Finset.univ, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hφ_single, ← mul_assoc, ← map_natCast (PadicInt.toZModPow (n + 1)) d, ← map_mul,
    mul_d_unregFiberWeight, map_sum, Finset.sum_mul, map_sum]
  set a : (ZMod p)ˣ := (zmodPowUnitsEquivProd hp2 n u).1
  have hu_decomp : (u : ZMod q) =
      PadicInt.toZModPow (n + 1) (teichmullerPadic p a : ℤ_[p]) *
        (1 + (p : ZMod q)) ^ (diamondProj hp2 n u).toAdd.val := by
    have hv := congrArg Units.val ((zmodPowUnitsEquivProd hp2 n).symm_apply_apply u).symm
    rwa [zmodPowUnitsEquivProd_symm_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_unitModPow_apply, coe_unitModPow_apply, val_oneAddPUnit, map_add, map_one,
      map_natCast] at hv
  have hteich_eq : (teichmullerPadic p a : ℤ_[p]) ^ (2 * e₀) =
      (teichmullerPadic p a : ℤ_[p]) ^ (2 * e) := by
    have h2m : 2 * ((p - 1) / 2) = p - 1 := by
      rcases hp.out.odd_of_ne_two hp2 with ⟨k, rfl⟩; omega
    have hpow_u : (teichmullerPadic p a) ^ (2 * e₀) = (teichmullerPadic p a) ^ (2 * e) :=
      pow_eq_pow_iff_modEq.mpr ((h2m ▸ hmod.mul_left' 2).symm.of_dvd
        (orderOf_dvd_of_pow_eq_one (teichmullerPadic_pow_pred a)))
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow_u
  have hprod_pow : PadicInt.toZModPow (n + 1) ((teichmullerPadic p a : ℤ_[p]) ^ (2 * e₀)) *
      (1 + (p : ZMod q)) ^ (2 * e * (diamondProj hp2 n u).toAdd.val) =
      ((u : ZMod q)) ^ (2 * e) := by
    rw [hteich_eq, map_pow,
      show (1 + (p : ZMod q)) ^ (2 * e * (diamondProj hp2 n u).toAdd.val) =
        ((1 + (p : ZMod q)) ^ (diamondProj hp2 n u).toAdd.val) ^ (2 * e) by
        rw [← pow_mul, mul_comm], ← mul_pow, ← hu_decomp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set z : ℕ := (u : ZMod q).val + j.val * q
  have hz_p : (z : ZMod p) = (a : ZMod p) := by
    have hval := congrArg Units.val (zmodPowUnitsEquivProd_apply_fst hp2 n u)
    rw [ZMod.unitsMap_val] at hval; change (a : ZMod p) = ZMod.cast (u : ZMod q) at hval
    have hz_mod : (z : ZMod p) = ((u : ZMod q).val : ZMod p) := by
      simp only [z, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
        zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero, q]
    rw [hval, hz_mod, ← ZMod.cast_natCast (dvd_pow_self p (Nat.succ_ne_zero n)) (u : ZMod q).val,
      ZMod.natCast_zmod_val]
  have hχ_dp : branchStickelbergerChar χ e₀ (z : ZMod (d * p)) =
      χ (z : ZMod d) * (teichmullerPadic p a : ℤ_[p]) ^ (2 * e₀) := by
    have hz_cop_p : Nat.Coprime z p := by rw [← ZMod.isUnit_iff_coprime, hz_p]; exact a.isUnit
    by_cases hz_d : Nat.Coprime z d
    · have hcop_m := Nat.isCoprime_iff_coprime.mpr (hz_d.mul_right hz_cop_p)
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) (dvd_mul_right d p) hcop_m
      have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd'
        (χ := (teichmullerPadicChar p) ^ (2 * e₀)) (dvd_mul_left p d) hcop_m
      rw [branchStickelbergerChar, MulChar.mul_apply]; simp only [Int.cast_natCast] at h1 h2
      rw [h1, h2, hz_p, MulChar.pow_apply_coe, teichmullerPadicChar_unit]
    · rw [MulChar.map_nonunit _ (by
          rw [ZMod.isUnit_iff_coprime]; exact fun hc ↦ hz_d hc.coprime_mul_right_right),
        MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
  rw [hχ_dp, map_mul, map_mul, map_mul, map_mul,
    map_pow (PadicInt.toZModPow (n + 1)) ((u : ZMod q).val : ℤ_[p]),
    map_natCast (PadicInt.toZModPow (n + 1)) (u : ZMod q).val, ZMod.natCast_zmod_val,
    ← hprod_pow]; ring

end StickelbergerKubotaLeopoldtSeries

/-! ### 7. Closed `0`-Binder Ground Witnesses and Drop-One Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma padicInt_eisenstein_linear_witness (p : ℕ) [Fact p.Prime] :
    let F : ℤ_[p][X] := Polynomial.X - Polynomial.C (p : ℤ_[p])
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)}
    Module.Finite ℤ_[p]⟦X⟧ M ∧ Module.IsTorsion ℤ_[p]⟦X⟧ M ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 ∧ Nontrivial M := by
  intro F M
  have hF_dist : F.IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
    refine ⟨⟨fun {n} hn ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C] at hn; have hn0 := Nat.lt_one_iff.mp hn; subst hn0
    simp only [F, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      neg_mem_iff]
    exact prime_mem_maximalIdeal_padicInt p
  have hF_ne : (F : ℤ_[p]⟦X⟧) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; simp [F] at h1
  have hmu := TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
    TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hF_dist.monic
      (hle (Ideal.subset_span (Set.mem_singleton _)))
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M = 1 := by
    have hpow := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hF_dist
      (Polynomial.irreducible_X_sub_C _) 1
    rwa [pow_one, Polynomial.natDegree_X_sub_C] at hpow
  have hnt : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    rcases Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop) with ⟨g, hg⟩
    have hc := congrArg PowerSeries.constantCoeff hg
    simp only [map_one, map_mul, Polynomial.constantCoeff_coe, Polynomial.coeff_sub,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, neg_mul, F] at hc
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) (hc ▸ (maximalIdeal ℤ_[p]).neg_mem
      ((maximalIdeal ℤ_[p]).mul_mem_right _ (prime_mem_maximalIdeal_padicInt p)))
  exact ⟨inferInstance, isTorsion_quotient_span_of_ne_zero hF_ne, hmu, hlam, hnt⟩

/-- **Closed `0`-Binder Dyadic Ground Verification ($p = 2$, Conductors $4$ and $12$)**:
instantiates `ferreroWashington_mu_eq_zero_minusSector` on $M_4$,
`cyclotomicTwoTower_minusSector_layer_bound` on $M_{12}$, and verifies $\mu_2 = 0$, $\lambda_2 = 1$,
and uniform mod-$2$ bounds on $\mathbb{Z}_2\llbracket X \rrbracket / (X - 2)$. -/
theorem dyadic_gaussian_minusTower_mu_zero_and_modTwo_bound :
    let F₄ := primeConductorStickelbergerSeries 2 (prime_mem_maximalIdeal_padicInt 2)
      (dyadicChiFour ℤ_[2]) (dyadicChiFour_neg_one ℤ_[2])
    let M₄ := ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₄}
    let F₁₂ := dyadicUnregStickelbergerSeries ℤ_[2] (prime_mem_maximalIdeal_padicInt 2) 3
      (by decide) (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
      (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])
    let M₁₂ := ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₁₂}
    let F_eis : ℤ_[2][X] := Polynomial.X - Polynomial.C (2 : ℤ_[2])
    let M_eis := ℤ_[2]⟦X⟧ ⧸ Ideal.span {(F_eis : ℤ_[2]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[2] M₄ = 0 ∧ Module.Finite ℤ_[2] M₄ ∧
      TauCeti.Iwasawa.muInvariant ℤ_[2] M₁₂ = 0 ∧ Module.Finite ℤ_[2] M₁₂ ∧
      Nontrivial M_eis ∧ TauCeti.Iwasawa.muInvariant ℤ_[2] M_eis = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[2] M_eis = 1 ∧
      (∀ n : ℕ, Nat.card (QuotSMulTop (2 : ℤ_[2])
        (QuotSMulTop (Iwasawa.omegaSeries 2 ℤ_[2] n) M_eis)) ≤
          2 ^ modUniformizerRank ℤ_[2] M_eis) := by
  intro F₄ M₄ F₁₂ M₁₂ F_eis M_eis
  let D₄ : CyclotomicTowerControlBundle 2 ℤ_[2] M₄
      (∀ _ : Unit, ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₄})
      (fun n ↦ QuotSMulTop (Iwasawa.omegaSeries 2 ℤ_[2] n) M₄) :=
    ⟨2, LinearMap.pi fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id⟩
  have _ : Subsingleton (LinearMap.ker D₄.ambientMap) :=
    ⟨fun a b ↦ Subtype.ext ((congrFun a.property ()).trans (congrFun b.property ()).symm)⟩
  obtain ⟨_, hμ₄, _, hfinO₄, _, _⟩ := ferreroWashington_mu_eq_zero_minusSector 2 ℤ_[2]
    (prime_mem_maximalIdeal_padicInt 2) (fun _ : Unit ↦ dyadicChiFour ℤ_[2])
    (fun _ ↦ dyadicChiFour_neg_one ℤ_[2]) D₄ (PadicInt.irreducible_p (p := 2)) inferInstance
  have _ : Subsingleton M₁₂ := Ideal.Quotient.subsingleton_iff.mpr
    (Ideal.span_singleton_eq_top.mpr isUnit_dyadicUnregStickelbergerSeries_padicInt_chiTwelve)
  let D₁₂ : CyclotomicTowerControlBundle 2 ℤ_[2] M₁₂
      (∀ _ : Unit, ℤ_[2]⟦X⟧ ⧸ Ideal.span {F₁₂})
      (fun n ↦ QuotSMulTop (Iwasawa.omegaSeries 2 ℤ_[2] n) M₁₂) :=
    ⟨2, LinearMap.pi fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id⟩
  have _ : Subsingleton (LinearMap.ker D₁₂.ambientMap) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
  obtain ⟨hμ₁₂, hfinO₁₂, _, _, _⟩ := cyclotomicTwoTower_minusSector_layer_bound
    (fun _ : Unit ↦ 3) (fun _ ↦ by decide) (fun _ ↦ dyadicChiTwelve ℤ_[2])
    (fun _ ↦ dyadicChiTwelve_neg_one ℤ_[2]) (fun _ ↦ dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])
    D₁₂ rfl inferInstance ⟨fun _ ↦ Finite.of_subsingleton,
      fun _ ↦ ⟨Finite.of_subsingleton, by rw [Nat.card_unique]⟩⟩
  obtain ⟨_, htorsE, hμE, hlamE, hntE⟩ := padicInt_eisenstein_linear_witness 2
  refine ⟨hμ₄, hfinO₄, hμ₁₂, hfinO₁₂, hntE, hμE, hlamE, fun n ↦ ?_⟩
  obtain ⟨_, _, hcard_mc⟩ := natCard_modCoinvariant_le_of_muInvariant_eq_zero 2
    (PadicInt.irreducible_p (p := 2)) htorsE hμE n
  have hcard_res : Nat.card (ResidueField ℤ_[2]) = 2 := by
    rw [Iwasawa.natCard_residueField_eq_pow_residueDegree 2 ℤ_[2],
      Iwasawa.residueDegree_padicInt, pow_one]
  rw [Nat.card_congr
    ((QuotSMulTop.restrictScalarsEquiv (A := ℤ_[2]⟦X⟧) (2 : ℤ_[2])).symm).toEquiv]
  simpa [hcard_res] using hcard_mc

/-- **Closed `0`-Binder Odd-Prime Ground Verification ($p \in \{3, 5\}$)**. -/
theorem oddPrime_three_five_cyclotomic_minusTower_growth :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let M₃ := ℤ_[3]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    let M₅ := ℤ_[5]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C (5 : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧)}
    let F₃ := primeConductorStickelbergerSeries 3 (prime_mem_maximalIdeal_padicInt 3)
      (canonicalPrimeOddChar 3) (canonicalPrimeOddChar_neg_one 3)
    let F₅ := primeConductorStickelbergerSeries 5 (prime_mem_maximalIdeal_padicInt 5)
      (canonicalPrimeOddChar 5) (canonicalPrimeOddChar_neg_one 5)
    (TauCeti.Iwasawa.muInvariant ℤ_[3] (ℤ_[3]⟦X⟧ ⧸ Ideal.span {F₃}) = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[3] M₃ = 0 ∧ TauCeti.Iwasawa.lambdaInvariant ℤ_[3] M₃ = 1 ∧
      ∀ n, padicValNat 3 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M₃)) = n + 1) ∧
    (TauCeti.Iwasawa.muInvariant ℤ_[5] (ℤ_[5]⟦X⟧ ⧸ Ideal.span {F₅}) = 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[5] M₅ = 0 ∧ TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M₅ = 1 ∧
      ∀ n, padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) M₅)) = n + 1) := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h3 := Iwasawa.padicInt_horizontal_growth_witness 3 (by decide)
  have h5 := Iwasawa.padicInt_horizontal_growth_witness 5 (by decide)
  exact ⟨⟨iwasawaMuInvariant_primeConductorStickelberger_eq_zero 3
      (prime_mem_maximalIdeal_padicInt 3) (canonicalPrimeOddChar 3)
      (canonicalPrimeOddChar_neg_one 3),
      h3.2.2.1, h3.2.2.2.1, fun n ↦ (h3.2.2.2.2 n).2.2⟩,
    ⟨iwasawaMuInvariant_primeConductorStickelberger_eq_zero 5
      (prime_mem_maximalIdeal_padicInt 5) (canonicalPrimeOddChar 5)
      (canonicalPrimeOddChar_neg_one 5),
      h5.2.2.1, h5.2.2.2.1, fun n ↦ (h5.2.2.2.2 n).2.2⟩⟩

/-- **Drop-One Sharpness Counterexample 1 (Necessity of $\mu = 0$)**:
on $V = \mathbb{Z}_p\llbracket X \rrbracket / (p)$, $\mu(V) = 1$,
$v_p(\lvert V / \omega_{p, n} V \rvert) = p^n$, and no linear or uniform mod-$p$ bound holds. -/
theorem sharpness_drop_muZero_vertical_exponential (p : ℕ) [Fact p.Prime] :
    let V := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[p] V = 1 ∧
      (∀ n : ℕ, padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V)) = p ^ n) ∧
      (¬ ∃ A B : ℕ, ∀ n : ℕ,
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V)) ≤ A * n + B) ∧
      (¬ ∃ B : ℕ, ∀ n : ℕ, Nat.card (ModCoinvariant p ℤ_[p] (p : ℤ_[p]) n V) ≤ B) := by
  intro V; have hvs := verticalPadic_mu_one_sharpness_counterexample p
  exact ⟨hvs.1, fun n ↦ (hvs.2.2.2.2.1 n).2.2, fun hlin ↦ by
    have h0 := (muInvariant_eq_zero_iff_exists_linear_padicValNat_omegaSeries
      (fun n ↦ (hvs.2.2.2.2.1 n).1)).mpr hlin; omega, hvs.2.2.2.2.2⟩

/-- **Drop-One Sharpness Counterexample 2 (Necessity of $\Lambda$-torsion)**:
$\mathbb{Z}_p\llbracket X \rrbracket$ has $\mu = 0$ yet every $\omega_{p, n}$-quotient is
infinite. -/
theorem sharpness_drop_torsion_free_infinite (p : ℕ) [Fact p.Prime] :
    Module.Finite ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ∧ TauCeti.Iwasawa.muInvariant ℤ_[p] ℤ_[p]⟦X⟧ = 0 ∧
      ¬ Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ∧
      ∀ n : ℕ, ¬ Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) ℤ_[p]⟦X⟧) := by
  refine ⟨inferInstance, TauCeti.Iwasawa.muInvariant_eq_zero_of_isTorsionFree, fun htors ↦ by
    obtain ⟨r, hr⟩ := @htors (1 : ℤ_[p]⟦X⟧)
    exact nonZeroDivisors.ne_zero r.2
      (by rwa [Submonoid.smul_def, smul_eq_mul, mul_one] at hr), fun n hfin ↦ ?_⟩
  have hmap : ∀ f g : ℤ_[p]⟦X⟧,
      (Submodule.Quotient.mk f : QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) ℤ_[p]⟦X⟧) =
        Submodule.Quotient.mk g → PowerSeries.constantCoeff f = PowerSeries.constantCoeff g := by
    intro f g hfg; rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hfg
    rcases hfg with ⟨h, -, hh⟩; have hc := congrArg PowerSeries.constantCoeff hh
    rw [map_sub, smul_eq_mul, map_mul, Iwasawa.constantCoeff_omegaSeries, zero_mul] at hc
    exact sub_eq_zero.mp hc.symm
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_surjective
    (Quotient.lift PowerSeries.constantCoeff fun f g h ↦ hmap f g (Quotient.sound h))
    fun c ↦ ⟨Submodule.Quotient.mk (PowerSeries.C c), PowerSeries.constantCoeff_C c⟩)

/-- **Drop-One Sharpness Counterexample 3 (Necessity of Uniform Control Bound `C_ctrl`)**:
$A_n = \mathbb{Z}/p^{p^n}\mathbb{Z}$ has $v_p(\lvert A_n \rvert) = p^n$, defeating every linear
bound $c n + B$. -/
theorem sharpness_drop_boundedControl_unbounded_layers (p : ℕ) [hp : Fact p.Prime] :
    let A : ℕ → Type := fun n ↦ ZMod (p ^ (p ^ n))
    (∀ n : ℕ, Finite (A n)) ∧ (∀ n : ℕ, padicValNat p (Nat.card (A n)) = p ^ n) ∧
      ¬ ∃ c B : ℕ, ∀ n : ℕ, padicValNat p (Nat.card (A n)) ≤ c * n + B := by
  intro A
  have hval : ∀ n : ℕ, padicValNat p (Nat.card (A n)) = p ^ n := fun n ↦ by
    have _ : NeZero (p ^ (p ^ n)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  refine ⟨fun n ↦ by
      have _ : NeZero (p ^ (p ^ n)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩; infer_instance,
    hval, fun ⟨c, B, hcB⟩ ↦
      (sharpness_drop_muZero_vertical_exponential p).2.2.1 ⟨c, B, fun n ↦ by
        rw [(sharpness_drop_muZero_vertical_exponential p).2.1 n, ← hval n]; exact hcB n⟩⟩

/-- **Drop-One Sharpness Counterexample 4 (Necessity of Finite Ambient Kernel)**:
the zero map $V = \mathbb{Z}_p\llbracket X \rrbracket / (p) \to 0$ has infinite kernel and
$\mu_{\mathbb{Z}_p}(V) = 1 \ne 0$. -/
theorem sharpness_drop_finiteKernel_ambientMap (p : ℕ) [Fact p.Prime] :
    let V := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧)}
    let f : V →ₗ[ℤ_[p]⟦X⟧] PUnit := 0
    TauCeti.Iwasawa.muInvariant ℤ_[p] PUnit = 0 ∧ Infinite (LinearMap.ker f) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] V = 1 ∧ TauCeti.Iwasawa.muInvariant ℤ_[p] V ≠ 0 := by
  intro V f
  have hP : TauCeti.Iwasawa.muInvariant ℤ_[p] PUnit = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_eq_charDivisor (fun _ ↦ ⟨1, Subsingleton.elim _ _⟩),
      TauCeti.Iwasawa.charDivisor_of_subsingleton, Finsupp.zero_apply]
  have hμ1 : TauCeti.Iwasawa.muInvariant ℤ_[p] V = 1 :=
    (verticalPadic_mu_one_sharpness_counterexample p).1
  have hinfV : Infinite V := (verticalQuotientRingEquiv p).toEquiv.infinite_iff.mpr
    (Infinite.of_injective (fun n : ℕ ↦ (PowerSeries.X : (ZMod p)⟦X⟧) ^ n) fun a b hab ↦ by
      have hc := congrArg (PowerSeries.coeff a) hab; simp only [PowerSeries.coeff_X_pow] at hc
      by_contra hne; simp [hne] at hc)
  exact ⟨hP, Infinite.of_injective
    (fun v : V ↦ (⟨v, by rw [LinearMap.ker_zero]; trivial⟩ : LinearMap.ker f))
    fun _ _ hab ↦ congrArg Subtype.val hab, hμ1, by omega⟩

end WitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
