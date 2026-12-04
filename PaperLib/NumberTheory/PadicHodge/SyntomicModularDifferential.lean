module

public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.SiegelLogDifferential
public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.SyntomicLogKernel
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Syntomic-to-de Rham Comparison on Pro-Level Modular Towers

Under standard Lean axioms, this module formalizes the Tsuji–Kato syntomic-to-de Rham
comparison formalism on pro-$p$ modular towers $X_1(N p^n)$ ($n \ge 1$) over an arbitrary
characteristic-zero coefficient field $E$, computing the Fontaine–Bloch–Kato dual exponential
$\exp^*_{p^n, r}$ of $(c, d)$-smoothed Beilinson–Kato syntomic tower elements in terms of
Euler-stabilized holomorphic Eisenstein differentials $(1 - p^{r-1} \varphi^{-1}) \omega$
(K. Kato, *Astérisque* 295, 2004, Theorems 6.6 and 9.7 and G. Kings, *LMS Lecture Note Ser.* 427,
2015, Sections 3–4).

## Main declarations

* Syntomic mapping-cone cohomology and Bloch–Kato dual exponential (`TowerFil`,
  `towerHodgeProj`, `synConeDiff`, `SyntomicCohomology`, `synDeRhamMap`, `expDual`,
  `expDual_surjective`, `expDual_mapSyntomic`, `expDual_diamondSyntomic`,
  `coresSyntomic_resSyntomic`, `traceTowerFil_expDual`, `traceTowerFil_expDual_eq_heckeUp`):
  quotient cohomology of $\mathrm{Fil}^r D_n \to D_n \oplus D_n$ and $U_p$-compatible Galois
  corestriction across all pro-$p$ levels $n \ge 1$.
* Syntomic $d\log_{\mathrm{syn}}$, symmetric-power Eisenstein cup product, and $(c, d)$-smoothing
  (`dlogSyn`, `dlogSynClass`, `SyntomicCupPairing`, `syntomicCup`, `IsAdmissibleSmoothing`,
  `katoSmoothingTower`, `katoSmoothingFil`, `katoSmoothingSyntomic`): logarithmic Frobenius-trace
  symbol map and cohomological symmetric-power cup product.
* Kato Theorems 6.6 and 9.7 (`SiegelEisensteinTower`, `eisensteinHolomorphicDiff`,
  `beilinsonKatoSyntomicElement`, `kato_syntomic_deRham_comparison`,
  `kato_expDual_beilinsonKato_tower`, `kato_expDual_eq_crisEulerOp_of_fil_inv`): unconditional
  syntomic-to-de Rham comparison, diamond equivariance, and wild pro-$p$ norm compatibility.
* Concrete zero-axiom realizations and sharpness counterexamples (`ordinarySiegelTowerMod5`,
  `ordinarySiegelTowerMod5_expDual_ne_zero`, `supersingularSiegelTowerMod3`,
  `supersingularSiegelTowerMod3_expDual_ne_zero`, `exceptional_syntomicConeDiff_not_injective_fst`,
  `unscaled_tower_violates_heckeUp_trace_compat`).
-/

@[expose] public section

namespace NumberTheory.SyntomicModularDifferential

open NumberTheory.SyntomicLogKernel
open scoped NumberTheory.SyntomicLogKernel NumberTheory.SiegelLogResidue
open scoped NumberTheory.SiegelLogResidue.SmoothingPair NumberTheory.SiegelLogDifferential

/-! ### 1. Syntomic mapping-cone cohomology and Fontaine–Bloch–Kato $\exp^*_{p^n, r}$ -/

section SyntomicTower

variable {E D : Type*} [Field E] [AddCommGroup D] [Module E D] {p k : ℕ}

/-- Pointwise $i$-th Hodge filtration submodule $\mathrm{Fil}^i D_n \subseteq D_n$ on the
pro-$p$ cyclotomic tower space at level $n$. -/
def TowerFil (M : FilteredFrobeniusModule E D p k) (N n : ℕ) (i : ℤ) :
    Submodule E (TowerSpace D N p n) :=
  ⟨⟨⟨{η | ∀ u : DiamondUnits N p n, η u ∈ M.fil i},
      fun h₁ h₂ u ↦ (M.fil i).add_mem (h₁ u) (h₂ u)⟩,
    fun _ ↦ (M.fil i).zero_mem⟩,
    fun c _ h u ↦ (M.fil i).smul_mem c (h u)⟩

@[scoped simp]
lemma mem_towerFil_iff (M : FilteredFrobeniusModule E D p k) (N n : ℕ) (i : ℤ)
    (η : TowerSpace D N p n) :
    η ∈ TowerFil M N n i ↔ ∀ u : DiamondUnits N p n, η u ∈ M.fil i := Iff.rfl

/-- Pointwise holomorphic Hodge projection $D_n \to \mathrm{Fil}^1 D_n$ for weight $k \ge 2$. -/
def towerHodgeProj (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (N n : ℕ) :
    TowerSpace D N p n →ₗ[E] TowerFil M N n 1 :=
  (M.hodgeProj.compLeft (DiamondUnits N p n)).codRestrict (TowerFil M N n 1)
    (fun η u ↦ hodgeProj_mem_fil_one M hk (η u))

@[scoped simp]
lemma towerHodgeProj_val_apply (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (N n : ℕ)
    (η : TowerSpace D N p n) (u : DiamondUnits N p n) :
    (towerHodgeProj M hk N n η : TowerSpace D N p n) u = M.hodgeProj (η u) := rfl

/-- Diamond action restricted to $\mathrm{Fil}^i D_n$. -/
def diamondTowerFil (M : FilteredFrobeniusModule E D p k) (N n : ℕ) (i : ℤ)
    (a : DiamondUnits N p n) :
    TowerFil M N n i →ₗ[E] TowerFil M N n i :=
  ((diamondTower (E := E) N p n a).comp (TowerFil M N n i).subtype).codRestrict
    (TowerFil M N n i) (fun η u ↦ η.2 (a⁻¹ * u))

/-- Galois trace / corestriction restricted to $\mathrm{Fil}^i D_{n+1} \to \mathrm{Fil}^i D_n$. -/
def traceTowerFil (M : FilteredFrobeniusModule E D p k) (N n : ℕ) [NeZero N] [NeZero p]
    (i : ℤ) :
    TowerFil M N (n + 1) i →ₗ[E] TowerFil M N n i :=
  ((traceTower (E := E) N p n).comp (TowerFil M N (n + 1) i).subtype).codRestrict
    (TowerFil M N n i) (fun η _ ↦ (M.fil i).sum_mem (fun u _ ↦ η.2 u))

/-- Functorial action of a `FilteredFrobeniusHom` on `TowerFil`. -/
def mapTowerFil {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂)
    (N n : ℕ) (i : ℤ) :
    TowerFil M₁ N n i →ₗ[E] TowerFil M₂ N n i :=
  ((f.toLinearMap.compLeft (DiamondUnits N p n)).comp (TowerFil M₁ N n i).subtype).codRestrict
    (TowerFil M₂ N n i) (fun η u ↦ f.map_fil i (η.2 u))

@[scoped simp]
lemma mapTowerFil_val_apply {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂)
    (N n : ℕ) (i : ℤ) (η : TowerFil M₁ N n i) (u : DiamondUnits N p n) :
    (mapTowerFil f N n i η : TowerSpace D₂ N p n) u = f.toLinearMap (η.1 u) := rfl

/-- Pointwise syntomic cone operator $1 - p^{-r}\varphi$ on `TowerSpace D N p n`. -/
def towerSynConeOp (M : FilteredFrobeniusModule E D p k) (N n r : ℕ) :
    TowerSpace D N p n →ₗ[E] TowerSpace D N p n :=
  (synConeOp M r).compLeft (DiamondUnits N p n)

@[scoped simp]
lemma towerSynConeOp_apply (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (η : TowerSpace D N p n) (u : DiamondUnits N p n) :
    towerSynConeOp M N n r η u = synConeOp M r (η u) := rfl

/-- Pointwise dual crystalline Euler operator $1 - p^{r-1}\varphi^{-1}$ on `TowerSpace D N p n`. -/
def towerCrisEulerOp (M : FilteredFrobeniusModule E D p k) (N n r : ℕ) :
    TowerSpace D N p n →ₗ[E] TowerSpace D N p n :=
  (crisEulerOp M r).compLeft (DiamondUnits N p n)

@[scoped simp]
lemma towerCrisEulerOp_apply (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (η : TowerSpace D N p n) (u : DiamondUnits N p n) :
    towerCrisEulerOp M N n r η u = crisEulerOp M r (η u) := rfl

/-- Under `IsSyntomicInvertible M r`, $1 - p^{-r}\varphi$ is injective on $\mathrm{Fil}^r D_n$. -/
theorem towerSynConeOp_fil_injective (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r) :
    Function.Injective (fun x : TowerFil M N n (r : ℤ) ↦ towerSynConeOp M N n r x.1) := by
  intro x₁ x₂ h_eq
  ext u
  exact hinv.1 (congrFun h_eq u)

/-- The syntomic mapping-cone coboundary differential
$d^0_{\mathrm{syn}, r} : \mathrm{Fil}^r D_n \to D_n \oplus D_n$,
sending $x \mapsto ((1 - p^{-r}\varphi) x, x)$. -/
def synConeDiff (M : FilteredFrobeniusModule E D p k) (N n r : ℕ) :
    TowerFil M N n (r : ℤ) →ₗ[E] TowerSpace D N p n × TowerSpace D N p n :=
  ((towerSynConeOp M N n r).prod LinearMap.id).comp (TowerFil M N n (r : ℤ)).subtype

/-- Syntomic mapping-cone cohomology $H^1_{\mathrm{syn}}(D_n, r)$ at tower level $n$ and
twist $r$, defined as $(D_n \oplus D_n) / \mathrm{im}(d^0_{\mathrm{syn}, r})$. -/
abbrev SyntomicCohomology (M : FilteredFrobeniusModule E D p k) (N n r : ℕ) : Type _ :=
  (TowerSpace D N p n × TowerSpace D N p n) ⧸ LinearMap.range (synConeDiff M N n r)

/-- Quotient projection $(D_n \oplus D_n) \to H^1_{\mathrm{syn}}(D_n, r)$. -/
def mkSyntomicClass (M : FilteredFrobeniusModule E D p k) (N n r : ℕ) :
    (TowerSpace D N p n × TowerSpace D N p n) →ₗ[E] SyntomicCohomology M N n r :=
  Submodule.mkQ (LinearMap.range (synConeDiff M N n r))

/-- Cochain-level syntomic de Rham regulator $(u, \xi) \mapsto \xi - (1 - p^{-r}\varphi)^{-1} u$. -/
noncomputable def synDeRhamCochain (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r) :
    (TowerSpace D N p n × TowerSpace D N p n) →ₗ[E] TowerSpace D N p n :=
  LinearMap.snd E _ _ -
    ((synResolvent M r hinv).toLinearMap.compLeft (DiamondUnits N p n)).comp
      (LinearMap.fst E _ _)

lemma range_synConeDiff_le_ker_synDeRhamCochain (M : FilteredFrobeniusModule E D p k)
    (N n r : ℕ) (hinv : IsSyntomicInvertible M r) :
    LinearMap.range (synConeDiff M N n r) ≤
      LinearMap.ker (synDeRhamCochain M N n r hinv) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  funext v
  change x.1 v - synResolvent M r hinv (synConeOp M r (x.1 v)) = 0
  rw [synResolvent_synConeOp, sub_self]

/-- Syntomic-to-de Rham comparison homomorphism $H^1_{\mathrm{syn}}(D_n, r) \to D_n$ descending
from `(u, ξ) ↦ ξ - (1 - p^{-r} φ)⁻¹ u`. -/
noncomputable def synDeRhamMap (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r) :
    SyntomicCohomology M N n r →ₗ[E] TowerSpace D N p n :=
  Submodule.liftQ (LinearMap.range (synConeDiff M N n r))
    (synDeRhamCochain M N n r hinv)
    (range_synConeDiff_le_ker_synDeRhamCochain M N n r hinv)

@[scoped simp]
lemma synDeRhamMap_mk (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r)
    (z : TowerSpace D N p n × TowerSpace D N p n) (v : DiamondUnits N p n) :
    synDeRhamMap M N n r hinv (mkSyntomicClass M N n r z) v =
      z.2 v - synResolvent M r hinv (z.1 v) := rfl

/-- The Fontaine–Bloch–Kato dual exponential homomorphism
$\exp^*_{p^n, r} : H^1_{\mathrm{syn}}(D_n, r) \to \mathrm{Fil}^1 D_n$ ($k \ge 2$). -/
noncomputable def expDual (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r) :
    SyntomicCohomology M N n r →ₗ[E] TowerFil M N n 1 :=
  (towerHodgeProj M hk N n).comp (synDeRhamMap M N n r hinv)

@[scoped simp]
lemma expDual_mk_val_apply (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r)
    (z : TowerSpace D N p n × TowerSpace D N p n) (v : DiamondUnits N p n) :
    (expDual M hk N n r hinv (mkSyntomicClass M N n r z) : TowerSpace D N p n) v =
      M.hodgeProj (z.2 v - synResolvent M r hinv (z.1 v)) := rfl

/-- Surjectivity of $\exp^*_{p^n, r}$ onto $\mathrm{Fil}^1 D_n$. -/
theorem expDual_surjective (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r) :
    Function.Surjective (expDual M hk N n r hinv) := by
  intro ω
  refine ⟨mkSyntomicClass M N n r (0, ω.1), ?_⟩
  ext v
  simp only [expDual_mk_val_apply, Pi.zero_apply, map_zero, sub_zero]
  exact M.hodgeProj_eq_self (ω.2 v)

/-- Functorial pushforward on $H^1_{\mathrm{syn}}$ induced by a `FilteredFrobeniusHom`. -/
def mapSyntomic {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂) (N n r : ℕ) :
    SyntomicCohomology M₁ N n r →ₗ[E] SyntomicCohomology M₂ N n r :=
  Submodule.mapQ (LinearMap.range (synConeDiff M₁ N n r))
    (LinearMap.range (synConeDiff M₂ N n r))
    (LinearMap.prodMap (f.toLinearMap.compLeft (DiamondUnits N p n))
      (f.toLinearMap.compLeft (DiamondUnits N p n)))
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨mapTowerFil f N n (r : ℤ) x, Prod.ext (funext fun v ↦ ?_) rfl⟩
      exact (f.comm_synConeOp r (x.1 v)).symm)

/-- Exact functoriality of $\exp^*_{p^n, r}$ under morphisms of filtered Frobenius modules. -/
theorem expDual_mapSyntomic {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂)
    (hk : 2 ≤ k) (N n r : ℕ) (h₁ : IsSyntomicInvertible M₁ r)
    (h₂ : IsSyntomicInvertible M₂ r) (c : SyntomicCohomology M₁ N n r) :
    expDual M₂ hk N n r h₂ (mapSyntomic f N n r c) =
      mapTowerFil f N n 1 (expDual M₁ hk N n r h₁ c) := by
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    ext v
    change M₂.hodgeProj (f.toLinearMap (z.2 v) - synResolvent M₂ r h₂ (f.toLinearMap (z.1 v))) =
      f.toLinearMap (M₁.hodgeProj (z.2 v - synResolvent M₁ r h₁ (z.1 v)))
    rw [← f.comm_synResolvent r h₁ h₂, ← map_sub, f.comm_hodgeProj]

/-- Galois / diamond operator $\langle a \rangle$ on $H^1_{\mathrm{syn}}(D_n, r)$ for
$a \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$. -/
def diamondSyntomic (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (a : DiamondUnits N p n) :
    SyntomicCohomology M N n r →ₗ[E] SyntomicCohomology M N n r :=
  Submodule.mapQ (LinearMap.range (synConeDiff M N n r))
    (LinearMap.range (synConeDiff M N n r))
    (LinearMap.prodMap (diamondTower (E := E) N p n a) (diamondTower (E := E) N p n a))
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨diamondTowerFil M N n (r : ℤ) a x, rfl⟩)

lemma synDeRhamMap_diamondSyntomic (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    (hinv : IsSyntomicInvertible M r) (a : DiamondUnits N p n)
    (c : SyntomicCohomology M N n r) :
    synDeRhamMap M N n r hinv (diamondSyntomic M N n r a c) =
      diamondTower (E := E) N p n a (synDeRhamMap M N n r hinv c) := by
  induction c using Submodule.Quotient.induction_on with
  | H _ => rfl

/-- Galois $(\mathbb{Z}/N p^n \mathbb{Z})^\times$-equivariance of $\exp^*_{p^n, r}$. -/
theorem expDual_diamondSyntomic (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k)
    (N n r : ℕ) (hinv : IsSyntomicInvertible M r) (a : DiamondUnits N p n)
    (c : SyntomicCohomology M N n r) :
    expDual M hk N n r hinv (diamondSyntomic M N n r a c) =
      diamondTowerFil M N n 1 a (expDual M hk N n r hinv c) := by
  induction c using Submodule.Quotient.induction_on with
  | H _ =>
    ext _
    rfl

/-- Galois corestriction $\mathrm{cores}_{n+1/n} : H^1_{\mathrm{syn}}(D_{n+1}, r) \to
H^1_{\mathrm{syn}}(D_n, r)$. -/
def coresSyntomic (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    [NeZero N] [NeZero p] :
    SyntomicCohomology M N (n + 1) r →ₗ[E] SyntomicCohomology M N n r :=
  Submodule.mapQ (LinearMap.range (synConeDiff M N (n + 1) r))
    (LinearMap.range (synConeDiff M N n r))
    (LinearMap.prodMap (traceTower (E := E) N p n) (traceTower (E := E) N p n))
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨traceTowerFil M N n (r : ℤ) x, Prod.ext (funext fun v ↦ ?_) rfl⟩
      exact map_sum (synConeOp M r) (fun u ↦ x.1 u) (diamondStepFiber N p n v))

/-- Galois restriction / inflation $\mathrm{res}_{n, n+1} : H^1_{\mathrm{syn}}(D_n, r) \to
H^1_{\mathrm{syn}}(D_{n+1}, r)$. -/
def resSyntomic (M : FilteredFrobeniusModule E D p k) (N n r : ℕ) :
    SyntomicCohomology M N n r →ₗ[E] SyntomicCohomology M N (n + 1) r :=
  Submodule.mapQ (LinearMap.range (synConeDiff M N n r))
    (LinearMap.range (synConeDiff M N (n + 1) r))
    (LinearMap.prodMap (pullbackTower (E := E) N p n) (pullbackTower (E := E) N p n))
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨pullbackTower (E := E) N p n x.1, fun u ↦ x.2 (diamondStepHom N p n u)⟩, rfl⟩)

/-- For all wild levels $n \ge 1$, $\mathrm{cores}_{n+1/n} \circ \mathrm{res}_{n, n+1} = p$ on
$H^1_{\mathrm{syn}}(D_n, r)$. -/
theorem coresSyntomic_resSyntomic (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    [NeZero N] [NeZero p] (hn : 1 ≤ n) (c : SyntomicCohomology M N n r) :
    coresSyntomic M N n r (resSyntomic M N n r c) = (p : E) • c := by
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    change mkSyntomicClass M N n r
      (traceTower (E := E) N p n (pullbackTower (E := E) N p n z.1),
       traceTower (E := E) N p n (pullbackTower (E := E) N p n z.2)) =
      (p : E) • mkSyntomicClass M N n r z
    rw [traceTower_pullbackTower N p n hn z.1, traceTower_pullbackTower N p n hn z.2,
      ← map_smul]
    rfl

lemma traceTower_synDeRhamMap (M : FilteredFrobeniusModule E D p k) (N n r : ℕ)
    [NeZero N] [NeZero p] (hinv : IsSyntomicInvertible M r)
    (c : SyntomicCohomology M N (n + 1) r) :
    traceTower (E := E) N p n (synDeRhamMap M N (n + 1) r hinv c) =
      synDeRhamMap M N n r hinv (coresSyntomic M N n r c) := by
  induction c using Submodule.Quotient.induction_on with
  | H z =>
    funext v
    change (∑ u ∈ diamondStepFiber N p n v, (z.2 u - synResolvent M r hinv (z.1 u))) =
      (∑ u ∈ diamondStepFiber N p n v, z.2 u) -
        synResolvent M r hinv (∑ u ∈ diamondStepFiber N p n v, z.1 u)
    rw [Finset.sum_sub_distrib, map_sum]

/-- Trace / corestriction compatibility of $\exp^*_{p^n, r}$ across $n + 1 \to n$:
$\mathrm{Tr}_{n+1/n} \circ \exp^*_{p^{n+1}, r} = \exp^*_{p^n, r} \circ \mathrm{cores}_{n+1/n}$. -/
theorem traceTowerFil_expDual (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k)
    (N n r : ℕ) [NeZero N] [NeZero p] (hinv : IsSyntomicInvertible M r)
    (c : SyntomicCohomology M N (n + 1) r) :
    traceTowerFil M N n 1 (expDual M hk N (n + 1) r hinv c) =
      expDual M hk N n r hinv (coresSyntomic M N n r c) := by
  ext v
  change (∑ u ∈ diamondStepFiber N p n v,
      M.hodgeProj (synDeRhamMap M N (n + 1) r hinv c u)) =
    M.hodgeProj (synDeRhamMap M N n r hinv (coresSyntomic M N n r c) v)
  rw [← map_sum, ← traceTower_apply (E := E), traceTower_synDeRhamMap]

/-- Pro-$p$ $U_p$-tower trace identity: whenever $\mathrm{cores}_{n+1/n}(z_{n+1}) = U_p(z_n)$,
$\mathrm{Tr}_{n+1/n}(\exp^*_{p^{n+1}, r}(z_{n+1})) = U_p(\exp^*_{p^n, r}(z_n))$. -/
theorem traceTowerFil_expDual_eq_heckeUp (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k)
    (N n r : ℕ) [NeZero N] [NeZero p] (hinv : IsSyntomicInvertible M r)
    (heckeUp : FilteredFrobeniusHom M M)
    (z_curr : SyntomicCohomology M N n r) (z_next : SyntomicCohomology M N (n + 1) r)
    (h_cores : coresSyntomic M N n r z_next = mapSyntomic heckeUp N n r z_curr) :
    traceTowerFil M N n 1 (expDual M hk N (n + 1) r hinv z_next) =
      mapTowerFil heckeUp N n 1 (expDual M hk N n r hinv z_curr) := by
  rw [traceTowerFil_expDual, h_cores, expDual_mapSyntomic heckeUp hk N n r hinv hinv]

end SyntomicTower

/-! ### 2. Syntomic $d\log_{\mathrm{syn}}$, Eisenstein cup pairing, and $(c, d)$-smoothing -/

section SyntomicDlogAndSmoothing

variable {E D₁ D₂ W : Type*} [Field E] [AddCommGroup D₁] [Module E D₁]
  [AddCommGroup D₂] [Module E D₂] [AddCommGroup W] [Module E W] {p k : ℕ}

/-- Cochain-level syntomic logarithmic differential $d\log_{\mathrm{syn}}(\eta) =
(\varphi^{-1}\eta - p^{-1}\eta, \eta)$ encoding the Frobenius-trace defect of
$\Phi(g)/g^p \equiv 1$ on logarithmic modular differentials $\eta \in \mathrm{Fil}^1 D_n$. -/
def dlogSyn (M : FilteredFrobeniusModule E D₁ p 2) (N n : ℕ) :
    TowerFil M N n 1 →ₗ[E] TowerSpace D₁ N p n × TowerSpace D₁ N p n :=
  ((((M.frob.symm.toLinearMap - (p : E)⁻¹ • LinearMap.id).compLeft (DiamondUnits N p n)).prod
    LinearMap.id)).comp (TowerFil M N n 1).subtype

@[scoped simp]
lemma dlogSyn_snd (M : FilteredFrobeniusModule E D₁ p 2) (N n : ℕ) (η : TowerFil M N n 1) :
    (dlogSyn M N n η).2 = η.1 := rfl

/-- Cohomological syntomic logarithmic differential class in $H^1_{\mathrm{syn}}(D_n, 1)$. -/
def dlogSynClass (M : FilteredFrobeniusModule E D₁ p 2) (N n : ℕ) :
    TowerFil M N n 1 →ₗ[E] SyntomicCohomology M N n 1 :=
  (mkSyntomicClass M N n 1).comp (dlogSyn M N n)

lemma coresSyntomic_dlogSynClass (M : FilteredFrobeniusModule E D₁ p 2) (N n : ℕ)
    [NeZero N] [NeZero p] (η : TowerFil M N (n + 1) 1) :
    coresSyntomic M N n 1 (dlogSynClass M N (n + 1) η) =
      dlogSynClass M N n (traceTowerFil M N n 1 η) := by
  change mkSyntomicClass M N n 1
    (traceTower (E := E) N p n (dlogSyn M N (n + 1) η).1,
     traceTower (E := E) N p n η.1) =
    mkSyntomicClass M N n 1 (dlogSyn M N n (traceTowerFil M N n 1 η))
  congr 1
  refine Prod.ext (funext fun v ↦ ?_) rfl
  change (∑ u ∈ diamondStepFiber N p n v, (M.frob.symm (η.1 u) - (p : E)⁻¹ • η.1 u)) =
    M.frob.symm (∑ u ∈ diamondStepFiber N p n v, η.1 u) -
      (p : E)⁻¹ • (∑ u ∈ diamondStepFiber N p n v, η.1 u)
  rw [Finset.sum_sub_distrib, map_sum, Finset.smul_sum]

/-- Symmetric-power syntomic cup pairing $D_1 \times W \to D_2$ pairing weight-$2$ logarithmic
modular differentials in $M_1$ with weight-$(k-2)$ Eisenstein sections in $(W, \varphi_W)$ into
a weight-$k$ filtered Frobenius module $M_2$. -/
structure SyntomicCupPairing (M₁ : FilteredFrobeniusModule E D₁ p 2)
    (M₂ : FilteredFrobeniusModule E D₂ p k) (frobW : W →ₗ[E] W) where
  /-- Underlying $E$-bilinear cup product $D_1 \times W \to D_2$. -/
  cup : D₁ →ₗ[E] W →ₗ[E] D₂
  /-- Frobenius multiplicativity $\varphi_2(x \cup w) = \varphi_1(x) \cup \varphi_W(w)$. -/
  frob_cup : ∀ (x : D₁) (w : W), M₂.frob (cup x w) = cup (M₁.frob x) (frobW w)
  /-- Hodge compatibility $\mathrm{Fil}^1 D_1 \cup W \subseteq \mathrm{Fil}^{k-1} D_2$. -/
  fil_cup : ∀ {x : D₁} (w : W), x ∈ M₁.fil 1 → cup x w ∈ M₂.fil ((k : ℤ) - 1)

lemma SyntomicCupPairing.frob_symm_cup_of_eigen {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    (P : SyntomicCupPairing M₁ M₂ frobW) {r : ℕ} {e : W}
    (he : frobW e = ((p : E) ^ (r - 1)) • e) (x : D₁) :
    P.cup (M₁.frob.symm x) e = ((p : E) ^ (r - 1)) • M₂.frob.symm (P.cup x e) := by
  apply M₂.frob.injective
  rw [P.frob_cup, M₁.frob.apply_symm_apply, he, map_smul, map_smul, M₂.frob.apply_symm_apply]

lemma SyntomicCupPairing.synConeOp_one_cup_eq [CharZero E] [NeZero p]
    {M₁ : FilteredFrobeniusModule E D₁ p 2} {M₂ : FilteredFrobeniusModule E D₂ p k}
    {frobW : W →ₗ[E] W} (P : SyntomicCupPairing M₁ M₂ frobW) {r : ℕ} (hr : 1 ≤ r)
    {e : W} (he : frobW e = ((p : E) ^ (r - 1)) • e) (x : D₁) :
    P.cup (synConeOp M₁ 1 x) e = synConeOp M₂ r (P.cup x e) := by
  simp only [synConeOp_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
  congr 1
  rw [P.frob_cup, he, map_smul, smul_smul]
  congr 1
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h_pow : (p : E) ^ r = (p : E) ^ (r - 1) * (p : E) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_add, pow_one]
  rw [pow_one, h_pow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero (r - 1) hp_ne), mul_one]

/-- Cohomological syntomic cup product $H^1_{\mathrm{syn}}(D_{1,n}, 1) \to
H^1_{\mathrm{syn}}(D_{2,n}, r)$ with a degree-$0$ syntomic Eisenstein section
$e \in W^{\varphi_W = p^{r-1}}$ across critical twists $1 \le r \le k - 1$. -/
def syntomicCup [CharZero E] [NeZero p] {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    (P : SyntomicCupPairing M₁ M₂ frobW) (N n : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1)
    (e : W) (he : frobW e = ((p : E) ^ (r - 1)) • e) :
    SyntomicCohomology M₁ N n 1 →ₗ[E] SyntomicCohomology M₂ N n r :=
  Submodule.mapQ (LinearMap.range (synConeDiff M₁ N n 1))
    (LinearMap.range (synConeDiff M₂ N n r))
    (LinearMap.prodMap ((P.cup.flip e).compLeft (DiamondUnits N p n))
      ((P.cup.flip e).compLeft (DiamondUnits N p n)))
    (by
      rintro _ ⟨x, rfl⟩
      have h_mem : ∀ v : DiamondUnits N p n, P.cup (x.1 v) e ∈ M₂.fil (r : ℤ) :=
        fun v ↦ M₂.fil_antitone (by omega) (P.fil_cup e (x.2 v))
      refine ⟨⟨fun v ↦ P.cup (x.1 v) e, h_mem⟩, Prod.ext (funext fun v ↦ ?_) rfl⟩
      exact (P.synConeOp_one_cup_eq hr1 he (x.1 v)).symm)

/-- Kato's admissible $(c, d)$-smoothing predicate: $c, d > 1$ with
$\gcd(c, 6 N p) = \gcd(d, 6 N p) = 1$. -/
def IsAdmissibleSmoothing (N p c d : ℕ) : Prop :=
  1 < c ∧ 1 < d ∧ c.Coprime (6 * N * p) ∧ d.Coprime (6 * N * p)

lemma coprime_tower_of_coprime_six_mul {N p m : ℕ} (n : ℕ) (hm : m.Coprime (6 * N * p)) :
    m.Coprime (N * p ^ n) :=
  (hm.coprime_dvd_right ⟨6 * p, by ring⟩).mul_right
    ((hm.coprime_dvd_right ⟨6 * N, by ring⟩).pow_right n)

/-- Canonical diamond element $\langle m \rangle_n \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$ for
$m$ coprime to $6 N p$. -/
def smoothingUnit {N p m : ℕ} (n : ℕ) (hm : m.Coprime (6 * N * p)) : DiamondUnits N p n :=
  ZMod.unitOfCoprime m (coprime_tower_of_coprime_six_mul n hm)

@[scoped simp]
lemma diamondStepHom_smoothingUnit {N p m : ℕ} (n : ℕ) (hm : m.Coprime (6 * N * p)) :
    diamondStepHom N p n (smoothingUnit (N := N) (p := p) (n + 1) hm) =
      smoothingUnit n hm := by
  apply Units.ext
  simp [smoothingUnit, ZMod.coe_unitOfCoprime]

/-- Nonvanishing of $(c^2 - 1)(d^2 - 1)$ over any characteristic-zero field $E$. -/
theorem smoothingTrivialFactor_ne_zero [CharZero E] {N p c d : ℕ}
    (hcd : IsAdmissibleSmoothing N p c d) :
    ((c : E) ^ 2 - 1) * ((d : E) ^ 2 - 1) ≠ 0 := by
  rcases hcd with ⟨hc1, hd1, _, _⟩
  have hc_ne : (c : E) ^ 2 - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_pow]
    exact_mod_cast ne_of_gt (by nlinarith : 1 < c ^ 2)
  have hd_ne : (d : E) ^ 2 - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_pow]
    exact_mod_cast ne_of_gt (by nlinarith : 1 < d ^ 2)
  exact mul_ne_zero hc_ne hd_ne

/-- Kato's $(c, d)$-smoothing operator
$(c^2 - c^{k+1-r}\langle c \rangle_n)(d^2 - d^{r'}\langle d \rangle_n)$ on $D_{2,n}$. -/
def katoSmoothingTower (N p n k r r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    TowerSpace D₂ N p n →ₗ[E] TowerSpace D₂ N p n :=
  (((c : E) ^ 2) • (LinearMap.id : TowerSpace D₂ N p n →ₗ[E] TowerSpace D₂ N p n) -
      ((c : E) ^ (k + 1 - r)) • diamondTower (E := E) N p n (smoothingUnit n hcd.2.2.1)).comp
    (((d : E) ^ 2) • (LinearMap.id : TowerSpace D₂ N p n →ₗ[E] TowerSpace D₂ N p n) -
      ((d : E) ^ r') • diamondTower (E := E) N p n (smoothingUnit n hcd.2.2.2))

lemma compLeft_katoSmoothingTower {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁]
    [AddCommGroup V₂] [Module E V₂] (g : V₁ →ₗ[E] V₂) (N p n k r r' c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) (η : TowerSpace V₁ N p n) :
    g.compLeft (DiamondUnits N p n) (katoSmoothingTower (E := E) N p n k r r' c d hcd η) =
      katoSmoothingTower (E := E) N p n k r r' c d hcd (g.compLeft (DiamondUnits N p n) η) := by
  funext v
  change g (katoSmoothingTower (E := E) N p n k r r' c d hcd η v) =
    katoSmoothingTower (E := E) N p n k r r' c d hcd (fun u ↦ g (η u)) v
  dsimp only [katoSmoothingTower, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, diamondTower_apply, map_sub, map_smul]

/-- Kato's $(c, d)$-smoothing operator restricted to $\mathrm{Fil}^i D_{2,n}$. -/
def katoSmoothingFil (M : FilteredFrobeniusModule E D₂ p k) (N n r r' c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) (i : ℤ) :
    TowerFil M N n i →ₗ[E] TowerFil M N n i :=
  (((c : E) ^ 2) • (LinearMap.id : TowerFil M N n i →ₗ[E] TowerFil M N n i) -
      ((c : E) ^ (k + 1 - r)) • diamondTowerFil M N n i (smoothingUnit n hcd.2.2.1)).comp
    (((d : E) ^ 2) • (LinearMap.id : TowerFil M N n i →ₗ[E] TowerFil M N n i) -
      ((d : E) ^ r') • diamondTowerFil M N n i (smoothingUnit n hcd.2.2.2))

lemma katoSmoothingFil_val (M : FilteredFrobeniusModule E D₂ p k) (N n r r' c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) (i : ℤ) (η : TowerFil M N n i) :
    (katoSmoothingFil M N n r r' c d hcd i η : TowerSpace D₂ N p n) =
      katoSmoothingTower (E := E) N p n k r r' c d hcd η.1 := by
  funext _
  rfl

/-- Kato's $(c, d)$-smoothing operator acting on $H^1_{\mathrm{syn}}(D_{2,n}, s)$. -/
def katoSmoothingSyntomic (M : FilteredFrobeniusModule E D₂ p k) (N n s r r' c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) :
    SyntomicCohomology M N n s →ₗ[E] SyntomicCohomology M N n s :=
  (((c : E) ^ 2) • (LinearMap.id : SyntomicCohomology M N n s →ₗ[E] SyntomicCohomology M N n s) -
      ((c : E) ^ (k + 1 - r)) • diamondSyntomic M N n s (smoothingUnit n hcd.2.2.1)).comp
    (((d : E) ^ 2) • (LinearMap.id : SyntomicCohomology M N n s →ₗ[E] SyntomicCohomology M N n s) -
      ((d : E) ^ r') • diamondSyntomic M N n s (smoothingUnit n hcd.2.2.2))

lemma traceTower_katoSmoothingTower (N p n k r r' c d : ℕ) [NeZero N] [NeZero p]
    (hcd : IsAdmissibleSmoothing N p c d) (η : TowerSpace D₂ N p (n + 1)) :
    traceTower (E := E) N p n (katoSmoothingTower (E := E) N p (n + 1) k r r' c d hcd η) =
      katoSmoothingTower (E := E) N p n k r r' c d hcd (traceTower (E := E) N p n η) := by
  dsimp only [katoSmoothingTower]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_smul, traceTower_diamondTower, diamondStepHom_smoothingUnit]

lemma coresSyntomic_katoSmoothingSyntomic (M : FilteredFrobeniusModule E D₂ p k)
    (N n s r r' c d : ℕ) [NeZero N] [NeZero p] (hcd : IsAdmissibleSmoothing N p c d)
    (z : SyntomicCohomology M N (n + 1) s) :
    coresSyntomic M N n s (katoSmoothingSyntomic M N (n + 1) s r r' c d hcd z) =
      katoSmoothingSyntomic M N n s r r' c d hcd (coresSyntomic M N n s z) := by
  induction z using Submodule.Quotient.induction_on with
  | H pair =>
    change mkSyntomicClass M N n s
      (traceTower (E := E) N p n
         (katoSmoothingTower (E := E) N p (n + 1) k r r' c d hcd pair.1),
       traceTower (E := E) N p n
         (katoSmoothingTower (E := E) N p (n + 1) k r r' c d hcd pair.2)) = _
    rw [traceTower_katoSmoothingTower, traceTower_katoSmoothingTower]
    rfl

end SyntomicDlogAndSmoothing

/-! ### 3. Kato's Theorems 6.6 and 9.7 on the Beilinson–Kato pro-$p$ tower -/

section KatoExplicitComparison

variable {E D₁ D₂ W : Type*} [Field E] [AddCommGroup D₁] [Module E D₁]
  [AddCommGroup D₂] [Module E D₂] [AddCommGroup W] [Module E W] {p k : ℕ}

/-- A pro-$p$ Siegel–Eisenstein distribution tower on $(X_1(N p^n))_{n \ge 1}$ pairing
norm-compatible weight-$2$ Siegel logarithmic differentials in $M_1$ with critical-twist
symmetric-power Eisenstein sections $e_r \in W^{\varphi_W = p^{r-1}}$ into $M_2$. -/
structure SiegelEisensteinTower (M₁ : FilteredFrobeniusModule E D₁ p 2)
    (M₂ : FilteredFrobeniusModule E D₂ p k) {frobW : W →ₗ[E] W}
    (P : SyntomicCupPairing M₁ M₂ frobW) (N : ℕ) [NeZero N] [NeZero p] where
  /-- Source Hecke $U_p$ operator on weight-$2$ logarithmic differentials. -/
  heckeUpSource : FilteredFrobeniusHom M₁ M₁
  /-- Target Hecke $U_p$ operator on the weight-$k$ symmetric-power module $M_2$. -/
  heckeUp : FilteredFrobeniusHom M₂ M₂
  /-- Unsmoothed Siegel logarithmic differential $\eta_n \in \mathrm{Fil}^1 D_{1,n}$. -/
  siegelLogDiff : ∀ n : ℕ, TowerFil M₁ N n 1
  /-- Wild norm relation $\mathrm{Tr}_{n+1/n}(\eta_{n+1}) = U_{p,1}(\eta_n)$ for $n \ge 1$. -/
  trace_siegelLogDiff : ∀ n : ℕ, 1 ≤ n →
    traceTowerFil M₁ N n 1 (siegelLogDiff (n + 1)) =
      mapTowerFil heckeUpSource N n 1 (siegelLogDiff n)
  /-- Symmetric-power Eisenstein section $e_r \in W$ at critical twist $r$. -/
  eisensteinSym : ℕ → W
  /-- Degree-$0$ syntomic Frobenius law $\varphi_W(e_r) = p^{r-1} e_r$ for $1 \le r \le k - 1$. -/
  frob_eisensteinSym : ∀ r : ℕ, 1 ≤ r → r ≤ k - 1 →
    frobW (eisensteinSym r) = ((p : E) ^ (r - 1)) • eisensteinSym r
  /-- Intertwining of source and target $U_p$ operators under Eisenstein cupping. -/
  heckeUp_cup : ∀ (x : D₁) (r : ℕ),
    heckeUp.toLinearMap (P.cup x (eisensteinSym r)) =
      P.cup (heckeUpSource.toLinearMap x) (eisensteinSym r)

/-- The holomorphic weight-$k$ $(c, d)$-smoothed Eisenstein modular differential
$\omega({}_{c,d} F^{(k)}_{1/(N p^n), 0}) = \mathcal{S}_{c,d}(d\log(g_n) \cup e_r) \in
\mathrm{Fil}^1 D_{2,n}$. -/
def eisensteinHolomorphicDiff {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) (hk : 2 ≤ k) (n r r' c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) :
    TowerFil M₂ N n 1 :=
  katoSmoothingFil M₂ N n r r' c d hcd 1
    ⟨fun v ↦ P.cup ((T.siegelLogDiff n).1 v) (T.eisensteinSym r),
     fun v ↦ M₂.fil_antitone (by omega) (P.fil_cup (T.eisensteinSym r) ((T.siegelLogDiff n).2 v))⟩

/-- The $(c, d)$-smoothed Beilinson–Kato syntomic tower element
${}_{c,d} z_{1, N, p^n}(k, r, r') \in H^1_{\mathrm{syn}}(D_{2,n}, r)$. -/
def beilinsonKatoSyntomicElement [CharZero E] {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) (n : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1)
    (r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    SyntomicCohomology M₂ N n r :=
  katoSmoothingSyntomic M₂ N n r r r' c d hcd
    (syntomicCup P N n hr1 hr2 (T.eisensteinSym r) (T.frob_eisensteinSym r hr1 hr2)
      (dlogSynClass M₁ N n (T.siegelLogDiff n)))

lemma coresSyntomic_beilinsonKato [CharZero E] {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    coresSyntomic M₂ N n r (beilinsonKatoSyntomicElement T (n + 1) hr1 hr2 r' c d hcd) =
      mapSyntomic T.heckeUp N n r (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd) := by
  rw [beilinsonKatoSyntomicElement, beilinsonKatoSyntomicElement,
    coresSyntomic_katoSmoothingSyntomic]
  have h_cup_cores :
      coresSyntomic M₂ N n r
          (syntomicCup P N (n + 1) hr1 hr2 (T.eisensteinSym r) (T.frob_eisensteinSym r hr1 hr2)
            (dlogSynClass M₁ N (n + 1) (T.siegelLogDiff (n + 1)))) =
        syntomicCup P N n hr1 hr2 (T.eisensteinSym r) (T.frob_eisensteinSym r hr1 hr2)
          (coresSyntomic M₁ N n 1 (dlogSynClass M₁ N (n + 1) (T.siegelLogDiff (n + 1)))) := by
    change mkSyntomicClass M₂ N n r _ = mkSyntomicClass M₂ N n r _
    congr 1
    exact Prod.ext
      (funext fun v ↦ (map_sum (P.cup.flip (T.eisensteinSym r)) _ _).symm)
      (funext fun v ↦ (map_sum (P.cup.flip (T.eisensteinSym r)) _ _).symm)
  rw [h_cup_cores, coresSyntomic_dlogSynClass, T.trace_siegelLogDiff n hn]
  have h_hecke_comm : ∀ z : SyntomicCohomology M₂ N n r,
      katoSmoothingSyntomic M₂ N n r r r' c d hcd (mapSyntomic T.heckeUp N n r z) =
        mapSyntomic T.heckeUp N n r (katoSmoothingSyntomic M₂ N n r r r' c d hcd z) := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H pair =>
      change mkSyntomicClass M₂ N n r
        (katoSmoothingTower (E := E) N p n k r r' c d hcd
           (T.heckeUp.toLinearMap.compLeft (DiamondUnits N p n) pair.1),
         katoSmoothingTower (E := E) N p n k r r' c d hcd
           (T.heckeUp.toLinearMap.compLeft (DiamondUnits N p n) pair.2)) =
        mkSyntomicClass M₂ N n r
        (T.heckeUp.toLinearMap.compLeft (DiamondUnits N p n)
           (katoSmoothingTower (E := E) N p n k r r' c d hcd pair.1),
         T.heckeUp.toLinearMap.compLeft (DiamondUnits N p n)
           (katoSmoothingTower (E := E) N p n k r r' c d hcd pair.2))
      rw [compLeft_katoSmoothingTower, compLeft_katoSmoothingTower]
  rw [← h_hecke_comm]
  congr 1
  change mkSyntomicClass M₂ N n r _ = mkSyntomicClass M₂ N n r _
  congr 1
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · change P.cup (M₁.frob.symm (T.heckeUpSource.toLinearMap ((T.siegelLogDiff n).1 v)) -
        (p : E)⁻¹ • T.heckeUpSource.toLinearMap ((T.siegelLogDiff n).1 v)) (T.eisensteinSym r) =
      T.heckeUp.toLinearMap (P.cup (M₁.frob.symm ((T.siegelLogDiff n).1 v) -
        (p : E)⁻¹ • (T.siegelLogDiff n).1 v) (T.eisensteinSym r))
    rw [← T.heckeUpSource.comm_frob_symm, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      map_sub, map_smul, T.heckeUp_cup, T.heckeUp_cup]
  · exact (T.heckeUp_cup ((T.siegelLogDiff n).1 v) r).symm

/-- **Kato Theorems 6.6 and 9.7 (Unconditional Syntomic-to-de Rham Comparison)**:
for every tower level $n$, critical twist $1 \le r \le k - 1$, and admissible $(c, d)$-smoothing,
the syntomic-to-de Rham comparison image of ${}_{c,d} z_{1, N, p^n}(k, r, r')$ in $D_{2,n}$ equals
$(1 - p^{r-1}\varphi^{-1})\,\omega({}_{c,d} F^{(k)}_{1/(N p^n), 0})$. -/
theorem kato_syntomic_deRham_comparison [CharZero E] {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) (hk : 2 ≤ k) (n : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (hinv : IsSyntomicInvertible M₂ r)
    (r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    synDeRhamMap M₂ N n r hinv (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd) =
      towerCrisEulerOp M₂ N n r (eisensteinHolomorphicDiff T hk n r r' c d hcd).1 := by
  have h_smooth_comm : ∀ z : SyntomicCohomology M₂ N n r,
      synDeRhamMap M₂ N n r hinv (katoSmoothingSyntomic M₂ N n r r r' c d hcd z) =
        katoSmoothingTower (E := E) N p n k r r' c d hcd (synDeRhamMap M₂ N n r hinv z) := by
    intro z
    dsimp only [katoSmoothingSyntomic, katoSmoothingTower]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul, synDeRhamMap_diamondSyntomic]
  rw [beilinsonKatoSyntomicElement, h_smooth_comm]
  have h_euler_smooth : ∀ η : TowerSpace D₂ N p n,
      towerCrisEulerOp M₂ N n r (katoSmoothingTower (E := E) N p n k r r' c d hcd η) =
        katoSmoothingTower (E := E) N p n k r r' c d hcd (towerCrisEulerOp M₂ N n r η) :=
    fun η ↦ compLeft_katoSmoothingTower (crisEulerOp M₂ r) N p n k r r' c d hcd η
  rw [eisensteinHolomorphicDiff, katoSmoothingFil_val, h_euler_smooth]
  congr 1
  funext v
  let ω_v : D₂ := P.cup ((T.siegelLogDiff n).1 v) (T.eisensteinSym r)
  change ω_v - synResolvent M₂ r hinv
      (P.cup (M₁.frob.symm ((T.siegelLogDiff n).1 v) - (p : E)⁻¹ • (T.siegelLogDiff n).1 v)
        (T.eisensteinSym r)) =
    crisEulerOp M₂ r ω_v
  have h_he := T.frob_eisensteinSym r hr1 hr2
  have h_cup_fst :
      P.cup (M₁.frob.symm ((T.siegelLogDiff n).1 v) - (p : E)⁻¹ • (T.siegelLogDiff n).1 v)
        (T.eisensteinSym r) =
      synConeOp M₂ r (((p : E) ^ (r - 1)) • M₂.frob.symm ω_v) := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      P.frob_symm_cup_of_eigen h_he, synConeOp_frob_symm_pow M₂ hr1 ω_v]
  rw [h_cup_fst, synResolvent_synConeOp, crisEulerOp_apply]

/-- **Kato Theorems 6.6 and 9.7 for $\exp^*_{p^n, r}$ across the Pro-$p$ Tower**:
for all wild tower levels $n \ge 1$, all critical twists $1 \le r \le k - 1$ ($k \ge 2$), and all
admissible $(c, d)$-smoothings, $\exp^*_{p^n, r}({}_{c,d} z_{1, N, p^n}(k, r, r'))$ equals
$\Pi_{\mathrm{Fil}^1}((1 - p^{r-1}\varphi^{-1})\omega({}_{c,d} F^{(k)}_{1/(N p^n), 0}))$, satisfies
$\mathrm{Tr}_{n+1/n} \circ \exp^*_{p^{n+1}, r} = U_p \circ \exp^*_{p^n, r}$, and is
$(\mathbb{Z}/N p^n \mathbb{Z})^\times$-equivariant. -/
theorem kato_expDual_beilinsonKato_tower [CharZero E] {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (hinv : IsSyntomicInvertible M₂ r)
    (r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    expDual M₂ hk N n r hinv (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd) =
        towerHodgeProj M₂ hk N n
          (towerCrisEulerOp M₂ N n r (eisensteinHolomorphicDiff T hk n r r' c d hcd).1) ∧
      traceTowerFil M₂ N n 1
          (expDual M₂ hk N (n + 1) r hinv
            (beilinsonKatoSyntomicElement T (n + 1) hr1 hr2 r' c d hcd)) =
        mapTowerFil T.heckeUp N n 1
          (expDual M₂ hk N n r hinv
            (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd)) ∧
      ∀ a : DiamondUnits N p n,
        expDual M₂ hk N n r hinv
            (diamondSyntomic M₂ N n r a
              (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd)) =
          diamondTowerFil M₂ N n 1 a
            (expDual M₂ hk N n r hinv
              (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd)) := by
  refine ⟨?_, ?_, fun a ↦ expDual_diamondSyntomic M₂ hk N n r hinv a _⟩
  · rw [expDual, LinearMap.comp_apply,
      kato_syntomic_deRham_comparison T hk n hr1 hr2 hinv r' c d hcd]
  · exact traceTowerFil_expDual_eq_heckeUp M₂ hk N n r hinv T.heckeUp _ _
      (coresSyntomic_beilinsonKato T hn hr1 hr2 r' c d hcd)

/-- Unprojected $\mathrm{Fil}^1$-equality when $\mathrm{Fil}^1 D_2$ is $\varphi^{-1}$-stable. -/
theorem kato_expDual_eq_crisEulerOp_of_fil_inv [CharZero E]
    {M₁ : FilteredFrobeniusModule E D₁ p 2} {M₂ : FilteredFrobeniusModule E D₂ p k}
    {frobW : W →ₗ[E] W} {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) (hk : 2 ≤ k) (n : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (hinv : IsSyntomicInvertible M₂ r)
    (r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d)
    (h_stab : ∀ x : D₂, x ∈ M₂.fil 1 → M₂.frob.symm x ∈ M₂.fil 1) :
    (expDual M₂ hk N n r hinv (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd) :
        TowerSpace D₂ N p n) =
      towerCrisEulerOp M₂ N n r (eisensteinHolomorphicDiff T hk n r r' c d hcd).1 := by
  rw [expDual, LinearMap.comp_apply,
    kato_syntomic_deRham_comparison T hk n hr1 hr2 hinv r' c d hcd]
  funext v
  rw [towerHodgeProj_val_apply, towerCrisEulerOp_apply]
  apply M₂.hodgeProj_eq_self
  have hω : (eisensteinHolomorphicDiff T hk n r r' c d hcd).1 v ∈ M₂.fil 1 :=
    (eisensteinHolomorphicDiff T hk n r r' c d hcd).2 v
  exact (M₂.fil 1).sub_mem hω ((M₂.fil 1).smul_mem _ (h_stab _ hω))

end KatoExplicitComparison

/-! ### 4. Concrete zero-axiom ordinary ($p=5$) and supersingular ($p=3$) towers -/

section ConcreteTowers

/-- Principal-cusp indicator $\delta^{(n)}_1 \in \mathrm{Fil}^1 D_n$ supported at
$1 \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$. -/
def principalCuspIndicator {E D : Type*} [Field E] [AddCommGroup D] [Module E D]
    {p k : ℕ} (M : FilteredFrobeniusModule E D p k) (N n : ℕ)
    (v₀ : D) (hv₀ : v₀ ∈ M.fil 1) :
    TowerFil M N n 1 :=
  ⟨fun u ↦ if u = 1 then v₀ else 0, fun u ↦ by
    by_cases hu : u = 1
    · subst hu
      simpa using hv₀
    · simp [hu]⟩

lemma traceTowerFil_principalCuspIndicator {E D : Type*} [Field E]
    [AddCommGroup D] [Module E D] {p k : ℕ} (M : FilteredFrobeniusModule E D p k)
    (N n : ℕ) [NeZero N] [NeZero p] (v₀ : D) (hv₀ : v₀ ∈ M.fil 1) :
    traceTowerFil M N n 1 (principalCuspIndicator M N (n + 1) v₀ hv₀) =
      principalCuspIndicator M N n v₀ hv₀ := by
  ext v
  change (∑ u ∈ diamondStepFiber N p n v, (if u = 1 then v₀ else 0)) =
    if v = 1 then v₀ else 0
  by_cases hv : v = 1
  · subst hv
    have h_mem : (1 : DiamondUnits N p (n + 1)) ∈ diamondStepFiber N p n 1 := by
      rw [mem_diamondStepFiber_iff, map_one]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro u _ hu_ne
      simp [hu_ne]
    · intro h_not_mem
      exact absurd h_mem h_not_mem
  · simp only [hv, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro u hu
    rw [mem_diamondStepFiber_iff] at hu
    have hu_ne : u ≠ 1 := fun hu1 ↦ hv (by rw [← hu, hu1, map_one])
    simp [hu_ne]

lemma katoSmoothingTower_indicator_one {E D : Type*} [Field E] [AddCommGroup D] [Module E D]
    {N p n k r r' c d : ℕ} (hcd : IsAdmissibleSmoothing N p c d) (v₀ : D)
    (hc_ne : smoothingUnit n hcd.2.2.1 ≠ 1)
    (hd_ne : smoothingUnit n hcd.2.2.2 ≠ 1)
    (hcd_ne : smoothingUnit n hcd.2.2.1 * smoothingUnit n hcd.2.2.2 ≠ 1) :
    katoSmoothingTower (E := E) N p n k r r' c d hcd (fun u ↦ if u = 1 then v₀ else 0) 1 =
      ((c : E) ^ 2 * (d : E) ^ 2) • v₀ := by
  have hci : (smoothingUnit n hcd.2.2.1)⁻¹ * 1 ≠ 1 := by
    rw [mul_one, inv_ne_one]
    exact hc_ne
  have hdi : (smoothingUnit n hcd.2.2.2)⁻¹ * 1 ≠ 1 := by
    rw [mul_one, inv_ne_one]
    exact hd_ne
  have hcdi : (smoothingUnit n hcd.2.2.2)⁻¹ * ((smoothingUnit n hcd.2.2.1)⁻¹ * 1) ≠ 1 := by
    rw [mul_one, ← mul_inv_rev, inv_ne_one]
    exact hcd_ne
  dsimp only [katoSmoothingTower, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, diamondTower_apply, ↓reduceIte,
    hci, hdi, hcdi, smul_zero, sub_zero, smul_smul]

/-- Trivial weight-$2$ symmetric-power ($k - 2 = 0$) pairing $D \times \mathbb{Q} \to D$. -/
noncomputable def weight2TrivialPairing :
    SyntomicCupPairing ordinaryWeight2Mod5 ordinaryWeight2Mod5 (LinearMap.id : ℚ →ₗ[ℚ] ℚ) where
  cup := (LinearMap.lsmul ℚ (Fin 2 → ℚ)).flip
  frob_cup _ _ := by simp
  fil_cup {_} s hv := (ordinaryWeight2Mod5.fil 1).smul_mem s hv

/-- Concrete Siegel–Eisenstein pro-$5$ tower at tame level $N = 11$ on `ordinaryWeight2Mod5`. -/
noncomputable def ordinarySiegelTowerMod5 :
    SiegelEisensteinTower ordinaryWeight2Mod5 ordinaryWeight2Mod5 weight2TrivialPairing 11 where
  heckeUpSource := FilteredFrobeniusHom.id ordinaryWeight2Mod5
  heckeUp := FilteredFrobeniusHom.id ordinaryWeight2Mod5
  siegelLogDiff n :=
    principalCuspIndicator ordinaryWeight2Mod5 11 n ![1, 0]
      ((mem_ordinaryWeight2Mod5_fil_one ![1, 0]).mpr rfl)
  trace_siegelLogDiff n _ :=
    traceTowerFil_principalCuspIndicator ordinaryWeight2Mod5 11 n ![1, 0] _
  eisensteinSym _ := 1
  frob_eisensteinSym r hr1 hr2 := by
    have hr_eq : r = 1 := by omega
    subst hr_eq
    simp
  heckeUp_cup _ _ := rfl

/-- Admissible $(c, d) = (7, 13)$ smoothing for $N = 11, p = 5$. -/
lemma isAdmissibleSmoothing_mod5_7_13 : IsAdmissibleSmoothing 11 5 7 13 :=
  ⟨by norm_num, by norm_num, by decide, by decide⟩

/-- Nonvanishing of $\exp^*_{5^n, 1}({}_{7,13} z_{1, 11, 5^n})$ at both $n = 1$ and $n = 2$. -/
theorem ordinarySiegelTowerMod5_expDual_ne_zero :
    let hinv := ordinaryWeight2Mod5_matrix_and_invertible.2.2.2
    expDual ordinaryWeight2Mod5 (by norm_num) 11 1 1 hinv
        (beilinsonKatoSyntomicElement ordinarySiegelTowerMod5 1
          (le_refl 1) (le_refl 1) 1 7 13 isAdmissibleSmoothing_mod5_7_13) ≠ 0 ∧
      expDual ordinaryWeight2Mod5 (by norm_num) 11 2 1 hinv
        (beilinsonKatoSyntomicElement ordinarySiegelTowerMod5 2
          (le_refl 1) (le_refl 1) 1 7 13 isAdmissibleSmoothing_mod5_7_13) ≠ 0 := by
  intro hinv
  have hk2 : 2 ≤ 2 := le_refl 2
  have h_n1 : expDual ordinaryWeight2Mod5 hk2 11 1 1 hinv
      (beilinsonKatoSyntomicElement ordinarySiegelTowerMod5 1
        (le_refl 1) (le_refl 1) 1 7 13 isAdmissibleSmoothing_mod5_7_13) ≠ 0 := by
    intro h_zero
    have h_eval := congrArg (fun η : TowerFil ordinaryWeight2Mod5 11 1 1 ↦ η.1 1 0) h_zero
    rw [expDual, LinearMap.comp_apply,
      kato_syntomic_deRham_comparison ordinarySiegelTowerMod5 hk2 1 (le_refl 1) (le_refl 1)
        hinv 1 7 13 isAdmissibleSmoothing_mod5_7_13] at h_eval
    have h_cup_eq :
        (fun v : DiamondUnits 11 5 1 ↦
          weight2TrivialPairing.cup ((ordinarySiegelTowerMod5.siegelLogDiff 1).1 v)
            (ordinarySiegelTowerMod5.eisensteinSym 1)) =
        (fun u : DiamondUnits 11 5 1 ↦ if u = 1 then ![(1 : ℚ), 0] else 0) := by
      funext u
      exact one_smul ℚ (if u = 1 then ![(1 : ℚ), 0] else 0)
    change ordinaryWeight2Mod5.hodgeProj
      (crisEulerOp ordinaryWeight2Mod5 1
        (katoSmoothingTower (E := ℚ) 11 5 1 2 1 1 7 13 isAdmissibleSmoothing_mod5_7_13
          (fun v ↦ weight2TrivialPairing.cup ((ordinarySiegelTowerMod5.siegelLogDiff 1).1 v)
            (ordinarySiegelTowerMod5.eisensteinSym 1)) 1)) 0 = 0 at h_eval
    rw [h_cup_eq] at h_eval
    have hc_ne : smoothingUnit (N := 11) (p := 5) 1 isAdmissibleSmoothing_mod5_7_13.2.2.1 ≠ 1 :=
      fun h ↦ by
        have hv := congrArg (fun u : DiamondUnits 11 5 1 ↦ (u : ZMod 55)) h
        revert hv
        decide
    have hd_ne : smoothingUnit (N := 11) (p := 5) 1 isAdmissibleSmoothing_mod5_7_13.2.2.2 ≠ 1 :=
      fun h ↦ by
        have hv := congrArg (fun u : DiamondUnits 11 5 1 ↦ (u : ZMod 55)) h
        revert hv
        decide
    have hcd_ne : smoothingUnit (N := 11) (p := 5) 1 isAdmissibleSmoothing_mod5_7_13.2.2.1 *
        smoothingUnit (N := 11) (p := 5) 1 isAdmissibleSmoothing_mod5_7_13.2.2.2 ≠ 1 :=
      fun h ↦ by
        have hv := congrArg (fun u : DiamondUnits 11 5 1 ↦ (u : ZMod 55)) h
        revert hv
        decide
    rw [katoSmoothingTower_indicator_one isAdmissibleSmoothing_mod5_7_13 ![1, 0]
      hc_ne hd_ne hcd_ne, map_smul, map_smul, Pi.smul_apply,
      ordinaryWeight2Mod5_hodgeProj_zero, crisEulerOp_apply] at h_eval
    simp only [Nat.sub_self, pow_zero, one_smul, Pi.sub_apply,
      ordinaryWeight2Mod5_frob_symm_zero] at h_eval
    norm_num at h_eval
  refine ⟨h_n1, fun h_n2 ↦ h_n1 ?_⟩
  have h_tr := (kato_expDual_beilinsonKato_tower ordinarySiegelTowerMod5 hk2
    (le_refl 1) (le_refl 1) (le_refl 1) hinv 1 7 13 isAdmissibleSmoothing_mod5_7_13).2.1
  rw [h_n2, map_zero] at h_tr
  exact h_tr.symm

/-- Multi-channel weight-$2$ Siegel source module on `Fin 3 → Fin 2 → ℚ` at $p = 3$ carrying
twisted Frobenius $\varphi_1(f)_j = 3^{-j} \varphi_{\mathrm{ss}}(f_j)$. -/
noncomputable def supersingularSourceMod3 :
    FilteredFrobeniusModule ℚ (Fin 3 → Fin 2 → ℚ) 3 2 where
  frob :=
    { toFun := fun f j ↦ ((3 : ℚ) ^ j.val)⁻¹ • supersingularWeight4Mod3.frob (f j)
      map_add' := fun f g ↦ funext fun j ↦ by simp [smul_add]
      map_smul' := fun c f ↦ funext fun j ↦ by simp [smul_comm c]
      invFun := fun g j ↦ ((3 : ℚ) ^ j.val) • supersingularWeight4Mod3.frob.symm (g j)
      left_inv := fun f ↦ funext fun j ↦ by simp [smul_smul]
      right_inv := fun g ↦ funext fun j ↦ by simp [smul_smul] }
  fil := twoStepFil
    (Submodule.pi Set.univ fun _ : Fin 3 ↦
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1)) 2
  fil_antitone := twoStepFil_antitone _ 2
  hodgeProj := (supersingularWeight4Mod3.hodgeProj).compLeft (Fin 3)
  hodgeProj_mem_fil f := by
    rw [mem_twoStepFil_iff _ 2 (by omega) (le_refl _)]
    intro j _
    exact supersingularWeight4Mod3_hodgeProj_one (f j)
  hodgeProj_eq_self {f} hf := by
    have hf' : ∀ j : Fin 3, f j 1 = 0 := fun j ↦ hf j (Set.mem_univ j)
    ext j i
    fin_cases i
    · rfl
    · exact (hf' j).symm

/-- Diagonal Frobenius $\varphi_2(w)_j = 3^j w_j$ on the symmetric-square Eisenstein space
`Fin 3 → ℚ` at $p = 3$. -/
def sym2FrobMod3 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun w j := ((3 : ℚ) ^ j.val) * w j
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    dsimp
    ring

/-- Symmetric-square syntomic cup pairing `Fin 3 → Fin 2 → ℚ` $\times$ `Fin 3 → ℚ` $\to$
`Fin 2 → ℚ` landing in `supersingularWeight4Mod3`. -/
noncomputable def supersingularSym2PairingMod3 :
    SyntomicCupPairing supersingularSourceMod3 supersingularWeight4Mod3 sym2FrobMod3 where
  cup :=
    { toFun := fun f ↦
        { toFun := fun w ↦ ∑ j : Fin 3, w j • f j
          map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by simp [mul_smul, Finset.smul_sum] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun w ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ LinearMap.ext fun w ↦ by
        simp [smul_smul, mul_comm c, Finset.smul_sum] }
  frob_cup f w := by
    change supersingularWeight4Mod3.frob (∑ j : Fin 3, w j • f j) =
      ∑ j : Fin 3, (((3 : ℚ) ^ j.val) * w j) •
        (((3 : ℚ) ^ j.val)⁻¹ • supersingularWeight4Mod3.frob (f j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h3 : (3 : ℚ) ^ j.val ≠ 0 := pow_ne_zero j.val (by norm_num)
    rw [map_smul, smul_smul, mul_comm ((3 : ℚ) ^ j.val) (w j), mul_assoc,
      mul_inv_cancel₀ h3, mul_one]
  fil_cup {f} w hf := by
    have hf' : ∀ j : Fin 3, f j 1 = 0 := fun j ↦ hf j (Set.mem_univ j)
    change (∑ j : Fin 3, w j • f j) ∈ supersingularWeight4Mod3.fil 3
    refine (supersingularWeight4Mod3.fil 3).sum_mem fun j _ ↦
      (supersingularWeight4Mod3.fil 3).smul_mem (w j) ?_
    exact (mem_supersingularWeight4Mod3_fil_three (f j)).mpr (hf' j)

/-- Concrete supersingular weight-$4$ Siegel–Eisenstein pro-$3$ tower at $p = 3, a_3 = 0,
N = 2$. -/
noncomputable def supersingularSiegelTowerMod3 :
    SiegelEisensteinTower supersingularSourceMod3 supersingularWeight4Mod3
      supersingularSym2PairingMod3 2 where
  heckeUpSource := FilteredFrobeniusHom.id supersingularSourceMod3
  heckeUp := FilteredFrobeniusHom.id supersingularWeight4Mod3
  siegelLogDiff n :=
    principalCuspIndicator supersingularSourceMod3 2 n (fun _ ↦ ![1, 0]) (by
      intro _ _
      rfl)
  trace_siegelLogDiff n _ :=
    traceTowerFil_principalCuspIndicator supersingularSourceMod3 2 n (fun _ ↦ ![1, 0]) _
  eisensteinSym r j := if j.val = r - 1 then 1 else 0
  frob_eisensteinSym r _ _ := by
    funext j
    change ((3 : ℚ) ^ j.val) * (if j.val = r - 1 then 1 else 0) =
      ((3 : ℚ) ^ (r - 1)) * (if j.val = r - 1 then 1 else 0)
    by_cases hj : j.val = r - 1
    · simp [hj]
    · simp [hj]
  heckeUp_cup _ _ := rfl

/-- Admissible $(c, d) = (5, 7)$ smoothing for $N = 2, p = 3$. -/
lemma isAdmissibleSmoothing_mod3_5_7 : IsAdmissibleSmoothing 2 3 5 7 :=
  ⟨by norm_num, by norm_num, by decide, by decide⟩

/-- Nonvanishing of $\exp^*_{3^2, r}({}_{5,7} z_{1, 2, 3^2}(4, r, 1))$ on
`supersingularSiegelTowerMod3` at wild level $n = 2$ across ALL THREE critical twists
$r = 1, 2, 3$. -/
theorem supersingularSiegelTowerMod3_expDual_ne_zero {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 3) :
    expDual supersingularWeight4Mod3 (by norm_num) 2 2 r
      (isSyntomicInvertible_supersingularWeight4Mod3 hr1 hr2)
      (beilinsonKatoSyntomicElement supersingularSiegelTowerMod3 2
        hr1 hr2 1 5 7 isAdmissibleSmoothing_mod3_5_7) ≠ 0 := by
  intro h_zero
  have hk4 : 2 ≤ 4 := by norm_num
  have hinv := isSyntomicInvertible_supersingularWeight4Mod3 hr1 hr2
  have h_eval := congrArg (fun η : TowerFil supersingularWeight4Mod3 2 2 1 ↦ η.1 1 0) h_zero
  rw [expDual, LinearMap.comp_apply,
    kato_syntomic_deRham_comparison supersingularSiegelTowerMod3 hk4 2 hr1 hr2
      hinv 1 5 7 isAdmissibleSmoothing_mod3_5_7] at h_eval
  have h_cup_ind :
      (fun v : DiamondUnits 2 3 2 ↦
        supersingularSym2PairingMod3.cup ((supersingularSiegelTowerMod3.siegelLogDiff 2).1 v)
          (supersingularSiegelTowerMod3.eisensteinSym r)) =
      (fun u : DiamondUnits 2 3 2 ↦ if u = 1 then ![(1 : ℚ), 0] else 0) := by
    funext u
    dsimp [supersingularSiegelTowerMod3, principalCuspIndicator, supersingularSym2PairingMod3]
    by_cases hu : u = 1
    · subst hu
      simp only [↓reduceIte]
      have hr_lt : r - 1 < 3 := by omega
      rw [Finset.sum_eq_single ⟨r - 1, hr_lt⟩]
      · simp
      · intro j _ hj_ne
        have hj_val : j.val ≠ r - 1 := fun h ↦ hj_ne (Fin.ext h)
        simp [hj_val]
      · intro h_abs
        exact absurd (Finset.mem_univ _) h_abs
    · simp [hu]
  change supersingularWeight4Mod3.hodgeProj
    (crisEulerOp supersingularWeight4Mod3 r
      (katoSmoothingTower (E := ℚ) 2 3 2 4 r 1 5 7 isAdmissibleSmoothing_mod3_5_7
        (fun v ↦ supersingularSym2PairingMod3.cup
          ((supersingularSiegelTowerMod3.siegelLogDiff 2).1 v)
          (supersingularSiegelTowerMod3.eisensteinSym r)) 1)) 0 = 0 at h_eval
  rw [h_cup_ind] at h_eval
  have hc_ne : smoothingUnit (N := 2) (p := 3) 2 isAdmissibleSmoothing_mod3_5_7.2.2.1 ≠ 1 :=
    fun h ↦ by
      have hv := congrArg (fun u : DiamondUnits 2 3 2 ↦ (u : ZMod 18)) h
      revert hv
      decide
  have hd_ne : smoothingUnit (N := 2) (p := 3) 2 isAdmissibleSmoothing_mod3_5_7.2.2.2 ≠ 1 :=
    fun h ↦ by
      have hv := congrArg (fun u : DiamondUnits 2 3 2 ↦ (u : ZMod 18)) h
      revert hv
      decide
  have hcd_ne : smoothingUnit (N := 2) (p := 3) 2 isAdmissibleSmoothing_mod3_5_7.2.2.1 *
      smoothingUnit (N := 2) (p := 3) 2 isAdmissibleSmoothing_mod3_5_7.2.2.2 ≠ 1 :=
    fun h ↦ by
      have hv := congrArg (fun u : DiamondUnits 2 3 2 ↦ (u : ZMod 18)) h
      revert hv
      decide
  rw [katoSmoothingTower_indicator_one isAdmissibleSmoothing_mod3_5_7 ![1, 0]
    hc_ne hd_ne hcd_ne, map_smul, map_smul, Pi.smul_apply,
    supersingularWeight4Mod3_hodgeProj_zero, crisEulerOp_apply, Pi.sub_apply,
    Pi.smul_apply, supersingularWeight4Mod3_frob_symm_zero] at h_eval
  norm_num at h_eval

end ConcreteTowers

/-! ### 5. Sharpness counterexamples on syntomic towers -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample #1 (Tower Non-Injectivity at $\alpha_p = p^r$)**:
on the rank-$1$ holomorphic module with crystalline Frobenius eigenvalue $\alpha_p = p^r$,
the first-component syntomic mapping-cone operator `towerSynConeOp` has a nontrivial kernel in
$\mathrm{Fil}^r D_n$ for every $n \ge 1$ (`¬ Function.Injective`), contrasting with
`towerSynConeOp_fil_injective`. -/
theorem exceptional_syntomicConeDiff_not_injective_fst (N p n k r : ℕ)
    [NeZero p] (hk : 2 ≤ k) (hr2 : r ≤ k - 1) :
    let hp_pow : ((p : ℚ) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (NeZero.ne p))
    let M := holomorphicRank1Module ℚ p k ((p : ℚ) ^ r) hp_pow
    ¬ Function.Injective (fun x : TowerFil M N n (r : ℤ) ↦ towerSynConeOp M N n r x.1) := by
  intro hp_pow M h_inj
  have hr_le : (r : ℤ) ≤ (k : ℤ) - 1 := by omega
  let x₁ : TowerFil M N n (r : ℤ) :=
    ⟨fun _ ↦ 1, fun _ ↦ mem_holomorphicRank1Module_fil_of_le ℚ p k ((p : ℚ) ^ r) hp_pow hr_le 1⟩
  have hx_eq :
      towerSynConeOp M N n r x₁.1 =
        towerSynConeOp M N n r (0 : TowerFil M N n (r : ℤ)).1 := by
    funext u
    rw [towerSynConeOp_apply, towerSynConeOp_apply, Submodule.coe_zero, Pi.zero_apply, map_zero]
    change synConeOp (holomorphicRank1Module ℚ p k ((p : ℚ) ^ r) hp_pow) r 1 = 0
    rw [synConeOp_apply, holomorphicRank1Module_frob_apply, mul_one, smul_eq_mul,
      inv_mul_cancel₀ hp_pow, sub_self]
  have hx_zero := congrArg (fun z : TowerFil M N n (r : ℤ) ↦ z.1 1) (h_inj hx_eq)
  exact one_ne_zero hx_zero

/-- **Sharpness Counterexample #2 (Violation of $U_p$ Norm Compatibility)**:
for the unscaled constant logarithmic section $\tilde{\eta}_n(u) = (1, 0)$ at $p = 5, N = 1$
with $U_5 = \mathrm{id}$, corestriction from $n = 2$ to $n = 1$ multiplies by $5 \ne 1$, so
$\mathrm{Tr}_{2/1}(\exp^*_{5^2, 1}(\tilde{z}_2)) \ne U_5(\exp^*_{5^1, 1}(\tilde{z}_1))$. -/
theorem unscaled_tower_violates_heckeUp_trace_compat :
    let hinv := ordinaryWeight2Mod5_matrix_and_invertible.2.2.2
    let η₁ : TowerFil ordinaryWeight2Mod5 1 1 1 :=
      ⟨fun _ ↦ ![1, 0], fun _ ↦ (mem_ordinaryWeight2Mod5_fil_one ![1, 0]).mpr rfl⟩
    let η₂ : TowerFil ordinaryWeight2Mod5 1 2 1 :=
      ⟨pullbackTower (E := ℚ) 1 5 1 η₁.1, fun u ↦ η₁.2 (diamondStepHom 1 5 1 u)⟩
    traceTowerFil ordinaryWeight2Mod5 1 1 1
        (expDual ordinaryWeight2Mod5 (by norm_num) 1 2 1 hinv
          (dlogSynClass ordinaryWeight2Mod5 1 2 η₂)) ≠
      mapTowerFil (FilteredFrobeniusHom.id ordinaryWeight2Mod5) 1 1 1
        (expDual ordinaryWeight2Mod5 (by norm_num) 1 1 1 hinv
          (dlogSynClass ordinaryWeight2Mod5 1 1 η₁)) := by
  intro hinv η₁ η₂ h_eq
  have h_res : dlogSynClass ordinaryWeight2Mod5 1 2 η₂ =
      resSyntomic ordinaryWeight2Mod5 1 1 1 (dlogSynClass ordinaryWeight2Mod5 1 1 η₁) := rfl
  rw [h_res, traceTowerFil_expDual,
    coresSyntomic_resSyntomic ordinaryWeight2Mod5 1 1 1 (le_refl 1), map_smul] at h_eq
  have h_coord := congrArg (fun f : TowerFil ordinaryWeight2Mod5 1 1 1 ↦ f.1 1 0) h_eq
  change (5 : ℚ) * (expDual ordinaryWeight2Mod5 (by norm_num) 1 1 1 hinv
      (dlogSynClass ordinaryWeight2Mod5 1 1 η₁)).1 1 0 =
    (expDual ordinaryWeight2Mod5 (by norm_num) 1 1 1 hinv
      (dlogSynClass ordinaryWeight2Mod5 1 1 η₁)).1 1 0 at h_coord
  have h_val : (expDual ordinaryWeight2Mod5 (by norm_num) 1 1 1 hinv
      (dlogSynClass ordinaryWeight2Mod5 1 1 η₁)).1 1 0 = 4 / 5 := by
    change ordinaryWeight2Mod5.hodgeProj
      (![1, 0] - synResolvent ordinaryWeight2Mod5 1 hinv
        (ordinaryWeight2Mod5.frob.symm ![1, 0] - ((5 : ℕ) : ℚ)⁻¹ • ![(1 : ℚ), 0])) 0 = 4 / 5
    have h_frob := synConeOp_frob_symm_pow ordinaryWeight2Mod5 (le_refl 1) ![(1 : ℚ), 0]
    simp only [Nat.sub_self, pow_zero, one_smul] at h_frob
    rw [← h_frob, synResolvent_synConeOp, ordinaryWeight2Mod5_hodgeProj_zero,
      Pi.sub_apply, ordinaryWeight2Mod5_frob_symm_zero]
    norm_num
  rw [h_val] at h_coord
  norm_num at h_coord

/-- Normalized wild-fiber $U_p$-trace recovery for formal $q$-expansion Siegel–Eisenstein
cup-product moments across pro-$p$ modular tower steps $N p^{n+1} \to N p^n$. -/
theorem normalized_heckeUp_sum_cupProductMoment {F : Type*} [Field F] [CharZero F]
    {N p n : ℕ} (S : NumberTheory.SiegelLogResidue.SmoothingPair N p n)
    (I : NumberTheory.SiegelLogDifferential.CriticalMomentIndex) {ζ : Fˣ}
    (hζ : IsPrimitiveRoot (↑ζ : F)
      (NumberTheory.SiegelLogResidue.towerModulus N p (n + 1)))
    (b : ℤ) (G : PowerSeries F) :
    ((p : F) ^ I.twist)⁻¹ •
        (∑ j ∈ Finset.range p,
          NumberTheory.SiegelLogDifferential.heckeUp p
            (NumberTheory.SiegelLogDifferential.cupProductMoment S.liftSucc I ζ
              (b + (j : ℤ) * (NumberTheory.SiegelLogResidue.towerModulus N p n : ℤ))
              (NumberTheory.SiegelLogDifferential.frobeniusVp p G))) =
      NumberTheory.SiegelLogDifferential.cupProductMoment S I (ζ ^ (p : ℤ)) b G := by
  have hp_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr S.prime_p.ne_zero
  have hpow_ne : (p : F) ^ I.twist ≠ 0 := pow_ne_zero I.twist hp_ne
  rw [NumberTheory.SiegelLogDifferential.heckeUp_sum_cupProductMoment S I hζ b G,
    smul_smul, inv_mul_cancel₀ hpow_ne, one_smul]

end SharpnessCounterexamples

end NumberTheory.SyntomicModularDifferential
