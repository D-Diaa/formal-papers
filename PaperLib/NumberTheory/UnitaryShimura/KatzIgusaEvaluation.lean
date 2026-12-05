module

public import
  PaperLib.NumberTheory.UnitaryShimura.OrdinaryIgusaTrivialization.BarsottiSlopeSplitting
public import
  PaperLib.NumberTheory.UnitaryShimura.OrdinaryIgusaTrivialization.PelPolarizationDuality
public import
  PaperLib.NumberTheory.UnitaryShimura.OrdinaryIgusaTrivialization.IgusaLevelTower
public import
  PaperLib.NumberTheory.UnitaryShimura.OrdinaryIgusaTrivialization.PelHodgeLine
public import
  PaperLib.NumberTheory.UnitaryShimura.OrdinaryIgusaTrivialization.HasseLocusUnit

import Mathlib.Tactic.Ring

/-!
# Ordinary PEL Igusa Trivialization and Katz Modular Evaluation

Headline synthesis of ordinary PEL Dieudonné–slope theory, Kottwitz signature `(a, b) ↔ (b, a)`
isotropic duality, simply transitive `GL_a(R) × GL_b(R)` Igusa frame torsors and prime-power
congruence towers, Katz modular rule evaluation and graded algebra trivialization, and canonical
mod-`p^n` Hasse power lifts (H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, 2004,
Chapters 6–8, N. M. Katz, *p-Adic Properties of Modular Schemes and Modular Forms*, LNM 350, 1973,
and K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, 2013, Chapters 5–7).

## Main declarations

* `ordinaryConnEtaleEquiv`, `ordinaryEtaleConnEquiv`, `ordinaryFourfoldPelDecompEquiv`,
  `ordinaryKottwitzRankBalance`, `henselFourfoldProjector_recovery`, `stdPelOrdinarySplitting`,
  `dualEtaleIgusaFrame`, `existsUnique_pelLevi_stabilizer_frob`.
* `cotangentPairOfIgusaFrame`, `igusaFrameOfCotangentPair`, `igusaFrameCotangentEquiv`,
  `dualCotangentPairOfLieFrame`, `evalKatzAtIgusaFrame`, `katzRuleOfIgusaFrame`, `igusaKatzEquiv`,
  `mapKatzModularRule`, `oneAlgebraRule`, `mulAlgebraRule`, `powAlgebraRule`,
  `baseChangeIgusaRule`, `igusaPosHodgeDetGenerator`.
* `hassePosKatzRule`, `hasseSplitKatzRule`, `canonicalHasseLiftKatzRule`,
  `canonicalHasseLiftKatzRule_congruent_unique`, `canonicalHasseLiftKatzRule_zmod_pow_eq_one`,
  `sig21IntegralSynthesis`, `sig21ZMod25Synthesis`, `sig21ZMod9Synthesis`,
  `supersingularObstructionModPAndPSq`, `mod25FermatWeightObstructionVsCanonicalLift`.
-/

@[expose] public section

open scoped Matrix TensorProduct
open UnitaryShimura.OrdinaryIgusaTrivialization.BarsottiSlopeSplitting hiding matrixUnitLinearEquiv
open UnitaryShimura.OrdinaryIgusaTrivialization.PelPolarizationDuality
open UnitaryShimura.OrdinaryIgusaTrivialization.IgusaLevelTower
open UnitaryShimura.OrdinaryIgusaTrivialization.PelHodgeLine
open UnitaryShimura.OrdinaryIgusaTrivialization.HasseLocusUnit

namespace UnitaryShimura.OrdinaryIgusaTrivialization

/-! ### 1. Ordinary PEL Dieudonné–Slope and Kottwitz `(a, b) ↔ (b, a)` Duality Synthesis -/

section OrdinaryPelSlopeDuality

variable {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]
variable {p n a b : ℕ} {F V ePlus : D →ₗ[R] D} {B : LinearMap.BilinForm R D}

/-- Total isotropy of `S.etaleSubmodule` under a Dieudonné-compatible alternating polarization `B`,
via `S.etaleFPowEquiv n` and `hPol.pow n` (`\label{thm:oit-ordinary-slope-isotropy}`). -/
theorem ordinaryEtale_isTotallyIsotropicOn (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) :
    IsTotallyIsotropicOn B S.etaleSubmodule := by
  refine etale_isTotallyIsotropicOn_of_frobEquiv (hPol.pow n) (S.etaleFPowEquiv n)
    (fun x ↦ (S.val_etaleFPowEquiv_apply n x).symm) (ϖ := (p : R) ^ n) (fun y ↦ ?_) (n := 1) ?_
  · rw [S.pow_V_eq_zero_of_mem_etaleSubmodule y.2, S.p_pow_eq_zero, zero_smul]
  · rw [pow_one]
    exact S.p_pow_eq_zero

/-- Surjectivity of `V` and `S.connectedVPowEquiv n` on `S.connectedSubmodule`
(`\label{thm:oit-ordinary-slope-isotropy}`). -/
theorem ordinaryConnected_surjective_V_and_pow (S : OrdinarySlopeSplitting R D p n F V) :
    (∀ x ∈ S.connectedSubmodule, ∃ x₀ ∈ S.connectedSubmodule, V x₀ = x) ∧
      Function.Surjective (S.connectedVPowEquiv n) := by
  refine ⟨fun x hx ↦ ⟨S.connectedVInv x, S.mapsTo_connectedVInv_connected x hx, ?_⟩,
    (S.connectedVPowEquiv n).surjective⟩
  have hx0 : S.etaleProj x = 0 := (S.mem_connectedSubmodule_iff x).mp hx
  have hv := LinearMap.congr_fun S.V_comp_connectedVInv x
  rwa [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hx0, sub_zero] at hv

/-- Total isotropy of `S.connectedSubmodule` under a Dieudonné-compatible alternating polarization
`B` (`\label{thm:oit-ordinary-slope-isotropy}`). -/
theorem ordinaryConnected_isTotallyIsotropicOn (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) :
    IsTotallyIsotropicOn B S.connectedSubmodule :=
  connected_isTotallyIsotropicOn hPol (ordinaryConnected_surjective_V_and_pow S).1
    (fun _ hy ↦ S.pow_F_eq_zero_of_mem_connectedSubmodule hy)

/-- Cross-slope bilinear expansion of `B x y` across `(S.etaleProj, S.connectedProj)`
(`\label{thm:oit-ordinary-slope-isotropy}`). -/
theorem ordinaryPolarization_cross_decomp (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) (x y : D) :
    B x y = B (S.etaleProj x) (S.connectedProj y) + B (S.connectedProj x) (S.etaleProj y) := by
  have hx : S.etaleProj x + S.connectedProj x = x :=
    LinearMap.congr_fun S.etaleProj_add_connectedProj x
  have hy : S.etaleProj y + S.connectedProj y = y :=
    LinearMap.congr_fun S.etaleProj_add_connectedProj y
  have hx_co : S.connectedProj x ∈ S.connectedSubmodule :=
    LinearMap.congr_fun S.etaleProj_comp_connectedProj x
  have hy_co : S.connectedProj y ∈ S.connectedSubmodule :=
    LinearMap.congr_fun S.etaleProj_comp_connectedProj y
  conv_lhs => rw [← hx, ← hy]
  simp only [map_add, LinearMap.add_apply]
  rw [ordinaryEtale_isTotallyIsotropicOn S hPol ⟨x, rfl⟩ ⟨y, rfl⟩]
  rw [ordinaryConnected_isTotallyIsotropicOn S hPol hx_co hy_co]
  ring

/-- Unimodularity criterion on an ordinary Barsotti–Tate module via `connEtalePairing` and
`etaleConnPairing` (`\label{thm:oit-ordinary-conn-etale-duality}`). -/
theorem ordinaryBilinForm_bijective_iff (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) :
    Function.Bijective (B : D →ₗ[R] Module.Dual R D) ↔
      Function.Bijective (connEtalePairing B S.etaleSubmodule S.connectedSubmodule) ∧
        Function.Bijective (etaleConnPairing B S.etaleSubmodule S.connectedSubmodule) :=
  bijective_bilinForm_iff_connEtale_and_etaleConn S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)

/-- Canonical `R`-linear connected–étale duality isomorphism
`S.connectedSubmodule ≃ₗ[R] Module.Dual R S.etaleSubmodule`
(`\label{thm:oit-ordinary-conn-etale-duality}`). -/
noncomputable def ordinaryConnEtaleEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    S.connectedSubmodule ≃ₗ[R] Module.Dual R S.etaleSubmodule :=
  connEtaleLinearEquiv S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol)
    (ordinaryConnected_isTotallyIsotropicOn S hPol) hBij

/-- Evaluation of `ordinaryConnEtaleEquiv` (`\label{thm:oit-ordinary-conn-etale-duality}`). -/
@[scoped simp] theorem ordinaryConnEtaleEquiv_apply (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (c : S.connectedSubmodule) (e : S.etaleSubmodule) :
    ordinaryConnEtaleEquiv S hPol hBij c e = B c.1 e.1 :=
  connEtaleLinearEquiv_apply S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol)
    (ordinaryConnected_isTotallyIsotropicOn S hPol) hBij c e

/-- Canonical `R`-linear étale–connected duality isomorphism
`S.etaleSubmodule ≃ₗ[R] Module.Dual R S.connectedSubmodule`
(`\label{thm:oit-ordinary-conn-etale-duality}`). -/
noncomputable def ordinaryEtaleConnEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    S.etaleSubmodule ≃ₗ[R] Module.Dual R S.connectedSubmodule :=
  etaleConnLinearEquiv S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol)
    (ordinaryConnected_isTotallyIsotropicOn S hPol) hBij

/-- Evaluation of `ordinaryEtaleConnEquiv` (`\label{thm:oit-ordinary-conn-etale-duality}`). -/
@[scoped simp] theorem ordinaryEtaleConnEquiv_apply (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (e : S.etaleSubmodule) (c : S.connectedSubmodule) :
    ordinaryEtaleConnEquiv S hPol hBij e c = B e.1 c.1 :=
  etaleConnLinearEquiv_apply S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol)
    (ordinaryConnected_isTotallyIsotropicOn S hPol) hBij e c

/-- Connected-submodule stability under iterated Verschiebung `V ^ k`. -/
lemma mapsTo_pow_V_connected (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    ∀ x ∈ S.connectedSubmodule, (V ^ k) x ∈ S.connectedSubmodule := by
  induction k with
  | zero => exact fun _ hx ↦ hx
  | succ k ih =>
    intro x hx
    rw [pow_succ']
    exact S.mapsTo_V_connected ((V ^ k) x) (ih x hx)

/-- Iterated Verschiebung–Frobenius adjointness across `ordinaryConnEtaleEquiv`
(`\label{thm:oit-ordinary-conn-etale-duality}`). -/
theorem ordinaryConnEtaleEquiv_intertwines_pow (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (k : ℕ) (c : S.connectedSubmodule) (e : S.etaleSubmodule) :
    ordinaryConnEtaleEquiv S hPol hBij ⟨(V ^ k) c.1, mapsTo_pow_V_connected S k c.1 c.2⟩ e =
      ordinaryConnEtaleEquiv S hPol hBij c (S.etaleFPowEquiv k e) := by
  rw [ordinaryConnEtaleEquiv_apply, ordinaryConnEtaleEquiv_apply, S.val_etaleFPowEquiv_apply]
  exact hPol.pow_verschiebung_frob_adj k c.1 e.1

/-- Under a nondegenerate Dieudonné polarization, any Rosati-switched split PEL idempotent `ePlus`
commuting with `F` also commutes with `V`, while `pelMinusIdempotent ePlus` commutes with `F`
(`\label{thm:oit-fourfold-kottwitz}`). -/
theorem pelIdempotent_comm_V_of_comm_F (hPol : IsDieudonnePolarization B F V)
    (hSplit : IsSplitPelIdempotent B ePlus)
    (hInj : Function.Injective (B : D →ₗ[R] Module.Dual R D))
    (heF : ePlus.comp F = F.comp ePlus) :
    ePlus.comp V = V.comp ePlus ∧
      (pelMinusIdempotent ePlus).comp F = F.comp (pelMinusIdempotent ePlus) := by
  have hMinusF : (pelMinusIdempotent ePlus).comp F = F.comp (pelMinusIdempotent ePlus) :=
    LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, pelMinusIdempotent_apply,
        pelMinusIdempotent_apply, map_sub, ← LinearMap.comp_apply ePlus F, heF,
        LinearMap.comp_apply]
  refine ⟨LinearMap.ext fun x ↦ hInj (LinearMap.ext fun y ↦ ?_), hMinusF⟩
  have hRos := (isSplitPelIdempotent_def B ePlus).mp hSplit
  calc
    B ((ePlus.comp V) x) y = B (V x) (pelMinusIdempotent ePlus y) := hRos.2 (V x) y
    _ = B x (F (pelMinusIdempotent ePlus y)) := hPol.verschiebung_frob_adj x _
    _ = B x (pelMinusIdempotent ePlus (F y)) := by
      rw [← LinearMap.comp_apply F, ← hMinusF, LinearMap.comp_apply]
    _ = B (ePlus x) (F y) := (hRos.2 x (F y)).symm
    _ = B ((V.comp ePlus) x) y := (hPol.verschiebung_frob_adj (ePlus x) y).symm

/-- Automatic intertwining of any `F`-equivariant endomorphism `ePlus` with `(S.etaleProj,
S.connectedProj)` (`\label{thm:oit-fourfold-kottwitz}`). -/
theorem pelIdempotent_comm_ordinaryProjectors (S : OrdinarySlopeSplitting R D p n F V)
    (heF : ePlus.comp F = F.comp ePlus) :
    ePlus.comp S.etaleProj = S.etaleProj.comp ePlus ∧
      ePlus.comp S.connectedProj = S.connectedProj.comp ePlus ∧
      (∀ x ∈ S.etaleSubmodule, ePlus x ∈ S.etaleSubmodule) ∧
      (∀ x ∈ S.connectedSubmodule, ePlus x ∈ S.connectedSubmodule) :=
  ⟨intertwine_etaleProj S S ePlus heF, intertwine_connectedProj S S ePlus heF,
    mapsTo_etaleSubmodule_of_intertwine S S ePlus heF,
    mapsTo_connectedSubmodule_of_intertwine S S ePlus heF⟩

/-- Canonical fourfold `R`-linear decomposition `((E⁺ × E⁻) × (C⁺ × C⁻)) ≃ₗ[R] D` synthesized from
an ordinary slope splitting `S` and an `F`-equivariant idempotent `ePlus`
(`\label{thm:oit-fourfold-kottwitz}`). -/
noncomputable def ordinaryFourfoldPelDecompEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (he_idem : ePlus.comp ePlus = ePlus) (heF : ePlus.comp F = F.comp ePlus) :
    ((↥(etalePlusSubmodule S.etaleSubmodule ePlus) ×
        ↥(etaleMinusSubmodule S.etaleSubmodule ePlus)) ×
      (↥(connPlusSubmodule S.connectedSubmodule ePlus) ×
        ↥(connMinusSubmodule S.connectedSubmodule ePlus))) ≃ₗ[R] D :=
  ordinaryPelFourfoldEquiv S.isCompl_etale_connected he_idem
    (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
    (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF)

/-- Cross-idempotent connected–étale isomorphism `C⁺ ≃ₗ[R] Module.Dual R E⁻`
(`\label{thm:oit-fourfold-kottwitz}`). -/
noncomputable def ordinaryConnPlusDualEtaleMinusEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) (hSplit : IsSplitPelIdempotent B ePlus)
    (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    ↥(connPlusSubmodule S.connectedSubmodule ePlus) ≃ₗ[R]
      Module.Dual R ↥(etaleMinusSubmodule S.etaleSubmodule ePlus) :=
  connPlusDualEtaleMinusEquiv S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
    hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
    (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij

/-- Cross-idempotent connected–étale isomorphism `C⁻ ≃ₗ[R] Module.Dual R E⁺`
(`\label{thm:oit-fourfold-kottwitz}`). -/
noncomputable def ordinaryConnMinusDualEtalePlusEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) (hSplit : IsSplitPelIdempotent B ePlus)
    (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    ↥(connMinusSubmodule S.connectedSubmodule ePlus) ≃ₗ[R]
      Module.Dual R ↥(etalePlusSubmodule S.etaleSubmodule ePlus) :=
  connMinusDualEtalePlusEquiv S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
    hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
    (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij

/-- Induced coordinate trivialization `E⁻ ≃ₗ[R] (Fin a → R)` from `C⁺ ≃ₗ[R] (Fin a → R)`
(`\label{thm:oit-fourfold-kottwitz}`). -/
noncomputable def ordinaryEtaleMinusFinEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) (hSplit : IsSplitPelIdempotent B ePlus)
    (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCPlus : ↥(connPlusSubmodule S.connectedSubmodule ePlus) ≃ₗ[R] (Fin a → R)) :
    ↥(etaleMinusSubmodule S.etaleSubmodule ePlus) ≃ₗ[R] (Fin a → R) :=
  etaleMinusFinEquiv S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
    hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
    (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij eCPlus

/-- Induced coordinate trivialization `E⁺ ≃ₗ[R] (Fin b → R)` from `C⁻ ≃ₗ[R] (Fin b → R)`
(`\label{thm:oit-fourfold-kottwitz}`). -/
noncomputable def ordinaryEtalePlusFinEquiv (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) (hSplit : IsSplitPelIdempotent B ePlus)
    (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCMinus : ↥(connMinusSubmodule S.connectedSubmodule ePlus) ≃ₗ[R] (Fin b → R)) :
    ↥(etalePlusSubmodule S.etaleSubmodule ePlus) ≃ₗ[R] (Fin b → R) :=
  etalePlusFinEquiv S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
    hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
    (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij eCMinus

/-- Synthesized Kottwitz `(a, b) ↔ (b, a)` rank-exchange and `(a + b)` eigenspace balance theorem
on an ordinary polarized split-prime PEL module (`\label{thm:oit-fourfold-kottwitz}`). -/
theorem ordinaryKottwitzRankBalance [Nontrivial R] (S : OrdinarySlopeSplitting R D p n F V)
    (hPol : IsDieudonnePolarization B F V) (hSplit : IsSplitPelIdempotent B ePlus)
    (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCPlus : ↥(connPlusSubmodule S.connectedSubmodule ePlus) ≃ₗ[R] (Fin a → R))
    (eCMinus : ↥(connMinusSubmodule S.connectedSubmodule ePlus) ≃ₗ[R] (Fin b → R)) :
    Module.finrank R ↥(etalePlusSubmodule S.etaleSubmodule ePlus) = b ∧
      Module.finrank R ↥(etaleMinusSubmodule S.etaleSubmodule ePlus) = a ∧
      Module.finrank R ↥(LinearMap.range ePlus) = a + b ∧
      Module.finrank R ↥(LinearMap.range (pelMinusIdempotent ePlus)) = a + b :=
  finrank_pelIdempotent_balance S.isCompl_etale_connected
    (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
    hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
    (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij eCPlus eCMinus

/-- Constructive Newton–Hensel recovery of the four split-prime ordinary projectors from `F ^ (d*n)`
and `ePlus` in `k` quadratic steps when `n ≤ 2 ^ k`
(`\label{cor:oit-hensel-fourfold-projectors}`). -/
theorem henselFourfoldProjector_recovery {d k : ℕ} {W : D →ₗ[R] D}
    (S : OrdinarySlopeSplitting R D p n F V) (hd : 1 ≤ d)
    (hFd : (F ^ d - LinearMap.id).comp S.etaleProj = (p : R) • W) (hk : n ≤ 2 ^ k)
    (he_idem : ePlus.comp ePlus = ePlus) (heF : ePlus.comp F = F.comp ePlus) :
    let E_k := henselIdempotentIter k (F ^ (d * n))
    E_k = S.etaleProj ∧
      Commute ePlus E_k ∧
      (ePlus.comp E_k).comp (ePlus.comp E_k) = ePlus.comp E_k ∧
      ePlus.comp E_k + (pelMinusIdempotent ePlus).comp E_k +
        ePlus.comp (LinearMap.id - E_k) + (pelMinusIdempotent ePlus).comp (LinearMap.id - E_k) =
          LinearMap.id := by
  have hEk : henselIdempotentIter k (F ^ (d * n)) = S.etaleProj :=
    S.henselIdempotentIter_pow_F_eq_etaleProj hd hFd hk
  refine ⟨hEk, commute_henselIdempotentIter (Commute.pow_right heF (d * n)) k, ?_, ?_⟩
  · rw [hEk]
    have hcomm : S.etaleProj.comp ePlus = ePlus.comp S.etaleProj :=
      (intertwine_etaleProj S S ePlus heF).symm
    calc
      (ePlus.comp S.etaleProj).comp (ePlus.comp S.etaleProj) =
          ePlus.comp ((S.etaleProj.comp ePlus).comp S.etaleProj) := rfl
      _ = (ePlus.comp ePlus).comp (S.etaleProj.comp S.etaleProj) := by
          rw [hcomm]
          rfl
      _ = ePlus.comp S.etaleProj := by rw [he_idem, S.etaleProj_idem]
  · ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, pelMinusIdempotent_apply, map_sub]
    abel

/-- Canonical ordinary slope splitting on `StdPelSpace R a b` over any commutative ring `R` with
`(p : R) ^ n = 0` (`\label{cor:oit-hensel-fourfold-projectors}`). -/
def stdPelOrdinarySplitting (a b : ℕ) (hp : (p : R) ^ n = 0) :
    OrdinarySlopeSplitting R (StdPelSpace R a b) p n
      (stdPelFrob R a b (p : R)) (stdPelVerschiebung R a b (p : R)) where
  isBarsottiTate := ⟨LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl⟩
  p_pow_eq_zero := hp
  etaleProj := (LinearMap.inr R _ _).comp (LinearMap.snd R _ _)
  etaleProj_idem := LinearMap.ext fun _ ↦ rfl
  etaleProj_comm_F := LinearMap.ext fun _ ↦
    Prod.ext (Prod.ext (smul_zero (p : R)).symm (smul_zero (p : R)).symm) rfl
  etaleProj_comm_V := LinearMap.ext fun _ ↦
    Prod.ext (by simp [stdPelVerschiebung_apply]) (by simp [stdPelVerschiebung_apply])
  etaleFInv := (LinearMap.inr R _ _).comp (LinearMap.snd R _ _)
  etaleProj_comp_etaleFInv := LinearMap.ext fun _ ↦ rfl
  F_comp_etaleFInv := LinearMap.ext fun _ ↦
    Prod.ext (by simp [stdPelFrob_apply]) (by simp [stdPelFrob_apply])
  etaleFInv_comp_F_etaleProj := LinearMap.ext fun _ ↦
    Prod.ext (by simp [stdPelFrob_apply]) (by simp [stdPelFrob_apply])
  connectedVInv := (LinearMap.inl R _ _).comp (LinearMap.fst R _ _)
  etaleProj_comp_connectedVInv := LinearMap.ext fun _ ↦ rfl
  V_comp_connectedVInv := LinearMap.ext fun _ ↦
    Prod.ext (by simp [stdPelVerschiebung_apply]) (by simp [stdPelVerschiebung_apply])
  connectedVInv_comp_V_connected := LinearMap.ext fun _ ↦
    Prod.ext (by simp [stdPelVerschiebung_apply]) (by simp [stdPelVerschiebung_apply])

/-- Identification of the étale and connected submodules of `stdPelOrdinarySplitting` with
`stdPelEtaleSubmodule R a b` and `stdPelConnSubmodule R a b`
(`\label{cor:oit-hensel-fourfold-projectors}`). -/
theorem stdPelOrdinarySplitting_submodules (a b : ℕ) (hp : (p : R) ^ n = 0) :
    (stdPelOrdinarySplitting a b hp).etaleSubmodule = stdPelEtaleSubmodule R a b ∧
      (stdPelOrdinarySplitting a b hp).connectedSubmodule = stdPelConnSubmodule R a b := by
  have he : ∀ x : StdPelSpace R a b, (stdPelOrdinarySplitting a b hp).etaleProj x = (0, x.2) :=
    fun _ ↦ rfl
  refine ⟨Submodule.ext fun x ↦ ?_, Submodule.ext fun x ↦ ?_⟩
  · rw [(stdPelOrdinarySplitting a b hp).mem_etaleSubmodule_iff, he, mem_stdPelEtaleSubmodule_iff]
    exact ⟨fun h ↦ (congrArg Prod.fst h).symm, fun hx1 ↦ Prod.ext hx1.symm rfl⟩
  · rw [(stdPelOrdinarySplitting a b hp).mem_connectedSubmodule_iff, he,
      mem_stdPelConnSubmodule_iff]
    exact ⟨fun h ↦ congrArg Prod.snd h, fun hx2 ↦ Prod.ext rfl hx2⟩

end OrdinaryPelSlopeDuality

/-! ### 2. Polarized Ordinary Igusa Frame Torsor and Levi Congruence Tower -/

section PolarizedIgusaTorsorAndTower

/-- Invertible transpose matrix unit `gᵀ ∈ GL_d(R)` of `g ∈ GL_d(R)`
(`\label{def:oit-dual-etale-igusa-frame}`). -/
def transposeMatrixUnit {R : Type*} [CommRing R] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) R)ˣ) : (Matrix (Fin d) (Fin d) R)ˣ where
  val := Matrix.transpose (g : Matrix (Fin d) (Fin d) R)
  inv := Matrix.transpose (↑g⁻¹ : Matrix (Fin d) (Fin d) R)
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Coercing `transposeMatrixUnit g` to a matrix gives `(g : Matrix (Fin d) (Fin d) R)ᵀ`. -/
@[scoped simp] theorem val_transposeMatrixUnit {R : Type*} [CommRing R] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) R)ˣ) :
    ((transposeMatrixUnit g : (Matrix (Fin d) (Fin d) R)ˣ) : Matrix (Fin d) (Fin d) R) =
      Matrix.transpose (g : Matrix (Fin d) (Fin d) R) := rfl

/-- Determinant invariance `det(gᵀ) = det(g)` in `Rˣ` (`\label{def:oit-dual-etale-igusa-frame}`). -/
theorem det_transposeMatrixUnit {R : Type*} [CommRing R] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) R)ˣ) :
    Units.map Matrix.detMonoidHom (transposeMatrixUnit g) = Units.map Matrix.detMonoidHom g :=
  Units.ext (Matrix.det_transpose (g : Matrix (Fin d) (Fin d) R))

/-- Antihomomorphism law `(g₁ * g₂)ᵀ = g₂ᵀ * g₁ᵀ` for `transposeMatrixUnit`. -/
theorem transposeMatrixUnit_mul {R : Type*} [CommRing R] {d : ℕ}
    (g₁ g₂ : (Matrix (Fin d) (Fin d) R)ˣ) :
    transposeMatrixUnit (g₁ * g₂) = transposeMatrixUnit g₂ * transposeMatrixUnit g₁ :=
  Units.ext (Matrix.transpose_mul (g₁ : Matrix (Fin d) (Fin d) R) (g₂ : Matrix (Fin d) (Fin d) R))

/-- Contragredient matrix unit `(g⁻¹)ᵀ ∈ GL_d(R)` (`\label{def:oit-dual-etale-igusa-frame}`). -/
def contragredientMatrixUnit {R : Type*} [CommRing R] {d : ℕ}
    (g : (Matrix (Fin d) (Fin d) R)ˣ) : (Matrix (Fin d) (Fin d) R)ˣ :=
  transposeMatrixUnit g⁻¹

/-- Covariant multiplicativity of `contragredientMatrixUnit`. -/
theorem contragredientMatrixUnit_mul {R : Type*} [CommRing R] {d : ℕ}
    (g₁ g₂ : (Matrix (Fin d) (Fin d) R)ˣ) :
    contragredientMatrixUnit (g₁ * g₂) =
      contragredientMatrixUnit g₁ * contragredientMatrixUnit g₂ := by
  change transposeMatrixUnit (g₁ * g₂)⁻¹ = _
  rw [mul_inv_rev, transposeMatrixUnit_mul]
  rfl

/-- Signature-switched contragredient PEL Levi map `(g⁺, g⁻) ↦ ((g⁻⁻¹)ᵀ, (g⁺⁻¹)ᵀ)` from
`PelLeviGroup R a b` to `PelLeviGroup R b a` (`\label{def:oit-dual-etale-igusa-frame}`). -/
def contragredientPelLevi {R : Type*} [CommRing R] {a b : ℕ}
    (g : PelLeviGroup R a b) : PelLeviGroup R b a :=
  (contragredientMatrixUnit g.2, contragredientMatrixUnit g.1)

/-- Multiplicativity of `contragredientPelLevi` (`\label{thm:oit-dual-etale-equivariance}`). -/
theorem contragredientPelLevi_mul {R : Type*} [CommRing R] {a b : ℕ}
    (g h : PelLeviGroup R a b) :
    contragredientPelLevi (g * h) = contragredientPelLevi g * contragredientPelLevi h :=
  Prod.ext (contragredientMatrixUnit_mul g.2 h.2) (contragredientMatrixUnit_mul g.1 h.1)

/-- Polarization-dual étale `PelIgusaFrame` of switched signature `(b, a)` induced by a connected
`PelIgusaFrame` of signature `(a, b)` (`\label{def:oit-dual-etale-igusa-frame}`). -/
noncomputable def dualEtaleIgusaFrame {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    {p n a b : ℕ} {F V ePlus : D →ₗ[R] D} (S : OrdinarySlopeSplitting R D p n F V)
    {B : LinearMap.BilinForm R D} (hPol : IsDieudonnePolarization B F V)
    (hSplit : IsSplitPelIdempotent B ePlus) (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (φConn : PelIgusaFrame R ↥(connPlusSubmodule S.connectedSubmodule ePlus)
      ↥(connMinusSubmodule S.connectedSubmodule ePlus) a b) :
    PelIgusaFrame R ↥(etalePlusSubmodule S.etaleSubmodule ePlus)
      ↥(etaleMinusSubmodule S.etaleSubmodule ePlus) b a where
  trivPlus := (ordinaryEtalePlusFinEquiv S hPol hSplit heF hBij φConn.trivMinus.symm).symm
  trivMinus := (ordinaryEtaleMinusFinEquiv S hPol hSplit heF hBij φConn.trivPlus.symm).symm

private lemma dualTranspose_piEquiv_act {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {d : ℕ} (e : (Fin d → R) ≃ₗ[R] M) (u : (Matrix (Fin d) (Fin d) R)ˣ) :
    ((dualTransposeLinearEquiv ((IgusaLevelTower.matrixUnitLinearEquiv u).trans e).symm).symm.trans
        (Module.piEquiv (Fin d) R R).symm) =
      ((dualTransposeLinearEquiv e.symm).symm.trans (Module.piEquiv (Fin d) R R).symm).trans
        (IgusaLevelTower.matrixUnitLinearEquiv (transposeMatrixUnit u)) := by
  have hpi (g : Module.Dual R (Fin d → R)) :
      (Module.piEquiv (Fin d) R R).symm g = fun i ↦ g (Pi.single i 1) := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun w ↦ ?_
    have hw : w = ∑ i, w i • Pi.single i (1 : R) := by
      ext k
      simp [Pi.single_apply]
    rw [Module.piEquiv_apply_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [map_smul]
  ext ℓ i
  have hvec : (u : Matrix (Fin d) (Fin d) R) *ᵥ Pi.single i (1 : R) =
      ∑ j : Fin d, (u : Matrix (Fin d) (Fin d) R) j i • Pi.single j (1 : R) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hpi, hpi]
  change ℓ (e ((u : Matrix (Fin d) (Fin d) R) *ᵥ Pi.single i 1)) =
    (Matrix.transpose (u : Matrix (Fin d) (Fin d) R) *ᵥ fun j ↦ ℓ (e (Pi.single j 1))) i
  rw [hvec, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Contragredient Levi equivariance of `dualEtaleIgusaFrame` under `PelIgusaFrame.act`: acting on
`φConn` by `g` acts on `dualEtaleIgusaFrame` by `contragredientPelLevi g`
(`\label{thm:oit-dual-etale-equivariance}`). -/
theorem dualEtaleIgusaFrame_act {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    {p n a b : ℕ} {F V ePlus : D →ₗ[R] D} (S : OrdinarySlopeSplitting R D p n F V)
    {B : LinearMap.BilinForm R D} (hPol : IsDieudonnePolarization B F V)
    (hSplit : IsSplitPelIdempotent B ePlus) (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (φConn : PelIgusaFrame R ↥(connPlusSubmodule S.connectedSubmodule ePlus)
      ↥(connMinusSubmodule S.connectedSubmodule ePlus) a b)
    (g : PelLeviGroup R a b) :
    dualEtaleIgusaFrame S hPol hSplit heF hBij (act φConn g) =
      act (dualEtaleIgusaFrame S hPol hSplit heF hBij φConn) (contragredientPelLevi g) := by
  have hinv_b : (contragredientMatrixUnit g.2)⁻¹ = transposeMatrixUnit g.2 := Units.ext rfl
  have hinv_a : (contragredientMatrixUnit g.1)⁻¹ = transposeMatrixUnit g.1 := Units.ext rfl
  apply PelIgusaFrame.ext
  · apply LinearEquiv.symm_bijective.injective
    let eDP := etalePlusDualConnMinusEquiv S.isCompl_etale_connected
      (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
      hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
      (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij
    change eDP.trans
        ((dualTransposeLinearEquiv ((IgusaLevelTower.matrixUnitLinearEquiv g.2).trans
            φConn.trivMinus).symm).symm.trans (Module.piEquiv (Fin b) R R).symm) =
      (eDP.trans ((dualTransposeLinearEquiv φConn.trivMinus.symm).symm.trans
          (Module.piEquiv (Fin b) R R).symm)).trans
        (IgusaLevelTower.matrixUnitLinearEquiv (contragredientMatrixUnit g.2)).symm
    rw [dualTranspose_piEquiv_act φConn.trivMinus g.2,
      ← IgusaLevelTower.matrixUnitLinearEquiv_inv, hinv_b]
    rfl
  · apply LinearEquiv.symm_bijective.injective
    let eDM := etaleMinusDualConnPlusEquiv S.isCompl_etale_connected
      (ordinaryEtale_isTotallyIsotropicOn S hPol) (ordinaryConnected_isTotallyIsotropicOn S hPol)
      hSplit (mapsTo_etaleSubmodule_of_intertwine S S ePlus heF)
      (mapsTo_connectedSubmodule_of_intertwine S S ePlus heF) hBij
    change eDM.trans
        ((dualTransposeLinearEquiv ((IgusaLevelTower.matrixUnitLinearEquiv g.1).trans
            φConn.trivPlus).symm).symm.trans (Module.piEquiv (Fin a) R R).symm) =
      (eDM.trans ((dualTransposeLinearEquiv φConn.trivPlus.symm).symm.trans
          (Module.piEquiv (Fin a) R R).symm)).trans
        (IgusaLevelTower.matrixUnitLinearEquiv (contragredientMatrixUnit g.1)).symm
    rw [dualTranspose_piEquiv_act φConn.trivPlus g.1,
      ← IgusaLevelTower.matrixUnitLinearEquiv_inv, hinv_a]
    rfl

/-- Transition cocycle transformation under `dualEtaleIgusaFrame`
(`\label{thm:oit-dual-etale-equivariance}`). -/
theorem transitionLevi_dualEtaleIgusaFrame {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    {p n a b : ℕ} {F V ePlus : D →ₗ[R] D} (S : OrdinarySlopeSplitting R D p n F V)
    {B : LinearMap.BilinForm R D} (hPol : IsDieudonnePolarization B F V)
    (hSplit : IsSplitPelIdempotent B ePlus) (heF : ePlus.comp F = F.comp ePlus)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (φ₁ φ₂ : PelIgusaFrame R ↥(connPlusSubmodule S.connectedSubmodule ePlus)
      ↥(connMinusSubmodule S.connectedSubmodule ePlus) a b) :
    transitionLevi (dualEtaleIgusaFrame S hPol hSplit heF hBij φ₁)
        (dualEtaleIgusaFrame S hPol hSplit heF hBij φ₂) =
      contragredientPelLevi (transitionLevi φ₁ φ₂) := by
  conv_lhs => rw [← act_transitionLevi φ₁ φ₂]
  rw [dualEtaleIgusaFrame_act, transitionLevi_act_right]

/-- Group-action law for `pelLeviIsometryEquiv` on `StdPelSpace R a b`
(`\label{thm:oit-levi-stabilizer-torsor}`). -/
theorem pelLeviIsometryEquiv_mul_apply {R : Type*} [CommRing R] {a b : ℕ}
    (g h : PelLeviGroup R a b) (x : StdPelSpace R a b) :
    pelLeviIsometryEquiv (g * h).1 (g * h).2 x =
      pelLeviIsometryEquiv g.1 g.2 (pelLeviIsometryEquiv h.1 h.2 x) := by
  simp only [pelLeviIsometryEquiv_apply, pelLeviLinearEquiv_apply, Prod.fst_mul, Prod.snd_mul,
    Units.val_mul, mul_inv_rev, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Frobenius-equivariant ordinary PEL Levi stabilizer theorem on `StdPelSpace R a b` over any
commutative ring `R` with `(p : R) ^ n = 0` (`\label{thm:oit-levi-stabilizer-torsor}`). -/
theorem existsUnique_pelLevi_stabilizer_frob {R : Type*} [CommRing R] {a b p n : ℕ}
    (hp : (p : R) ^ n = 0)
    (Φ : (stdPelBilinForm R a b).IsometryEquiv (stdPelBilinForm R a b))
    (hIdem : ∀ x, Φ (stdPelIdempotentPlus R a b x) = stdPelIdempotentPlus R a b (Φ x))
    (hFrob : ∀ x, Φ (stdPelFrob R a b (p : R) x) = stdPelFrob R a b (p : R) (Φ x)) :
    ∃! g : PelLeviGroup R a b, Φ = pelLeviIsometryEquiv g.1 g.2 := by
  let S := stdPelOrdinarySplitting a b hp
  obtain ⟨hEt_eq, hCo_eq⟩ := stdPelOrdinarySplitting_submodules a b hp
  have hΦ_lin : Φ.toLinearEquiv.toLinearMap.comp (stdPelFrob R a b (p : R)) =
      (stdPelFrob R a b (p : R)).comp Φ.toLinearEquiv.toLinearMap := LinearMap.ext hFrob
  have hΦ_symm_lin : Φ.symm.toLinearEquiv.toLinearMap.comp (stdPelFrob R a b (p : R)) =
      (stdPelFrob R a b (p : R)).comp Φ.symm.toLinearEquiv.toLinearMap := by
    refine LinearMap.ext fun y ↦ Φ.toLinearEquiv.injective ?_
    exact (Φ.toLinearEquiv.apply_symm_apply _).trans
      ((congrArg (stdPelFrob R a b (p : R)) (Φ.toLinearEquiv.apply_symm_apply y).symm).trans
        (hFrob (Φ.symm y)).symm)
  have hC : ∀ x ∈ stdPelConnSubmodule R a b, Φ x ∈ stdPelConnSubmodule R a b :=
    hCo_eq ▸ mapsTo_connectedSubmodule_of_intertwine S S Φ.toLinearEquiv.toLinearMap hΦ_lin
  have hCsym : ∀ x ∈ stdPelConnSubmodule R a b, Φ.symm x ∈ stdPelConnSubmodule R a b :=
    hCo_eq ▸ mapsTo_connectedSubmodule_of_intertwine S S Φ.symm.toLinearEquiv.toLinearMap
      hΦ_symm_lin
  have hE : ∀ x ∈ stdPelEtaleSubmodule R a b, Φ x ∈ stdPelEtaleSubmodule R a b :=
    hEt_eq ▸ mapsTo_etaleSubmodule_of_intertwine S S Φ.toLinearEquiv.toLinearMap hΦ_lin
  exact exists_unique_pelLevi_of_stabilizer Φ hIdem hC hCsym hE

/-- Surjectivity of `resIgusaFrame π` deduced from surjectivity of `pelLeviMap π a b`
(`\label{thm:oit-congruence-tower-synthesis}`). -/
theorem resIgusaFrame_surjective_of_surjective_levi {R_high R_low : Type*}
    [CommRing R_high] [CommRing R_low] {π : R_high →+* R_low} {a b : ℕ}
    (hLevi : Function.Surjective (pelLeviMap π a b)) :
    Function.Surjective
      (resIgusaFrame π :
        PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b →
          PelIgusaFrame R_low (Fin a → R_low) (Fin b → R_low) a b) := by
  intro ψ
  obtain ⟨g, hg⟩ := hLevi (transitionLevi (stdPelIgusaFrame R_low a b) ψ)
  refine ⟨act (stdPelIgusaFrame R_high a b) g, ?_⟩
  rw [resIgusaFrame_act, resIgusaFrame_std, hg, act_transitionLevi]

/-- Simply transitive torsor equivalence between the `resIgusaFrame π`-fiber through `φ₀` and
`pelCongruenceKer π a b` (`\label{thm:oit-congruence-tower-synthesis}`). -/
def igusaFiberEquivCongruenceKer {R_high R_low : Type*} [CommRing R_high] [CommRing R_low]
    (π : R_high →+* R_low) {a b : ℕ}
    (φ₀ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    pelCongruenceKer π a b ≃
      {φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b //
        resIgusaFrame π φ = resIgusaFrame π φ₀} where
  toFun k := ⟨act φ₀ k.1, resIgusaFrame_act_of_mem_pelCongruenceKer φ₀ k.2⟩
  invFun φ := ⟨transitionLevi φ₀ φ.1,
    (resIgusaFrame_eq_iff_transitionLevi_mem π φ₀ φ.1).mp φ.2.symm⟩
  left_inv k := Subtype.ext (transitionLevi_act_right φ₀ k.1)
  right_inv φ := Subtype.ext (act_transitionLevi φ₀ φ.1)

/-- Nonemptiness and exact prime-power cardinality `p ^ ((m - n) * (a ^ 2 + b ^ 2))` of every fiber
of `resIgusaFrame` along `ZMod (p ^ m) →+* ZMod (p ^ n)` for `1 ≤ n ≤ m`
(`\label{thm:oit-congruence-tower-synthesis}`). -/
theorem natCard_igusaFiber_zmod_pow (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (a b : ℕ)
    (ψ : PelIgusaFrame (ZMod (p ^ n)) (Fin a → ZMod (p ^ n)) (Fin b → ZMod (p ^ n)) a b) :
    let π := ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))
    Nonempty {φ : PelIgusaFrame (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m)) a b //
      resIgusaFrame π φ = ψ} ∧
    Nat.card {φ : PelIgusaFrame (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m)) a b //
      resIgusaFrame π φ = ψ} = p ^ ((m - n) * (a ^ 2 + b ^ 2)) := by
  let π := ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))
  obtain ⟨φ₀, hφ₀⟩ := igusaTransition_surjective p hn hnm a b ψ
  refine ⟨⟨⟨φ₀, hφ₀⟩⟩, ?_⟩
  have hcongr :
      {φ : PelIgusaFrame (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m)) a b //
        resIgusaFrame π φ = ψ} ≃
      {φ : PelIgusaFrame (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m)) a b //
        resIgusaFrame π φ = resIgusaFrame π φ₀} :=
    Equiv.subtypeEquivRight fun φ ↦ by rw [hφ₀]
  rw [Nat.card_congr hcongr, ← Nat.card_congr (igusaFiberEquivCongruenceKer π φ₀)]
  exact natCard_pelCongruenceKer_zmod_pow p hn hnm a b

end PolarizedIgusaTorsorAndTower

/-! ### 3. Katz–Igusa Modular Rule Trivialization and Graded Algebra Bridge -/

section KatzIgusaBridge
section CoframeDictionary
variable {R Ωp Ωm : Type*} [CommRing R]
  [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ}
/-- Canonical conversion of a `PelIgusaFrame` into a split cotangent coframe pair
`((φ⁺)⁻¹ : Ωp ≃ₗ R^a, (φ⁻)⁻¹ : Ωm ≃ₗ R^b)` (`\label{def:oit-eval-katz-igusa}`). -/
def cotangentPairOfIgusaFrame (φ : PelIgusaFrame R Ωp Ωm a b) :
    (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) :=
  (φ.trivPlus.symm, φ.trivMinus.symm)

/-- Definitional unfolding of `cotangentPairOfIgusaFrame`. -/
theorem cotangentPairOfIgusaFrame_def (φ : PelIgusaFrame R Ωp Ωm a b) :
    cotangentPairOfIgusaFrame φ = (φ.trivPlus.symm, φ.trivMinus.symm) := rfl

/-- First projection of `cotangentPairOfIgusaFrame φ`. -/
@[scoped simp] theorem cotangentPairOfIgusaFrame_fst (φ : PelIgusaFrame R Ωp Ωm a b) :
    (cotangentPairOfIgusaFrame φ).1 = φ.trivPlus.symm := rfl

/-- Second projection of `cotangentPairOfIgusaFrame φ`. -/
@[scoped simp] theorem cotangentPairOfIgusaFrame_snd (φ : PelIgusaFrame R Ωp Ωm a b) :
    (cotangentPairOfIgusaFrame φ).2 = φ.trivMinus.symm := rfl

/-- Inverse conversion constructing a `PelIgusaFrame` from a split cotangent coframe pair
(`\label{def:oit-eval-katz-igusa}`). -/
def igusaFrameOfCotangentPair
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    PelIgusaFrame R Ωp Ωm a b :=
  ⟨α.1.symm, α.2.symm⟩

/-- `trivPlus` projection of `igusaFrameOfCotangentPair α`. -/
@[scoped simp] theorem trivPlus_igusaFrameOfCotangentPair
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    (igusaFrameOfCotangentPair α).trivPlus = α.1.symm := rfl

/-- `trivMinus` projection of `igusaFrameOfCotangentPair α`. -/
@[scoped simp] theorem trivMinus_igusaFrameOfCotangentPair
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    (igusaFrameOfCotangentPair α).trivMinus = α.2.symm := rfl

/-- Bijection between `PelIgusaFrame R Ωp Ωm a b` and split Katz cotangent coframe pairs
(`\label{def:oit-eval-katz-igusa}`). -/
def igusaFrameCotangentEquiv :
    PelIgusaFrame R Ωp Ωm a b ≃ (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)) where
  toFun := cotangentPairOfIgusaFrame
  invFun := igusaFrameOfCotangentPair
  left_inv _ := PelIgusaFrame.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl

/-- Forward application of `igusaFrameCotangentEquiv`. -/
@[scoped simp] theorem igusaFrameCotangentEquiv_apply (φ : PelIgusaFrame R Ωp Ωm a b) :
    igusaFrameCotangentEquiv φ = cotangentPairOfIgusaFrame φ := rfl

/-- Inverse application of `igusaFrameCotangentEquiv`. -/
@[scoped simp] theorem igusaFrameCotangentEquiv_symm_apply
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R))) :
    igusaFrameCotangentEquiv.symm α = igusaFrameOfCotangentPair α := rfl

/-- Exact action compatibility between `IgusaLevelTower.act` and `twistCotangentFrame`
(`\label{lem:oit-frame-coframe-laws}`). -/
theorem cotangentPairOfIgusaFrame_act (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) :
    cotangentPairOfIgusaFrame (act φ g) =
      (twistCotangentFrame φ.trivPlus.symm g.1⁻¹,
        twistCotangentFrame φ.trivMinus.symm g.2⁻¹) := by
  refine Prod.ext (LinearEquiv.ext fun _ ↦ ?_) (LinearEquiv.ext fun _ ↦ ?_)
  · rw [cotangentPairOfIgusaFrame_fst, trivPlus_act, twistCotangentFrame_apply]
    rfl
  · rw [cotangentPairOfIgusaFrame_snd, trivMinus_act, twistCotangentFrame_apply]
    rfl

/-- Inverse action compatibility: twisting `α` by `(gp, gm)` acts on `igusaFrameOfCotangentPair α`
by `(gp⁻¹, gm⁻¹)` (`\label{lem:oit-frame-coframe-laws}`). -/
theorem igusaFrameOfCotangentPair_twist
    (α : (Ωp ≃ₗ[R] (Fin a → R)) × (Ωm ≃ₗ[R] (Fin b → R)))
    (gp : (Matrix (Fin a) (Fin a) R)ˣ) (gm : (Matrix (Fin b) (Fin b) R)ˣ) :
    igusaFrameOfCotangentPair (twistCotangentFrame α.1 gp, twistCotangentFrame α.2 gm) =
      act (igusaFrameOfCotangentPair α) (gp⁻¹, gm⁻¹) := by
  apply igusaFrameCotangentEquiv.injective
  rw [igusaFrameCotangentEquiv_apply, igusaFrameCotangentEquiv_apply,
    cotangentPairOfIgusaFrame_act, inv_inv, inv_inv]
  rfl

/-- Transition dictionary relating `frameTransitionMatrix` on coframes to `(transitionLevi φ₀ φ)⁻¹`
(`\label{lem:oit-frame-coframe-laws}`). -/
theorem frameTransitionMatrix_cotangentPair (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    frameTransitionMatrix φ₀.trivPlus.symm φ.trivPlus.symm = (transitionLevi φ₀ φ).1⁻¹ ∧
      frameTransitionMatrix φ₀.trivMinus.symm φ.trivMinus.symm = (transitionLevi φ₀ φ).2⁻¹ := by
  have hact := cotangentPairOfIgusaFrame_act φ₀ (transitionLevi φ₀ φ)
  rw [act_transitionLevi] at hact
  exact ⟨((twistCotangentFrame_eq_iff φ₀.trivPlus.symm φ.trivPlus.symm _).mp
      (congrArg Prod.fst hact).symm).symm,
    ((twistCotangentFrame_eq_iff φ₀.trivMinus.symm φ.trivMinus.symm _).mp
      (congrArg Prod.snd hact).symm).symm⟩

/-- Dual cotangent coframe pair on `(Module.Dual R LPlus, Module.Dual R LMinus)` induced by a Lie
frame `φ : PelIgusaFrame R LPlus LMinus a b` (`\label{lem:oit-frame-coframe-laws}`). -/
noncomputable def dualCotangentPairOfLieFrame {LPlus LMinus : Type*}
    [AddCommGroup LPlus] [Module R LPlus] [AddCommGroup LMinus] [Module R LMinus]
    (φ : PelIgusaFrame R LPlus LMinus a b) :
    (Module.Dual R LPlus ≃ₗ[R] (Fin a → R)) × (Module.Dual R LMinus ≃ₗ[R] (Fin b → R)) :=
  ((dualTransposeLinearEquiv φ.trivPlus).trans (Module.piEquiv (Fin a) R R).symm,
    (dualTransposeLinearEquiv φ.trivMinus).trans (Module.piEquiv (Fin b) R R).symm)

/-- Matrix-transpose equivariance of `dualCotangentPairOfLieFrame` under `act φ g`
(`\label{lem:oit-frame-coframe-laws}`). -/
theorem dualCotangentPairOfLieFrame_act {LPlus LMinus : Type*}
    [AddCommGroup LPlus] [Module R LPlus] [AddCommGroup LMinus] [Module R LMinus]
    (φ : PelIgusaFrame R LPlus LMinus a b) (g : PelLeviGroup R a b) :
    dualCotangentPairOfLieFrame (act φ g) =
      (twistCotangentFrame (dualCotangentPairOfLieFrame φ).1 (transposeMatrixUnit g.1),
        twistCotangentFrame (dualCotangentPairOfLieFrame φ).2 (transposeMatrixUnit g.2)) := by
  have hcompP (e : (Fin a → R) ≃ₗ[R] LPlus) :
      (dualTransposeLinearEquiv e).trans (Module.piEquiv (Fin a) R R).symm =
        (dualTransposeLinearEquiv e.symm).symm.trans (Module.piEquiv (Fin a) R R).symm :=
    LinearEquiv.ext fun _ ↦ rfl
  have hcompM (e : (Fin b → R) ≃ₗ[R] LMinus) :
      (dualTransposeLinearEquiv e).trans (Module.piEquiv (Fin b) R R).symm =
        (dualTransposeLinearEquiv e.symm).symm.trans (Module.piEquiv (Fin b) R R).symm :=
    LinearEquiv.ext fun _ ↦ rfl
  refine Prod.ext ?_ ?_
  · change (dualTransposeLinearEquiv ((IgusaLevelTower.matrixUnitLinearEquiv g.1).trans
        φ.trivPlus)).trans (Module.piEquiv (Fin a) R R).symm = _
    rw [hcompP, dualTranspose_piEquiv_act φ.trivPlus g.1, ← hcompP]
    rfl
  · change (dualTransposeLinearEquiv ((IgusaLevelTower.matrixUnitLinearEquiv g.2).trans
        φ.trivMinus)).trans (Module.piEquiv (Fin b) R R).symm = _
    rw [hcompM, dualTranspose_piEquiv_act φ.trivMinus g.2, ← hcompM]
    rfl

end CoframeDictionary

section ModularEvaluationAndEquiv

variable {R Ωp Ωm A B : Type*} [CommRing R]
  [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {a b : ℕ} {kp km : ℤ}
/-- Direct evaluation of an `A`-valued Katz modular rule `f` of bidegree `(kp, km)` at a split PEL
Igusa frame `φ : PelIgusaFrame R Ωp Ωm a b` (`\label{def:oit-eval-katz-igusa}`). -/
def evalKatzAtIgusaFrame (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) : A :=
  f (cotangentPairOfIgusaFrame φ)

/-- Definitional unfolding of `evalKatzAtIgusaFrame` (`\label{def:oit-eval-katz-igusa}`). -/
theorem evalKatzAtIgusaFrame_def (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame f φ = f (φ.trivPlus.symm, φ.trivMinus.symm) := rfl

/-- Evaluating the zero Katz modular rule at `φ` gives `0`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_zero (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (0 : KatzModularRule R Ωp Ωm a b kp km A) φ = 0 := rfl

/-- Additivity of `evalKatzAtIgusaFrame` in the modular rule. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_add (f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (f₁ + f₂) φ = evalKatzAtIgusaFrame f₁ φ + evalKatzAtIgusaFrame f₂ φ := rfl

/-- Negation compatibility of `evalKatzAtIgusaFrame`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_neg (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (-f) φ = -evalKatzAtIgusaFrame f φ := rfl

/-- Subtraction compatibility of `evalKatzAtIgusaFrame`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_sub (f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (f₁ - f₂) φ = evalKatzAtIgusaFrame f₁ φ - evalKatzAtIgusaFrame f₂ φ := rfl

/-- Scalar-multiplication compatibility of `evalKatzAtIgusaFrame`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_smul {S₀ : Type*} [Monoid S₀] [DistribMulAction S₀ A]
    [SMulCommClass S₀ R A] (c : S₀) (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (c • f) φ = c • evalKatzAtIgusaFrame f φ := rfl

/-- Covariant `PelLeviGroup` equivariance of `evalKatzAtIgusaFrame` under `act φ g`
(`\label{thm:oit-igusa-katz-equiv}`). -/
theorem evalKatzAtIgusaFrame_act (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) :
    evalKatzAtIgusaFrame f (act φ g) =
      (bidegreeDetChar kp km g.1 g.2 : Rˣ) • evalKatzAtIgusaFrame f φ := by
  change f (cotangentPairOfIgusaFrame (act φ g)) = _
  rw [cotangentPairOfIgusaFrame_act, f.map_twist, bidegreeDetChar_inv, bidegreeDetChar_neg_weight,
    inv_inv]
  rfl

/-- Transition-cocycle evaluation formula comparing `evalKatzAtIgusaFrame f φ` to `φ₀`
(`\label{thm:oit-igusa-katz-equiv}`). -/
theorem evalKatzAtIgusaFrame_eq_transitionLevi_smul (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame f φ =
      (bidegreeDetChar kp km (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 : Rˣ) •
        evalKatzAtIgusaFrame f φ₀ := by
  conv_lhs => rw [← act_transitionLevi φ₀ φ]
  exact evalKatzAtIgusaFrame_act f φ₀ (transitionLevi φ₀ φ)

/-- Extensionality of `KatzModularRule` via `evalKatzAtIgusaFrame` across all `PelIgusaFrame`s
(`\label{thm:oit-igusa-katz-equiv}`). -/
theorem katzModularRule_ext_igusaFrame {f₁ f₂ : KatzModularRule R Ωp Ωm a b kp km A}
    (h : ∀ φ : PelIgusaFrame R Ωp Ωm a b, evalKatzAtIgusaFrame f₁ φ = evalKatzAtIgusaFrame f₂ φ) :
    f₁ = f₂ :=
  KatzModularRule.ext fun α ↦ h (igusaFrameOfCotangentPair α)

/-- Unique `KatzModularRule` of bidegree `(kp, km)` taking value `v₀ : A` at a base
`PelIgusaFrame` `φ₀` (`\label{def:oit-eval-katz-igusa}`). -/
def katzRuleOfIgusaFrame (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b) (v₀ : A) :
    KatzModularRule R Ωp Ωm a b kp km A :=
  katzRuleOfFiber kp km φ₀.trivPlus.symm φ₀.trivMinus.symm v₀

/-- Definitional unfolding of `katzRuleOfIgusaFrame`. -/
theorem katzRuleOfIgusaFrame_def (kp km : ℤ) (φ₀ : PelIgusaFrame R Ωp Ωm a b) (v₀ : A) :
    katzRuleOfIgusaFrame kp km φ₀ v₀ =
      katzRuleOfFiber kp km φ₀.trivPlus.symm φ₀.trivMinus.symm v₀ := rfl

/-- Evaluating `katzRuleOfIgusaFrame kp km φ₀ v₀` at `φ₀` recovers `v₀`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self (kp km : ℤ)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (v₀ : A) :
    evalKatzAtIgusaFrame (katzRuleOfIgusaFrame kp km φ₀ v₀) φ₀ = v₀ :=
  katzRuleOfFiber_eval_base kp km φ₀.trivPlus.symm φ₀.trivMinus.symm v₀

/-- Evaluating `katzRuleOfIgusaFrame kp km φ₀ v₀` at any frame `φ`
(`\label{thm:oit-igusa-katz-equiv}`). -/
theorem evalKatzAtIgusaFrame_katzRuleOfIgusaFrame (kp km : ℤ)
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) (v₀ : A) :
    evalKatzAtIgusaFrame (katzRuleOfIgusaFrame kp km φ₀ v₀) φ =
      (bidegreeDetChar kp km (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 : Rˣ) • v₀ := by
  rw [evalKatzAtIgusaFrame_eq_transitionLevi_smul _ φ₀ φ,
    evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self]

/-- Covariant `R`-linear pushforward of `KatzModularRule` along any `R`-linear map `L : A →ₗ[R] B`
(`\label{thm:oit-igusa-katz-equiv}`). -/
def mapKatzModularRule (L : A →ₗ[R] B) :
    KatzModularRule R Ωp Ωm a b kp km A →ₗ[R] KatzModularRule R Ωp Ωm a b kp km B where
  toFun f := ⟨fun α ↦ L (f α), fun αp αm gp gm ↦ by
    change L (f (twistCotangentFrame αp gp, twistCotangentFrame αm gm)) =
      (bidegreeDetChar (-kp) (-km) gp gm : Rˣ) • L (f (αp, αm))
    rw [f.map_twist αp αm gp gm, Units.smul_def, Units.smul_def, map_smul]⟩
  map_add' f₁ f₂ := KatzModularRule.ext fun α ↦ map_add L (f₁ α) (f₂ α)
  map_smul' r f := KatzModularRule.ext fun α ↦ map_smul L r (f α)

/-- `evalKatzAtIgusaFrame` commutes with `mapKatzModularRule L`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_mapKatzModularRule (L : A →ₗ[R] B)
    (f : KatzModularRule R Ωp Ωm a b kp km A) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (mapKatzModularRule L f) φ = L (evalKatzAtIgusaFrame f φ) := rfl
end ModularEvaluationAndEquiv

section IgusaKatzEquiv
variable {R Ωp Ωm : Type*} [CommRing R]
  [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ}
/-- **Katz–Igusa Trivialization Isomorphism**: fixing a base `PelIgusaFrame` `φ₀` identifies
`KatzModularRule R Ωp Ωm a b kp km A` `R`-linearly with `A` via `evalKatzAtIgusaFrame · φ₀`
(`\label{thm:oit-igusa-katz-equiv}`). -/
def igusaKatzEquiv (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) :
    KatzModularRule R Ωp Ωm a b kp km A ≃ₗ[R] A :=
  katzRuleEquivFiber kp km A φ₀.trivPlus.symm φ₀.trivMinus.symm

/-- Definitional unfolding of `igusaKatzEquiv`. -/
theorem igusaKatzEquiv_def (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) :
    igusaKatzEquiv kp km A φ₀ =
      katzRuleEquivFiber kp km A φ₀.trivPlus.symm φ₀.trivMinus.symm := rfl

/-- Forward application of `igusaKatzEquiv` evaluates at `φ₀`. -/
@[scoped simp] theorem igusaKatzEquiv_apply (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (f : KatzModularRule R Ωp Ωm a b kp km A) :
    igusaKatzEquiv kp km A φ₀ f = evalKatzAtIgusaFrame f φ₀ := rfl

/-- Inverse application of `igusaKatzEquiv` reconstructs `katzRuleOfIgusaFrame`. -/
@[scoped simp] theorem igusaKatzEquiv_symm_apply (kp km : ℤ) (A : Type*)
    [AddCommGroup A] [Module R A] (φ₀ : PelIgusaFrame R Ωp Ωm a b) (v₀ : A) :
    (igusaKatzEquiv kp km A φ₀).symm v₀ = katzRuleOfIgusaFrame kp km φ₀ v₀ := rfl

/-- Levi transformation law for `igusaKatzEquiv` under `act φ₀ g`
(`\label{thm:oit-igusa-katz-equiv}`). -/
theorem igusaKatzEquiv_act (kp km : ℤ) (A : Type*) [AddCommGroup A] [Module R A]
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b)
    (f : KatzModularRule R Ωp Ωm a b kp km A) :
    igusaKatzEquiv kp km A (act φ₀ g) f =
      (bidegreeDetChar kp km g.1 g.2 : Rˣ) • igusaKatzEquiv kp km A φ₀ f :=
  evalKatzAtIgusaFrame_act f φ₀ g

end IgusaKatzEquiv

section GradedAlgebraAndTowerBridge

variable {R Ωp Ωm : Type*} [CommRing R]
  [AddCommGroup Ωp] [Module R Ωp] [AddCommGroup Ωm] [Module R Ωm] {a b : ℕ}
/-- Evaluating `oneRule` at any `PelIgusaFrame` gives `1 : R`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
@[scoped simp] theorem evalKatzAtIgusaFrame_oneRule (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (oneRule : KatzModularRule R Ωp Ωm a b 0 0 R) φ = 1 := rfl

/-- Multiplicativity of `evalKatzAtIgusaFrame` on `mulRule`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
@[scoped simp] theorem evalKatzAtIgusaFrame_mulRule {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (mulRule f₁ f₂) φ =
      evalKatzAtIgusaFrame f₁ φ * evalKatzAtIgusaFrame f₂ φ := rfl

/-- Power compatibility of `evalKatzAtIgusaFrame` on `powRule`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
@[scoped simp] theorem evalKatzAtIgusaFrame_powRule (m : ℕ) {kp km : ℤ}
    (f : KatzModularRule R Ωp Ωm a b kp km R) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (powRule m f) φ = (evalKatzAtIgusaFrame f φ) ^ m := rfl

/-- Weight-cast invariance of `evalKatzAtIgusaFrame` under `castWeight`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_castWeight {k₁p k₂p k₁m k₂m : ℤ}
    (hkp : k₁p = k₂p) (hkm : k₁m = k₂m) {A : Type*} [AddCommGroup A] [Module R A]
    (f : KatzModularRule R Ωp Ωm a b k₁p k₁m A) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (castWeight hkp hkm f) φ = evalKatzAtIgusaFrame f φ := rfl

/-- Multiplicative compatibility of `igusaKatzEquiv` with `mulRule`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
theorem igusaKatzEquiv_mulRule {k₁p k₁m k₂p k₂m : ℤ} (φ₀ : PelIgusaFrame R Ωp Ωm a b)
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m R) (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m R) :
    igusaKatzEquiv (k₁p + k₂p) (k₁m + k₂m) R φ₀ (mulRule f₁ f₂) =
      igusaKatzEquiv k₁p k₁m R φ₀ f₁ * igusaKatzEquiv k₂p k₂m R φ₀ f₂ := rfl

/-- Unit modular rule `1` in bidegree `(0, 0)` valued in any commutative `R`-algebra `A`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
def oneAlgebraRule (A : Type*) [CommRing A] [Algebra R A] :
    KatzModularRule R Ωp Ωm a b 0 0 A :=
  ⟨fun _ ↦ 1, isKatzEquivariant_const_weight_zero (1 : A)⟩

/-- Evaluating `oneAlgebraRule A` at any Igusa frame gives `1 : A`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_oneAlgebraRule {A : Type*} [CommRing A] [Algebra R A]
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (oneAlgebraRule (Ωp := Ωp) (Ωm := Ωm) (a := a) (b := b) A) φ = 1 := rfl

/-- Graded multiplication of `A`-valued Katz modular rules for any commutative `R`-algebra `A`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
def mulAlgebraRule {A : Type*} [CommRing A] [Algebra R A] {k₁p k₁m k₂p k₂m : ℤ}
    (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m A)
    (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m A) :
    KatzModularRule R Ωp Ωm a b (k₁p + k₂p) (k₁m + k₂m) A where
  toFun α := f₁ α * f₂ α
  map_twist' αp αm gp gm := by
    change f₁ (twistCotangentFrame αp gp, twistCotangentFrame αm gm) *
        f₂ (twistCotangentFrame αp gp, twistCotangentFrame αm gm) =
      (bidegreeDetChar (-(k₁p + k₂p)) (-(k₁m + k₂m)) gp gm : Rˣ) • (f₁ (αp, αm) * f₂ (αp, αm))
    rw [f₁.map_twist, f₂.map_twist, neg_add k₁p k₂p, neg_add k₁m k₂m, bidegreeDetChar_add_weight]
    simp only [Units.smul_def, Units.val_mul, Algebra.smul_def, map_mul]
    ring

/-- Evaluating `mulAlgebraRule f₁ f₂` at `φ` multiplies `evalKatzAtIgusaFrame` values in `A`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_mulAlgebraRule {A : Type*} [CommRing A] [Algebra R A]
    {k₁p k₁m k₂p k₂m : ℤ} (f₁ : KatzModularRule R Ωp Ωm a b k₁p k₁m A)
    (f₂ : KatzModularRule R Ωp Ωm a b k₂p k₂m A) (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (mulAlgebraRule f₁ f₂) φ =
      evalKatzAtIgusaFrame f₁ φ * evalKatzAtIgusaFrame f₂ φ := rfl

/-- Natural-number power of an `A`-valued Katz modular rule in any commutative `R`-algebra `A`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
def powAlgebraRule {A : Type*} [CommRing A] [Algebra R A] (m : ℕ) {kp km : ℤ}
    (f : KatzModularRule R Ωp Ωm a b kp km A) :
    KatzModularRule R Ωp Ωm a b (m • kp) (m • km) A where
  toFun α := f α ^ m
  map_twist' αp αm gp gm := by
    change f (twistCotangentFrame αp gp, twistCotangentFrame αm gm) ^ m =
      (bidegreeDetChar (-(m • kp)) (-(m • km)) gp gm : Rˣ) • (f (αp, αm) ^ m)
    rw [f.map_twist]
    have hp : -(m • kp) = (m : ℤ) * (-kp) := by simp
    have hm : -(m • km) = (m : ℤ) * (-km) := by simp
    rw [hp, hm, bidegreeDetChar_zsmul_weight, zpow_natCast]
    simp only [Units.smul_def, Units.val_pow_eq_pow_val, Algebra.smul_def, map_pow, mul_pow]

/-- Evaluating `powAlgebraRule m f` at `φ` computes `(evalKatzAtIgusaFrame f φ) ^ m` in `A`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_powAlgebraRule {A : Type*} [CommRing A] [Algebra R A]
    (m : ℕ) {kp km : ℤ} (f : KatzModularRule R Ωp Ωm a b kp km A)
    (φ : PelIgusaFrame R Ωp Ωm a b) :
    evalKatzAtIgusaFrame (powAlgebraRule m f) φ = (evalKatzAtIgusaFrame f φ) ^ m := rfl

/-- Base change of scalar Katz modular rules parameterized directly by `PelIgusaFrame` base frames
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
def baseChangeIgusaRule {S ΩSp ΩSm : Type*} [CommRing S]
    [AddCommGroup ΩSp] [Module S ΩSp] [AddCommGroup ΩSm] [Module S ΩSm]
    {kp km : ℤ} (π : R →+* S)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ψ₀ : PelIgusaFrame S ΩSp ΩSm a b)
    (f : KatzModularRule R Ωp Ωm a b kp km R) :
    KatzModularRule S ΩSp ΩSm a b kp km S :=
  baseChangeRule π φ₀.trivPlus.symm φ₀.trivMinus.symm ψ₀.trivPlus.symm ψ₀.trivMinus.symm f

/-- Evaluating `baseChangeIgusaRule π φ₀ ψ₀ f` at `ψ₀` applies `π` to the `φ₀`-evaluation. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_baseChangeIgusaRule_base {S ΩSp ΩSm : Type*}
    [CommRing S] [AddCommGroup ΩSp] [Module S ΩSp] [AddCommGroup ΩSm] [Module S ΩSm]
    {kp km : ℤ} (π : R →+* S)
    (φ₀ : PelIgusaFrame R Ωp Ωm a b) (ψ₀ : PelIgusaFrame S ΩSp ΩSm a b)
    (f : KatzModularRule R Ωp Ωm a b kp km R) :
    evalKatzAtIgusaFrame (baseChangeIgusaRule π φ₀ ψ₀ f) ψ₀ = π (evalKatzAtIgusaFrame f φ₀) :=
  katzRuleEquivFiber_baseChangeRule π
    φ₀.trivPlus.symm φ₀.trivMinus.symm ψ₀.trivPlus.symm ψ₀.trivMinus.symm f

/-- Equivariant compatibility of `baseChangeIgusaRule` and `resIgusaFrame` across every standard
Igusa frame `φ` (`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
theorem evalKatzAtIgusaFrame_baseChange_resIgusaFrame {R_high R_low : Type*}
    [CommRing R_high] [CommRing R_low] {kp km : ℤ} (π : R_high →+* R_low)
    (f : KatzModularRule R_high (Fin a → R_high) (Fin b → R_high) a b kp km R_high)
    (φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    evalKatzAtIgusaFrame
        (baseChangeIgusaRule π (stdPelIgusaFrame R_high a b) (stdPelIgusaFrame R_low a b) f)
        (resIgusaFrame π φ) =
      π (evalKatzAtIgusaFrame f φ) := by
  let g := transitionLevi (stdPelIgusaFrame R_high a b) φ
  rw [resIgusaFrame_def, evalKatzAtIgusaFrame_act, evalKatzAtIgusaFrame_baseChangeIgusaRule_base]
  rw [evalKatzAtIgusaFrame_eq_transitionLevi_smul f (stdPelIgusaFrame R_high a b) φ]
  have hchar : (bidegreeDetChar kp km (pelLeviMap π a b g).1 (pelLeviMap π a b g).2 : R_low) =
      π (bidegreeDetChar kp km g.1 g.2 : R_high) :=
    (congrArg Units.val (unitsMap_bidegreeDetChar π kp km g.1 g.2)).symm
  rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, map_mul, hchar]

/-- Projective-tower evaluation compatibility between `zmodTowerReduceRule` and `resIgusaFrame`
across `ZMod (p ^ m) →+* ZMod (p ^ n)` (`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
theorem evalKatzAtIgusaFrame_zmodTowerReduceRule_resIgusaFrame (p : ℕ) {n m : ℕ} (hnm : n ≤ m)
    {kp km : ℤ}
    (f : KatzModularRule (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m))
      a b kp km (ZMod (p ^ m)))
    (φ : PelIgusaFrame (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m)) a b) :
    evalKatzAtIgusaFrame (zmodTowerReduceRule p hnm f)
        (resIgusaFrame (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) φ) =
      ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)) (evalKatzAtIgusaFrame f φ) :=
  evalKatzAtIgusaFrame_baseChange_resIgusaFrame
    (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) f φ

/-- Top exterior Hodge determinant generator on `Ωp` attached to a `PelIgusaFrame`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
def igusaPosHodgeDetGenerator (φ : PelIgusaFrame R Ωp Ωm a b) : Ωp [⋀^Fin a]→ₗ[R] R :=
  hodgeDetGenerator φ.trivPlus.symm

/-- Contragredient determinant scaling of `igusaPosHodgeDetGenerator` under `act φ g`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
theorem igusaPosHodgeDetGenerator_act (φ : PelIgusaFrame R Ωp Ωm a b) (g : PelLeviGroup R a b) :
    igusaPosHodgeDetGenerator (act φ g) =
      ((Units.map Matrix.detMonoidHom g.1)⁻¹ : Rˣ) • igusaPosHodgeDetGenerator φ := by
  change hodgeDetGenerator (cotangentPairOfIgusaFrame (act φ g)).1 = _
  rw [cotangentPairOfIgusaFrame_act, hodgeDetGenerator_twist_eq_det_smul, ← map_inv, Units.smul_def]
  rfl

/-- Frame-independent Hodge determinant bridge: `katzRuleWeightOnePosEquivHodgeDet` equals
`evalKatzAtIgusaFrame f φ • igusaPosHodgeDetGenerator φ` at every `PelIgusaFrame` `φ`
(`\label{thm:oit-graded-algebra-and-tower-bridge}`). -/
theorem katzRuleWeightOnePosEquivHodgeDet_evalIgusaFrame
    (φ₀ φ : PelIgusaFrame R Ωp Ωm a b) (f : KatzModularRule R Ωp Ωm a b 1 0 R) :
    katzRuleWeightOnePosEquivHodgeDet φ₀.trivPlus.symm φ₀.trivMinus.symm f =
      evalKatzAtIgusaFrame f φ • igusaPosHodgeDetGenerator φ :=
  katzRuleWeightOnePosEquivHodgeDet_apply_any_frame φ₀.trivPlus.symm φ₀.trivMinus.symm f
    (cotangentPairOfIgusaFrame φ)

end GradedAlgebraAndTowerBridge

end KatzIgusaBridge

/-! ### 4. Canonical Hasse Invariant Igusa Trivialization and Mod-`p^n` Lift Uniqueness -/

section HasseTrivializationAndLifts

/-- Characteristic-`p` positive-block Hasse modular rule of Fermat bidegree `(p - 1, 0)` attached
to a Verschiebung matrix `A_V` in base Igusa frame `φ₀` (`\label{def:oit-hasse-katz-rules}`). -/
def hassePosKatzRule {R₁ Ωp Ωm : Type*} [CommRing R₁]
    [AddCommGroup Ωp] [Module R₁ Ωp] [AddCommGroup Ωm] [Module R₁ Ωm]
    (p : ℕ) {a b : ℕ}
    (φ₀ : PelIgusaFrame R₁ Ωp Ωm a b) (A_V : Matrix (Fin a) (Fin a) R₁) :
    KatzModularRule R₁ Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0 R₁ :=
  katzRuleOfIgusaFrame ((p - 1 : ℕ) : ℤ) 0 φ₀ (hasseDet A_V)

/-- Evaluating `hassePosKatzRule p φ₀ A_V` at any Igusa frame `φ` computes the Hasse determinant of
the Verschiebung-twisted matrix `verschiebungBasisChange p (transitionLevi φ₀ φ).1 A_V`
(`\label{thm:oit-charp-hasse-igusa}`). -/
theorem evalKatzAtIgusaFrame_hassePosKatzRule {R₁ Ωp Ωm : Type*} [CommRing R₁]
    [AddCommGroup Ωp] [Module R₁ Ωp] [AddCommGroup Ωm] [Module R₁ Ωm]
    (p : ℕ) [Fact p.Prime] [CharP R₁ p] {a b : ℕ}
    (φ₀ φ : PelIgusaFrame R₁ Ωp Ωm a b) (A_V : Matrix (Fin a) (Fin a) R₁) :
    evalKatzAtIgusaFrame (hassePosKatzRule p φ₀ A_V) φ =
      hasseDet (verschiebungBasisChange p (transitionLevi φ₀ φ).1 A_V) := by
  change evalKatzAtIgusaFrame (katzRuleOfIgusaFrame ((p - 1 : ℕ) : ℤ) 0 φ₀ (hasseDet A_V)) φ = _
  rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame, bidegreeDetChar_def, zpow_zero, mul_one,
    zpow_natCast, hasseDet_verschiebungBasisChange, Units.smul_def, smul_eq_mul]

/-- Characteristic-`p` full split PEL Hasse modular rule of parallel bidegree `(p - 1, p - 1)`
attached to `(Apos, Aneg)` in base frame `φ₀` (`\label{def:oit-hasse-katz-rules}`). -/
def hasseSplitKatzRule {R₁ Ωp Ωm : Type*} [CommRing R₁]
    [AddCommGroup Ωp] [Module R₁ Ωp] [AddCommGroup Ωm] [Module R₁ Ωm]
    (p : ℕ) {a b : ℕ}
    (φ₀ : PelIgusaFrame R₁ Ωp Ωm a b)
    (Apos : Matrix (Fin a) (Fin a) R₁) (Aneg : Matrix (Fin b) (Fin b) R₁) :
    KatzModularRule R₁ Ωp Ωm a b ((p - 1 : ℕ) : ℤ) ((p - 1 : ℕ) : ℤ) R₁ :=
  katzRuleOfIgusaFrame ((p - 1 : ℕ) : ℤ) ((p - 1 : ℕ) : ℤ) φ₀
    (hasseDet (splitPelMatrix Apos Aneg))

/-- Evaluating `hasseSplitKatzRule p φ₀ Apos Aneg` at any frame `φ` matches `hasseDet` of the
`blockDiagUnit`-twisted split PEL Verschiebung matrix (`\label{thm:oit-charp-hasse-igusa}`). -/
theorem evalKatzAtIgusaFrame_hasseSplitKatzRule {R₁ Ωp Ωm : Type*} [CommRing R₁]
    [AddCommGroup Ωp] [Module R₁ Ωp] [AddCommGroup Ωm] [Module R₁ Ωm]
    (p : ℕ) [Fact p.Prime] [CharP R₁ p] {a b : ℕ}
    (φ₀ φ : PelIgusaFrame R₁ Ωp Ωm a b)
    (Apos : Matrix (Fin a) (Fin a) R₁) (Aneg : Matrix (Fin b) (Fin b) R₁) :
    evalKatzAtIgusaFrame (hasseSplitKatzRule p φ₀ Apos Aneg) φ =
      hasseDet (verschiebungBasisChange p
        (blockDiagUnit (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2)
        (splitPelMatrix Apos Aneg)) := by
  change evalKatzAtIgusaFrame (katzRuleOfIgusaFrame _ _ φ₀ _) φ = _
  rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame, bidegreeDetChar_def, zpow_natCast, zpow_natCast,
    hasseDet_splitPelMatrix, hasseDet_verschiebungBasisChange_splitPelMatrix, Units.smul_def,
    smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rfl

/-- Over `ZMod p`, any Verschiebung matrix `A_V` admitting an Igusa trivialization
`verschiebungBasisChange p g A_V = 1` is ordinary and its `hassePosKatzRule` evaluates identically
to `1` on every `ZMod p`-rational Igusa frame (`\label{thm:oit-charp-hasse-igusa}`). -/
theorem hassePosKatzRule_zmod_p_eq_one_of_igusaTriv (p : ℕ) [Fact p.Prime] {a b : ℕ}
    {Ωp Ωm : Type*} [AddCommGroup Ωp] [Module (ZMod p) Ωp] [AddCommGroup Ωm] [Module (ZMod p) Ωm]
    (φ₀ : PelIgusaFrame (ZMod p) Ωp Ωm a b)
    {g : (Matrix (Fin a) (Fin a) (ZMod p))ˣ} {A_V : Matrix (Fin a) (Fin a) (ZMod p)}
    (htriv : verschiebungBasisChange p g A_V = 1) :
    IsOrdinaryVerschiebung A_V ∧
      ∀ φ : PelIgusaFrame (ZMod p) Ωp Ωm a b,
        evalKatzAtIgusaFrame (hassePosKatzRule p φ₀ A_V) φ = 1 := by
  obtain ⟨hord, hdet⟩ := isOrdinaryVerschiebung_of_verschiebungBasisChange_eq_one p htriv
  have hferm : ∀ u : (Matrix (Fin a) (Fin a) (ZMod p))ˣ,
      (u : Matrix (Fin a) (Fin a) (ZMod p)).det ^ (p - 1) = 1 := fun u ↦ by
    let ud : (ZMod p)ˣ := Units.map Matrix.detMonoidHom u
    have hud : ((ud ^ (p - 1) : (ZMod p)ˣ) : ZMod p) = 1 :=
      congrArg Units.val (ZMod.units_pow_card_sub_one_eq_one p ud)
    exact (Units.val_pow_eq_pow_val ud (p - 1)).symm.trans hud
  rw [hferm g, one_mul] at hdet
  refine ⟨hord, fun φ ↦ ?_⟩
  rw [evalKatzAtIgusaFrame_hassePosKatzRule, hasseDet_verschiebungBasisChange_det_pow, hferm,
    hdet, mul_one]

/-- Lifting mod-`p` ordinary Verschiebung/Frobenius blocks across a nilpotent `(p)`-kernel to a
unique mod-`p^n` Barsotti–Tate `OrdinarySlopeSplitting`
(`\label{thm:oit-hasse-ordinary-splitting-bridge}`). -/
theorem ordinarySlopeSplittingOfModPHasseUnits {Rₙ R₁ : Type*} [CommRing Rₙ] [CommRing R₁]
    {p n a b : ℕ} (hpn : (p : Rₙ) ^ n = 0) (π : Rₙ →+* R₁)
    (hsurj : Function.Surjective π) (hker : RingHom.ker π ≤ Ideal.span {(p : Rₙ)})
    {A_conn : Matrix (Fin a) (Fin a) Rₙ} {A_et : Matrix (Fin b) (Fin b) Rₙ}
    (hConn : IsOrdinaryVerschiebung (A_conn.map π))
    (hEt : IsOrdinaryVerschiebung (A_et.map π)) :
    ∃ (uConn : (Matrix (Fin a) (Fin a) Rₙ)ˣ) (uEt : (Matrix (Fin b) (Fin b) Rₙ)ˣ),
      (uConn : Matrix (Fin a) (Fin a) Rₙ) = A_conn ∧
      (uEt : Matrix (Fin b) (Fin b) Rₙ) = A_et ∧
      Nonempty (OrdinarySlopeSplitting Rₙ ((Fin a → Rₙ) × (Fin b → Rₙ)) p n
        (blockOrdinaryF p uConn uEt) (blockOrdinaryV p uConn uEt)) := by
  have hdet_c : IsUnit A_conn.det := by
    apply (isUnit_iff_isUnit_map_of_pow_eq_zero hpn π hsurj hker A_conn.det).mpr
    rw [RingHom.map_det]
    exact (isOrdinaryVerschiebung_def (A_conn.map π)).mp hConn
  have hdet_e : IsUnit A_et.det := by
    apply (isUnit_iff_isUnit_map_of_pow_eq_zero hpn π hsurj hker A_et.det).mpr
    rw [RingHom.map_det]
    exact (isOrdinaryVerschiebung_def (A_et.map π)).mp hEt
  let uConn := ((Matrix.isUnit_iff_isUnit_det A_conn).mpr hdet_c).unit
  let uEt := ((Matrix.isUnit_iff_isUnit_det A_et).mpr hdet_e).unit
  refine ⟨uConn, uEt, IsUnit.unit_spec _, IsUnit.unit_spec _, ⟨?_⟩⟩
  exact (OrdinarySlopeSplitting.ofConnectedEquiv hpn (unitConnIsBarsottiTatePair p uConn)
    (IgusaLevelTower.matrixUnitLinearEquiv uConn) rfl).prod
    (OrdinarySlopeSplitting.ofEtaleEquiv hpn (unitConnIsBarsottiTatePair p uEt).symm
      (IgusaLevelTower.matrixUnitLinearEquiv uEt) rfl)

/-- Converse criterion: if `(F, Matrix.mulVecLin A_V)` on `Fin a → R` admits a purely connected
`OrdinarySlopeSplitting` (`S.etaleProj = 0`), then `IsOrdinaryVerschiebung A_V` holds
(`\label{thm:oit-hasse-ordinary-splitting-bridge}`). -/
theorem isOrdinaryVerschiebung_of_connectedSlopeSplitting {R : Type*} [CommRing R]
    {p n a : ℕ} {F : (Fin a → R) →ₗ[R] (Fin a → R)} {A_V : Matrix (Fin a) (Fin a) R}
    (S : OrdinarySlopeSplitting R (Fin a → R) p n F (Matrix.mulVecLin A_V))
    (he0 : S.etaleProj = 0) :
    IsOrdinaryVerschiebung A_V := by
  apply (isOrdinaryVerschiebung_iff_bijective_mulVecLin A_V).mpr
  refine Function.bijective_iff_has_inverse.mpr ⟨S.connectedVInv, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hL := LinearMap.congr_fun S.connectedVInv_comp_V_connected x
    rwa [he0, sub_zero, LinearMap.comp_id, LinearMap.comp_apply, LinearMap.id_apply] at hL
  · have hR := LinearMap.congr_fun S.V_comp_connectedVInv x
    rwa [he0, sub_zero, LinearMap.comp_apply, LinearMap.id_apply] at hR

/-- Canonical level-`n` Hasse power lift `h ^ (p ^ (n - 1))` of a weight-`(p - 1, 0)` Katz modular
rule, landing in Euler–Fermat–Hasse bidegree `(p ^ (n - 1) • (p - 1), 0)`
(`\label{def:oit-hasse-katz-rules}`). -/
def canonicalHasseLiftKatzRule {Rₙ Ωp Ωm : Type*} [CommRing Rₙ]
    [AddCommGroup Ωp] [Module Rₙ Ωp] [AddCommGroup Ωm] [Module Rₙ Ωm]
    {a b : ℕ} (p n : ℕ) (h : KatzModularRule Rₙ Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0 Rₙ) :
    KatzModularRule Rₙ Ωp Ωm a b ((p ^ (n - 1)) • ((p - 1 : ℕ) : ℤ)) 0 Rₙ :=
  castWeight rfl (smul_zero (p ^ (n - 1))) (powRule (p ^ (n - 1)) h)

/-- Evaluating `canonicalHasseLiftKatzRule p n h` at `φ` computes `canonicalHasseLiftPow p n`. -/
@[scoped simp] theorem evalKatzAtIgusaFrame_canonicalHasseLiftKatzRule {Rₙ Ωp Ωm : Type*}
    [CommRing Rₙ] [AddCommGroup Ωp] [Module Rₙ Ωp] [AddCommGroup Ωm] [Module Rₙ Ωm]
    {a b : ℕ} (p n : ℕ) (h : KatzModularRule Rₙ Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0 Rₙ)
    (φ : PelIgusaFrame Rₙ Ωp Ωm a b) :
    evalKatzAtIgusaFrame (canonicalHasseLiftKatzRule p n h) φ =
      canonicalHasseLiftPow p n (evalKatzAtIgusaFrame h φ) := rfl

/-- Rule-level mod-`p^n` Hasse lift uniqueness: over any `Rₙ` with `(p : Rₙ) ^ n = 0` (`1 ≤ n`),
any two weight-`(p - 1, 0)` Katz rules congruent modulo `p` at a single base frame `φ₀` have
identical `p ^ (n - 1)`-th power rules on ALL Igusa frames
(`\label{thm:oit-canonical-hasse-lift-katz-rule}`). -/
theorem canonicalHasseLiftKatzRule_congruent_unique {Rₙ Ωp Ωm : Type*} [CommRing Rₙ]
    [AddCommGroup Ωp] [Module Rₙ Ωp] [AddCommGroup Ωm] [Module Rₙ Ωm]
    {p : ℕ} [Fact p.Prime] {n a b : ℕ} (hn : 1 ≤ n) (hpn : (p : Rₙ) ^ n = 0)
    (φ₀ : PelIgusaFrame Rₙ Ωp Ωm a b)
    {h₁ h₂ : KatzModularRule Rₙ Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0 Rₙ}
    (hh : evalKatzAtIgusaFrame h₁ φ₀ - evalKatzAtIgusaFrame h₂ φ₀ ∈ Ideal.span {(p : Rₙ)}) :
    canonicalHasseLiftKatzRule p n h₁ = canonicalHasseLiftKatzRule p n h₂ := by
  apply (igusaKatzEquiv ((p ^ (n - 1)) • ((p - 1 : ℕ) : ℤ)) 0 Rₙ φ₀).injective
  rw [igusaKatzEquiv_apply, igusaKatzEquiv_apply, evalKatzAtIgusaFrame_canonicalHasseLiftKatzRule,
    evalKatzAtIgusaFrame_canonicalHasseLiftKatzRule]
  exact canonicalHasseLiftPow_eq_of_sub_mem_span_of_pow_eq_zero hn hpn hh

/-- Euler–Fermat exponentiation law `u ^ (p ^ (n - 1) * (p - 1)) = 1` in `(ZMod (p ^ n))ˣ` deduced
from Fermat's little theorem and `canonicalHasseLiftPow_eq_one_of_sub_one_mem_span`
(`\label{thm:oit-canonical-hasse-lift-katz-rule}`). -/
theorem zmod_pow_units_euler_fermat (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (u : (ZMod (p ^ n))ˣ) :
    u ^ (p ^ (n - 1) * (p - 1)) = 1 := by
  have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega : n ≠ 0)
  let π := ZMod.castHom hdvd (ZMod p)
  have h1 : Units.map π.toMonoidHom u ^ (p - 1) = 1 :=
    ZMod.units_pow_card_sub_one_eq_one p (Units.map π.toMonoidHom u)
  have hker : (u : ZMod (p ^ n)) ^ (p - 1) - 1 ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_one, map_pow]
    exact sub_eq_zero.mpr (congrArg Units.val h1)
  have hspan : (u : ZMod (p ^ n)) ^ (p - 1) - 1 ∈ Ideal.span {(p : ZMod (p ^ n))} := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((u : ZMod (p ^ n)) ^ (p - 1) - 1)
    rw [← hz] at hker ⊢
    rw [RingHom.mem_ker, map_intCast] at hker
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hker
    rw [Ideal.mem_span_singleton]
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    push_cast
    rfl
  have hpow := canonicalHasseLiftPow_eq_one_of_sub_one_mem_span hn
    (prime_pow_eq_zero_zmod p n) hspan
  rw [canonicalHasseLiftPow_def, ← pow_mul, mul_comm (p - 1)] at hpow
  exact Units.ext ((Units.val_pow_eq_pow_val u _).trans hpow)

/-- Global Igusa trivialization modulo `p^n`: over `ZMod (p ^ n)` (`1 ≤ n`), any weight-`(p - 1, 0)`
Katz rule `h` satisfying `evalKatzAtIgusaFrame h φ₀ ≡ 1 (mod p)` has canonical `p ^ (n - 1)`-th
power identically equal to `1` at EVERY Igusa frame `φ`
(`\label{thm:oit-canonical-hasse-lift-katz-rule}`). -/
theorem canonicalHasseLiftKatzRule_zmod_pow_eq_one (p : ℕ) [Fact p.Prime] {n a b : ℕ}
    {Ωp Ωm : Type*} [AddCommGroup Ωp] [Module (ZMod (p ^ n)) Ωp]
    [AddCommGroup Ωm] [Module (ZMod (p ^ n)) Ωm] (hn : 1 ≤ n)
    (φ₀ : PelIgusaFrame (ZMod (p ^ n)) Ωp Ωm a b)
    {h : KatzModularRule (ZMod (p ^ n)) Ωp Ωm a b ((p - 1 : ℕ) : ℤ) 0 (ZMod (p ^ n))}
    (hh : evalKatzAtIgusaFrame h φ₀ - 1 ∈ Ideal.span {(p : ZMod (p ^ n))})
    (φ : PelIgusaFrame (ZMod (p ^ n)) Ωp Ωm a b) :
    evalKatzAtIgusaFrame (canonicalHasseLiftKatzRule p n h) φ = 1 := by
  have hbase : evalKatzAtIgusaFrame (canonicalHasseLiftKatzRule p n h) φ₀ = 1 := by
    rw [evalKatzAtIgusaFrame_canonicalHasseLiftKatzRule]
    exact canonicalHasseLiftPow_eq_one_of_sub_one_mem_span hn (prime_pow_eq_zero_zmod p n) hh
  rw [evalKatzAtIgusaFrame_eq_transitionLevi_smul _ φ₀ φ, hbase]
  have hch : bidegreeDetChar ((p ^ (n - 1)) • ((p - 1 : ℕ) : ℤ)) 0
      (transitionLevi φ₀ φ).1 (transitionLevi φ₀ φ).2 = 1 := by
    rw [bidegreeDetChar_def, zpow_zero, mul_one, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast]
    exact zmod_pow_units_euler_fermat p hn (Units.map Matrix.detMonoidHom (transitionLevi φ₀ φ).1)
  rw [hch, one_smul]

end HasseTrivializationAndLifts

/-! ### 5. End-to-End Signature `(2, 1)` Realizations and Sharpness Counterexamples -/

section Sig21RealizationsAndSharpness

/-- Unconditional integral synthesis for signature `(2, 1)` over `ℤ`: unimodular PEL duality with
switched étale ranks `(1, 2)` and Katz–Igusa evaluation in weights `(3, 2)` and `(4, 4)`
(`\label{thm:oit-sig21-end-to-end}`). -/
theorem sig21IntegralSynthesis :
    Function.Bijective
      (stdPelBilinForm ℤ 2 1 : StdPelSpace ℤ 2 1 →ₗ[ℤ] Module.Dual ℤ (StdPelSpace ℤ 2 1)) ∧
    Module.finrank ℤ ↥(etalePlusSubmodule (stdPelEtaleSubmodule ℤ 2 1)
      (stdPelIdempotentPlus ℤ 2 1)) = 1 ∧
    Module.finrank ℤ ↥(etaleMinusSubmodule (stdPelEtaleSubmodule ℤ 2 1)
      (stdPelIdempotentPlus ℤ 2 1)) = 2 ∧
    evalKatzAtIgusaFrame (mulRule stdKatzRuleInt32 stdKatzRuleInt44) (stdPelIgusaFrame ℤ 2 1) = 1 ∧
    evalKatzAtIgusaFrame stdKatzRuleInt32
      (act (stdPelIgusaFrame ℤ 2 1) (swapMatrixUnitInt2, 1)) = -1 ∧
    evalKatzAtIgusaFrame stdKatzRuleInt44
      (act (stdPelIgusaFrame ℤ 2 1) (swapMatrixUnitInt2, 1)) = 1 := by
  have hp := intPelWitness_unimodular_and_rank_exchange
  have hk := stdKatzRuleInt_32_44_properties
  have hinv : swapMatrixUnitInt2⁻¹ = swapMatrixUnitInt2 := by decide
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_, ?_⟩
  · rw [evalKatzAtIgusaFrame_mulRule, evalKatzAtIgusaFrame_def, evalKatzAtIgusaFrame_def]
    have h32 : stdKatzRuleInt32 (LinearEquiv.refl ℤ _, LinearEquiv.refl ℤ _) = 1 :=
      katzRuleOfFiber_eval_base 3 2 _ _ 1
    have h44 : stdKatzRuleInt44 (LinearEquiv.refl ℤ _, LinearEquiv.refl ℤ _) = 1 :=
      katzRuleOfFiber_eval_base 4 4 _ _ 1
    exact (congrArg₂ (· * ·) h32 h44).trans (mul_one 1)
  · change stdKatzRuleInt32 (cotangentPairOfIgusaFrame _) = -1
    rw [cotangentPairOfIgusaFrame_act, hinv, inv_one, twistCotangentFrame_one]
    exact hk.2.2.2.1
  · change stdKatzRuleInt44 (cotangentPairOfIgusaFrame _) = 1
    rw [cotangentPairOfIgusaFrame_act, hinv, inv_one, twistCotangentFrame_one]
    exact hk.2.2.2.2

/-- End-to-end signature `(2, 1)` synthesis over `ZMod 25` and `ZMod 5`: ordinary slope splitting,
polarization isotropy, congruence kernel order `3125`, weights `(3, 2)` and `(4, 4)` modular
evaluations, and mod-`25` canonical Hasse `5`-th power normalization
(`\label{thm:oit-sig21-end-to-end}`). -/
theorem sig21ZMod25Synthesis :
    let hp25 : (5 : ZMod 25) ^ 2 = 0 := by decide
    let S25 := stdPelOrdinarySplitting (R := ZMod 25) 2 1 (p := 5) (n := 2) hp25
    IsTotallyIsotropicOn (stdPelBilinForm (ZMod 25) 2 1) S25.etaleSubmodule ∧
    IsTotallyIsotropicOn (stdPelBilinForm (ZMod 25) 2 1) S25.connectedSubmodule ∧
    Nat.card (pelCongruenceKer (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) 2 1) = 3125 ∧
    evalKatzAtIgusaFrame stdKatzRuleZMod25Weight32
      (act (stdPelIgusaFrame (ZMod 25) 2 1) (upperTriUnitZMod25⁻¹, twoUnit1x1ZMod25⁻¹)) = 9 ∧
    evalKatzAtIgusaFrame stdKatzRuleZMod25Weight44
      (act (stdPelIgusaFrame (ZMod 25) 2 1) (upperTriUnitZMod25⁻¹, twoUnit1x1ZMod25⁻¹)) = 16 ∧
    hasseDet igusaLiftMatrixZMod25 ≠ 1 ∧
    canonicalHasseLiftPow 5 2 (hasseDet igusaLiftMatrixZMod25) = 1 ∧
    IsOrdinaryVerschiebung ordinaryMatrixZMod5 := by
  have hp25 : (5 : ZMod 25) ^ 2 = 0 := by decide
  let S25 := stdPelOrdinarySplitting (R := ZMod 25) 2 1 (p := 5) (n := 2) hp25
  have hPol25 := stdPelBilinForm_isDieudonnePolarization (ZMod 25) 2 1 5
  have hk25 := stdKatzRuleZMod25_32_44_reduction_and_twist
  have hh25 := igusaLiftMatrixZMod25_det_ne_one_and_canonicalHasseLiftPow_eq_one
  refine ⟨ordinaryEtale_isTotallyIsotropicOn S25 hPol25,
    ordinaryConnected_isTotallyIsotropicOn S25 hPol25,
    natCard_pelCongruenceKer_zmod25_zmod5_sig21, ?_, ?_, hh25.1, hh25.2,
    isOrdinaryVerschiebung_ordinaryMatrixZMod5⟩
  · change stdKatzRuleZMod25Weight32 (cotangentPairOfIgusaFrame _) = 9
    rw [cotangentPairOfIgusaFrame_act, inv_inv, inv_inv]
    exact hk25.2.2.2.1
  · change stdKatzRuleZMod25Weight44 (cotangentPairOfIgusaFrame _) = 16
    rw [cotangentPairOfIgusaFrame_act, inv_inv, inv_inv]
    exact hk25.2.2.2.2

/-- End-to-end signature `(2, 1)` synthesis over `ZMod 9`: ordinary slope splitting, genuine
level-`2` torsion, rank exchange, congruence kernel order `243`, and evaluations `(7, 4)` at
`witnessFrameZMod9` in weights `(3, 2)` and `(4, 4)` (`\label{thm:oit-sig21-end-to-end}`). -/
theorem sig21ZMod9Synthesis :
    Nonempty (OrdinarySlopeSplitting (ZMod 9) (StdPelSpace (ZMod 9) 2 1) 3 2
      (stdPelFrob (ZMod 9) 2 1 3) (stdPelVerschiebung (ZMod 9) 2 1 3)) ∧
    witnessFrameZMod9 ≠ stdPelIgusaFrame (ZMod 9) 2 1 ∧
    Nat.card (pelCongruenceKer (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) 2 1) = 243 ∧
    evalKatzAtIgusaFrame (katzRuleOfIgusaFrame 3 2 (stdPelIgusaFrame (ZMod 9) 2 1) (1 : ZMod 9))
      witnessFrameZMod9 = 7 ∧
    evalKatzAtIgusaFrame (katzRuleOfIgusaFrame 4 4 (stdPelIgusaFrame (ZMod 9) 2 1) (1 : ZMod 9))
      witnessFrameZMod9 = 4 := by
  have hp9 : (3 : ZMod 9) ^ 2 = 0 := by decide
  obtain ⟨hd1, hd2⟩ := pelDetChar_witnessLeviZMod9
  have htr : transitionLevi (stdPelIgusaFrame (ZMod 9) 2 1) witnessFrameZMod9 = witnessLeviZMod9 :=
    transitionLevi_act_right (stdPelIgusaFrame (ZMod 9) 2 1) witnessLeviZMod9
  refine ⟨⟨stdPelOrdinarySplitting 2 1 hp9⟩, witnessFrameZMod9_ne_std,
    natCard_pelCongruenceKer_zmod9_zmod3_sig21, ?_, ?_⟩
  · rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame, htr, bidegreeDetChar_def, Units.smul_def,
      smul_eq_mul, mul_one, Units.val_mul]
    change (((pelDetChar (ZMod 9) 2 1 witnessLeviZMod9).1 ^ (3 : ℕ) : (ZMod 9)ˣ) : ZMod 9) *
      (((pelDetChar (ZMod 9) 2 1 witnessLeviZMod9).2 ^ (2 : ℕ) : (ZMod 9)ˣ) : ZMod 9) = 7
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hd1, hd2]
    decide
  · rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame, htr, bidegreeDetChar_def, Units.smul_def,
      smul_eq_mul, mul_one, Units.val_mul]
    change (((pelDetChar (ZMod 9) 2 1 witnessLeviZMod9).1 ^ (4 : ℕ) : (ZMod 9)ˣ) : ZMod 9) *
      (((pelDetChar (ZMod 9) 2 1 witnessLeviZMod9).2 ^ (4 : ℕ) : (ZMod 9)ˣ) : ZMod 9) = 4
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hd1, hd2]
    decide

/-- Synthesized supersingular obstruction for all `p ≥ 2`: rank-`2` supersingular Barsotti–Tate
operators over `ZMod p` and `ZMod (p ^ 2)` admit no `OrdinarySlopeSplitting` AND fail
`IsOrdinaryVerschiebung` (`\label{thm:oit-sharpness-obstructions}`). -/
theorem supersingularObstructionModPAndPSq {p : ℕ} (hp : 2 ≤ p) :
    IsBarsottiTatePair p (supersingularFModP p) (supersingularVModP p) ∧
    LinearMap.range (supersingularFModP p) ⊓ LinearMap.ker (supersingularFModP p) ≠ ⊥ ∧
    IsEmpty (OrdinarySlopeSplitting (ZMod p) (Fin 2 → ZMod p) p 1
      (supersingularFModP p) (supersingularVModP p)) ∧
    IsEmpty (OrdinarySlopeSplitting (ZMod (p ^ 2)) (Fin 2 → ZMod (p ^ 2)) p 2
      (supersingularFModPSq p) (supersingularVModPSq p)) ∧
    hasseDet (supersingularMatrixModP p) = 0 ∧
    ¬ IsOrdinaryVerschiebung (supersingularMatrixModP p) ∧
    ¬ IsOrdinaryVerschiebung (supersingularMatrixModPSq p) := by
  have h1_p : (1 : ZMod p) ≠ 0 := fun h10 ↦ by
    have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h10)
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hd
    omega
  have h1_psq : (1 : ZMod (p ^ 2)) ≠ 0 := fun h10 ↦ by
    have hd : p ^ 2 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ 2)).mp (by simpa using h10)
    have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd (by omega) hd
    have hge : 4 ≤ p ^ 2 := (sq p).symm ▸ Nat.mul_le_mul hp hp
    omega
  have hdetP : hasseDet (supersingularMatrixModP p) = 0 := by
    have h00 : supersingularMatrixModP p 0 0 = 0 := rfl
    have h01 : supersingularMatrixModP p 0 1 = 0 := rfl
    rw [hasseDet_def, Matrix.det_fin_two, h00, h01]
    ring
  have hdetPSq : hasseDet (supersingularMatrixModPSq p) = -(p : ZMod (p ^ 2)) := by
    have h00 : supersingularMatrixModPSq p 0 0 = 0 := rfl
    have h01 : supersingularMatrixModPSq p 0 1 = (p : ZMod (p ^ 2)) := rfl
    have h10 : supersingularMatrixModPSq p 1 0 = 1 := rfl
    have h11 : supersingularMatrixModPSq p 1 1 = 0 := rfl
    rw [hasseDet_def, Matrix.det_fin_two, h00, h01, h10, h11]
    ring
  refine ⟨supersingularModP_isBarsottiTatePair p, supersingularModP_range_inf_ker_ne_bot hp,
    supersingularModP_isEmpty_ordinarySlopeSplitting hp,
    supersingularModPSq_isEmpty_ordinarySlopeSplitting hp, hdetP, ?_, ?_⟩
  · rw [isOrdinaryVerschiebung_def, ← hasseDet_def, hdetP]
    exact fun ⟨u, hu⟩ ↦ h1_p (by rw [← u.mul_inv, hu, zero_mul])
  · rw [isOrdinaryVerschiebung_def, ← hasseDet_def, hdetPSq]
    intro hu
    rcases hu.pow 2 with ⟨u, hu2⟩
    have hp0 : (-(p : ZMod (p ^ 2))) ^ 2 = 0 := by
      rw [neg_sq]
      exact zmod_p_pow_eq_zero p 2
    rw [hp0] at hu2
    exact h1_psq (by rw [← u.mul_inv, hu2, zero_mul])

/-- Non-nilpotent kernel lifting failure in signature `(2, 1)` along `ℤ →+* ZMod 5`: neither
`pelLeviMap` nor `resIgusaFrame` is surjective (`\label{thm:oit-sharpness-obstructions}`). -/
theorem nonNilpotentIgusaTowerObstructionSig21 :
    ¬ (∀ x ∈ RingHom.ker (Int.castRingHom (ZMod 5)), IsNilpotent x) ∧
    ¬ Function.Surjective (pelLeviMap (Int.castRingHom (ZMod 5)) 2 1) ∧
    ¬ Function.Surjective
      (resIgusaFrame (Int.castRingHom (ZMod 5)) :
        PelIgusaFrame ℤ (Fin 2 → ℤ) (Fin 1 → ℤ) 2 1 →
          PelIgusaFrame (ZMod 5) (Fin 2 → ZMod 5) (Fin 1 → ZMod 5) 2 1) := by
  have hnotLevi : ¬ Function.Surjective (pelLeviMap (Int.castRingHom (ZMod 5)) 2 1) := by
    intro hsurj
    obtain ⟨g, hg⟩ := hsurj (1, twoUnitMatZMod5)
    exact not_exists_lift_twoUnitMatZMod5 ⟨g.2, congrArg Prod.snd hg⟩
  refine ⟨not_forall_isNilpotent_ker_int_zmod5, hnotLevi, fun hsurj ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hsurj (act (stdPelIgusaFrame (ZMod 5) 2 1) (1, twoUnitMatZMod5))
  rw [resIgusaFrame_def] at hφ
  have heq := act_injective (stdPelIgusaFrame (ZMod 5) 2 1) hφ
  exact not_exists_lift_twoUnitMatZMod5
    ⟨(transitionLevi (stdPelIgusaFrame ℤ 2 1) φ).2, congrArg Prod.snd heq⟩

/-- Mod-`25` Fermat weight `(4, 0)` obstruction versus canonical `5`-th power recovery in signature
`(2, 1)`: constant `1` fails weight-`(4, 0)` Katz equivariance (`2⁻⁴ = 11 ≠ 1`), and congruent
lifts `h₁ ≠ h₂` (`1 ≠ 6`) disagree in weight `(4, 0)` yet become identically `1` on all Igusa
frames after `canonicalHasseLiftKatzRule 5 2` (`\label{thm:oit-sharpness-obstructions}`). -/
theorem mod25FermatWeightObstructionVsCanonicalLift :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let φ₀ := stdPelIgusaFrame (ZMod (5 ^ 2)) 2 1
    let h₁ := katzRuleOfIgusaFrame ((5 - 1 : ℕ) : ℤ) 0 φ₀ (1 : ZMod (5 ^ 2))
    let h₂ := katzRuleOfIgusaFrame ((5 - 1 : ℕ) : ℤ) 0 φ₀ (6 : ZMod (5 ^ 2))
    ¬ IsKatzEquivariant (ZMod 25) 4 0
      (fun _ : ((Fin 2 → ZMod 25) ≃ₗ[ZMod 25] (Fin 2 → ZMod 25)) ×
        ((Fin 1 → ZMod 25) ≃ₗ[ZMod 25] (Fin 1 → ZMod 25)) ↦ (1 : ZMod 25)) ∧
    evalKatzAtIgusaFrame h₁ φ₀ - evalKatzAtIgusaFrame h₂ φ₀ ∈ Ideal.span {(5 : ZMod (5 ^ 2))} ∧
    h₁ ≠ h₂ ∧
    canonicalHasseLiftKatzRule 5 2 h₁ = canonicalHasseLiftKatzRule 5 2 h₂ ∧
    ∀ φ : PelIgusaFrame (ZMod (5 ^ 2)) (Fin 2 → ZMod (5 ^ 2)) (Fin 1 → ZMod (5 ^ 2)) 2 1,
      evalKatzAtIgusaFrame (canonicalHasseLiftKatzRule 5 2 h₁) φ = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ₀ := stdPelIgusaFrame (ZMod (5 ^ 2)) 2 1
  let h₁ := katzRuleOfIgusaFrame ((5 - 1 : ℕ) : ℤ) 0 φ₀ (1 : ZMod (5 ^ 2))
  let h₂ := katzRuleOfIgusaFrame ((5 - 1 : ℕ) : ℤ) 0 φ₀ (6 : ZMod (5 ^ 2))
  have hcong : evalKatzAtIgusaFrame h₁ φ₀ - evalKatzAtIgusaFrame h₂ φ₀ ∈
      Ideal.span {(5 : ZMod (5 ^ 2))} := by
    rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self,
      evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self, Ideal.mem_span_singleton]
    exact ⟨-1, by decide⟩
  have hne : h₁ ≠ h₂ := fun heq ↦ by
    have hv := congrArg (fun f ↦ evalKatzAtIgusaFrame f φ₀) heq
    rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self,
      evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self] at hv
    exact absurd hv (by decide)
  have hh1 : evalKatzAtIgusaFrame h₁ φ₀ - 1 ∈ Ideal.span {(5 : ZMod (5 ^ 2))} := by
    rw [evalKatzAtIgusaFrame_katzRuleOfIgusaFrame_self, sub_self]
    exact Ideal.zero_mem _
  refine ⟨constant_fn_not_katzEquivariant_fermat_weight_zmod25 (by decide : 0 < 2)
      (LinearEquiv.refl _ _) (LinearEquiv.refl _ _),
    hcong, hne,
    canonicalHasseLiftKatzRule_congruent_unique (by decide : 1 ≤ 2)
      (prime_pow_eq_zero_zmod 5 2) φ₀ hcong,
    canonicalHasseLiftKatzRule_zmod_pow_eq_one 5 (by decide : 1 ≤ 2) φ₀ hh1⟩

end Sig21RealizationsAndSharpness

end UnitaryShimura.OrdinaryIgusaTrivialization
